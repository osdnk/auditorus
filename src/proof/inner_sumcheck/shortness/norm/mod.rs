pub mod caps;
pub mod meter;
pub mod slack;

use crate::proof::inner_sumcheck::helpers::{add_scaled, draw_ring, eq_table, local, split};
use crate::proof::inner_sumcheck::values::Side;
use crate::proof::layout::{Layout, COMPONENTS, GROUPS, KR_DIGITS, SLOTS};
use crate::NTT;
use caps::{CAPS, KD_PLANE, KR_PLANE, LIVE, SLOT_PLANES};
use meter::group_energies;
use rokoko::common::config::MOD_Q;
use rokoko::common::ring_arithmetic::RingElement;
use rokoko::hexl::bindings::{add_mod, multiply_mod};
use rokoko::protocol::snark::{
    combination, eq, table, witness_in, Claim, ClaimExpr, Region, Transcript, Vars, Weight,
};
use std::array::from_fn;

pub const REPS: usize = 3;
const SLOT_VARS: usize = SLOTS.trailing_zeros() as usize;

struct Draw {
    points: [Vec<u64>; REPS],
    bootstrap_vars: usize,
}

impl Draw {
    fn new(layout: &Layout, transcript: &mut Transcript) -> Draw {
        let vars = layout.s.vars().len() - COMPONENTS.ilog2() as usize;
        Draw {
            points: from_fn(|_| (0..vars).map(|_| transcript.sample_u64_mod_q()).collect()),
            bootstrap_vars: layout.bootstraps.ilog2() as usize,
        }
    }

    fn bootstrap(&self, r: usize) -> Vec<u64> {
        self.points[r][..self.bootstrap_vars].to_vec()
    }

    fn planes(&self, r: usize) -> Vec<u64> {
        eq_table(&self.points[r][self.bootstrap_vars..])
    }

    fn values(&self, groups: &[[RingElement; GROUPS]]) -> [RingElement; REPS] {
        from_fn(|r| {
            let mut t = RingElement::zero(NTT);
            let weights = eq_table(&self.points[r]);
            assert_eq!(weights.len(), groups.len() * GROUPS, "one energy per group");
            for (g, &e) in groups.as_flattened().iter().zip(&weights) {
                add_scaled(&mut t, g, e);
            }
            t
        })
    }

    fn check(&self, values: &[RingElement; REPS]) {
        for (r, t) in values.iter().enumerate() {
            assert_eq!(t.representation, NTT, "norm value {r} is not in NTT form");
            let want = self
                .planes(r)
                .iter()
                .zip(&CAPS)
                .fold(0, |acc, (&e, &cap)| unsafe {
                    add_mod(acc, multiply_mod(e, cap, MOD_Q), MOD_Q)
                });
            let got = t.constant_term_from_incomplete_ntt();
            assert_eq!(got, want, "norm repetition {r}: ct(T) = {got}, want {want}");
        }
    }
}

fn windows(layout: &Layout) -> [(Region, Vars); 6] {
    let b = layout.bootstraps.ilog2() as usize;
    let [u1, u2, u3] = layout.u.map(|r| (r, r.vars().leading(b + SLOT_VARS)));
    let (kd, kr, s) = (layout.kd, layout.kr, layout.s);
    [
        u1,
        u2,
        u3,
        (kd, kd.vars().leading(b)),
        (kr, kr.vars()),
        (s, s.vars()),
    ]
}

fn slot_table(planes: &[u64]) -> Vec<u64> {
    SLOT_PLANES
        .iter()
        .map(|p| p.map_or(0, |p| planes[p]))
        .collect()
}

/// Σ_r c_r Σ_{b,p} eq(ρ_r, (b, p)) Σ_{w ∈ G_{b,p}} w·conj(w), the slack of each group included.
fn expr(layout: &Layout, draw: &Draw, cs: &[RingElement; REPS]) -> ClaimExpr {
    let planes: [Vec<u64>; REPS] = from_fn(|r| draw.planes(r));
    let over_b = |region: Region, r: usize| eq(draw.bootstrap(r)).on(split(layout, region).0);
    let merged = |window: Vars, part: &dyn Fn(usize) -> (RingElement, Vec<Weight>)| {
        combination((0..REPS).map(part).collect()).on(window)
    };
    let [u1, u2, u3, (kd, kd_window), (kr, kr_window), (s, s_window)] = windows(layout);
    let steps = [u1, u2, u3].map(|(u, window)| {
        let slots = local(layout, u).leading(SLOT_VARS);
        let weight = merged(window, &|r| {
            let t = table(slot_table(&planes[r])).on(slots);
            (cs[r].clone(), vec![over_b(u, r), t])
        });
        (u, weight)
    });
    let digits = split(layout, kr).1.trailing(KR_DIGITS.ilog2() as usize);
    let groups = s.vars().leading(draw.points[0].len());
    let switches = [
        (
            kd,
            merged(kd_window, &|r| {
                let c = &cs[r] * &RingElement::constant(planes[r][KD_PLANE], NTT);
                (c, vec![over_b(kd, r)])
            }),
        ),
        (
            kr,
            merged(kr_window, &|r| {
                let t = table(planes[r][KR_PLANE..LIVE].to_vec()).on(digits);
                (cs[r].clone(), vec![over_b(kr, r), t])
            }),
        ),
        (
            s,
            merged(s_window, &|r| {
                (cs[r].clone(), vec![eq(draw.points[r].clone()).on(groups)])
            }),
        ),
    ];
    steps
        .into_iter()
        .chain(switches)
        .map(|(region, weight)| weight * witness_in(region) * witness_in(region).conjugate())
        .reduce(|sum, term| sum + term)
        .unwrap()
}

pub fn claim(
    layout: &Layout,
    side: Side,
    transcript: &mut Transcript,
) -> ([RingElement; REPS], Claim) {
    let draw = Draw::new(layout, transcript);
    let values = match side {
        Side::Prover(data) => draw.values(&group_energies(layout, data)),
        Side::Verifier(values) => {
            draw.check(&values.norm);
            values.norm.clone()
        }
    };
    transcript.update_with_ring_element_slice(&values);
    let batch: [RingElement; REPS] = from_fn(|_| draw_ring(transcript));
    let mut value = RingElement::zero(NTT);
    batch
        .iter()
        .zip(&values)
        .for_each(|(c, t)| value += &(c * t));
    (values, Claim::sums_to(expr(layout, &draw, &batch), value))
}

#[cfg(test)]
mod tests {
    use super::slack::tests::{squares, ZERO};
    use super::slack::{energies, roots, slack_element, trace_slack};
    use super::*;
    use crate::params::{K, N};
    use crate::proof::inner_sumcheck::fixtures::*;
    use crate::proof::inner_sumcheck::values::Values;
    use crate::proof::layout::tests::instance;
    use crate::proof::layout::{KS_SLOTS, ROWS, ROW_SLOTS};
    use rokoko::common::ring_arithmetic::Representation;
    use rokoko::protocol::snark::{prove_claims, verify_claims};

    const SEED: u64 = 0x4E;

    fn with_norm(norm: &[RingElement; REPS]) -> Values {
        Values {
            constant: from_fn(|_| RingElement::zero(NTT)),
            binariness: RingElement::zero(NTT),
            norm: norm.clone(),
        }
    }

    fn roundtrip(layout: &Layout, w: &Witness, tamper: impl Fn(&mut [RingElement; REPS])) {
        let mut hp = commitment(SEED);
        let (mut values, proved) = claim(layout, Side::Prover(&w.data), &mut hp);
        let (proof, _) = prove_claims(w, &[proved], &mut hp);
        tamper(&mut values);
        let mut hv = commitment(SEED);
        let (_, verified) = claim(layout, Side::Verifier(&with_norm(&values)), &mut hv);
        verify_claims((layout.height, layout.width), &[verified], &proof, &mut hv);
        assert_eq!(hp.sample_u64(), hv.sample_u64(), "transcripts diverged");
    }

    fn rejected(layout: &Layout, w: &Witness, by: &str) {
        let refusal =
            outcome(|| roundtrip(layout, w, |_| {})).expect_err("a dishonest witness was accepted");
        assert!(refusal.contains(by), "{refusal}");
    }

    fn constant_terms(layout: &Layout, w: &Witness) -> Vec<[u64; GROUPS]> {
        group_energies(layout, &w.data)
            .iter()
            .map(|g| g.each_ref().map(|x| x.constant_term_from_incomplete_ntt()))
            .collect()
    }

    fn set_slack(layout: &Layout, w: &mut Witness, b: usize, p: usize, target: u64) {
        let element = slack_element(&roots(&[target])[0]);
        let first = COMPONENTS * at(layout, layout.s, b, p);
        w.data[first..first + COMPONENTS].clone_from_slice(&element.0);
    }

    fn swap(w: &mut Witness, a: usize, b: usize) {
        (0..COMPONENTS).for_each(|c| w.data.swap(COMPONENTS * a + c, COMPONENTS * b + c));
    }

    #[test]
    fn every_group_and_its_slack_sum_to_the_cap() {
        let x = placed(2, 0x3A);
        let roots = trace_slack(&x.traces);
        for (b, (cts, t)) in constant_terms(&x.layout, &x.w)
            .iter()
            .zip(&x.traces)
            .enumerate()
        {
            assert_eq!(*cts, CAPS, "bootstrap {b}");
            let e = energies(t);
            for p in 0..GROUPS {
                assert_eq!(e[p] + squares(&roots[b * GROUPS + p]), CAPS[p]);
            }
        }
    }

    #[test]
    fn honest_bootstraps_satisfy_the_norm_claim() {
        for (bootstraps, seed) in [(1, 0x46), (2, 0x3B), (4, 0x3C)] {
            let x = placed(bootstraps, seed);
            roundtrip(&x.layout, &x.w, |_| {});
        }
    }

    #[test]
    fn the_values_are_the_claim_sums() {
        let x = placed(2, 0x3D);
        let draw = Draw::new(&x.layout, &mut commitment(SEED));
        let values = draw.values(&group_energies(&x.layout, &x.w.data));
        for (r, t) in values.iter().enumerate() {
            let cs = from_fn(|q| RingElement::constant((q == r) as u64, NTT));
            assert_eq!(&expr(&x.layout, &draw, &cs).sum(&x.w), t, "repetition {r}");
        }
    }

    #[test]
    fn slot_63_is_counted_in_no_plane() {
        let mut x = placed(2, 0x48);
        let honest = constant_terms(&x.layout, &x.w);
        for (b, step) in [(0, 5), (1, 600), (0, 800), (1, 890)] {
            nudge(&mut x.w, u_slot(&x.layout, b, step, SLOTS - 1), 33, 1);
        }
        assert_eq!(constant_terms(&x.layout, &x.w), honest);
        roundtrip(&x.layout, &x.w, |_| {});
    }

    #[test]
    fn a_zero_mask_bootstrap_is_accepted() {
        let (layout, mut traces) = instance(2, 0x3E);
        traces[0] = ZERO.clone();
        let w = witness(&layout, &traces);
        assert_eq!(constant_terms(&layout, &w), vec![CAPS; 2]);
        roundtrip(&layout, &w, |_| {});
    }

    #[test]
    fn a_slack_for_another_target_is_rejected() {
        let mut x = placed(2, 0x3F);
        let target = CAPS[2] - energies(&x.traces[1])[2];
        set_slack(&x.layout, &mut x.w, 1, 2, target + 1);
        rejected(&x.layout, &x.w, "norm repetition 0");
        set_slack(&x.layout, &mut x.w, 1, 2, target);
        roundtrip(&x.layout, &x.w, |_| {});
    }

    #[test]
    fn a_changed_digit_changes_its_plane_and_is_rejected() {
        let mut x = placed(2, 0x40);
        let layout = x.layout;
        for (b, step, c, k) in [(0, 300, 4, 1), (1, N - 1, K, 6), (1, 700, 0, 3)] {
            let at = u_slot(&layout, b, step, ROW_SLOTS * c + k);
            nudge(&mut x.w, at, 12, 1);
            assert_ne!(constant_terms(&layout, &x.w)[b][k], CAPS[k]);
            rejected(&layout, &x.w, "norm repetition 0");
            nudge(&mut x.w, at, 12, -1);
        }
        for at in [
            at(&layout, layout.kd, 1, 3 * KS_SLOTS + 4),
            at(&layout, layout.kr, 0, 2 * KR_DIGITS + 3),
        ] {
            nudge(&mut x.w, at, 100, -1);
            rejected(&layout, &x.w, "norm repetition 0");
            nudge(&mut x.w, at, 100, 1);
        }
        roundtrip(&layout, &x.w, |_| {});
    }

    #[test]
    fn tampered_values_are_rejected() {
        let x = placed(2, 0x41);
        let mut monomial = RingElement::new(Representation::Coefficients);
        monomial.v[1] = 1;
        monomial.to_representation(NTT);
        let off_constant = outcome(|| roundtrip(&x.layout, &x.w, |v| v[1] += &monomial));
        let refusal = off_constant.expect_err("a moved coefficient was accepted");
        assert!(refusal.contains("round claim mismatch"), "{refusal}");
        let one = RingElement::constant(1, NTT);
        let constant = outcome(|| roundtrip(&x.layout, &x.w, |v| v[2] += &one));
        let refusal = constant.expect_err("a wrong constant term was accepted");
        assert!(refusal.contains("norm repetition 2"), "{refusal}");
    }

    #[test]
    fn opposite_slack_errors_in_two_groups_do_not_cancel() {
        let mut x = placed(2, 0x42);
        let layout = x.layout;
        let total = |cts: &[[u64; GROUPS]]| cts.iter().flatten().sum::<u64>();
        let (a, b) = (at(&layout, layout.s, 0, 0), at(&layout, layout.s, 1, 0));
        swap(&mut x.w, a, b);
        assert_eq!(
            total(&constant_terms(&layout, &x.w)),
            2 * CAPS.iter().sum::<u64>()
        );
        rejected(&layout, &x.w, "norm repetition 0");
        swap(&mut x.w, a, b);
        let e = energies(&x.traces[0]);
        let delta = 1 << 20;
        set_slack(&layout, &mut x.w, 0, 1, CAPS[1] - e[1] + delta);
        set_slack(&layout, &mut x.w, 0, 5, CAPS[5] - e[5] - delta);
        assert_eq!(
            total(&constant_terms(&layout, &x.w)),
            2 * CAPS.iter().sum::<u64>()
        );
        rejected(&layout, &x.w, "norm repetition 0");
    }

    #[test]
    fn energy_moved_between_planes_is_rejected() {
        let mut x = placed(2, 0x43);
        let layout = x.layout;
        for step in 0..N {
            for c in 0..ROWS {
                let slot = ROW_SLOTS * c;
                let low = u_slot(&layout, 1, step, slot);
                let top = u_slot(&layout, 1, step, slot + 3);
                swap(&mut x.w, low, top);
            }
        }
        let cts = constant_terms(&layout, &x.w);
        assert_eq!(cts[1].iter().sum::<u64>(), CAPS.iter().sum::<u64>());
        assert!(cts[1][3] > CAPS[3] && cts[1][0] < CAPS[0]);
        rejected(&layout, &x.w, "norm repetition 0");
    }

    #[test]
    #[should_panic(expected = "bootstrap 1 plane 0: energy 30198988800 over the cap 10119695063")]
    fn the_prover_refuses_a_trace_with_its_energy_concentrated_in_one_plane() {
        let (_, mut traces) = instance(2, 0x44);
        traces[1]
            .u
            .as_flattened_mut()
            .as_flattened_mut()
            .iter_mut()
            .for_each(|x| *x = *x & !255 | 128);
        trace_slack(&traces);
    }

    #[test]
    fn the_values_are_absorbed_before_the_batching_challenges() {
        let x = placed(2, 0x47);
        let (honest, _) = claim(&x.layout, Side::Prover(&x.w.data), &mut commitment(SEED));
        let mut other = honest.clone();
        let mut monomial = RingElement::new(Representation::Coefficients);
        monomial.v[7] = 1;
        monomial.to_representation(NTT);
        other[2] += &monomial;
        let (mut ha, mut hb) = (commitment(SEED), commitment(SEED));
        claim(&x.layout, Side::Verifier(&with_norm(&honest)), &mut ha);
        claim(&x.layout, Side::Verifier(&with_norm(&other)), &mut hb);
        assert_ne!(ha.sample_u64(), hb.sample_u64());
    }

    #[test]
    fn the_repetitions_draw_independent_points() {
        let layout = Layout::new(4, 1 << 13, 1 << 6);
        let draw = Draw::new(&layout, &mut commitment(SEED));
        assert!(draw.points.iter().all(|p| p.len() == 2 + 4));
        for (r, q) in [(0, 1), (0, 2), (1, 2)] {
            let (a, b) = (&draw.points[r], &draw.points[q]);
            assert!(
                a.iter().zip(b).all(|(x, y)| x != y),
                "repetitions {r} and {q}"
            );
        }
    }
}
