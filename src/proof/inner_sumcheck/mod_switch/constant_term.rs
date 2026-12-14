use super::{body_bits, body_one_hot, body_sum, mask_one_hot, one_hot_sums};
use crate::extension::power_into;
use crate::params::*;
use crate::proof::inner_sumcheck::helpers::{add_scaled, draw_ring, eq_table, split};
use crate::proof::inner_sumcheck::values::Side;
use crate::proof::layout::{Layout, COMPONENTS, CT_SLOTS, ELEMENTS, MASKS, PLANES};
use crate::NTT;
use rokoko::common::config::MOD_Q;
use rokoko::common::ring_arithmetic::RingElement;
use rokoko::hexl::bindings::{add_mod, multiply_mod, sub_mod};
use rokoko::protocol::snark::{
    combination, eq, table, witness_in, Claim, ClaimExpr, Region, Transcript, Vars, Weight,
};
use std::array::from_fn;
use std::iter::once;

pub const REPS: usize = 3;
pub(super) const TYPES: usize = 5;
pub(super) const J_VARS: usize = (K_S * RING_DEGREE).ilog2() as usize;
pub(super) const M_VARS: usize = K_S.ilog2() as usize;

pub(super) type At<'a> = (usize, &'a RingElement);
type Push = fn(&mut Groups, &Blocks, At, &Repetition, &Polys, u64);

const PUSHES: [Push; TYPES] = [
    mask_one_hot::push,
    one_hot_sums::push,
    body_sum::push,
    body_one_hot::push,
    body_bits::push,
];

pub(super) const TARGETS: [u64; TYPES] = [
    mask_one_hot::TARGET,
    one_hot_sums::TARGET,
    body_sum::TARGET,
    body_one_hot::TARGET,
    body_bits::TARGET,
];

#[derive(Clone)]
pub(super) struct Repetition {
    pub(super) link: Vec<u64>,
    pub(super) sums: Vec<u64>,
    pub(super) body: Vec<u64>,
    pub(super) mu: [u64; TYPES],
}

#[derive(Clone)]
pub struct Draw {
    bootstrap_vars: usize,
    reps: [Repetition; REPS],
}

pub(super) struct Polys {
    pub(super) conj_theta: Ring,
    pub(super) degree_conj_theta: Ring,
    pub(super) conj_v: Ring,
    pub(super) conj_w: Ring,
    pub(super) conj_w_top: Ring,
}

#[derive(Clone, Copy)]
pub(super) struct Block {
    at: Vars,
    shift: usize,
}

pub(super) struct Blocks {
    pub(super) bootstrap_vars: usize,
    pub(super) j: Block,
    pub(super) h: Block,
    pub(super) m: Block,
    pub(super) p: Block,
    pub(super) eb_h: Block,
    pub(super) o: Block,
    pub(super) d: Block,
}

#[derive(Clone)]
pub(super) enum Factor {
    Eq(Vec<u64>),
    Table(Vec<u64>),
}

#[derive(Clone)]
struct Part {
    rep: usize,
    gamma: RingElement,
    b: Vec<u64>,
    factors: Vec<(Block, Factor)>,
}

pub(super) struct Group {
    region: Region,
    b: Vars,
    component: Block,
    parts: Vec<Part>,
}

pub(super) struct Groups {
    pub(super) e: Group,
    pub(super) pi: Group,
    pub(super) eb: Group,
    pub(super) input: Group,
}

pub(super) fn negated(x: u64) -> u64 {
    unsafe { sub_mod(0, x, MOD_Q) }
}

pub(super) fn unit(k: usize, len: usize) -> Vec<u64> {
    (0..len).map(|x| (x == k) as u64).collect()
}

pub(super) fn padded_eq(point: &[u64], len: usize) -> Vec<u64> {
    let mut t = eq_table(point);
    t.resize(len, 0);
    t
}

pub(super) fn top_bit(p: usize) -> u64 {
    match (MS_SHIFT..LOG_Q).contains(&(p as u32)) {
        true => 1 << (p - MS_SHIFT as usize),
        false => 0,
    }
}

fn bit(p: usize) -> u64 {
    match p < LOG_Q as usize {
        true => 1 << p,
        false => 0,
    }
}

pub(super) fn conjugated(coefficient: impl Fn(usize) -> u64) -> Ring {
    Ring::from_coefficients(coefficient).conjugate()
}

pub(super) fn times(x: &Ring, c: u64) -> Ring {
    let mut y = Ring::new(NTT);
    y.fma(x, c);
    y
}

pub(super) fn body_word(blocks: &Blocks) -> Vec<(Block, Factor)> {
    vec![
        (blocks.m, Factor::Table(unit(K_S, MASKS))),
        (blocks.p, Factor::Table(unit(0, PLANES))),
    ]
}

/// ct(w·x) is the constant term of ⟨constant_readout(w), components of x⟩.
fn constant_readout(w: &Ring) -> [RingElement; COMPONENTS] {
    let mut shifted = RingElement::zero(NTT);
    power_into(&mut shifted, 1, &w.0[1]);
    [w.0[0].clone(), shifted]
}

fn target(mu: &[u64; TYPES]) -> u64 {
    TARGETS.iter().zip(mu).fold(0, |acc, (&t, &m)| unsafe {
        add_mod(acc, multiply_mod(t, m, MOD_Q), MOD_Q)
    })
}

impl Polys {
    fn new() -> Polys {
        Polys {
            conj_theta: conjugated(|_| 1),
            degree_conj_theta: conjugated(|_| RING_DEGREE as u64),
            conj_v: conjugated(|t| t as u64),
            conj_w: conjugated(bit),
            conj_w_top: conjugated(top_bit),
        }
    }
}

impl Factor {
    fn weight(&self, at: Vars) -> Weight {
        match self {
            Factor::Eq(point) => eq(point.clone()).on(at),
            Factor::Table(values) => table(values.clone()).on(at),
        }
    }

    fn values(&self) -> Vec<u64> {
        match self {
            Factor::Eq(point) => eq_table(point),
            Factor::Table(values) => values.clone(),
        }
    }
}

fn group<const L: usize>(layout: &Layout, region: Region, lens: [usize; L]) -> (Group, [Block; L]) {
    let (b, mut rest, component) = split(layout, region);
    let blocks = lens.map(|len| {
        let (at, tail) = rest.split_at(len);
        rest = tail;
        Block {
            at,
            shift: tail.len() + component.len(),
        }
    });
    assert!(rest.is_empty(), "the blocks leave index bits unweighted");
    let component = Block {
        at: component,
        shift: 0,
    };
    let group = Group {
        region,
        b,
        component,
        parts: Vec::new(),
    };
    (group, blocks)
}

impl Group {
    pub(super) fn push(
        &mut self,
        (rep, c): At,
        gamma: Ring,
        b: &[u64],
        factors: Vec<(Block, Factor)>,
    ) {
        for (part, gamma) in constant_readout(&gamma).iter().enumerate() {
            let mut factors = factors.clone();
            factors.push((self.component, Factor::Table(unit(part, COMPONENTS))));
            self.parts.push(Part {
                rep,
                gamma: c * gamma,
                b: b.to_vec(),
                factors,
            });
        }
    }

    fn expr(&self) -> ClaimExpr {
        let parts = self.parts.iter().map(|p| {
            let factors = once(eq(p.b.clone()).on(self.b))
                .chain(p.factors.iter().map(|(block, f)| f.weight(block.at)))
                .collect();
            (p.gamma.clone(), factors)
        });
        combination(parts.collect()).on(self.region.vars()) * witness_in(self.region)
    }

    fn tables(&self, len: usize) -> Vec<Vec<u64>> {
        self.parts
            .iter()
            .map(|p| {
                let mut t = vec![1; len];
                for (block, f) in &p.factors {
                    let values = f.values();
                    let mask = values.len() - 1;
                    for (i, x) in t.iter_mut().enumerate() {
                        *x = unsafe { multiply_mod(*x, values[(i >> block.shift) & mask], MOD_Q) };
                    }
                }
                t
            })
            .collect()
    }
}

impl Groups {
    fn all(&self) -> [&Group; 4] {
        [&self.e, &self.pi, &self.eb, &self.input]
    }

    fn expr(&self) -> ClaimExpr {
        let [e, pi, eb, input] = self.all().map(Group::expr);
        e + pi + eb + input
    }
}

fn accumulate(data: &[RingElement], tables: &[Vec<u64>]) -> Vec<RingElement> {
    let mut acc = vec![RingElement::zero(NTT); tables.len()];
    for (i, x) in data.iter().enumerate() {
        for (a, t) in acc.iter_mut().zip(tables) {
            if t[i] != 0 {
                add_scaled(a, x, t[i]);
            }
        }
    }
    acc
}

impl Draw {
    pub fn new(layout: &Layout, transcript: &mut Transcript) -> Draw {
        let bootstrap_vars = layout.bootstraps.ilog2() as usize;
        let mut scalars =
            |n: usize| -> Vec<u64> { (0..n).map(|_| transcript.sample_u64_mod_q()).collect() };
        let reps = from_fn(|_| Repetition {
            link: scalars(bootstrap_vars + J_VARS),
            sums: scalars(bootstrap_vars + J_VARS),
            body: scalars(bootstrap_vars),
            mu: scalars(TYPES).try_into().unwrap(),
        });
        Draw {
            bootstrap_vars,
            reps,
        }
    }

    fn groups(&self, layout: &Layout, c: &[RingElement; REPS]) -> Groups {
        assert_eq!(
            self.bootstrap_vars,
            layout.bootstraps.ilog2() as usize,
            "the draw is for another number of bootstraps"
        );
        let polys = Polys::new();
        let (e, [j, h]) = group(layout, layout.e, [J_VARS, 1]);
        let pi_blocks = [MASKS.ilog2() as usize, PLANES.ilog2() as usize];
        let (pi, [m, p]) = group(layout, layout.pi, pi_blocks);
        let (eb, [eb_h]) = group(layout, layout.eb, [1]);
        let input_blocks = [ELEMENTS.ilog2() as usize, CT_SLOTS.ilog2() as usize];
        let (input, [o, d]) = group(layout, layout.switched, input_blocks);
        let blocks = Blocks {
            bootstrap_vars: self.bootstrap_vars,
            j,
            h,
            m,
            p,
            eb_h,
            o,
            d,
        };
        let mut groups = Groups { e, pi, eb, input };
        for (rep, (x, c)) in self.reps.iter().zip(c).enumerate() {
            for (push, &mu) in PUSHES.iter().zip(&x.mu) {
                push(&mut groups, &blocks, (rep, c), x, &polys, mu);
            }
        }
        groups
    }

    pub fn values(&self, layout: &Layout, data: &[RingElement]) -> [RingElement; REPS] {
        let one = RingElement::constant(1, NTT);
        let groups = self.groups(layout, &from_fn(|_| one.clone()));
        let mut y: [RingElement; REPS] = from_fn(|_| RingElement::zero(NTT));
        let mut s = RingElement::zero(NTT);
        for g in groups.all() {
            let len = g.region.len() >> self.bootstrap_vars;
            let tables = g.tables(len);
            let sums: Vec<Vec<RingElement>> = (0..layout.bootstraps)
                .map(|b| {
                    let start = g.region.start() + b * len;
                    accumulate(&data[start..start + len], &tables)
                })
                .collect();
            for (a, p) in g.parts.iter().enumerate() {
                s.set_zero();
                for (sums, e) in sums.iter().zip(eq_table(&p.b)) {
                    add_scaled(&mut s, &sums[a], e);
                }
                y[p.rep] += &(&p.gamma * &s);
            }
        }
        y
    }

    pub fn check(&self, values: &[RingElement; REPS]) {
        for (r, (y, x)) in values.iter().zip(&self.reps).enumerate() {
            assert_eq!(
                y.representation, NTT,
                "constant-term value {r} is not in NTT form"
            );
            let (got, want) = (y.constant_term_from_incomplete_ntt(), target(&x.mu));
            assert_eq!(
                got, want,
                "constant-term repetition {r}: ct(Y) = {got}, want {want}"
            );
        }
    }
}

pub fn claim(
    layout: &Layout,
    side: Side,
    transcript: &mut Transcript,
) -> ([RingElement; REPS], Claim) {
    let draw = Draw::new(layout, transcript);
    let values = match side {
        Side::Prover(data) => draw.values(layout, data),
        Side::Verifier(values) => {
            draw.check(&values.constant);
            values.constant.clone()
        }
    };
    transcript.update_with_ring_element_slice(&values);
    let c: [RingElement; REPS] = from_fn(|_| draw_ring(transcript));
    let mut value = RingElement::zero(NTT);
    c.iter().zip(&values).for_each(|(c, y)| value += &(c * y));
    let expr = draw.groups(layout, &c).expr();
    (values, Claim::sums_to(expr, value))
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::proof::inner_sumcheck::fixtures::*;
    use crate::proof::inner_sumcheck::values::Values;
    use crate::proof::layout::extent;
    use rokoko::common::arithmetic::centered_i64_from_u64_mod_q_scalar;
    use rokoko::common::config::DEGREE;
    use rokoko::common::ring_arithmetic::Representation;
    use rokoko::hexl::bindings::inv_mod;
    use rokoko::protocol::snark::{prove_claims, verify_claims, ClaimsProof};

    pub(crate) const LINK: usize = 0;
    pub(crate) const SUMS: usize = 1;
    pub(crate) const BODY_SUM: usize = 2;
    pub(crate) const BODY_LINK: usize = 3;
    pub(crate) const SWITCH: usize = 4;
    pub(crate) const LAST: usize = RING_DEGREE - 1;
    const SEED: u64 = 0x7C;

    fn with_constant(constant: &[RingElement; REPS]) -> Values {
        Values {
            constant: constant.clone(),
            binariness: RingElement::zero(NTT),
            norm: from_fn(|_| RingElement::zero(NTT)),
        }
    }

    fn drawn(layout: &Layout) -> Draw {
        Draw::new(layout, &mut commitment(SEED))
    }

    fn proved(layout: &Layout, w: &Witness) -> (ClaimsProof, [RingElement; REPS], Transcript) {
        let mut hp = commitment(SEED);
        let (values, claim) = claim(layout, Side::Prover(&w.data), &mut hp);
        let (proof, _) = prove_claims(w, &[claim], &mut hp);
        (proof, values, hp)
    }

    fn verified(layout: &Layout, proof: &ClaimsProof, values: &[RingElement; REPS]) -> Transcript {
        let mut hv = commitment(SEED);
        let (_, claim) = claim(layout, Side::Verifier(&with_constant(values)), &mut hv);
        verify_claims((layout.height, layout.width), &[claim], proof, &mut hv);
        hv
    }

    fn with_mu(draw: &Draw, mu: impl Fn(&[u64; TYPES]) -> [u64; TYPES]) -> Draw {
        let mut d = draw.clone();
        d.reps.iter_mut().for_each(|x| x.mu = mu(&x.mu));
        d
    }

    fn holding(layout: &Layout, w: &Witness) -> [bool; TYPES] {
        let draw = drawn(layout);
        from_fn(|k| {
            let unit = with_mu(&draw, |_| from_fn(|i| (i == k) as u64));
            let y = unit.values(layout, &w.data);
            y.iter()
                .all(|y| y.constant_term_from_incomplete_ntt() == TARGETS[k])
        })
    }

    pub(crate) fn expect(layout: &Layout, w: &Witness, broken: &[usize]) {
        let want: [bool; TYPES] = from_fn(|k| !broken.contains(&k));
        assert_eq!(holding(layout, w), want, "relations holding");
        let draw = drawn(layout);
        let verdict = outcome(|| draw.check(&draw.values(layout, &w.data)));
        match broken {
            [] => assert_eq!(verdict, Ok(())),
            _ => {
                let message = verdict.expect_err("a broken relation was accepted");
                assert!(message.contains("constant-term repetition 0"), "{message}");
            }
        }
    }

    pub(crate) fn refuses(x: &mut Instance, changes: &[Change], broken: &[usize]) {
        let layout = x.layout;
        tampered(&mut x.w, changes, |w| expect(&layout, w, broken));
    }

    pub(crate) fn flipped(w: &Witness, x: usize, t: usize) -> Change {
        let c = coefficient(w, x, t);
        assert!(c < 2, "not a bit");
        (x, t, 1 - c as i64)
    }

    pub(crate) fn bumped(w: &Witness, x: usize, t: usize, by: i64) -> Change {
        (
            x,
            t,
            centered_i64_from_u64_mod_q_scalar(coefficient(w, x, t)) + by,
        )
    }

    pub(crate) fn hot(x: u16) -> (usize, usize) {
        let x = x as usize;
        (x >> RING_DEGREE.ilog2(), x & LAST)
    }

    pub(crate) fn inside(x: u16) -> bool {
        (2..LAST - 1).contains(&hot(x).1)
    }

    pub(crate) fn mask_entry(layout: &Layout, b: usize, j: usize, h: usize) -> usize {
        at(layout, layout.e, b, 2 * j + h)
    }

    pub(crate) fn plane(layout: &Layout, b: usize, m: usize, p: usize) -> usize {
        at(layout, layout.pi, b, m * PLANES + p)
    }

    pub(crate) fn digit(layout: &Layout, b: usize, o: usize, d: usize) -> usize {
        at(layout, layout.switched, b, o * CT_SLOTS + d)
    }

    fn inverse(x: &RingElement) -> RingElement {
        let mut h = x.clone();
        h.from_incomplete_ntt_to_homogenized_field_extensions();
        let mut inv = h.inverse();
        inv.from_homogenized_field_extensions_to_incomplete_ntt();
        inv
    }

    fn monomial(k: usize) -> RingElement {
        let mut x = RingElement::new(Representation::Coefficients);
        x.v[k] = 1;
        x.to_representation(NTT);
        x
    }

    fn batched(c: &[RingElement; REPS], y: &[RingElement; REPS]) -> RingElement {
        c.iter()
            .zip(y)
            .fold(RingElement::zero(NTT), |acc, (c, y)| &acc + &(c * y))
    }

    fn forged(
        draw: &Draw,
        truth: &[RingElement; REPS],
        c: &[RingElement; REPS],
    ) -> [RingElement; REPS] {
        let ct = |x: &RingElement| x.constant_term_from_incomplete_ntt();
        let constant = |x: u64| RingElement::constant(x, NTT);
        let gap: [u64; REPS] =
            from_fn(|r| unsafe { sub_mod(target(&draw.reps[r].mu), ct(&truth[r]), MOD_Q) });
        let inv = inverse(&c[0]);
        let ratio = &inv * &c[2];
        let u = (1..DEGREE)
            .map(monomial)
            .find(|u| ct(&(&ratio * u)) != 0)
            .unwrap();
        let rest = &(&c[1] * &constant(gap[1])) + &(&c[2] * &constant(gap[2]));
        let a = ct(&(&inv * &rest).negate());
        let b = ct(&(&ratio * &u));
        let lambda = unsafe { multiply_mod(sub_mod(a, gap[0], MOD_Q), inv_mod(b, MOD_Q), MOD_Q) };
        let d1 = constant(gap[1]);
        let d2 = &constant(gap[2]) + &(&u * &constant(lambda));
        let d0 = (&inv * &(&(&c[1] * &d1) + &(&c[2] * &d2))).negate();
        [&truth[0] + &d0, &truth[1] + &d1, &truth[2] + &d2]
    }

    #[test]
    fn honest_bootstraps_satisfy_every_relation_and_verify() {
        for (bootstraps, seed) in [(1, 0x51), (2, 0x52), (4, 0x54)] {
            let x = placed(bootstraps, seed);
            expect(&x.layout, &x.w, &[]);
            let (proof, values, mut hp) = proved(&x.layout, &x.w);
            let mut hv = verified(&x.layout, &proof, &values);
            assert_eq!(hp.sample_u64(), hv.sample_u64(), "transcripts diverged");
        }
    }

    #[test]
    fn native_values_are_the_claim_sums() {
        for (bootstraps, seed) in [(2, 0x5A), (4, 0x5B)] {
            let x = placed(bootstraps, seed);
            let draw = drawn(&x.layout);
            let values = draw.values(&x.layout, &x.w.data);
            let one = RingElement::constant(1, NTT);
            let groups = draw.groups(&x.layout, &from_fn(|_| one.clone()));
            for (r, y) in values.iter().enumerate() {
                let alone = |g: &Group| Group {
                    region: g.region,
                    b: g.b,
                    component: g.component,
                    parts: g.parts.iter().filter(|p| p.rep == r).cloned().collect(),
                };
                let only = Groups {
                    e: alone(&groups.e),
                    pi: alone(&groups.pi),
                    eb: alone(&groups.eb),
                    input: alone(&groups.input),
                };
                assert_eq!(
                    &only.expr().sum(&x.w),
                    y,
                    "B = {bootstraps}, repetition {r}"
                );
            }
        }
    }

    #[test]
    fn the_repetitions_draw_pairwise_different_points_and_scalars() {
        let n = extent(4).next_power_of_two();
        let draw = drawn(&Layout::new(4, n >> 6, 1 << 6));
        for (r, x) in draw.reps.iter().enumerate() {
            assert_ne!(x.link, x.sums, "repetition {r}");
            assert!(
                (1..TYPES).all(|k| !x.mu[..k].contains(&x.mu[k])),
                "repetition {r}"
            );
            for (q, y) in draw.reps.iter().enumerate().skip(r + 1) {
                let pair = format!("repetitions {r} and {q}");
                assert_ne!(x.link, y.link, "{pair}");
                assert_ne!(x.sums, y.sums, "{pair}");
                assert_ne!(x.body, y.body, "{pair}");
                assert_ne!(x.mu, y.mu, "{pair}");
            }
        }
    }

    #[test]
    fn a_wrong_constant_term_in_any_single_repetition_is_refused() {
        let x = placed(2, 0x66);
        let draw = drawn(&x.layout);
        let honest = draw.values(&x.layout, &x.w.data);
        draw.check(&honest);
        for r in 0..REPS {
            let mut values = honest.clone();
            values[r] += &RingElement::constant(1, NTT);
            let message = outcome(|| draw.check(&values)).unwrap_err();
            let want = format!("constant-term repetition {r}:");
            assert!(message.contains(&want), "{message}");
        }
    }

    #[test]
    fn tampered_values_are_refused() {
        let x = placed(2, 0x60);
        let (proof, honest, _) = proved(&x.layout, &x.w);
        let mut moved = honest.clone();
        moved[1] += &monomial(7);
        let message = outcome(|| {
            verified(&x.layout, &proof, &moved);
        })
        .expect_err("a moved coefficient was accepted");
        assert!(
            message.contains("round claim mismatch in sumcheck round 0"),
            "{message}"
        );
        let mut constant = honest.clone();
        constant[0] += &RingElement::constant(1, NTT);
        let message = outcome(|| {
            verified(&x.layout, &proof, &constant);
        })
        .expect_err("a wrong constant term was accepted");
        assert!(message.contains("constant-term repetition 0"), "{message}");
        verified(&x.layout, &proof, &honest);
    }

    #[test]
    fn values_fitted_to_batching_challenges_drawn_before_their_absorption_are_refused() {
        let mut x = placed(2, 0x65);
        let j = (0..K_S * RING_DEGREE)
            .find(|&j| inside(x.traces[0].x[j]))
            .unwrap();
        let (h, t) = hot(x.traces[0].x[j]);
        let e = mask_entry(&x.layout, 0, j, h);
        let layout = x.layout;
        tampered(&mut x.w, &[(e, t, 0), (e, t + 1, 1)], |w| {
            let mut early = commitment(SEED);
            let draw = Draw::new(&layout, &mut early);
            let truth = draw.values(&layout, &w.data);
            outcome(|| draw.check(&truth)).expect_err("the link is broken");
            let c: [RingElement; REPS] = from_fn(|_| draw_ring(&mut early));
            let constant = forged(&draw, &truth, &c);
            assert_ne!(constant, truth);
            assert_eq!(batched(&c, &constant), batched(&c, &truth));
            draw.check(&constant);
            let mut hp = commitment(SEED);
            let (_, claim) = claim(&layout, Side::Verifier(&with_constant(&constant)), &mut hp);
            let (proof, _) = prove_claims(w, &[claim], &mut hp);
            let message = outcome(|| {
                verified(&layout, &proof, &constant);
            })
            .expect_err("values fitted to early batching challenges were accepted");
            assert!(
                message.contains("round claim mismatch in sumcheck round 0"),
                "{message}"
            );
        });
    }

    #[test]
    fn errors_that_equal_type_scalars_would_cancel_are_refused() {
        let mut x = placed(2, 0x61);
        let b = (0..2)
            .find(|&b| hot(x.traces[b].b_tilde) != (0, 0))
            .unwrap();
        let changes = [
            (at(&x.layout, x.layout.eb, b, 0), 0, 1),
            bumped(&x.w, digit(&x.layout, b, K_S, 0), 0, 1),
        ];
        let layout = x.layout;
        tampered(&mut x.w, &changes, |w| {
            let equal = with_mu(&drawn(&layout), |mu| {
                let mut mu = *mu;
                mu[BODY_SUM] = mu[SWITCH];
                mu
            });
            equal.check(&equal.values(&layout, &w.data));
            expect(&layout, w, &[BODY_SUM, SWITCH]);
        });
    }

    #[test]
    fn opposite_errors_in_two_bootstraps_are_refused() {
        let mut x = placed(2, 0x62);
        let changes = [
            bumped(&x.w, digit(&x.layout, 0, K_S, 1), 0, 1),
            bumped(&x.w, digit(&x.layout, 1, K_S, 1), 0, -1),
        ];
        let layout = x.layout;
        tampered(&mut x.w, &changes, |w| {
            let mut level = drawn(&layout);
            level
                .reps
                .iter_mut()
                .for_each(|r| r.body = vec![(MOD_Q + 1) >> 1]);
            level.check(&level.values(&layout, &w.data));
            expect(&layout, w, &[SWITCH]);
        });
        let j = (0..K_S * RING_DEGREE)
            .find(|&j| inside(x.traces[0].x[j]) && inside(x.traces[1].x[j]))
            .unwrap();
        let mut changes = vec![];
        for (b, by) in [(0, 1i64), (1, -1)] {
            let (h, t) = hot(x.traces[b].x[j]);
            let e = mask_entry(&x.layout, b, j, h);
            changes.extend([(e, t, 0), (e, (t as i64 + by) as usize, 1)]);
        }
        refuses(&mut x, &changes, &[LINK]);
    }
}
