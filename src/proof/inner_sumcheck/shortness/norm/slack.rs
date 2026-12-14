use super::caps::{radix, CAPS, D, RHO, RHO_KS, U};
use crate::params::{Ring, RING_DEGREE};
use crate::proof::layout::{split, Layout, COMPONENTS, GROUPS};
use crate::trace::Trace;
use rokoko::common::matrix::VerticallyAlignedMatrix;
use rokoko::common::ring_arithmetic::RingElement;

pub const ROOTS: usize = RING_DEGREE;
pub const ROOT_LOG: u32 = 13;

const GREEDY: usize = ROOTS - 4;
const HARMONIC: u64 = 7;
const ROOT_BATCH: usize = 16;

const _: () = {
    let mut p = 0;
    while p < GROUPS {
        assert!(root_bound(CAPS[p]) < 1 << ROOT_LOG);
        p += 1;
    }
};

pub const fn root_bound(target: u64) -> u64 {
    (target / GREEDY as u64).isqrt() + HARMONIC
}

fn energy<const R: usize, T: Copy + Into<i64>>(values: &[T]) -> [u64; R] {
    values.iter().fold([0; R], |mut e, &x| {
        e.iter_mut()
            .zip(split::<R>(x.into()))
            .for_each(|(e, t)| *e += (t * t) as u64);
        e
    })
}

pub fn energies(trace: &Trace) -> [u64; GROUPS] {
    let u = energy::<{ radix(U) }, _>(trace.u.as_flattened().as_flattened());
    let rho = energy::<{ radix(RHO) }, _>(trace.rho.as_flattened().as_flattened());
    let d = energy::<{ radix(D) }, _>(trace.d.as_flattened().as_flattened());
    let rho_ks = energy::<{ radix(RHO_KS) }, _>(trace.rho_ks.as_flattened());
    let mut e = [0; GROUPS];
    e.iter_mut()
        .zip(u.into_iter().chain(rho).chain(d).chain(rho_ks))
        .for_each(|(e, x)| *e = x);
    e
}

pub fn slack(energies: &[[u64; GROUPS]]) -> Vec<[u16; ROOTS]> {
    let mut targets = Vec::with_capacity(energies.len() * GROUPS);
    for (b, energies) in energies.iter().enumerate() {
        for (p, (&e, &cap)) in energies.iter().zip(&CAPS).enumerate() {
            assert!(
                e <= cap,
                "bootstrap {b} plane {p}: energy {e} over the cap {cap}"
            );
            targets.push(cap - e);
        }
    }
    roots(&targets)
}

pub fn trace_slack(traces: &[Trace]) -> Vec<[u16; ROOTS]> {
    let energies: Vec<[u64; GROUPS]> = traces.iter().map(energies).collect();
    slack(&energies)
}

/// 256 roots below 2^13 whose squares sum to each target: 252 greedy, then four squares.
pub fn roots(targets: &[u64]) -> Vec<[u16; ROOTS]> {
    let mut roots = vec![[0; ROOTS]; targets.len()];
    let mut rests = [0; ROOT_BATCH];
    for (targets, roots) in targets.chunks(ROOT_BATCH).zip(roots.chunks_mut(ROOT_BATCH)) {
        let rests = &mut rests[..targets.len()];
        for (rest, &t) in rests.iter_mut().zip(targets) {
            assert!(
                root_bound(t) < 1 << ROOT_LOG,
                "the target {t} needs roots past 2^{ROOT_LOG}"
            );
            *rest = t;
        }
        for (j, k) in (1..=GREEDY as u64).rev().enumerate() {
            for (rest, roots) in rests.iter_mut().zip(roots.iter_mut()) {
                let x = isqrt_ratio(*rest, k);
                roots[j] = x as u16;
                *rest -= x * x;
            }
        }
        for (roots, &rest) in roots.iter_mut().zip(rests.iter()) {
            roots[GREEDY..].copy_from_slice(&four_squares(rest).map(|x| x as u16));
        }
    }
    roots
}

fn four_squares(m: u64) -> [u64; 4] {
    let up = |x: u64| {
        let r = x.isqrt();
        r + (r * r < x) as u64
    };
    for a in up(m.div_ceil(4))..=m.isqrt() {
        let r1 = m - a * a;
        for b in (up(r1.div_ceil(3))..=a.min(r1.isqrt())).rev() {
            let r2 = r1 - b * b;
            if !two_squares_may_reach(r2) {
                continue;
            }
            let mut c = b.min(r2.isqrt());
            let mut e = (r2 - c * c).isqrt();
            while e <= c {
                match (c * c + e * e).cmp(&r2) {
                    std::cmp::Ordering::Equal => return [a, b, c, e],
                    std::cmp::Ordering::Less => e += 1,
                    std::cmp::Ordering::Greater => c -= 1,
                }
            }
        }
    }
    unreachable!("every integer is a sum of four squares")
}

fn two_squares_may_reach(n: u64) -> bool {
    let odd = n.checked_shr(n.trailing_zeros() & !1).unwrap_or(0);
    odd & 3 != 3 && odd & 7 != 6
}

fn isqrt_ratio(x: u64, k: u64) -> u64 {
    let fits = |r: u64| r as u128 * r as u128 * k as u128 <= x as u128;
    let mut r = (x as f64 / k as f64).sqrt() as u64;
    while !fits(r) {
        r -= 1;
    }
    while fits(r + 1) {
        r += 1;
    }
    r
}

pub fn slack_element(roots: &[u16; ROOTS]) -> Ring {
    Ring::from_coefficients(|t| roots[t] as u64)
}

pub fn place_slack(
    layout: &Layout,
    witness: &mut VerticallyAlignedMatrix<RingElement>,
    roots: &[[u16; ROOTS]],
) {
    assert_eq!(
        roots.len() * COMPONENTS,
        layout.s.len(),
        "one slack element per group"
    );
    let slots = witness.data[layout.s.range()].chunks_exact_mut(COMPONENTS);
    for (x, roots) in slots.zip(roots) {
        x.iter_mut()
            .zip(slack_element(roots).0)
            .for_each(|(x, part)| *x = part);
    }
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::params::{DELTA, K, P};
    use crate::proof::inner_sumcheck::shortness::norm::caps::{LIVE, NORM_PLANES};
    use crate::proof::layout::tests::{IDENTITY, KEYS, TEST_VECTOR};
    use crate::proof::layout::HALF;
    use crate::trace::bootstrap_trace;
    use crate::{decrypt, encrypt, keygen, Ciphertext, NTT};
    use rand::rngs::StdRng;
    use rand::{Rng, SeedableRng};
    use std::array::from_fn;
    use std::sync::LazyLock;

    pub(crate) static ZERO: LazyLock<Trace> = LazyLock::new(|| {
        rokoko::common::init_common();
        let ct = Ciphertext(from_fn(|o| match o < K {
            true => Ring::new(NTT),
            false => Ring::constant(3 * DELTA),
        }));
        bootstrap_trace(&KEYS.0, &TEST_VECTOR, &ct)
    });

    pub(crate) fn squares(roots: &[u16; ROOTS]) -> u64 {
        roots.iter().map(|&r| r as u64 * r as u64).sum()
    }

    fn largest(roots: &[u16; ROOTS]) -> u64 {
        *roots.iter().max().unwrap() as u64
    }

    #[test]
    fn the_root_bound_covers_the_largest_cap() {
        let harmonic: f64 = (1..GREEDY).map(|i| 1.0 / i as f64).sum();
        assert!(harmonic < HARMONIC as f64);
        let cap = *CAPS.iter().max().unwrap();
        let real = (cap as f64 / GREEDY as f64).sqrt() + harmonic;
        assert!(real.floor() as u64 <= root_bound(cap));
        assert_eq!(root_bound(cap), 6343);
        assert!(ROOTS as u64 / 2 * ((1 << ROOT_LOG) - 1u64).pow(2) < cap);
    }

    #[test]
    fn slack_roots_square_to_every_target_below_the_bound() {
        let mut rng = StdRng::seed_from_u64(0x51AC);
        let limit = GREEDY as u64 * ((1 << ROOT_LOG) - HARMONIC).pow(2) - 1;
        let mut caps = CAPS[..LIVE].to_vec();
        caps.dedup();
        caps.push(limit);
        for cap in caps {
            let t = (cap / GREEDY as u64).isqrt();
            let mut ts: Vec<u64> = (0..64).chain([cap, cap - 1, cap / 2, cap / 3]).collect();
            ts.extend((1..200).map(|k| cap.saturating_sub(k * k)));
            ts.extend((0..t.min(64)).flat_map(|k| {
                let s = GREEDY as u64 * (t - k).pow(2);
                [s, s + 2 * k + 1, s - 1]
            }));
            ts.extend((0..32).flat_map(|j| [1 << j, (1 << (2 * j)) - 1, 2 << (2 * j)]));
            ts.extend((0..2000).map(|_| rng.random_range(0..=cap)));
            ts.retain(|&x| x <= cap);
            let bound = root_bound(cap);
            let all = roots(&ts);
            for (i, (&t, r)) in ts.iter().zip(&all).enumerate() {
                assert_eq!(squares(r), t, "target {t}");
                assert!(
                    largest(r) <= bound,
                    "target {t}: {} over {bound}",
                    largest(r)
                );
                if i < 300 {
                    assert_eq!(roots(&[t])[0], *r);
                }
            }
        }
        assert_eq!(roots(&[0]), vec![[0; ROOTS]]);
        assert_eq!(root_bound(limit), (1 << ROOT_LOG) - 1);
    }

    #[test]
    #[should_panic(expected = "the target 16882544700 needs roots past 2^13")]
    fn a_target_past_the_root_bound_is_refused() {
        roots(&[GREEDY as u64 * ((1 << ROOT_LOG) - HARMONIC).pow(2)]);
    }

    #[test]
    fn slack_elements_carry_the_roots() {
        rokoko::common::init_common();
        let ts = [0, 1, CAPS[0], CAPS[3] - 12345, CAPS[7], CAPS[11], 7, 8];
        for (&t, r) in ts.iter().zip(&roots(&ts)) {
            let x = slack_element(r);
            let energy =
                x.0.iter()
                    .map(|c| (c * &c.conjugate()).constant_term_from_incomplete_ntt());
            assert_eq!(energy.sum::<u64>(), t);
            assert!(x.coefficients().iter().zip(r).all(|(&c, &r)| c == r as u64));
        }
    }

    #[test]
    fn a_zero_mask_ciphertext_gets_the_whole_cap_as_slack() {
        let trace = &*ZERO;
        assert!(trace.x.iter().all(|&x| x == 0));
        let counts = [
            trace.u.as_flattened().as_flattened().len(),
            trace.rho.as_flattened().as_flattened().len(),
            trace.d.as_flattened().as_flattened().len(),
            trace.rho_ks.as_flattened().len(),
        ];
        let planes = [0, 4, 7, 8].map(|p| NORM_PLANES[p].count as usize);
        assert_eq!(counts, planes);
        assert_eq!(energies(trace), [0; GROUPS]);
        for (p, r) in slack(&[energies(trace)]).iter().enumerate() {
            assert_eq!(squares(r), CAPS[p], "plane {p}");
            assert!(largest(r) <= root_bound(CAPS[p]), "plane {p}");
        }
        assert_eq!(slack(&[CAPS]), vec![[0; ROOTS]; GROUPS]);
    }

    #[test]
    fn honest_bootstraps_stay_under_the_caps() {
        let (keys, per_key) = (4, 64);
        let mut rng = StdRng::seed_from_u64(0x200);
        let mut all = Vec::with_capacity(keys * per_key);
        for _ in 0..keys {
            let (pk, sk) = keygen(&mut rng);
            for _ in 0..per_key {
                let x = rng.random_range(-4..4);
                let trace = bootstrap_trace(&pk, &TEST_VECTOR, &encrypt(&sk, x, &mut rng));
                assert_eq!(
                    decrypt(&sk, &trace.output),
                    IDENTITY[(x & (P as i64 - 1)) as usize]
                );
                all.push(energies(&trace));
            }
        }
        for p in 0..LIVE {
            assert!(all.iter().all(|e| e[p] <= CAPS[p]), "plane {p}");
        }
        assert!(all.iter().all(|e| e[LIVE..] == [0; GROUPS - LIVE]));
        let honest = &all[..32];
        for (g, r) in slack(honest).iter().enumerate() {
            let (b, p) = (g / GROUPS, g & (GROUPS - 1));
            assert_eq!(squares(r) + honest[b][p], CAPS[p]);
            assert!(largest(r) <= root_bound(CAPS[p]));
        }
    }

    #[test]
    #[should_panic(expected = "bootstrap 1 plane 8: energy 33554432 over the cap 12953761")]
    fn a_trace_over_a_cap_is_refused() {
        let trace = &*ZERO;
        let mut over = trace.clone();
        over.rho_ks = [[-HALF as i32; RING_DEGREE]; K];
        slack(&[energies(trace), energies(&over)]);
    }
}
