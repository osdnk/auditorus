use crate::params::{BS, K, KS, N, RING_DEGREE};
use crate::proof::layout::{
    offset, BASE_LOG, GROUPS, HALF, KR_DIGITS, KS_SLOTS, MASK, RHO_DIGITS, ROWS, ROW_SLOTS, SLOTS,
    U_DIGITS,
};

pub const LIVE: usize = 12;
pub const SIGMAS: u128 = 8;

pub(super) const U: u32 = BS.log_bases[0];
pub(super) const RHO: u32 = BS.log_cutoff;
pub(super) const D: u32 = KS.log_bases[0];
pub(super) const RHO_KS: u32 = KS.log_cutoff;
pub(super) const KD_PLANE: usize = U_DIGITS + RHO_DIGITS;
pub(super) const KR_PLANE: usize = KD_PLANE + 1;
pub(super) const SLOT_PLANES: [Option<usize>; SLOTS] = slot_planes();
const STEP_ROWS: u64 = (N * (K + 1) * RING_DEGREE) as u64;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Plane {
    pub log: u32,
    pub digit: usize,
    pub count: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Moments {
    pub total: u128,
    pub squares: u128,
    pub fourths: u128,
}

pub const NORM_PLANES: [Plane; GROUPS] = planes();
pub const KD_PLANES: [Plane; KS.len()] = kd_planes();
pub const CAPS: [u64; GROUPS] = caps();

const _: () = {
    assert!(BS.len() == 1 && ROWS == K + 1 && ROW_SLOTS == U_DIGITS + RHO_DIGITS);
    assert!(radix(U) == U_DIGITS && radix(RHO) == RHO_DIGITS && radix(D) == 1);
    assert!(radix(RHO_KS) == KR_DIGITS && KR_PLANE + KR_DIGITS == LIVE && LIVE <= GROUPS);
    assert!(KS.len() <= KS_SLOTS && ROWS * ROW_SLOTS < SLOTS);
    let mut l = 0;
    while l < KS.len() {
        assert!(radix(KS.log_bases[l]) == 1);
        l += 1;
    }
};

pub const fn radix(log: u32) -> usize {
    log.div_ceil(BASE_LOG) as usize
}

const fn planes() -> [Plane; GROUPS] {
    let sources = [
        (U, STEP_ROWS),
        (RHO, STEP_ROWS),
        (D, (K * KS.len() * RING_DEGREE) as u64),
        (RHO_KS, (K * RING_DEGREE) as u64),
    ];
    let mut planes = [Plane {
        log: 1,
        digit: 0,
        count: 0,
    }; GROUPS];
    let mut p = 0;
    let mut s = 0;
    while s < sources.len() {
        let (log, count) = sources[s];
        let mut digit = 0;
        while digit < radix(log) {
            planes[p] = Plane { log, digit, count };
            digit += 1;
            p += 1;
        }
        s += 1;
    }
    assert!(p == LIVE);
    planes
}

const fn kd_planes() -> [Plane; KS.len()] {
    let mut planes = [Plane {
        log: 1,
        digit: 0,
        count: (K * RING_DEGREE) as u64,
    }; KS.len()];
    let mut l = 0;
    while l < KS.len() {
        planes[l].log = KS.log_bases[l];
        l += 1;
    }
    planes
}

const fn slot_planes() -> [Option<usize>; SLOTS] {
    let mut planes = [None; SLOTS];
    let mut c = 0;
    while c < ROWS {
        let mut k = 0;
        while k < ROW_SLOTS {
            planes[ROW_SLOTS * c + k] = Some(k);
            k += 1;
        }
        c += 1;
    }
    planes
}

const fn clamp(x: i64, hi: i64) -> i64 {
    if x < 0 {
        0
    } else if x > hi {
        hi
    } else {
        x
    }
}

const fn below(z: i64, shift: u32, v: i64, top: bool) -> i64 {
    let period = shift + BASE_LOG;
    let (full, part) = if top {
        (0, z)
    } else {
        (z >> period << shift, z & ((1 << period) - 1))
    };
    full + clamp(part - (v << shift), 1 << shift)
}

/// Exact counts of x², x⁴ for one digit of the balanced split, over every value of the plane's range.
pub const fn moments(plane: Plane) -> Moments {
    let radix = radix(plane.log);
    let half = 1i64 << (plane.log - 1);
    let (lo, hi) = (offset(radix) - half, offset(radix) + half);
    assert!(lo >= 0);
    let shift = BASE_LOG * plane.digit as u32;
    let top = plane.digit + 1 == radix;
    let (mut v, last) = if top {
        (lo >> shift, (hi - 1) >> shift)
    } else {
        (0, MASK)
    };
    let mut m = Moments {
        total: (hi - lo) as u128,
        squares: 0,
        fourths: 0,
    };
    while v <= last {
        let n = (below(hi, shift, v, top) - below(lo, shift, v, top)) as u128;
        let t = (v - HALF).unsigned_abs() as u128;
        m.squares += n * t * t;
        m.fourths += n * t * t * t * t;
        v += 1;
    }
    m
}

pub const fn cap(planes: &[Plane]) -> u64 {
    let mut total = 1;
    let mut i = 0;
    while i < planes.len() {
        let t = moments(planes[i]).total;
        if t > total {
            total = t;
        }
        i += 1;
    }
    let (mut mean, mut spread) = (0, 0);
    i = 0;
    while i < planes.len() {
        let m = moments(planes[i]);
        let (n, scale) = (planes[i].count as u128, total / m.total);
        mean += n * m.squares * scale;
        spread +=
            SIGMAS * SIGMAS * n * (m.fourths * m.total - m.squares * m.squares) * scale * scale;
        i += 1;
    }
    let root = spread.isqrt();
    (mean + root + (root * root < spread) as u128).div_ceil(total) as u64
}

const fn caps() -> [u64; GROUPS] {
    let mut caps = [0; GROUPS];
    let mut p = 0;
    while p < GROUPS {
        caps[p] = match p == KD_PLANE {
            true => cap(&KD_PLANES),
            false => cap(&[NORM_PLANES[p]]),
        };
        p += 1;
    }
    caps
}

#[cfg(test)]
pub(super) mod tests {
    use super::*;
    use crate::lift;
    use crate::proof::layout::{digit, split};
    use crate::NTT;
    use rand::rngs::StdRng;
    use rand::{Rng, SeedableRng};
    use rokoko::common::config::{DEGREE, MOD_Q};
    use rokoko::common::decomposition::decompose;
    use rokoko::common::ring_arithmetic::{Representation, RingElement};

    pub(crate) fn exact(plane: Plane) -> (f64, f64) {
        let m = moments(plane);
        let m2 = m.squares as f64 / m.total as f64;
        (m2, m.fourths as f64 / m.total as f64 - m2 * m2)
    }

    fn centered(c: u64) -> i64 {
        c as i64 - (c > MOD_Q / 2) as i64 * MOD_Q as i64
    }

    #[test]
    fn the_split_recomposes_and_is_rokokos() {
        rokoko::common::init_common();
        let mut rng = StdRng::seed_from_u64(0x5917);
        for plane in &NORM_PLANES[..LIVE] {
            let r = radix(plane.log);
            let half = 1i64 << (plane.log - 1);
            let mut values: Vec<i64> = (4..DEGREE).map(|_| rng.random_range(-half..half)).collect();
            values.extend([-half, half - 1, 0, -1]);
            let mut x = RingElement::new(Representation::Coefficients);
            x.v.iter_mut().zip(&values).for_each(|(c, &v)| *c = lift(v));
            x.to_representation(NTT);
            for (k, mut d) in decompose(&[x], BASE_LOG as u64, r).into_iter().enumerate() {
                d.to_representation(Representation::Coefficients);
                for (&v, &c) in values.iter().zip(&d.v) {
                    assert_eq!(digit(v, r, k), centered(c), "{v} digit {k} of {r}");
                }
            }
            for &v in &values {
                let recomposed = (0..r)
                    .rev()
                    .fold(0, |acc, k| (acc << BASE_LOG) + digit(v, r, k));
                assert_eq!(recomposed, v);
                assert!((0..r - 1).all(|k| (-HALF..HALF).contains(&digit(v, r, k))));
            }
        }
        assert_eq!(split::<4>(-(1 << 28)), [0, 0, 0, -16]);
        assert_eq!(split::<4>((1 << 28) - 1), [-1, 0, 0, 16]);
        assert_eq!(split::<1>(-8), [-8]);
    }

    #[test]
    fn exact_moments_match_enumeration() {
        for log in [4, 9, 12, 13, 16, 17, 21] {
            let r = radix(log);
            let half = 1i64 << (log - 1);
            for k in 0..r {
                let mut m = Moments {
                    total: 0,
                    squares: 0,
                    fourths: 0,
                };
                for x in -half..half {
                    let t = digit(x, r, k).unsigned_abs() as u128;
                    m.total += 1;
                    m.squares += t * t;
                    m.fourths += t * t * t * t;
                }
                let plane = Plane {
                    log,
                    digit: k,
                    count: 0,
                };
                assert_eq!(moments(plane), m, "log {log} digit {k}");
            }
        }
    }

    #[test]
    fn exact_moments_match_monte_carlo_on_the_trace_ranges() {
        let mut rng = StdRng::seed_from_u64(0x3C);
        let samples = 1 << 22;
        for (p, &plane) in NORM_PLANES[..LIVE].iter().enumerate() {
            let (r, half) = (radix(plane.log), 1i64 << (plane.log - 1));
            let (mut s2, mut s4, mut s8) = (0.0, 0.0, 0.0);
            for _ in 0..samples {
                let t = digit(rng.random_range(-half..half), r, plane.digit) as f64;
                let t2 = t * t;
                s2 += t2;
                s4 += t2 * t2;
                s8 += t2 * t2 * t2 * t2;
            }
            let n = samples as f64;
            let (m2, var) = exact(plane);
            let m4 = var + m2 * m2;
            let (z2, z4) = (
                (s2 / n - m2) / (var / n).sqrt(),
                (s4 / n - m4) / ((s8 / n - (s4 / n).powi(2)) / n).sqrt(),
            );
            assert!(
                z2.abs() < 6.0 && z4.abs() < 6.0,
                "plane {p}: z {z2:.2} {z4:.2}"
            );
        }
    }

    #[test]
    fn the_caps_are_the_mean_plus_eight_deviations() {
        assert_eq!(
            CAPS,
            [
                10119695063,
                10119695063,
                10119695063,
                158426606,
                10119695063,
                10119695063,
                158426606,
                61210,
                12953761,
                12953761,
                12953761,
                810057,
                0,
                0,
                0,
                0
            ]
        );
        for (p, (&plane, &cap)) in NORM_PLANES.iter().zip(&CAPS).enumerate() {
            let sources = match p == KD_PLANE {
                true => &KD_PLANES[..],
                false => std::slice::from_ref(&plane),
            };
            let (mean, var) = sources.iter().fold((0.0, 0.0), |(mean, var), &source| {
                let (m2, v) = exact(source);
                let n = source.count as f64;
                (mean + n * m2, var + n * v)
            });
            let real = mean + SIGMAS as f64 * var.sqrt();
            assert!(real <= cap as f64 && (cap as f64) < real + 1.0, "plane {p}");
            if p < LIVE {
                let top = plane.digit + 1 == radix(plane.log);
                let width = 1u128
                    << if top {
                        plane.log - BASE_LOG * plane.digit as u32
                    } else {
                        BASE_LOG
                    };
                let m = moments(plane);
                assert_eq!(12 * m.squares, (width * width + 2) * m.total, "plane {p}");
            }
        }
    }

    #[test]
    fn slot_63_belongs_to_no_plane() {
        assert_eq!(SLOT_PLANES[SLOTS - 1], None);
        let counted = SLOT_PLANES.iter().filter(|p| p.is_some()).count();
        assert_eq!(counted, ROWS * ROW_SLOTS);
    }
}
