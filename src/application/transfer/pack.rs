use super::{BASE, HALF};
use crate::extension::Dot;
use crate::params::{Ring, CONDUCTOR, K, PACK, RING_DEGREE};
use crate::{box_of, sample_extract, Ciphertext, PublicKey, NTT};
use rokoko::common::ring_arithmetic::Representation;
use std::array::from_fn;

pub const E_X: [&[i64]; BASE - 1] = [&[0], &[0, 1], &[-1, 0, 1]];

pub fn boxes() -> [Ring; BASE - 1] {
    from_fn(|x| Ring::from_coefficients(|t| (box_of(t) == x + 1) as u64))
}

pub fn ok(y: &Ciphertext) -> [Ciphertext; BASE - 1] {
    from_fn(|x| {
        let mut ok = Ciphertext(from_fn(|_| Ring::new(NTT)));
        let mut rotated = Ring::new(NTT);
        for &kappa in E_X[x] {
            let shift = (CONDUCTOR as i64 - kappa) as usize & (CONDUCTOR - 1);
            for (sum, y) in ok.0.iter_mut().zip(&y.0) {
                rotated.monomial_minus_one_into(shift, y);
                *sum += &rotated;
                *sum += y;
            }
        }
        ok.0[K] += &Ring::constant((x as u64 + 1) * HALF);
        ok
    })
}

pub fn pack(pk: &PublicKey, y: &Ciphertext) -> [Ring; K + 1] {
    let lwe = ok(y).each_ref().map(|ok| sample_extract::<K>(&ok.0));
    let mut alpha = Ring::new(Representation::StridedCoefficients);
    let mut d = vec![Ring::new(NTT); PACK.len()];
    let digits = lwe.each_ref().map(|(a, _)| {
        let mut digits = Vec::with_capacity(K * RING_DEGREE * PACK.len());
        for a in a {
            for (t, &a) in a.iter().enumerate() {
                let (c, k) = Ring::position(t);
                alpha.0[c].v[k] = a;
            }
            PACK.decompose_into(&alpha, &mut d);
            for t in 0..RING_DEGREE {
                let (c, k) = Ring::position(t);
                digits.extend(d.iter().map(|d| d.0[c].v[k]));
            }
        }
        digits
    });
    let mut sums: [Ring; (BASE - 1) * (K + 1)] = from_fn(|_| Ring::new(NTT));
    for (i, column) in pk.pck.chunks_exact(K + 1).enumerate() {
        for (sums, digits) in sums.chunks_exact_mut(K + 1).zip(&digits) {
            sums.iter_mut()
                .zip(column)
                .for_each(|(sum, key)| sum.fma(key, digits[i]));
        }
    }
    let mut r: [Ring; K + 1] = from_fn(|_| Ring::new(NTT));
    Dot::new(BASE - 1).many_into(&mut r, &boxes(), &sums);
    let b = Ring::from_coefficients(|t| match box_of(t) {
        x @ 1..BASE => lwe[x - 1].1,
        _ => 0,
    });
    let zero = Ring::new(NTT);
    from_fn(|o| match o < K {
        true => &zero - &r[o],
        false => &b - &r[o],
    })
}

#[cfg(test)]
mod tests {
    use super::super::{plus, sign_polynomial};
    use super::*;
    use crate::proof::layout::tests::KEYS;
    use crate::trace::bootstrap_trace;
    use crate::{decrypt, encrypt, phase, trivial};
    use rand::rngs::StdRng;
    use rand::SeedableRng;
    use rokoko::common::arithmetic::centered_i64_from_u64_mod_q_scalar;

    #[test]
    fn the_packed_test_vector_selects_o_times_x() {
        rokoko::common::init_common();
        let (pk, sk) = (&KEYS.0, &KEYS.1);
        let mut rng = StdRng::seed_from_u64(0x9A);
        let sign = trivial(&sign_polynomial());
        for t in [-4, -1, 0, 3] {
            let o = (t >= 0) as i64;
            let input = plus(encrypt(sk, t, &mut rng), HALF);
            let y = bootstrap_trace(pk, &sign, &input).output;
            let phase = centered_i64_from_u64_mod_q_scalar(phase(sk, &y));
            let want = (2 * o - 1) * HALF as i64;
            assert!((phase - want).abs() < HALF as i64 / 2, "y for t = {t}");
            for (x, ok) in ok(&y).iter().enumerate() {
                assert_eq!(
                    decrypt(sk, ok),
                    (x as i64 + 1) * o,
                    "ok_{} for t = {t}",
                    x + 1
                );
            }
            let v = pack(pk, &y);
            for x in 0..BASE as i64 {
                let selected = bootstrap_trace(pk, &v, &encrypt(sk, x, &mut rng)).output;
                assert_eq!(decrypt(sk, &selected), o * x, "x = {x}, t = {t}");
            }
        }
    }
}
