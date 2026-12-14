use crate::gadget::Gadget;
use crate::params::*;
use crate::{
    blind_rotate_with, key_switch_with, lift, representatives, top_bits, Ciphertext, PublicKey,
    Switched,
};
use rokoko::common::config::{MOD_Q, NUM_SLOTS, SLOT_DEGREE};
use std::array::from_fn;
use std::convert::Infallible;

#[derive(Clone, PartialEq)]
pub struct Trace {
    /// Ciphertext entering the bootstrap, K mask elements and the body.
    pub input: Ciphertext,
    /// Final accumulator of the blind rotation, leaving the bootstrap.
    pub output: Ciphertext,
    /// Key-switched input, K_S mask elements and the body.
    pub switched: Switched,
    /// Lifts in [0, 2^LOG_Q) of the conjugated mask coefficients, the LWE mask, plus MS_ROUND.
    pub pi: [[u64; RING_DEGREE]; K_S],
    /// Lift in [0, 2^LOG_Q) of the body constant term plus MS_ROUND.
    pub pi_b: u64,
    /// Mod-switched mask, the top bits of pi, in [0, CONDUCTOR); the first N drive the steps.
    pub x: [u16; K_S * RING_DEGREE],
    /// Mod-switched body, the top bits of pi_b.
    pub b_tilde: u16,
    /// Step i, row r, digit j at [i][r * BS.len() + j]: BS digits of (Y^x_i - 1) acc_i[r].
    pub u: Box<[[[i32; RING_DEGREE]; (K + 1) * BS.len()]; N]>,
    /// Step i, row r: BS cutoff of the same decomposition.
    pub rho: Box<[[[i32; RING_DEGREE]; K + 1]; N]>,
    /// Row j, digit l: KS digits of the mask rows of the input.
    pub d: [[[i8; RING_DEGREE]; KS.len()]; K],
    /// Row j: KS cutoff of the same decomposition.
    pub rho_ks: [[i32; RING_DEGREE]; K],
}

pub fn element<T: Copy + Into<i64>>(coefficients: &[T; RING_DEGREE]) -> Ring {
    Ring::from_coefficients(|t| lift(coefficients[t].into()))
}

fn centered(c: u64) -> i64 {
    c as i64 - (c > MOD_Q / 2) as i64 * MOD_Q as i64
}

trait Small: Copy + Into<i64> {
    fn narrow(x: i64) -> Self;
}

impl Small for i8 {
    fn narrow(x: i64) -> Self {
        x as i8
    }
}

impl Small for i32 {
    fn narrow(x: i64) -> Self {
        x as i32
    }
}

fn natural<T: Small>(coefficients: &Ring, values: &mut [T; RING_DEGREE]) {
    for (c, part) in coefficients.0.iter().enumerate() {
        for (r, row) in part.v.chunks_exact(NUM_SLOTS).enumerate() {
            for (s, &x) in row.iter().enumerate() {
                values[(s * SLOT_DEGREE + r) * E + c] = T::narrow(centered(x));
            }
        }
    }
}

fn record<T: Small>(
    gadget: &Gadget,
    c: &Ring,
    strided_digits: &mut [Ring],
    digits: &mut [[T; RING_DEGREE]],
    cutoff: &mut [i32; RING_DEGREE],
) {
    gadget.decompose_into(c, strided_digits);
    let rest = gadget.cutoff(c, strided_digits);
    strided_digits
        .iter()
        .zip(digits)
        .for_each(|(s, d)| natural(s, d));
    natural(&rest, cutoff);
}

pub fn bootstrap_trace(pk: &PublicKey, v: &[Ring; K + 1], ct: &Ciphertext) -> Trace {
    let mut d = [[[0; RING_DEGREE]; KS.len()]; K];
    let mut rho_ks = [[0; RING_DEGREE]; K];
    let Ok(switched) = key_switch_with::<Infallible>(pk, ct, |j, c, s| {
        record(&KS, c, s, &mut d[j], &mut rho_ks[j]);
        Ok(())
    });
    let (pi, pi_b) = representatives(&switched);
    let x: [u16; K_S * RING_DEGREE] = from_fn(|j| top_bits(pi.as_flattened()[j]) as u16);
    let b_tilde = top_bits(pi_b) as u16;
    let mut u: Box<[_; N]> = vec![[[0; RING_DEGREE]; (K + 1) * BS.len()]; N]
        .try_into()
        .unwrap();
    let mut rho: Box<[_; N]> = vec![[[0; RING_DEGREE]; K + 1]; N].try_into().unwrap();
    let a = from_fn(|j| x[j] as usize);
    let Ok(acc) = blind_rotate_with::<Infallible>(pk, v, &a, b_tilde as usize, |i, r, c, s| {
        record(
            &BS,
            c,
            s,
            &mut u[i][r * BS.len()..][..BS.len()],
            &mut rho[i][r],
        );
        Ok(())
    });
    Trace {
        input: ct.clone(),
        output: Ciphertext(acc),
        switched,
        pi,
        pi_b,
        x,
        b_tilde,
        u,
        rho,
        d,
        rho_ks,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::extension::Dot;
    use crate::{decrypt, encrypt, eval, glwe_zero, keygen, lift, test_polynomial, trivial, NTT};
    use rand::rngs::StdRng;
    use rand::SeedableRng;
    use rokoko::common::ring_arithmetic::Representation;
    use std::slice::from_ref;

    const LUT: [i64; P as usize] = [1, -3, 2, 0, -1, 3, -2, 0];

    fn replay<T: Small>(
        gadget: &Gadget,
        c: &Ring,
        strided_digits: &mut [Ring],
        digits: &[[T; RING_DEGREE]],
        cutoff: &[i32; RING_DEGREE],
    ) {
        for (l, (s, d)) in strided_digits.iter_mut().zip(digits).enumerate() {
            let half = 1i64 << (gadget.log_bases[l] - 1);
            for (t, &x) in d.iter().enumerate() {
                assert!((-half..half).contains(&x.into()));
                let (part, k) = Ring::position(t);
                s.0[part].v[k] = lift(x.into());
            }
            s.0.iter_mut()
                .for_each(|s| s.representation = Representation::StridedCoefficients);
        }
        let rest = gadget.cutoff(c, strided_digits);
        let half = 1i64 << (gadget.log_cutoff - 1);
        for (t, &x) in cutoff.iter().enumerate() {
            let (part, k) = Ring::position(t);
            assert!((-half..half).contains(&x.into()));
            assert_eq!(centered(rest.0[part].v[k]), x.into());
        }
    }

    #[test]
    fn traces_of_every_message_replay_to_the_output_of_eval() {
        let mut rng = StdRng::seed_from_u64(1);
        let (pk, sk) = keygen(&mut rng);
        let v = trivial(&test_polynomial(&LUT));
        for m in -(P as i64 / 2)..P as i64 / 2 {
            let ct = encrypt(&sk, m, &mut rng);
            let trace = bootstrap_trace(&pk, &v, &ct);
            assert_eq!(trace.output, eval(&pk, &[1], &LUT, from_ref(&ct)));
            assert_eq!(
                decrypt(&sk, &trace.output),
                LUT[(m & (P as i64 - 1)) as usize]
            );
            let Ok(switched) = key_switch_with::<Infallible>(&pk, &ct, |j, c, s| {
                replay(&KS, c, s, &trace.d[j], &trace.rho_ks[j]);
                Ok(())
            });
            let (pi, pi_b) = representatives(&switched);
            assert!(trace.pi == pi && trace.pi_b == pi_b && trace.input == ct);
            assert_eq!(switched, trace.switched);
            let a = from_fn(|j| trace.x[j] as usize);
            let b = trace.b_tilde as usize;
            let Ok(acc) = blind_rotate_with::<Infallible>(&pk, &v, &a, b, |i, r, c, s| {
                replay(
                    &BS,
                    c,
                    s,
                    &trace.u[i][r * BS.len()..][..BS.len()],
                    &trace.rho[i][r],
                );
                Ok(())
            });
            assert_eq!(Ciphertext(acc), trace.output);
        }
    }

    #[test]
    fn an_encrypted_test_vector_bootstraps_like_its_polynomial() {
        let mut rng = StdRng::seed_from_u64(2);
        let (pk, sk) = keygen(&mut rng);
        let mut v: [Ring; K + 1] = glwe_zero(&mut rng, &sk.z, &mut Dot::new(K), SIGMA_BK)
            .try_into()
            .unwrap();
        v[K] += &test_polynomial(&LUT);
        assert!(v[..K].iter().all(|r| *r != Ring::new(NTT)));
        for m in -(P as i64 / 2)..P as i64 / 2 {
            let trace = bootstrap_trace(&pk, &v, &encrypt(&sk, m, &mut rng));
            assert_eq!(
                decrypt(&sk, &trace.output),
                LUT[(m & (P as i64 - 1)) as usize]
            );
        }
    }
}
