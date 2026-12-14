pub mod application;
pub mod extension;
pub mod gadget;
pub mod params;
pub mod proof;
pub mod run;
pub mod trace;
pub mod utils;

use extension::Dot;
use params::*;
use rand::seq::index::sample;
use rand::Rng;
use rand_distr::{Distribution, Normal};
use rokoko::common::config::MOD_Q;
use rokoko::common::ring_arithmetic::Representation;
use rokoko::hexl::bindings::{add_mod, multiply_mod};
use std::array::from_fn;
use std::convert::Infallible;
use std::slice::from_mut;

const NTT: Representation = Representation::IncompleteNTT;
const BK_STRIDE: usize = (K + 1) * BS.len() * (K + 1);

#[derive(Clone, Debug, PartialEq)]
pub struct Ciphertext(pub [Ring; K + 1]);

#[derive(Clone, Debug, PartialEq)]
pub struct Switched(pub [Ring; K_S + 1]);

pub struct SecretKey {
    pub s: Vec<bool>,
    pub s_ring: [Ring; K_S],
    pub z: [Ring; K],
}

pub struct PublicKey {
    bk: Vec<Ring>,
    ksk: Vec<Ring>,
    pck: Vec<Ring>,
}

pub fn lift(x: i64) -> u64 {
    if x < 0 {
        MOD_Q - x.unsigned_abs()
    } else {
        x as u64
    }
}

fn uniform(rng: &mut impl Rng) -> Ring {
    let mut x = Ring::new(NTT);
    x.0.iter_mut()
        .for_each(|x| x.v.iter_mut().for_each(|c| *c = rng.random_range(0..MOD_Q)));
    x
}

fn gaussian(rng: &mut impl Rng, sigma: f64) -> Ring {
    let normal = Normal::new(0.0, sigma).unwrap();
    Ring::from_coefficients(|_| lift(normal.sample(rng).round() as i64))
}

fn sparse_bits(rng: &mut impl Rng, len: usize, weight: usize) -> Vec<bool> {
    let mut bits = vec![false; len];
    sample(rng, len, weight)
        .into_iter()
        .for_each(|i| bits[i] = true);
    bits
}

fn from_bits(bits: &[bool]) -> Ring {
    Ring::from_coefficients(|t| bits.get(t).is_some_and(|&b| b) as u64)
}

fn glwe_zero(rng: &mut impl Rng, key: &[Ring], dot: &mut Dot<E>, sigma: f64) -> Vec<Ring> {
    let mut c: Vec<Ring> = key.iter().map(|_| uniform(rng)).collect();
    let mut b = gaussian(rng, sigma);
    dot.many_into(from_mut(&mut b), &c, key);
    c.push(b);
    c
}

pub fn keygen(rng: &mut impl Rng) -> (PublicKey, SecretKey) {
    let s = sparse_bits(rng, N, HW_S);
    let z_bits = sparse_bits(rng, K * RING_DEGREE, HW);
    let s_ring = from_fn(|m| from_bits(&s[m * RING_DEGREE..N.min((m + 1) * RING_DEGREE)]));
    let z: [Ring; K] = from_fn(|j| from_bits(&z_bits[j * RING_DEGREE..(j + 1) * RING_DEGREE]));

    let mut dot = Dot::new(K);
    let mut bk = Vec::with_capacity(N * BK_STRIDE);
    for &s_i in &s {
        for r in 0..=K {
            for j in 0..BS.len() {
                let mut column = glwe_zero(rng, &z, &mut dot, SIGMA_BK);
                if s_i {
                    column[r] += &Ring::constant(BS.factor(j));
                }
                bk.extend(column);
            }
        }
    }

    let mut dot = Dot::new(K_S);
    let mut ksk = Vec::with_capacity(K * KS.len() * (K_S + 1));
    for z_j in &z {
        for l in 0..KS.len() {
            let mut column = glwe_zero(rng, &s_ring, &mut dot, SIGMA_KSK);
            column[K_S].fma(z_j, KS.factor(l));
            ksk.extend(column);
        }
    }

    let mut dot = Dot::new(K);
    let mut pck = Vec::with_capacity(z_bits.len() * PACK.len() * (K + 1));
    for &z_i in &z_bits {
        for l in 0..PACK.len() {
            let mut column = glwe_zero(rng, &z, &mut dot, SIGMA_BK);
            if z_i {
                column[K] += &Ring::constant(PACK.factor(l));
            }
            pck.extend(column);
        }
    }

    (PublicKey { bk, ksk, pck }, SecretKey { s, s_ring, z })
}

pub fn encrypt(sk: &SecretKey, x: i64, rng: &mut impl Rng) -> Ciphertext {
    let mut c = glwe_zero(rng, &sk.z, &mut Dot::new(K), SIGMA_BK);
    c[K] += &Ring::constant(unsafe { multiply_mod(DELTA, lift(x), MOD_Q) });
    Ciphertext(c.try_into().unwrap())
}

fn phase_under(key: &[Ring], ct: &[Ring]) -> u64 {
    let mut a_s = Ring::new(NTT);
    Dot::new(key.len()).many_into(from_mut(&mut a_s), &ct[..key.len()], key);
    (&ct[key.len()] - &a_s).constant_term_from_incomplete_ntt()
}

pub fn phase(sk: &SecretKey, ct: &Ciphertext) -> u64 {
    phase_under(&sk.z, &ct.0)
}

fn decode(phase: u64) -> i64 {
    let q = MOD_Q as u128;
    let x = ((2 * P as u128 * phase as u128 + q) / (2 * q)) as u64 & (P - 1);
    x as i64 - if x >= P / 2 { P as i64 } else { 0 }
}

pub fn decrypt(sk: &SecretKey, ct: &Ciphertext) -> i64 {
    decode(phase(sk, ct))
}

pub fn linear_combination(w: &[i64], cts: &[Ciphertext]) -> Ciphertext {
    assert_eq!(w.len(), cts.len());
    let mut sum = Ciphertext(from_fn(|_| Ring::new(NTT)));
    for (&w, ct) in w.iter().zip(cts) {
        sum.0
            .iter_mut()
            .zip(&ct.0)
            .for_each(|(acc, x)| acc.fma(x, lift(w)));
    }
    sum
}

pub fn box_of(j: usize) -> usize {
    ((j * P as usize + RING_DEGREE) / CONDUCTOR) & (P as usize - 1)
}

pub fn test_polynomial(g: &[i64; P as usize]) -> Ring {
    let half = P as usize / 2;
    assert!((0..half).all(|x| (g[x] + g[x + half]) & (P as i64 - 1) == 0));
    assert!(g.iter().all(|y| (-(half as i64)..half as i64).contains(y)));
    Ring::from_coefficients(|j| unsafe { multiply_mod(DELTA, lift(g[box_of(j)]), MOD_Q) })
}

pub fn trivial(v: &Ring) -> [Ring; K + 1] {
    from_fn(|r| match r < K {
        true => Ring::new(NTT),
        false => v.clone(),
    })
}

fn sample_extract<const M: usize>(ct: &[Ring]) -> ([[u64; RING_DEGREE]; M], u64) {
    let a = from_fn(|m| ct[m].conjugate().coefficients().try_into().unwrap());
    (a, ct[M].constant_term_from_incomplete_ntt())
}

fn representatives(ct: &Switched) -> ([[u64; RING_DEGREE]; K_S], u64) {
    let (a, b) = sample_extract(&ct.0);
    let round = |c: u64| unsafe { add_mod(c, MS_ROUND, MOD_Q) };
    (a.map(|a| a.map(round)), round(b))
}

fn top_bits(c: u64) -> usize {
    (c >> MS_SHIFT) as usize
}

pub fn mod_switch(ct: &Switched) -> ([usize; N], usize) {
    let (a, b) = representatives(ct);
    (from_fn(|j| top_bits(a.as_flattened()[j])), top_bits(b))
}

fn blind_rotate_with<F>(
    pk: &PublicKey,
    v: &[Ring; K + 1],
    a: &[usize; N],
    b: usize,
    mut decompose: impl FnMut(usize, usize, &Ring, &mut [Ring]) -> Result<(), F>,
) -> Result<[Ring; K + 1], F> {
    let mut acc: [Ring; K + 1] = from_fn(|_| Ring::new(NTT));
    for (acc, v) in acc.iter_mut().zip(v) {
        acc.monomial_minus_one_into((CONDUCTOR - b) & (CONDUCTOR - 1), v);
        *acc += v;
    }

    let mut c = Ring::new(NTT);
    let mut coefficients = Ring::new(Representation::StridedCoefficients);
    let mut u = vec![Ring::new(NTT); (K + 1) * BS.len()];
    let mut dot = Dot::new(u.len());
    for (i, (&x, bk_i)) in a.iter().zip(pk.bk.chunks_exact(BK_STRIDE)).enumerate() {
        for (r, (row, digits)) in acc.iter().zip(u.chunks_exact_mut(BS.len())).enumerate() {
            c.monomial_minus_one_into(x, row);
            c.strided_coefficients_into(&mut coefficients);
            decompose(i, r, &coefficients, digits)?;
            digits
                .iter_mut()
                .for_each(Ring::from_strided_coefficients_to_incomplete_ntt_representation);
        }
        dot.many_into(&mut acc, &u, bk_i);
    }
    Ok(acc)
}

pub fn blind_rotate(pk: &PublicKey, v: &[Ring; K + 1], a: &[usize; N], b: usize) -> [Ring; K + 1] {
    let Ok(acc) = blind_rotate_with::<Infallible>(pk, v, a, b, |_, _, c, digits| {
        BS.decompose_into(c, digits);
        Ok(())
    });
    acc
}

fn key_switch_with<F>(
    pk: &PublicKey,
    ct: &Ciphertext,
    mut decompose: impl FnMut(usize, &Ring, &mut [Ring]) -> Result<(), F>,
) -> Result<Switched, F> {
    let mut coefficients = Ring::new(Representation::StridedCoefficients);
    let mut d = vec![Ring::new(NTT); K * KS.len()];
    for (j, (a, digits)) in ct.0.iter().zip(d.chunks_exact_mut(KS.len())).enumerate() {
        a.strided_coefficients_into(&mut coefficients);
        decompose(j, &coefficients, digits)?;
        digits
            .iter_mut()
            .for_each(Ring::from_strided_coefficients_to_incomplete_ntt_representation);
    }
    let mut r: [Ring; K_S + 1] = from_fn(|_| Ring::new(NTT));
    Dot::new(d.len()).many_into(&mut r, &d, &pk.ksk);
    let zero = Ring::new(NTT);
    Ok(Switched(from_fn(|o| {
        if o < K_S {
            &zero - &r[o]
        } else {
            &ct.0[K] - &r[o]
        }
    })))
}

pub fn key_switch(pk: &PublicKey, ct: &Ciphertext) -> Switched {
    let Ok(switched) = key_switch_with::<Infallible>(pk, ct, |_, c, digits| {
        KS.decompose_into(c, digits);
        Ok(())
    });
    switched
}

pub fn bootstrap(pk: &PublicKey, v: &[Ring; K + 1], ct: &Ciphertext) -> Ciphertext {
    let (a, b) = mod_switch(&key_switch(pk, ct));
    Ciphertext(blind_rotate(pk, v, &a, b))
}

pub fn eval(pk: &PublicKey, w: &[i64], g: &[i64; P as usize], cts: &[Ciphertext]) -> Ciphertext {
    bootstrap(
        pk,
        &trivial(&test_polynomial(g)),
        &linear_combination(w, cts),
    )
}
