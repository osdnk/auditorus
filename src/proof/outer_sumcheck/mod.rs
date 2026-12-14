pub mod prover;
pub mod verifier;

#[cfg(test)]
mod tests;

use crate::extension::{Dot, Extension};
use crate::params::*;
use crate::proof::layout::ROWS;
use crate::{PublicKey, BK_STRIDE, NTT};
use rokoko::common::config::{DEGREE, MOD_Q, NUM_SLOTS, SLOT_DEGREE};
use rokoko::common::ring_arithmetic::{FieldExtension, RingElement};
use rokoko::protocol::snark::Transcript;
use rokoko::protocol::sumcheck_utils::polynomial::Polynomial;
use std::array::from_fn;

pub const STEP_CUBE: usize = K_S * RING_DEGREE;
pub const STEP_VARS: usize = STEP_CUBE.trailing_zeros() as usize;
const CUBIC: usize = 4;
const ENDPOINTS: usize = 5;
const BITS: usize = (u64::BITS - (MOD_Q - 1).leading_zeros()) as usize;

const _: () = assert!(BS.len() == 1 && ROWS == K + 1 && E == 2);
const _: () = assert!(STEP_CUBE.is_power_of_two() && N < STEP_CUBE);

pub type RowWeights = [Ring; K + 1];

#[derive(Clone, Debug)]
pub struct Proof {
    pub rounds: Vec<Polynomial<FieldExtension>>,
    pub m: Ring,
    pub a: Ring,
    pub l: RingElement,
}

pub const RING_BYTES: usize = DEGREE * BITS / 8;

impl Proof {
    pub fn bytes(&self) -> usize {
        let field = SLOT_DEGREE * BITS / 8;
        self.rounds.len() * CUBIC * field + ENDPOINTS * RING_BYTES
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Claims {
    pub gamma: RowWeights,
    pub beta: Vec<FieldExtension>,
    pub iota: Vec<FieldExtension>,
    pub m: Ring,
    pub a: Ring,
    pub l: RingElement,
}

pub fn fold_bk(pk: &PublicKey, weights: impl Fn(usize, &mut RowWeights)) -> Vec<Ring> {
    let mut folded = Vec::with_capacity(N * ROWS);
    fold_bk_into(pk, weights, |_, f| folded.extend_from_slice(f));
    folded
}

pub fn fold_bk_into(
    pk: &PublicKey,
    weights: impl Fn(usize, &mut RowWeights),
    mut folded: impl FnMut(usize, &RowWeights),
) {
    let mut w: RowWeights = from_fn(|_| Ring::new(NTT));
    let mut dot = Dot::transposed(K + 1);
    for (i, bk_i) in pk.bk.chunks_exact(BK_STRIDE).enumerate() {
        weights(i, &mut w);
        let mut f: RowWeights = from_fn(|_| Ring::new(NTT));
        dot.many_into(&mut f, &w, bk_i);
        folded(i, &f);
    }
}

pub fn combine(w: &RowWeights, rows: &[Ring; K + 1]) -> Ring {
    let mut sum = Ring::new(NTT);
    w.iter().zip(rows).for_each(|(w, row)| sum += &(w * row));
    sum
}

/// ⟨readout(γ), x⟩ is the Y-coefficient of Σ_r γ_r x_r.
pub fn readout(w: &[Ring]) -> Vec<RingElement> {
    w.iter()
        .flat_map(|g| [g.0[1].clone(), g.0[0].clone()])
        .collect()
}

pub fn relation(m: &Ring, a: &Ring, l: &RingElement) -> RingElement {
    let mut r = &m.0[1] * &a.0[0];
    r += &(&m.0[0] * &a.0[1]);
    r -= l;
    r
}

fn num_vars(bootstraps: usize) -> usize {
    assert!(
        bootstraps.is_power_of_two(),
        "the bootstraps must fill a cube, got {bootstraps}"
    );
    bootstraps.ilog2() as usize + STEP_VARS
}

fn draw_gamma(transcript: &mut Transcript) -> RowWeights {
    let mut gamma = vec![RingElement::zero(NTT); E * (K + 1)];
    transcript.sample_ring_element_ntt_slots_same_vec_into(&mut gamma);
    let mut parts = gamma.into_iter();
    from_fn(|_| Extension(from_fn(|_| parts.next().unwrap())))
}

fn draw_projection(transcript: &mut Transcript) -> [FieldExtension; NUM_SLOTS] {
    let mut combination = RingElement::zero(NTT);
    transcript.sample_ring_element_into(&mut combination);
    combination.from_incomplete_ntt_to_homogenized_field_extensions();
    combination.split_into_field_extensions()
}

fn endpoints(proof: &Proof) -> [&RingElement; ENDPOINTS] {
    [
        &proof.m.0[0],
        &proof.m.0[1],
        &proof.a.0[0],
        &proof.a.0[1],
        &proof.l,
    ]
}

fn absorb_endpoints(
    gamma: RowWeights,
    mut point: Vec<FieldExtension>,
    proof: &Proof,
    transcript: &mut Transcript,
) -> Claims {
    endpoints(proof)
        .into_iter()
        .for_each(|x| transcript.update_with_ring_element(x));
    let iota = point.split_off(point.len() - STEP_VARS);
    Claims {
        gamma,
        beta: point,
        iota,
        m: proof.m.clone(),
        a: proof.a.clone(),
        l: proof.l.clone(),
    }
}
