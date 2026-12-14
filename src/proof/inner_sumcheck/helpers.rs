use crate::extension::{power_into, Extension};
use crate::params::Ring;
use crate::proof::layout::Layout;
use crate::NTT;
use rokoko::common::config::{DEGREE, MOD_Q};
use rokoko::common::ring_arithmetic::{FieldExtension, RingElement};
use rokoko::common::structured_row::PreprocessedRow;
use rokoko::common::sumcheck_element::SumcheckElement;
use rokoko::hexl::bindings::eltwise_fma_mod;
use rokoko::protocol::snark::{tensor_at, Region, Transcript, Vars};
use std::array::from_fn;

pub(super) fn draw_ring(transcript: &mut Transcript) -> RingElement {
    let mut x = RingElement::zero(NTT);
    transcript.sample_ring_element_ntt_slots_into(&mut x);
    x
}

pub(super) fn draw_tower(transcript: &mut Transcript) -> Ring {
    Extension(from_fn(|_| draw_ring(transcript)))
}

pub(super) fn local(layout: &Layout, region: Region) -> Vars {
    region.vars().split_at(layout.bootstraps.ilog2() as usize).1
}

pub(super) fn split(layout: &Layout, region: Region) -> (Vars, Vars, Vars) {
    let (b, local) = region.vars().split_at(layout.bootstraps.ilog2() as usize);
    let (index, c) = local.split_at(local.len() - 1);
    (b, index, c)
}

/// ⟨conjugate_readout(w), σ(x)⟩ is the Y-coefficient of w·conj(x).
pub(super) fn conjugate_readout(w: &Ring) -> Vec<RingElement> {
    let mut shifted = RingElement::zero(NTT);
    power_into(&mut shifted, 2 * DEGREE - 1, &w.0[0]);
    vec![w.0[1].clone(), shifted]
}

pub(super) fn masked(point: &[FieldExtension], live: usize, len: usize) -> Vec<FieldExtension> {
    (0..len)
        .map(|x| match x < live {
            true => tensor_at(point, x),
            false => FieldExtension::zero(),
        })
        .collect()
}

pub(super) fn radix(live: usize, len: usize, log: u32) -> Vec<u64> {
    (0..len)
        .map(|d| if d < live { 1 << (log * d as u32) } else { 0 })
        .collect()
}

pub(super) fn eq_table(point: &[u64]) -> Vec<u64> {
    let layers: Vec<FieldExtension> = point
        .iter()
        .map(|&x| FieldExtension::from_base(x))
        .collect();
    let row = PreprocessedRow::from_layers(&layers).preprocessed_row;
    row.iter().map(|x| x.coeffs[0]).collect()
}

pub(super) fn add_scaled(acc: &mut RingElement, x: &RingElement, c: u64) {
    let len = acc.v.len() as u64;
    unsafe {
        eltwise_fma_mod(
            acc.v.as_mut_ptr(),
            x.v.as_ptr(),
            c,
            acc.v.as_ptr(),
            len,
            MOD_Q,
        )
    };
}
