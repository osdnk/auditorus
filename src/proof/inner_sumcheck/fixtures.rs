use crate::lift;
use crate::params::{Ring, K};
use crate::proof::inner_sumcheck::shortness::norm::slack::{place_slack, trace_slack};
use crate::proof::layout::tests::{instance_in_blocks, TEST_VECTOR};
use crate::proof::layout::{place, Layout, COMPONENTS, STEPS};
use crate::trace::Trace;
use crate::NTT;
use rokoko::common::matrix::VerticallyAlignedMatrix;
use rokoko::common::ring_arithmetic::{Representation, RingElement};
use rokoko::protocol::snark::{Region, Transcript};
use std::panic::{catch_unwind, AssertUnwindSafe};

pub type Witness = VerticallyAlignedMatrix<RingElement>;

pub type Change = (usize, usize, i64);

pub struct Instance {
    pub layout: Layout,
    pub test_vectors: Vec<[Ring; K + 1]>,
    pub traces: Vec<Trace>,
    pub w: Witness,
}

pub fn placed(bootstraps: usize, seed: u64) -> Instance {
    placed_in_blocks(vec![TEST_VECTOR.clone()], bootstraps, seed)
}

pub fn placed_in_blocks(
    test_vectors: Vec<[Ring; K + 1]>,
    bootstraps: usize,
    seed: u64,
) -> Instance {
    let (layout, traces) = instance_in_blocks(&test_vectors, bootstraps, seed);
    let w = witness(&layout, &traces);
    Instance {
        layout,
        test_vectors,
        traces,
        w,
    }
}

pub fn commitment(seed: u64) -> Transcript {
    let mut transcript = Transcript::new();
    transcript.update_with_ring_element(&RingElement::constant(seed, NTT));
    transcript
}

pub fn witness(layout: &Layout, traces: &[Trace]) -> Witness {
    let mut w = place(layout, traces);
    place_slack(layout, &mut w, &trace_slack(traces));
    w
}

pub fn u_slot(layout: &Layout, b: usize, step: usize, slot: usize) -> usize {
    let r = STEPS
        .iter()
        .rposition(|&(offset, _)| offset <= step)
        .unwrap();
    let (offset, steps) = STEPS[r];
    at(layout, layout.u[r], b, slot * steps + step - offset)
}

pub fn at(layout: &Layout, r: Region, b: usize, local: usize) -> usize {
    (r.start() + b * (r.len() >> layout.bootstraps.ilog2())) / COMPONENTS + local
}

pub fn nudge(w: &mut Witness, at: usize, t: usize, by: i64) {
    let delta = Ring::from_coefficients(|s| if s == t { lift(by) } else { 0 });
    (0..COMPONENTS).for_each(|c| w.data[COMPONENTS * at + c] += &delta.0[c]);
}

fn part(x: usize, t: usize) -> (usize, usize) {
    (COMPONENTS * x + (t & 1), t >> 1)
}

pub fn coefficient(w: &Witness, x: usize, t: usize) -> u64 {
    let (x, k) = part(x, t);
    let mut e = w.data[x].clone();
    e.to_representation(Representation::Coefficients);
    e.v[k]
}

pub fn set(w: &mut Witness, x: usize, t: usize, value: i64) {
    let (x, k) = part(x, t);
    let e = &mut w.data[x];
    e.to_representation(Representation::Coefficients);
    e.v[k] = lift(value);
    e.to_representation(NTT);
}

pub fn tampered<R>(w: &mut Witness, changes: &[Change], f: impl FnOnce(&Witness) -> R) -> R {
    let saved: Vec<RingElement> = changes
        .iter()
        .map(|&(x, t, _)| w.data[part(x, t).0].clone())
        .collect();
    changes.iter().for_each(|&(x, t, v)| set(w, x, t, v));
    let result = f(w);
    for (&(x, t, _), e) in changes.iter().zip(saved).rev() {
        w.data[part(x, t).0] = e;
    }
    result
}

pub fn outcome(f: impl FnOnce()) -> Result<(), String> {
    catch_unwind(AssertUnwindSafe(f)).map_err(|error| match error.downcast::<String>() {
        Ok(message) => *message,
        Err(error) => error
            .downcast::<&str>()
            .map(|m| m.to_string())
            .unwrap_or_default(),
    })
}
