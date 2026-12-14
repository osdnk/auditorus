use super::caps::{KD_PLANE, KR_PLANE, SLOT_PLANES};
use crate::proof::layout::{Layout, COMPONENTS, GROUPS, KR_DIGITS, STEPS};
use crate::NTT;
use rokoko::common::ring_arithmetic::{incomplete_ntt_dot_into, RingElement};
use rokoko::protocol::snark::Region;
use std::array::from_fn;

const RUN: usize = 32;

const _: () = assert!(
    STEPS[0].1.is_multiple_of(RUN)
        && STEPS[1].1.is_multiple_of(RUN)
        && STEPS[2].1.is_multiple_of(RUN)
);

/// Σ x·conj(x) per group: its constant term is the group's energy Σ coefficients².
struct Meter {
    groups: [RingElement; GROUPS],
    conj: Vec<RingElement>,
}

impl Meter {
    fn new() -> Meter {
        Meter {
            groups: from_fn(|_| RingElement::zero(NTT)),
            conj: vec![RingElement::zero(NTT); RUN],
        }
    }

    fn add(&mut self, p: usize, xs: &[RingElement], step: usize) {
        let count = xs.len().div_ceil(step);
        for start in (0..count).step_by(RUN) {
            let n = RUN.min(count - start);
            let xs = &xs[start * step..];
            let conj = &mut self.conj[..n];
            xs.iter()
                .step_by(step)
                .zip(conj.iter_mut())
                .for_each(|(x, c)| x.conjugate_into(c));
            incomplete_ntt_dot_into(&mut self.groups[p], xs, step, conj, 1, n);
        }
    }

    fn slot(&mut self, slot: usize, run: &[RingElement]) {
        if let Some(p) = SLOT_PLANES[slot] {
            self.add(p, run, 1);
        }
    }

    fn kr(&mut self, kr: &[RingElement]) {
        for d in 0..KR_DIGITS {
            for c in 0..COMPONENTS {
                let first = COMPONENTS * d + c;
                self.add(KR_PLANE + d, &kr[first..], COMPONENTS * KR_DIGITS);
            }
        }
    }

    fn slack(&mut self, slack: &[RingElement]) {
        for (p, group) in slack.chunks_exact(COMPONENTS).enumerate() {
            self.add(p, group, 1);
        }
    }
}

fn bootstrap_energies(layout: &Layout, data: &[RingElement], b: usize) -> [RingElement; GROUPS] {
    let mut meter = Meter::new();
    let at = |r: Region| {
        let len = r.len() >> layout.bootstraps.ilog2();
        &data[r.start() + b * len..][..len]
    };
    for (r, (_, steps)) in layout.u.into_iter().zip(STEPS) {
        for (slot, run) in at(r).chunks_exact(COMPONENTS * steps).enumerate() {
            meter.slot(slot, run);
        }
    }
    meter.add(KD_PLANE, at(layout.kd), 1);
    meter.kr(at(layout.kr));
    meter.slack(at(layout.s));
    meter.groups
}

pub fn group_energies(layout: &Layout, data: &[RingElement]) -> Vec<[RingElement; GROUPS]> {
    (0..layout.bootstraps)
        .map(|b| bootstrap_energies(layout, data, b))
        .collect()
}
