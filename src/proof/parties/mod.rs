pub mod prover;
pub mod transcript;
pub mod verifier;

use super::inner_sumcheck::mod_switch::REPS;
use super::inner_sumcheck::shortness::norm;
use super::inner_sumcheck::Values;
use super::instantiation;
use super::layout::extent;
use super::outer_sumcheck::{self, RING_BYTES};
use rokoko::common::ring_arithmetic::RingElement;
use rokoko::protocol::config::SumcheckRoundProof;
use rokoko::protocol::snark::ClaimsProof;
use rokoko::protocol::wire;
use std::time::{Duration, Instant};

#[derive(Clone, Debug, Default)]
pub struct Stages(pub Vec<(&'static str, Duration)>);

impl Stages {
    fn time<T>(&mut self, stage: &'static str, f: impl FnOnce() -> T) -> T {
        let start = Instant::now();
        let out = f();
        self.0.push((stage, start.elapsed()));
        out
    }

    pub fn total(&self) -> Duration {
        self.0.iter().map(|&(_, time)| time).sum()
    }
}

pub fn witness_len(bootstraps: usize) -> usize {
    instantiation::fitting(extent(bootstraps))
}

pub struct Proof {
    pub rc_commitment: Vec<RingElement>,
    pub outer: outer_sumcheck::Proof,
    pub values: Values,
    pub claims: ClaimsProof,
    pub round: SumcheckRoundProof,
}

impl Proof {
    pub fn bytes(&self) -> usize {
        self.outer.bytes()
            + (REPS + 1 + norm::REPS) * RING_BYTES
            + wire::initial_to_bytes(&self.claims).len()
            + wire::to_bytes(&self.round).len()
    }
}
