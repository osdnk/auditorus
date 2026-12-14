use super::mod_switch::REPS;
use super::shortness::norm;
use rokoko::common::ring_arithmetic::RingElement;

pub struct Values {
    pub constant: [RingElement; REPS],
    pub binariness: RingElement,
    pub norm: [RingElement; norm::REPS],
}

#[derive(Clone, Copy)]
pub enum Side<'a> {
    Prover(&'a [RingElement]),
    Verifier(&'a Values),
}
