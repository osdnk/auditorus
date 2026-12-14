pub mod body_bits;
pub mod body_one_hot;
pub mod body_sum;
pub mod constant_term;
pub mod mask_bits;
pub mod mask_one_hot;
pub mod one_hot_sums;

pub use constant_term::REPS;

use super::values::Side;
use crate::proof::layout::Layout;
use rokoko::common::ring_arithmetic::{FieldExtension, RingElement};
use rokoko::protocol::snark::{Claim, Transcript};

pub fn claims(
    layout: &Layout,
    beta: &[FieldExtension],
    side: Side,
    transcript: &mut Transcript,
) -> (Vec<Claim>, [RingElement; REPS]) {
    let mask = mask_bits::claim(layout, beta, transcript);
    let (values, constant) = constant_term::claim(layout, side, transcript);
    (vec![mask, constant], values)
}
