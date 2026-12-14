pub mod binariness;
pub mod norm;

use super::values::Side;
use crate::proof::layout::Layout;
use rokoko::common::ring_arithmetic::RingElement;
use rokoko::protocol::snark::{Claim, Transcript};

pub fn claims(
    layout: &Layout,
    side: Side,
    transcript: &mut Transcript,
) -> (Vec<Claim>, RingElement, [RingElement; norm::REPS]) {
    let (binariness, binary) = binariness::claim(layout, side, transcript);
    let (norm, energy) = norm::claim(layout, side, transcript);
    (vec![binary, energy], binariness, norm)
}
