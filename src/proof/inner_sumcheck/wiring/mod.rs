mod rounds;
mod transfer;
mod weights;

use crate::proof::layout::Layout;
use crate::proof::Statement;
use rokoko::protocol::snark::{Claim, Transcript};

pub fn claim(layout: &Layout, statement: &Statement, transcript: &mut Transcript) -> Claim {
    match *statement {
        Statement::Rounds { input, output } => rounds::claim(layout, input, output, transcript),
        Statement::Transfer {
            s,
            r,
            a,
            s_new,
            r_new,
            y,
        } => transfer::claim(layout, [s, r, a], [s_new, r_new], y, transcript),
    }
}
