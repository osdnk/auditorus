use super::constant_term::*;
use crate::params::{Ring, K_S, MS_ROUND};
use crate::proof::inner_sumcheck::helpers::radix;
use crate::proof::layout::{BASE_LOG, CT_DIGITS, CT_SLOTS, ELEMENTS};

pub(super) const TARGET: u64 = MS_ROUND;

/// π_b recomposes ct(in_body) + MS_ROUND.
pub(super) fn push(
    groups: &mut Groups,
    blocks: &Blocks,
    at: At,
    rep: &Repetition,
    polys: &Polys,
    mu: u64,
) {
    groups
        .pi
        .push(at, times(&polys.conj_w, mu), &rep.body, body_word(blocks));
    let digits = vec![
        (blocks.o, Factor::Table(unit(K_S, ELEMENTS))),
        (
            blocks.d,
            Factor::Table(radix(CT_DIGITS, CT_SLOTS, BASE_LOG)),
        ),
    ];
    groups
        .input
        .push(at, Ring::constant(negated(mu)), &rep.body, digits);
}

#[cfg(test)]
mod tests {
    use super::super::constant_term::tests::*;
    use crate::params::{K_S, LOG_Q, MS_SHIFT};
    use crate::proof::inner_sumcheck::fixtures::*;
    use crate::proof::layout::CT_DIGITS;

    #[test]
    fn body_bits_and_the_input_body_are_bound_by_the_body_link_and_switch() {
        let mut x = placed(2, 0x5E);
        let shift = MS_SHIFT as usize;
        let bits: [(usize, usize, &[usize]); 4] = [
            (0, shift + 3, &[BODY_LINK, SWITCH]),
            (1, LOG_Q as usize - 1, &[BODY_LINK, SWITCH]),
            (1, 3, &[SWITCH]),
            (0, shift - 1, &[SWITCH]),
        ];
        for (b, t, broken) in bits {
            let change = flipped(&x.w, plane(&x.layout, b, K_S, 0), t);
            refuses(&mut x, &[change], broken);
        }
        let digits: [(usize, usize, usize, usize, &[usize]); 4] = [
            (0, K_S, 0, 0, &[SWITCH]),
            (1, K_S, CT_DIGITS - 1, 0, &[SWITCH]),
            (1, K_S, 2, 9, &[]),
            (0, 1, 0, 0, &[]),
        ];
        for (b, o, d, t, broken) in digits {
            let change = bumped(&x.w, digit(&x.layout, b, o, d), t, 1);
            refuses(&mut x, &[change], broken);
        }
    }
}
