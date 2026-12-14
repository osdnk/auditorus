use crate::params::*;
use crate::proof::inner_sumcheck::helpers::{conjugate_readout, draw_tower, masked, radix, split};
use crate::proof::layout::{Layout, BASE_LOG, CT_DIGITS, CT_SLOTS, ELEMENTS, MASKS, PLANES};
use crate::proof::outer_sumcheck::readout;
use crate::NTT;
use rokoko::common::ring_arithmetic::{FieldExtension, RingElement};
use rokoko::common::sumcheck_element::SumcheckElement;
use rokoko::protocol::snark::{
    challenge_point, embed_fe, eq, table, tensor_at, witness_in, Claim, ClaimExpr, Region,
    Transcript,
};
use std::slice::from_ref;

/// Σ_m eq(α_m, m) Y(λ_S·(conj(in_m) − Σ_{p<50} 2^p π_{m,p})) over the mask elements m < K_S,
/// and its sum −Σ_m eq(α_m, m) Y(λ_S·H) for H with every coefficient MS_ROUND.
pub fn expr(
    layout: &Layout,
    beta: &[FieldExtension],
    transcript: &mut Transcript,
) -> (ClaimExpr, RingElement) {
    let lambda_s = draw_tower(transcript);
    let alpha_m = challenge_point(transcript, K_S.ilog2() as usize);
    let over_b = |r: Region| eq(beta.to_vec()).on(split(layout, r).0);
    let (_, index, c) = split(layout, layout.switched);
    let (o, d) = index.split_at(ELEMENTS.ilog2() as usize);
    let input = over_b(layout.switched)
        * table(masked(&alpha_m, K_S, ELEMENTS)).on(o)
        * table(radix(CT_DIGITS, CT_SLOTS, BASE_LOG)).on(d)
        * table(conjugate_readout(&lambda_s)).on(c)
        * witness_in(layout.switched).conjugate();
    let (_, index, c) = split(layout, layout.pi);
    let (m, p) = index.split_at(MASKS.ilog2() as usize);
    let negated = &Ring::new(NTT) - &lambda_s;
    let pi = over_b(layout.pi)
        * table(masked(&alpha_m, K_S, MASKS)).on(m)
        * table(radix(LOG_Q as usize, PLANES, 1)).on(p)
        * table(readout(from_ref(&negated))).on(c)
        * witness_in(layout.pi);
    let mut live = FieldExtension::zero();
    (0..K_S).for_each(|m| live += &tensor_at(&alpha_m, m));
    let h = Ring::from_coefficients(|_| MS_ROUND);
    let value = (&embed_fe(&live) * &(&lambda_s * &h).0[1]).negate();
    (input + pi, value)
}

pub fn claim(layout: &Layout, beta: &[FieldExtension], transcript: &mut Transcript) -> Claim {
    let (expr, value) = expr(layout, beta, transcript);
    Claim::sums_to(expr, value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::inner_sumcheck::fixtures::*;
    use rokoko::protocol::snark::{prove_claims, verify_claims};

    fn point(x: &Instance, seed: u64) -> Vec<FieldExtension> {
        challenge_point(&mut commitment(seed), x.layout.bootstraps.ilog2() as usize)
    }

    fn sums(x: &Instance, seed: u64) -> (RingElement, RingElement) {
        let (expr, value) = expr(&x.layout, &point(x, seed), &mut commitment(seed));
        (expr.sum(&x.w), value)
    }

    fn input(x: &Instance, b: usize, o: usize, d: usize) -> usize {
        at(&x.layout, x.layout.switched, b, o * CT_SLOTS + d)
    }

    fn pi(x: &Instance, b: usize, m: usize, p: usize) -> usize {
        at(&x.layout, x.layout.pi, b, m * PLANES + p)
    }

    #[test]
    fn the_mask_mod_switch_holds_on_honest_witnesses() {
        let x = placed(2, 0x31);
        let (sum, value) = sums(&x, 0x31);
        assert_eq!(sum, value);
    }

    #[test]
    fn every_mask_digit_and_bit_is_bound() {
        let mut x = placed(2, 0x32);
        let changes = [
            (input(&x, 1, K_S - 1, CT_DIGITS - 1), 200),
            (input(&x, 0, 0, 0), 0),
            (pi(&x, 1, 2, LOG_Q as usize - 1), 17),
            (pi(&x, 0, 0, 0), 255),
        ];
        for (at, t) in changes {
            nudge(&mut x.w, at, t, 1);
            let (sum, value) = sums(&x, 0x32);
            assert_ne!(sum, value, "element {at}, coefficient {t}");
            nudge(&mut x.w, at, t, -1);
        }
    }

    #[test]
    fn the_body_and_padding_are_ignored() {
        let mut x = placed(2, 0x33);
        let changes = [
            input(&x, 0, K_S, 3),
            input(&x, 1, 1, CT_DIGITS),
            input(&x, 1, ELEMENTS - 1, 0),
            pi(&x, 0, K_S, 5),
            pi(&x, 1, 1, LOG_Q as usize + 5),
            pi(&x, 1, MASKS - 1, 0),
        ];
        for at in changes {
            nudge(&mut x.w, at, 7, 1);
        }
        let (sum, value) = sums(&x, 0x33);
        assert_eq!(sum, value);
    }

    #[test]
    fn honest_bootstraps_prove_and_verify_through_rokoko() {
        let x = placed(2, 0x34);
        let claims = |transcript: &mut Transcript| {
            let beta = challenge_point(transcript, 1);
            [claim(&x.layout, &beta, transcript)]
        };
        let mut hp = commitment(0x34);
        let (proof, _) = prove_claims(&x.w, &claims(&mut hp), &mut hp);
        let mut hv = commitment(0x34);
        let shape = (x.layout.height, x.layout.width);
        verify_claims(shape, &claims(&mut hv), &proof, &mut hv);
        assert_eq!(hp.sample_u64(), hv.sample_u64(), "transcripts diverged");
    }
}
