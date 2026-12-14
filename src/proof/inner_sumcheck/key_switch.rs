use super::helpers::{draw_tower, local, masked, radix, split};
use crate::extension::Dot;
use crate::params::*;
use crate::proof::layout::{
    Layout, BASE_LOG, CT_DIGITS, CT_ELEMENTS, CT_SLOTS, ELEMENTS, KS_SLOTS,
};
use crate::proof::outer_sumcheck::readout;
use crate::{PublicKey, NTT};
use rokoko::common::ring_arithmetic::{FieldExtension, RingElement};
use rokoko::common::sumcheck_element::SumcheckElement;
use rokoko::protocol::snark::{
    challenge_point, embed_fe, eq, powers, table, tensor_at, witness_in, Claim, ClaimExpr, Region,
    Transcript,
};
use std::array::from_fn;
use std::slice::{from_mut, from_ref};

pub struct KeySwitch {
    lambda_k: Ring,
    lambda_o: Ring,
    alpha_j: Vec<FieldExtension>,
    alpha_o: Vec<FieldExtension>,
    rows: [Ring; K],
    elements: [Ring; K_S + 1],
}

impl KeySwitch {
    pub fn draw(transcript: &mut Transcript) -> KeySwitch {
        let lambda_k = draw_tower(transcript);
        let lambda_o = draw_tower(transcript);
        let alpha_j = challenge_point(transcript, K.ilog2() as usize);
        let alpha_o = challenge_point(transcript, ELEMENTS.ilog2() as usize);
        let rows = from_fn(|j| lambda_k.scale(&embed_fe(&tensor_at(&alpha_j, j))));
        let elements = from_fn(|o| lambda_o.scale(&embed_fe(&tensor_at(&alpha_o, o))));
        KeySwitch {
            lambda_k,
            lambda_o,
            alpha_j,
            alpha_o,
            rows,
            elements,
        }
    }

    fn digit_weights(&self, pk: &PublicKey) -> Vec<RingElement> {
        let mut dot = Dot::new(K_S + 1);
        (0..K * KS_SLOTS)
            .flat_map(|x| {
                let (j, l) = (x >> KS_SLOTS.ilog2(), x & (KS_SLOTS - 1));
                let mut entry = Ring::new(NTT);
                if l < KS.len() {
                    entry.fma(&self.rows[j], KS.factor(l));
                    let ksk = &pk.ksk[(j * KS.len() + l) * (K_S + 1)..][..K_S + 1];
                    dot.many_into(from_mut(&mut entry), &self.elements, ksk);
                }
                readout(from_ref(&entry))
            })
            .collect()
    }

    pub fn terms(&self, pk: &PublicKey, layout: &Layout, beta: &[FieldExtension]) -> ClaimExpr {
        let over_b = |r: Region| eq(beta.to_vec()).on(split(layout, r).0);
        let kd = over_b(layout.kd)
            * table(self.digit_weights(pk)).on(local(layout, layout.kd))
            * witness_in(layout.kd);
        let (_, index, c) = split(layout, layout.kr);
        let (j, d) = index.split_at(K.ilog2() as usize);
        let kr = over_b(layout.kr)
            * eq(self.alpha_j.clone()).on(j)
            * powers(1 << BASE_LOG, d.len()).on(d)
            * table(readout(from_ref(&self.lambda_k))).on(c)
            * witness_in(layout.kr);
        let (_, index, c) = split(layout, layout.switched);
        let (o, d) = index.split_at(ELEMENTS.ilog2() as usize);
        let switched = over_b(layout.switched)
            * table(masked(&self.alpha_o, K_S + 1, ELEMENTS)).on(o)
            * table(radix(CT_DIGITS, CT_SLOTS, BASE_LOG)).on(d)
            * table(readout(from_ref(&self.lambda_o))).on(c)
            * witness_in(layout.switched);
        let (_, index, c) = split(layout, layout.input);
        let (o, d) = index.split_at(CT_ELEMENTS.ilog2() as usize);
        let input = |rows: Vec<FieldExtension>, lambda: &Ring| {
            over_b(layout.input)
                * table(rows).on(o)
                * table(radix(CT_DIGITS, CT_SLOTS, BASE_LOG)).on(d)
                * table(readout(from_ref(&(&Ring::new(NTT) - lambda)))).on(c)
                * witness_in(layout.input)
        };
        let body = (0..CT_ELEMENTS)
            .map(|o| match o == K {
                true => tensor_at(&self.alpha_o, K_S),
                false => FieldExtension::zero(),
            })
            .collect();
        kd + kr
            + switched
            + input(masked(&self.alpha_j, K, CT_ELEMENTS), &self.lambda_k)
            + input(body, &self.lambda_o)
    }
}

pub fn claim(
    pk: &PublicKey,
    layout: &Layout,
    beta: &[FieldExtension],
    transcript: &mut Transcript,
) -> Claim {
    Claim::sums_to_zero(KeySwitch::draw(transcript).terms(pk, layout, beta))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::inner_sumcheck::fixtures::*;
    use crate::proof::layout::tests::KEYS;
    use crate::proof::layout::KR_DIGITS;
    use rokoko::protocol::snark::{prove_claims, verify_claims};

    fn beta(x: &Instance, transcript: &mut Transcript) -> Vec<FieldExtension> {
        challenge_point(transcript, x.layout.bootstraps.ilog2() as usize)
    }

    fn sum(x: &Instance, seed: u64) -> RingElement {
        let mut transcript = commitment(seed);
        let beta = beta(x, &mut transcript);
        let key_switch = KeySwitch::draw(&mut transcript);
        key_switch.terms(&KEYS.0, &x.layout, &beta).sum(&x.w)
    }

    #[test]
    fn the_key_switch_holds_on_honest_witnesses() {
        let x = placed(2, 0x61);
        assert_eq!(sum(&x, 0x61), RingElement::zero(NTT));
    }

    #[test]
    fn every_digit_cutoff_and_element_is_bound() {
        let mut x = placed(2, 0x62);
        let layout = x.layout;
        for (at, t) in [
            (at(&layout, layout.kd, 1, 5 * KS_SLOTS + 2), 9),
            (at(&layout, layout.kr, 1, 7 * KR_DIGITS + 3), 200),
            (at(&layout, layout.input, 0, 3 * CT_SLOTS + 4), 31),
            (
                at(&layout, layout.input, 1, K * CT_SLOTS + CT_DIGITS - 1),
                0,
            ),
            (at(&layout, layout.switched, 0, K_S * CT_SLOTS + 6), 0),
            (at(&layout, layout.switched, 1, 2 * CT_SLOTS), 77),
        ] {
            nudge(&mut x.w, at, t, 1);
            assert_ne!(
                sum(&x, 0x62),
                RingElement::zero(NTT),
                "element {at}, coefficient {t}"
            );
            nudge(&mut x.w, at, t, -1);
        }
    }

    #[test]
    fn padding_is_ignored() {
        let mut x = placed(2, 0x63);
        let layout = x.layout;
        for at in [
            at(&layout, layout.input, 0, (K + 1) * CT_SLOTS + 2),
            at(&layout, layout.input, 1, 2 * CT_SLOTS + CT_DIGITS),
            at(&layout, layout.switched, 0, (K_S + 1) * CT_SLOTS),
        ] {
            nudge(&mut x.w, at, 7, 1);
        }
        assert_eq!(sum(&x, 0x63), RingElement::zero(NTT));
    }

    #[test]
    fn honest_bootstraps_prove_and_verify_through_rokoko() {
        let x = placed(2, 0x64);
        let claims = |transcript: &mut Transcript| {
            let beta = beta(&x, transcript);
            [claim(&KEYS.0, &x.layout, &beta, transcript)]
        };
        let mut hp = commitment(0x64);
        let (proof, _) = prove_claims(&x.w, &claims(&mut hp), &mut hp);
        let mut hv = commitment(0x64);
        let shape = (x.layout.height, x.layout.width);
        verify_claims(shape, &claims(&mut hv), &proof, &mut hv);
        assert_eq!(hp.sample_u64(), hv.sample_u64(), "transcripts diverged");
    }
}
