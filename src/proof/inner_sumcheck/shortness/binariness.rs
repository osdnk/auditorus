use crate::proof::inner_sumcheck::values::Side;
use crate::proof::layout::Layout;
use crate::NTT;
use rokoko::common::ring_arithmetic::{Representation, RingElement};
use rokoko::protocol::snark::{witness_in, Claim, ClaimExpr, Region, Transcript};

fn ones_conj() -> RingElement {
    let mut ones = RingElement::all(1, Representation::Coefficients);
    ones.to_representation(NTT);
    ones.conjugate()
}

fn binary_regions(layout: &Layout) -> [Region; 3] {
    [layout.e, layout.pi, layout.eb]
}

/// Σ x·conj(x) − x·conj(θ) over E, PI and EB: its constant term Σ_t x_t (x_t − 1) vanishes on bits.
pub fn value(layout: &Layout, data: &[RingElement]) -> RingElement {
    let ones_conj = ones_conj();
    let zero = || RingElement::zero(NTT);
    let (mut sum, mut right, mut product) = (zero(), zero(), zero());
    for r in binary_regions(layout) {
        for x in &data[r.range()] {
            x.conjugate_into(&mut right);
            right -= &ones_conj;
            product *= (x, &right);
            sum += &product;
        }
    }
    sum
}

pub fn expr(layout: &Layout) -> ClaimExpr {
    let ones_conj = ones_conj();
    let [e, pi, eb] = binary_regions(layout)
        .map(|r| witness_in(r) * witness_in(r).conjugate() - witness_in(r).scale(&ones_conj));
    e + pi + eb
}

pub fn check(value: &RingElement) {
    assert_eq!(
        value.representation, NTT,
        "the binariness value is not in NTT form"
    );
    let residue = value.constant_term_from_incomplete_ntt();
    assert_eq!(residue, 0, "binariness residue {residue} is nonzero");
}

pub fn claim(layout: &Layout, side: Side, transcript: &mut Transcript) -> (RingElement, Claim) {
    let v = match side {
        Side::Prover(data) => value(layout, data),
        Side::Verifier(values) => {
            check(&values.binariness);
            values.binariness.clone()
        }
    };
    transcript.update_with_ring_element(&v);
    (v.clone(), Claim::sums_to(expr(layout), v))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::*;
    use crate::proof::inner_sumcheck::fixtures::*;
    use crate::proof::inner_sumcheck::mod_switch::constant_term::tests::{
        expect, hot, inside, mask_entry, plane, LAST, LINK, SUMS,
    };
    use crate::proof::inner_sumcheck::values::Values;
    use crate::proof::layout::PLANES;
    use rokoko::protocol::snark::{prove_claims, verify_claims};
    use std::array::from_fn;

    fn residue(layout: &Layout, w: &Witness) -> u64 {
        value(layout, &w.data).constant_term_from_incomplete_ntt()
    }

    #[test]
    fn ones_conj_has_the_orientation_that_gives_x_times_x_minus_one() {
        let mut x = placed(2, 0xB1);
        let entry = at(&x.layout, x.layout.pi, 1, 3 * PLANES - 1);
        for (c, want) in [(2, 2), (-1, 2), (3, 6)] {
            set(&mut x.w, entry, LAST, c);
            assert_eq!(residue(&x.layout, &x.w), want, "coefficient {c}");
        }
    }

    #[test]
    fn the_value_is_the_claim_sum_and_honest_bits_have_zero_residue() {
        let x = placed(2, 0xB2);
        let v = value(&x.layout, &x.w.data);
        assert_eq!(v, expr(&x.layout).sum(&x.w));
        check(&v);
    }

    #[test]
    fn non_binary_coefficients_are_refused_even_where_the_constant_terms_hold() {
        let mut x = placed(2, 0x5F);
        let j = (0..K_S * RING_DEGREE)
            .find(|&j| inside(x.traces[0].x[j]))
            .unwrap();
        let (h, t) = hot(x.traces[0].x[j]);
        let e = mask_entry(&x.layout, 0, j, h);
        let b = (0..2).find(|&b| inside(x.traces[b].b_tilde)).unwrap();
        let (hb, tb) = hot(x.traces[b].b_tilde);
        let eb = at(&x.layout, x.layout.eb, b, hb);
        let cases: [(Vec<Change>, &[usize], u64); 5] = [
            (vec![(e, t, 2)], &[LINK, SUMS], 2),
            (vec![(e, t - 1, 1), (e, t, -1), (e, t + 1, 1)], &[], 2),
            (vec![(eb, tb - 1, 1), (eb, tb, -1), (eb, tb + 1, 1)], &[], 2),
            (vec![(plane(&x.layout, 1, 2, 10), 33, 2)], &[], 2),
            (vec![(plane(&x.layout, 0, K_S + 2, 0), 0, 3)], &[], 6),
        ];
        let layout = x.layout;
        for (changes, broken, want) in cases {
            tampered(&mut x.w, &changes, |w| {
                expect(&layout, w, broken);
                let message = outcome(|| check(&value(&layout, &w.data))).unwrap_err();
                let residue = format!("binariness residue {want} is nonzero");
                assert!(message.contains(&residue), "{message}");
            });
        }
    }

    #[test]
    fn honest_bits_prove_and_verify_through_rokoko() {
        let x = placed(2, 0xB3);
        let mut hp = commitment(0xB3);
        let (binariness, proved) = claim(&x.layout, Side::Prover(&x.w.data), &mut hp);
        let (proof, _) = prove_claims(&x.w, &[proved], &mut hp);
        let values = Values {
            constant: from_fn(|_| RingElement::zero(NTT)),
            binariness,
            norm: from_fn(|_| RingElement::zero(NTT)),
        };
        let mut hv = commitment(0xB3);
        let (_, verified) = claim(&x.layout, Side::Verifier(&values), &mut hv);
        verify_claims(
            (x.layout.height, x.layout.width),
            &[verified],
            &proof,
            &mut hv,
        );
        assert_eq!(hp.sample_u64(), hv.sample_u64(), "transcripts diverged");
    }
}
