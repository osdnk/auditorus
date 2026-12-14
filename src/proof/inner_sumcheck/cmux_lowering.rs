use super::helpers::{conjugate_readout, draw_ring, draw_tower, local, masked, radix, split};
use crate::params::*;
use crate::proof::layout::{
    Layout, BASE_LOG, COMPONENTS, CT_DIGITS, CT_ELEMENTS, CT_SLOTS, RHO_DIGITS, ROWS, ROW_SLOTS,
    SLOTS, STEPS, U_DIGITS,
};
use crate::proof::outer_sumcheck::{
    combine, fold_bk_into, readout, Claims, RowWeights, STEP_CUBE, STEP_VARS,
};
use crate::{PublicKey, NTT};
use rokoko::common::config::MOD_Q;
use rokoko::common::ring_arithmetic::{FieldExtension, RingElement};
use rokoko::common::structured_row::PreprocessedRow;
use rokoko::common::sumcheck_element::SumcheckElement;
use rokoko::protocol::snark::{
    challenge_point, combination, embed_fe, eq, table, tensor_at, witness_in, Claim, ClaimExpr,
    Region, Transcript, Vars, Weight,
};
use std::array::from_fn;
use std::slice::from_ref;

pub fn gt(iota: &[FieldExtension]) -> Vec<FieldExtension> {
    assert_eq!(
        iota.len(),
        STEP_VARS,
        "iota' addresses the {STEP_CUBE} steps"
    );
    let eq = PreprocessedRow::from_layers(iota).preprocessed_row;
    let mut gt = vec![FieldExtension::zero(); STEP_CUBE];
    for i in (0..STEP_CUBE - 1).rev() {
        gt[i] = gt[i + 1] + eq[i + 1];
    }
    gt
}

fn live_steps(iota: &[FieldExtension]) -> Vec<FieldExtension> {
    let mut eq = PreprocessedRow::from_layers(iota).preprocessed_row;
    eq[N..].fill(FieldExtension::zero());
    eq
}

fn u_digit_slots(row: usize) -> Vec<u64> {
    (0..SLOTS)
        .map(|s| match s.checked_sub(ROW_SLOTS * row) {
            Some(k) if k < U_DIGITS => 1 << (BASE_LOG * k as u32),
            _ => 0,
        })
        .collect()
}

fn rho_digit_slots(rho_weights: &[Ring; ROWS], part: usize) -> Vec<RingElement> {
    let mut slots = vec![RingElement::zero(NTT); SLOTS];
    for (row, weight) in rho_weights.iter().enumerate() {
        let mut held = Ring::new(NTT);
        held.fma(weight, BS.factor(0));
        let digits = (0..U_DIGITS)
            .map(|k| (&held, k))
            .chain((0..RHO_DIGITS).map(|k| (weight, k)));
        for (slot, (base, k)) in slots[ROW_SLOTS * row..].iter_mut().zip(digits) {
            let mut w = Ring::new(NTT);
            w.fma(base, 1 << (BASE_LOG * k as u32));
            *slot = readout(from_ref(&w))[part].clone();
        }
    }
    slots
}

fn u_region_weight(
    tables: [Vec<RingElement>; ROWS],
    rho_weights: &[Ring; ROWS],
    live: &[FieldExtension],
    (offset, steps): (usize, usize),
    local: Vars,
) -> Weight {
    let (s, step_c) = local.split_at(SLOTS.ilog2() as usize);
    let (i, c) = step_c.split_at(step_c.len() - 1);
    let one = RingElement::constant(1, NTT);
    let mut parts: Vec<(RingElement, Vec<Weight>)> = tables
        .into_iter()
        .enumerate()
        .map(|(row, mut per_step)| {
            per_step.resize(COMPONENTS * steps, RingElement::zero(NTT));
            let factors = vec![table(u_digit_slots(row)).on(s), table(per_step).on(step_c)];
            (one.clone(), factors)
        })
        .collect();
    for part in 0..COMPONENTS {
        let unit: Vec<u64> = (0..COMPONENTS).map(|x| (x == part) as u64).collect();
        let factors = vec![
            table(rho_digit_slots(rho_weights, part)).on(s),
            table(live[offset..offset + steps].to_vec()).on(i),
            table(unit).on(c),
        ];
        parts.push((one.clone(), factors));
    }
    combination(parts)
}

fn start_term(
    layout: &Layout,
    beta: &[FieldExtension],
    rows: &RowWeights,
    test_vectors: &[[Ring; K + 1]],
) -> ClaimExpr {
    let blocks = test_vectors.len();
    let (b, h, c) = split(layout, layout.eb);
    let (top, low) = b.split_at(blocks.ilog2() as usize);
    let (beta_top, beta_low) = beta.split_at(blocks.ilog2() as usize);
    let terms = test_vectors.iter().enumerate().map(|(k, v)| {
        let term = eq(beta_low.to_vec()).on(low) * table(vec![1, MOD_Q - 1]).on(h);
        let term = match blocks {
            1 => term,
            _ => {
                let block: Vec<FieldExtension> = (0..blocks)
                    .map(|x| match x == k {
                        true => tensor_at(beta_top, k),
                        false => FieldExtension::zero(),
                    })
                    .collect();
                term * table(block).on(top)
            }
        };
        term * table(conjugate_readout(&combine(rows, v))).on(c) * witness_in(layout.eb).conjugate()
    });
    terms.reduce(|x, y| x + y).expect("no test vectors")
}

/// Y(λ_A·A*) − μ_L·L* + Y(λ_M·(M* + Σ_{i<N} eq(ι', i))), with the output sharing the bk pass.
pub fn lowering(
    pk: &PublicKey,
    test_vectors: &[[Ring; K + 1]],
    layout: &Layout,
    outer: &Claims,
    transcript: &mut Transcript,
) -> (ClaimExpr, RingElement) {
    assert_eq!(
        (outer.beta.len(), outer.iota.len()),
        (layout.bootstraps.ilog2() as usize, STEP_VARS),
        "the outer sumcheck's point does not address this layout"
    );
    let lambda_a = draw_tower(transcript);
    let lambda_m = draw_tower(transcript);
    let mu_l = draw_ring(transcript);
    let lambda_n = draw_tower(transcript);
    let alpha_n = challenge_point(transcript, CT_ELEMENTS.ilog2() as usize);
    let final_rows: RowWeights = from_fn(|r| lambda_n.scale(&embed_fe(&tensor_at(&alpha_n, r))));
    let gt = gt(&outer.iota);
    let live = live_steps(&outer.iota);
    let gamma_a: RowWeights = from_fn(|r| &lambda_a * &outer.gamma[r]);
    let mut tables = STEPS.map(|_| from_fn(|_| Vec::new()));
    let weights = |i: usize, w: &mut RowWeights| {
        let gt_i = embed_fe(&gt[i]);
        for (r, (w, g)) in w.iter_mut().zip(&gamma_a).enumerate() {
            *w = g.scale(&gt_i);
            *w -= &final_rows[r];
        }
    };
    fold_bk_into(pk, weights, |i, u_i| {
        let region = STEPS.partition_point(|&(offset, _)| offset <= i) - 1;
        for (table, u) in tables[region].iter_mut().zip(u_i) {
            table.extend(u.0.iter().rev().cloned());
        }
    });
    let rho_weights: [Ring; ROWS] = from_fn(|c| &Ring::new(NTT) - &outer.gamma[c].scale(&mu_l));

    let over_b = |r: Region| eq(outer.beta.clone()).on(split(layout, r).0);
    let halves = || table(vec![1, MOD_Q - 1]);
    let (_, index, c) = split(layout, layout.e);
    let (j, h) = index.split_at(STEP_VARS);
    let e = over_b(layout.e)
        * table(live.clone()).on(j)
        * halves().on(h)
        * table(readout(from_ref(&lambda_m))).on(c)
        * witness_in(layout.e);
    let start_rows: RowWeights = from_fn(|r| &gamma_a[r] - &final_rows[r]);
    let eb = start_term(layout, &outer.beta, &start_rows, test_vectors);
    let (_, index, c) = split(layout, layout.output);
    let (o, d) = index.split_at(CT_ELEMENTS.ilog2() as usize);
    let output = over_b(layout.output)
        * table(masked(&alpha_n, K + 1, CT_ELEMENTS)).on(o)
        * table(radix(CT_DIGITS, CT_SLOTS, BASE_LOG)).on(d)
        * table(readout(from_ref(&lambda_n))).on(c)
        * witness_in(layout.output);
    let expr = layout
        .u
        .into_iter()
        .zip(STEPS.into_iter().zip(tables))
        .fold(e + eb + output, |sum, (r, (steps, tables))| {
            let local = local(layout, r);
            let weight = u_region_weight(tables, &rho_weights, &live, steps, local);
            sum + over_b(r) * weight.on(local) * witness_in(r)
        });

    let mut steps = FieldExtension::zero();
    live.iter().for_each(|x| steps += x);
    let mut m = outer.m.clone();
    m.0[0] += &embed_fe(&steps);
    let mut value = (&lambda_a * &outer.a).0[1].clone();
    value -= &(&mu_l * &outer.l);
    value += &(&lambda_m * &m).0[1];
    (expr, value)
}

pub fn claim(
    pk: &PublicKey,
    test_vectors: &[[Ring; K + 1]],
    layout: &Layout,
    outer: &Claims,
    transcript: &mut Transcript,
) -> Claim {
    let (expr, value) = lowering(pk, test_vectors, layout, outer, transcript);
    Claim::sums_to(expr, value)
}

#[cfg(test)]
mod tests {
    use super::super::fixtures::*;
    use super::*;
    use crate::proof::layout::tests::{
        encrypted_test_vector, instance, one_hot_elements, IDENTITY, KEYS, SIGN, TEST_VECTOR,
    };
    use crate::proof::outer_sumcheck::{fold_bk, prover, verifier};
    use crate::trace::element;
    use rokoko::protocol::snark::{challenge_point, prove_claims, tensor_at, verify_claims};

    fn lowered_with(
        x: &Instance,
        test_vectors: &[[Ring; K + 1]],
        seed: u64,
    ) -> (ClaimExpr, RingElement) {
        let mut transcript = commitment(seed);
        let (_, outer) = prover::prove(&KEYS.0, &x.test_vectors, &x.traces, &mut transcript);
        lowering(&KEYS.0, test_vectors, &x.layout, &outer, &mut transcript)
    }

    fn lowered(x: &Instance, seed: u64) -> (ClaimExpr, RingElement) {
        lowered_with(x, &x.test_vectors, seed)
    }

    fn roundtrip(x: &Instance, seed: u64) {
        let mut hp = commitment(seed);
        let (proof, outer) = prover::prove(&KEYS.0, &x.test_vectors, &x.traces, &mut hp);
        let claims = [claim(&KEYS.0, &x.test_vectors, &x.layout, &outer, &mut hp)];
        let (claims_proof, _) = prove_claims(&x.w, &claims, &mut hp);
        let mut hv = commitment(seed);
        let outer = verifier::verify(&proof, x.layout.bootstraps, &mut hv);
        let claims = [claim(&KEYS.0, &x.test_vectors, &x.layout, &outer, &mut hv)];
        let shape = (x.layout.height, x.layout.width);
        verify_claims(shape, &claims, &claims_proof, &mut hv);
        assert_eq!(hp.sample_u64(), hv.sample_u64(), "transcripts diverged");
    }

    #[test]
    fn gt_is_the_suffix_sum_of_eq() {
        let iota = challenge_point(&mut commitment(8), STEP_VARS);
        let eq: Vec<FieldExtension> = (0..STEP_CUBE).map(|t| tensor_at(&iota, t)).collect();
        let gt = gt(&iota);
        for i in 0..STEP_CUBE {
            let mut expected = FieldExtension::zero();
            eq[i + 1..].iter().for_each(|e| expected += e);
            assert_eq!(gt[i], expected, "GT({i})");
        }
    }

    #[test]
    fn the_endpoints_decompose_as_the_lowering_reads_them() {
        let (_, traces) = instance(2, 9);
        let test_vectors = std::slice::from_ref(&*TEST_VECTOR);
        let (proof, claims) = prover::prove(&KEYS.0, test_vectors, &traces, &mut commitment(9));
        let Claims {
            gamma, beta, iota, ..
        } = &claims;
        let f = fold_bk(&KEYS.0, |_, w| w.clone_from(gamma));
        let gt = gt(iota);
        let eq: Vec<RingElement> = (0..N).map(|i| embed_fe(&tensor_at(iota, i))).collect();
        let zero = || Ring::new(NTT);
        let (mut a, mut l, mut m) = (zero(), zero(), zero());
        let mut live = RingElement::zero(NTT);
        eq.iter().for_each(|e| live += e);
        for (b, trace) in traces.iter().enumerate() {
            let [eb0, eb1] = one_hot_elements(trace.b_tilde);
            let mut a_b = &combine(gamma, &TEST_VECTOR) * &(&eb0 - &eb1).conjugate();
            let (mut l_b, mut m_b) = (zero(), zero());
            for i in 0..N {
                let gt_i = embed_fe(&gt[i]);
                for c in 0..ROWS {
                    let u = element(&trace.u[i][c]);
                    let mut row = element(&trace.rho[i][c]);
                    row.fma(&u, BS.factor(0));
                    a_b += &(&f[i * ROWS + c].scale(&gt_i) * &u);
                    l_b += &(&gamma[c].scale(&eq[i]) * &row);
                }
                let [e0, e1] = one_hot_elements(trace.x[i]);
                m_b += &(&e0 - &e1).scale(&eq[i]);
            }
            let w = embed_fe(&tensor_at(beta, b));
            a += &a_b.scale(&w);
            l += &l_b.scale(&w);
            m += &m_b.scale(&w);
        }
        assert_eq!(proof.a, a, "A* through GT, F_gamma and the body one-hot");
        assert_eq!(proof.l, l.0[1], "L* through eq(iota') and gamma");
        let mut shifted = proof.m.clone();
        shifted.0[0] += &live;
        assert_eq!(shifted, m, "M* through eq(iota') and the mask one-hots");
    }

    #[test]
    fn the_claim_sums_to_its_value_over_the_witness() {
        let x = placed(2, 0x22);
        let (expr, value) = lowered(&x, 0x22);
        assert_ne!(value, RingElement::zero(NTT));
        assert_eq!(expr.sum(&x.w), value);
    }

    #[test]
    fn every_digit_cutoff_and_one_hot_is_bound() {
        let mut x = placed(2, 0x23);
        let (expr, value) = lowered(&x, 0x23);
        let layout = x.layout;
        for (at, t) in [
            (u_slot(&layout, 1, 300, ROW_SLOTS * 3 + 2), 17),
            (u_slot(&layout, 0, 0, ROW_SLOTS * K), 0),
            (u_slot(&layout, 1, N - 1, ROW_SLOTS * K + U_DIGITS + 2), 255),
            (at(&layout, layout.e, 0, 2 * 5), 9),
            (at(&layout, layout.e, 1, 2 * (N - 1) + 1), 100),
            (at(&layout, layout.eb, 1, 1), 3),
            (at(&layout, layout.output, 0, K * CT_SLOTS + 6), 0),
            (at(&layout, layout.output, 1, 3 * CT_SLOTS + 4), 31),
        ] {
            nudge(&mut x.w, at, t, 1);
            assert_ne!(expr.sum(&x.w), value, "element {at}, coefficient {t}");
            nudge(&mut x.w, at, t, -1);
        }
        assert_eq!(expr.sum(&x.w), value);
    }

    #[test]
    fn padding_is_ignored() {
        let mut x = placed(2, 0x24);
        let (expr, value) = lowered(&x, 0x24);
        let layout = x.layout;
        for at in [
            u_slot(&layout, 0, 10, SLOTS - 1),
            u_slot(&layout, 1, N + 5, 0),
            u_slot(&layout, 1, N + 15, ROW_SLOTS * K + U_DIGITS),
            at(&layout, layout.e, 0, 2 * (N + 20)),
            at(&layout, layout.output, 0, (K + 1) * CT_SLOTS + 2),
            at(&layout, layout.output, 1, 2 * CT_SLOTS + CT_DIGITS),
        ] {
            nudge(&mut x.w, at, 7, 1);
        }
        assert_eq!(expr.sum(&x.w), value);
    }

    #[test]
    fn honest_bootstraps_prove_and_verify_through_rokoko() {
        for (bootstraps, seed) in [(1, 0x11), (2, 0x21), (4, 0x41)] {
            roundtrip(&placed(bootstraps, seed), seed);
        }
    }

    #[test]
    fn blocks_of_encrypted_test_vectors_prove_and_verify_through_rokoko() {
        let identity = encrypted_test_vector(&IDENTITY, 0x31);
        let sign = encrypted_test_vector(&SIGN, 0x32);
        assert!(identity[..K].iter().all(|r| *r != Ring::new(NTT)));
        for (test_vectors, bootstraps, seed) in [
            (vec![identity.clone(), sign.clone()], 4, 0x33),
            (
                vec![sign.clone(), identity, TEST_VECTOR.clone(), sign],
                8,
                0x34,
            ),
        ] {
            let x = placed_in_blocks(test_vectors, bootstraps, seed);
            let (expr, value) = lowered(&x, seed);
            assert_eq!(expr.sum(&x.w), value, "{bootstraps} bootstraps");
            let mut swapped = x.test_vectors.clone();
            swapped.swap(0, 1);
            let (expr, value) = lowered_with(&x, &swapped, seed);
            assert_ne!(expr.sum(&x.w), value, "{bootstraps} bootstraps, swapped");
            roundtrip(&x, seed);
        }
    }

    #[test]
    #[should_panic(expected = "round claim mismatch")]
    fn a_changed_digit_is_refused_through_rokoko() {
        let mut x = placed(2, 0x25);
        let at = u_slot(&x.layout, 0, 600, ROW_SLOTS * 5 + 1);
        nudge(&mut x.w, at, 40, 1);
        roundtrip(&x, 0x25);
    }
}
