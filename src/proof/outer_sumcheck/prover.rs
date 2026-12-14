use super::*;
use crate::trace::{element, Trace};
use rokoko::common::ring_arithmetic::incomplete_ntt_dot_into;
use rokoko::common::structured_row::PreprocessedRow;
use rokoko::protocol::snark::{challenge_point, embed_fe};
use rokoko::protocol::sumcheck_utils::common::{HighOrderSumcheckData, SumcheckBaseData};
use rokoko::protocol::sumcheck_utils::diff::DiffSumcheck;
use rokoko::protocol::sumcheck_utils::elephant_cell::ElephantCell;
use rokoko::protocol::sumcheck_utils::flat::FlatRounds;
use rokoko::protocol::sumcheck_utils::linear::LinearSumcheck;
use rokoko::protocol::sumcheck_utils::product::ProductSumcheck;
use rokoko::protocol::sumcheck_utils::ring_to_field_combiner::{
    ring_polynomial_to_field, RingToFieldCombiner,
};
use rokoko::protocol::sumcheck_utils::sum::SumSumcheck;
use std::slice::from_mut;

type Cell = ElephantCell<dyn HighOrderSumcheckData<Element = RingElement>>;

pub struct Tables {
    pub m: [Vec<RingElement>; E],
    pub a: [Vec<RingElement>; E],
    pub l: Vec<RingElement>,
}

struct BootstrapTables<'a> {
    m: [&'a mut [RingElement]; E],
    a: [&'a mut [RingElement]; E],
    l: &'a mut [RingElement],
}

/// A_i = Σ_r γ_r acc_i[r], rebuilt from the recorded digits, held past step N.
fn reconstruct(
    f_gamma: &[Ring],
    start: &Ring,
    gamma: &RowWeights,
    trace: &Trace,
    out: BootstrapTables,
) {
    let BootstrapTables { m, a, l } = out;
    let mut a_i = Ring::new(NTT);
    a_i.monomial_minus_one_into(
        (CONDUCTOR - trace.b_tilde as usize) & (CONDUCTOR - 1),
        start,
    );
    a_i += start;
    let one = Ring::constant(1);
    let digit_factor = BS.factor(0) as i64;
    let gamma_readout = readout(gamma);
    let mut m_i = Ring::new(NTT);
    let mut digits: [Ring; ROWS] = from_fn(|_| Ring::new(NTT));
    let mut recomposed = vec![RingElement::zero(NTT); E * ROWS];
    let mut dot = Dot::new(ROWS);
    let steps = trace.u.iter().zip(trace.rho.iter()).zip(&trace.x);
    for (i, (f_i, ((u_i, rho_i), &x))) in f_gamma.chunks_exact(ROWS).zip(steps).enumerate() {
        m_i.monomial_minus_one_into(x as usize, &one);
        (0..E).for_each(|c| m[c][i].set_from(&m_i.0[c]));
        (0..E).for_each(|c| a[c][i].set_from(&a_i.0[c]));
        for (r, (u, rho)) in u_i.iter().zip(rho_i).enumerate() {
            digits[r] = element(u);
            let row = element(&from_fn(|k| digit_factor * u[k] as i64 + rho[k] as i64));
            recomposed[E * r..][..E]
                .iter_mut()
                .zip(row.0)
                .for_each(|(slot, part)| *slot = part);
        }
        incomplete_ntt_dot_into(&mut l[i], &gamma_readout, 1, &recomposed, 1, E * ROWS);
        dot.many_into(from_mut(&mut a_i), &digits, f_i);
    }
    for i in N..STEP_CUBE {
        (0..E).for_each(|c| a[c][i].set_from(&a_i.0[c]));
    }
}

pub fn tables(
    f_gamma: &[Ring],
    test_vectors: &[[Ring; K + 1]],
    traces: &[Trace],
    gamma: &RowWeights,
) -> Tables {
    assert_eq!(
        f_gamma.len(),
        N * ROWS,
        "F_gamma holds {ROWS} digits for each of the {N} steps"
    );
    assert!(!traces.is_empty(), "no bootstraps to tabulate");
    let blocks = test_vectors.len();
    assert!(
        blocks.is_power_of_two() && traces.len().is_multiple_of(blocks),
        "{} bootstraps do not split into {blocks} blocks",
        traces.len()
    );
    let per_block = traces.len() / blocks;
    let starts: Vec<Ring> = test_vectors.iter().map(|v| combine(gamma, v)).collect();
    let len = traces.len() * STEP_CUBE;
    let [mut m0, mut m1, mut a0, mut a1, mut l] = from_fn(|_| vec![RingElement::zero(NTT); len]);
    let m = m0
        .chunks_exact_mut(STEP_CUBE)
        .zip(m1.chunks_exact_mut(STEP_CUBE));
    let a = a0
        .chunks_exact_mut(STEP_CUBE)
        .zip(a1.chunks_exact_mut(STEP_CUBE));
    let per_bootstrap = m.zip(a).zip(l.chunks_exact_mut(STEP_CUBE)).zip(traces);
    for (b, ((((m0, m1), (a0, a1)), l), trace)) in per_bootstrap.enumerate() {
        let out = BootstrapTables {
            m: [m0, m1],
            a: [a0, a1],
            l,
        };
        reconstruct(f_gamma, &starts[b / per_block], gamma, trace, out);
    }
    Tables {
        m: [m0, m1],
        a: [a0, a1],
        l,
    }
}

pub fn prove(
    pk: &PublicKey,
    test_vectors: &[[Ring; K + 1]],
    traces: &[Trace],
    transcript: &mut Transcript,
) -> (Proof, Claims) {
    let vars = num_vars(traces.len());
    let gamma = draw_gamma(transcript);
    let f_gamma = fold_bk(pk, |_, w| w.clone_from(&gamma));
    let Tables { m, a, l } = tables(&f_gamma, test_vectors, traces, &gamma);
    drop(f_gamma);
    let tau = challenge_point(transcript, vars);
    let projection = draw_projection(transcript);
    let eq = PreprocessedRow::from_layers(&tau).preprocessed_row;
    let eq = eq.iter().map(embed_fe).collect();
    let [m0, m1] = m;
    let [a0, a1] = a;
    let leaves = [eq, m0, m1, a0, a1, l].map(|t| ElephantCell::new(LinearSumcheck::from_data(t)));
    let [eq, m0, m1, a0, a1, l] = &leaves;
    let m1_a0 = ElephantCell::new(ProductSumcheck::new(m1.clone(), a0.clone()));
    let m0_a1 = ElephantCell::new(ProductSumcheck::new(m0.clone(), a1.clone()));
    let m_a = ElephantCell::new(SumSumcheck::new(m1_a0, m0_a1));
    let m_a_minus_l = ElephantCell::new(DiffSumcheck::new(m_a, l.clone()));
    let root: Cell = ElephantCell::new(ProductSumcheck::new(eq.clone(), m_a_minus_l));
    let outputs = [root.clone()];
    let flat = FlatRounds::new(&outputs, vars);
    let unit = [RingElement::constant(1, NTT)];
    let mut combiner = RingToFieldCombiner::new(root);
    combiner.load_challenges_from(projection);
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);
    let mut previous: Option<RingElement> = None;
    for round in 1..=vars {
        let mut poly = Polynomial::new(0);
        if round <= flat.rounds() {
            let mut ring = flat.round_polynomial(&outputs, &unit, previous.as_ref());
            ring_polynomial_to_field(&mut ring, &projection, &mut poly);
        } else {
            combiner.univariate_polynomial_into(&mut poly);
        }
        transcript.update_with_field_extension_slice(&poly.coefficients);
        let challenge = challenge_point(transcript, 1)[0];
        let embedded = embed_fe(&challenge);
        leaves
            .iter()
            .for_each(|leaf| leaf.borrow_mut().partial_evaluate(&embedded));
        rounds.push(poly);
        point.push(challenge);
        previous = Some(embedded);
    }
    point.reverse();
    let [m0, m1, a0, a1, l] =
        [m0, m1, a0, a1, l].map(|leaf| leaf.borrow().final_evaluations().clone());
    let proof = Proof {
        rounds,
        m: Extension([m0, m1]),
        a: Extension([a0, a1]),
        l,
    };
    let claims = absorb_endpoints(gamma, point, &proof, transcript);
    (proof, claims)
}
