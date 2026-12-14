use super::prover::{prove, tables};
use super::verifier::verify;
use super::*;
use crate::blind_rotate;
use crate::proof::layout::tests::{
    encrypted_test_vector, traces_in_blocks, IDENTITY, KEYS, SIGN, TEST_VECTOR,
};
use crate::trace::{element, Trace};
use rokoko::protocol::snark::{challenge_point, eq_weighted_sum};
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::LazyLock;

const CHECKED: [usize; 10] = [0, 1, 2, 511, 512, 767, 768, N - 1, N, 1023];

static V: LazyLock<[[Ring; K + 1]; 1]> = LazyLock::new(|| [TEST_VECTOR.clone()]);

fn pk() -> &'static PublicKey {
    rokoko::common::init_common();
    &KEYS.0
}

fn zero() -> Ring {
    Ring::new(NTT)
}

fn monomial(t: usize) -> Ring {
    let sign = if t & RING_DEGREE == 0 { 1 } else { MOD_Q - 1 };
    Ring::from_coefficients(|k| sign * (k == t & (RING_DEGREE - 1)) as u64)
}

fn honest(messages: &[i64], seed: u64) -> Vec<Trace> {
    traces_in_blocks(&*V, messages, seed)
}

fn commitment(seed: u64) -> Transcript {
    let mut transcript = Transcript::new();
    transcript.update_with_ring_element(&RingElement::constant(seed, NTT));
    transcript
}

fn refusal(f: impl FnOnce()) -> String {
    let error = catch_unwind(AssertUnwindSafe(f)).expect_err("the verifier accepted");
    match error.downcast::<String>() {
        Ok(message) => *message,
        Err(error) => error.downcast::<&str>().unwrap().to_string(),
    }
}

fn verifies(proof: &Proof, bootstraps: usize, seed: u64) {
    verify(proof, bootstraps, &mut commitment(seed));
}

fn prove_and_verify(
    test_vectors: &[[Ring; K + 1]],
    traces: &[Trace],
    seed: u64,
) -> (Proof, Claims) {
    let mut hp = commitment(seed);
    let (proof, claims) = prove(pk(), test_vectors, traces, &mut hp);
    let mut hv = commitment(seed);
    assert_eq!(verify(&proof, traces.len(), &mut hv), claims);
    assert_eq!(challenge_point(&mut hp, 1), challenge_point(&mut hv, 1));
    (proof, claims)
}

#[test]
fn honest_proofs_of_one_two_and_four_bootstraps_verify() {
    for (messages, seed) in [(&[2][..], 1), (&[-4, 1][..], 2), (&[3, -1, 0, 2][..], 3)] {
        let traces = honest(messages, seed);
        let (proof, claims) = prove_and_verify(&*V, &traces, seed);
        let b = messages.len().ilog2() as usize;
        assert_eq!(
            (proof.rounds.len(), claims.beta.len(), claims.iota.len()),
            (b + STEP_VARS, b, STEP_VARS)
        );
    }
}

#[test]
fn the_endpoints_are_the_tables_at_the_reversed_point() {
    let traces = honest(&[1, -2, 3, 0], 4);
    let (proof, claims) = prove_and_verify(&*V, &traces, 4);
    let f = fold_bk(pk(), |_, w| w.clone_from(&claims.gamma));
    let t = tables(&f, &*V, &traces, &claims.gamma);
    let z = [&claims.beta[..], &claims.iota[..]].concat();
    let chronological: Vec<FieldExtension> = z.iter().rev().copied().collect();
    assert!((1..z.len()).all(|j| !z[j..].contains(&z[j - 1])));
    for (table, value, name) in [
        (&t.m[0], &proof.m.0[0], "M0"),
        (&t.m[1], &proof.m.0[1], "M1"),
        (&t.a[0], &proof.a.0[0], "A0"),
        (&t.a[1], &proof.a.0[1], "A1"),
        (&t.l, &proof.l, "L"),
    ] {
        assert_eq!(&eq_weighted_sum(&z, table), value, "{name}*");
        assert_ne!(
            &eq_weighted_sum(&chronological, table),
            value,
            "{name}* unreversed"
        );
    }
}

fn replays(test_vectors: &[[Ring; K + 1]], traces: &[Trace], seed: u64) {
    let gamma = draw_gamma(&mut commitment(seed));
    let f = fold_bk(pk(), |_, w| w.clone_from(&gamma));
    let t = tables(&f, test_vectors, traces, &gamma);
    let one = Ring::constant(1);
    let at_table = |x: &[Vec<RingElement>; E], i: usize| Extension(from_fn(|c| x[c][i].clone()));
    let per_block = traces.len() / test_vectors.len();
    for (b, trace) in traces.iter().enumerate() {
        let at = |i: usize| b * STEP_CUBE + i;
        let v = &test_vectors[b / per_block];
        let rotation = monomial((CONDUCTOR - trace.b_tilde as usize) & (CONDUCTOR - 1));
        let mut acc: RowWeights = from_fn(|r| &rotation * &v[r]);
        for i in 0..N {
            if CHECKED.contains(&i) {
                assert_eq!(at_table(&t.a, at(i)), combine(&gamma, &acc), "A({b}, {i})");
            }
            for (c, u) in trace.u[i].iter().enumerate() {
                let u = element(u);
                for (r, acc_r) in acc.iter_mut().enumerate() {
                    *acc_r += &(&pk().bk[i * BK_STRIDE + c * (K + 1) + r] * &u);
                }
            }
        }
        let x: [usize; N] = from_fn(|j| trace.x[j] as usize);
        assert_eq!(acc, blind_rotate(pk(), v, &x, trace.b_tilde as usize));
        for i in CHECKED.into_iter().filter(|&i| i >= N) {
            assert_eq!(at_table(&t.a, at(i)), combine(&gamma, &acc), "A({b}, {i})");
        }
        for i in 0..STEP_CUBE {
            let (m, a) = (at_table(&t.m, at(i)), at_table(&t.a, at(i)));
            let (want_m, want_l) = match i < N {
                true => (&monomial(x[i]) - &one, (&m * &a).0[1].clone()),
                false => (zero(), RingElement::zero(NTT)),
            };
            assert_eq!((&m, &t.l[at(i)]), (&want_m, &want_l), "M, L at ({b}, {i})");
        }
    }
}

#[test]
fn the_tables_replay_the_accumulators() {
    replays(&*V, &honest(&[1, -3], 5), 5);
    let test_vectors = [
        encrypted_test_vector(&IDENTITY, 6),
        encrypted_test_vector(&SIGN, 7),
    ];
    let traces = traces_in_blocks(&test_vectors, &[2, 0, -1, 3], 8);
    replays(&test_vectors, &traces, 8);
}

#[test]
fn fold_matches_a_brute_force_sum_over_rows() {
    let gamma = draw_gamma(&mut commitment(6));
    let mut parts = vec![RingElement::zero(NTT); E * N * (K + 1)];
    commitment(7).sample_ring_element_vec_into(&mut parts);
    let weights: Vec<Ring> = parts
        .chunks_exact(E)
        .map(|p| Extension(from_fn(|c| p[c].clone())))
        .collect();
    let per_step =
        |i: usize, w: &mut RowWeights| w.clone_from_slice(&weights[i * (K + 1)..][..K + 1]);
    let constant = |_: usize, w: &mut RowWeights| w.clone_from(&gamma);
    for (f, step, w) in [
        (fold_bk(pk(), constant), 0, &gamma[..]),
        (fold_bk(pk(), per_step), K + 1, &weights[..]),
    ] {
        for i in 0..N {
            for c in 0..ROWS {
                let mut expected = zero();
                for r in 0..=K {
                    expected += &(&w[i * step + r] * &pk().bk[i * BK_STRIDE + c * (K + 1) + r]);
                }
                assert_eq!(
                    f[i * ROWS + c],
                    expected,
                    "F({i}, {c}), weights {step} apart"
                );
            }
        }
    }
}

#[test]
fn a_trace_with_one_broken_cmux_step_is_refused() {
    let traces = honest(&[0, 3], 10);
    for (b, i, r, k, digit) in [
        (1, 300, 3, 17, true),
        (0, 0, K, 0, true),
        (1, N - 1, K, 255, false),
    ] {
        let mut broken = traces.clone();
        match digit {
            true => broken[b].u[i][r][k] += 1,
            false => broken[b].rho[i][r][k] -= 1,
        }
        let (proof, _) = prove(pk(), &*V, &broken, &mut commitment(10));
        let message = refusal(|| verifies(&proof, 2, 10));
        assert!(message.contains("cmux round 0:"), "{message}");
    }
}

#[test]
fn tampered_endpoints_and_round_polynomials_are_refused() {
    let traces = honest(&[-2, 1], 11);
    let (proof, _) = prove_and_verify(&*V, &traces, 11);
    let one = RingElement::constant(1, NTT);
    for e in 0..ENDPOINTS {
        let mut bad = proof.clone();
        let [m0, m1] = &mut bad.m.0;
        let [a0, a1] = &mut bad.a.0;
        *[m0, m1, a0, a1, &mut bad.l][e] += &one;
        let message = refusal(|| verifies(&bad, 2, 11));
        assert!(message.contains("cmux final check"), "{message}");
    }
    for round in 0..proof.rounds.len() {
        for c in 0..CUBIC {
            let mut bad = proof.clone();
            bad.rounds[round].coefficients[c] += &FieldExtension::from_base(1);
            let message = refusal(|| verifies(&bad, 2, 11));
            assert!(
                message.contains(&format!("cmux round {round}:")),
                "{message}"
            );
        }
    }
    let mut short = proof.clone();
    short.rounds.pop();
    let message = refusal(|| verifies(&short, 2, 11));
    assert!(
        message.contains("the cmux sumcheck runs 11 rounds"),
        "{message}"
    );
    let message = refusal(|| verifies(&proof, 4, 11));
    assert!(
        message.contains("the cmux sumcheck runs 12 rounds"),
        "{message}"
    );
    let mut quadratic = proof.clone();
    quadratic.rounds[3].num_coefficients = 3;
    let message = refusal(|| verifies(&quadratic, 2, 11));
    assert!(message.contains("cmux round 3 is not a cubic"), "{message}");
    verifies(&proof, 2, 11);
}
