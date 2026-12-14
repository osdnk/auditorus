use super::*;
use rokoko::common::sumcheck_element::SumcheckElement;
use rokoko::protocol::snark::{challenge_point, embed_fe, eq_layers_fe};
use rokoko::protocol::sumcheck_utils::ring_to_field_combiner::ring_polynomial_to_field;

fn project_to_field(x: RingElement, projection: &[FieldExtension; NUM_SLOTS]) -> FieldExtension {
    let mut ring = Polynomial::new(0);
    ring.coefficients[0] = x;
    ring.num_coefficients = 1;
    let mut field = Polynomial::new(0);
    ring_polynomial_to_field(&mut ring, projection, &mut field);
    field.at_zero()
}

pub fn verify(proof: &Proof, bootstraps: usize, transcript: &mut Transcript) -> Claims {
    let vars = num_vars(bootstraps);
    let gamma = draw_gamma(transcript);
    let tau = challenge_point(transcript, vars);
    let projection = draw_projection(transcript);
    assert_eq!(
        proof.rounds.len(),
        vars,
        "the cmux sumcheck runs {vars} rounds, the proof has {}",
        proof.rounds.len()
    );
    let mut claim = FieldExtension::zero();
    let mut point = Vec::with_capacity(vars);
    for (round, poly) in proof.rounds.iter().enumerate() {
        assert_eq!(
            poly.num_coefficients, CUBIC,
            "cmux round {round} is not a cubic"
        );
        transcript.update_with_field_extension_slice(&poly.coefficients);
        assert_eq!(
            poly.at_zero() + poly.at_one(),
            claim,
            "cmux round {round}: p(0) + p(1) is not the running claim"
        );
        let challenge = challenge_point(transcript, 1)[0];
        claim = poly.at(&challenge);
        point.push(challenge);
    }
    point.reverse();
    let mut endpoint = relation(&proof.m, &proof.a, &proof.l);
    endpoint *= &embed_fe(&eq_layers_fe(&tau, &point));
    assert_eq!(
        project_to_field(endpoint, &projection),
        claim,
        "cmux final check: eq(tau, z) (M1* A0* + M0* A1* - L*) is not the last round's value"
    );
    absorb_endpoints(gamma, point, proof, transcript)
}
