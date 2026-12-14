pub mod cmux_lowering;
pub mod key_switch;
pub mod mod_switch;
pub mod shortness;
pub mod values;
pub mod wiring;

mod helpers;

#[cfg(test)]
mod fixtures;

use super::layout::Layout;
use super::outer_sumcheck;
use super::Statement;
use crate::params::{Ring, K};
use crate::PublicKey;
use rokoko::protocol::snark::{Claim, Transcript};

pub use values::{Side, Values};

pub fn claims(
    pk: &PublicKey,
    test_vectors: &[[Ring; K + 1]],
    layout: &Layout,
    statement: &Statement,
    outer: &outer_sumcheck::Claims,
    side: Side,
    transcript: &mut Transcript,
) -> (Vec<Claim>, Values) {
    let mut claims = vec![wiring::claim(layout, statement, transcript)];
    claims.push(cmux_lowering::claim(
        pk,
        test_vectors,
        layout,
        outer,
        transcript,
    ));
    claims.push(key_switch::claim(pk, layout, &outer.beta, transcript));
    let (mod_switch, constant) = mod_switch::claims(layout, &outer.beta, side, transcript);
    claims.extend(mod_switch);
    let (shortness, binariness, norm) = shortness::claims(layout, side, transcript);
    claims.extend(shortness);
    (
        claims,
        Values {
            constant,
            binariness,
            norm,
        },
    )
}

#[cfg(test)]
mod tests {
    use super::fixtures::{commitment, witness};
    use super::*;
    use crate::application::transfer::{test_vectors, transfer_traces};
    use crate::encrypt;
    use crate::proof::layout::tests::{test_layout, KEYS};
    use crate::proof::outer_sumcheck::{prover, verifier};
    use crate::Ciphertext;
    use rand::rngs::StdRng;
    use rand::SeedableRng;
    use rokoko::protocol::snark::{prove_claims, verify_claims};

    #[test]
    fn transfer_traces_satisfy_every_claim_through_rokoko() {
        rokoko::common::init_common();
        let (pk, sk) = (&KEYS.0, &KEYS.1);
        let mut rng = StdRng::seed_from_u64(0x7A);
        let mut digits = |x: i64| -> Vec<Ciphertext> {
            (0..2)
                .map(|i| encrypt(sk, (x >> (2 * i)) & 3, &mut rng))
                .collect()
        };
        let (s, r, a) = (digits(9), digits(4), digits(6));
        let (traces, [s_new, r_new]) = transfer_traces(pk, &s, &r, &a);
        let y = traces[1].output.clone();
        let statement = Statement::Transfer {
            s: &s,
            r: &r,
            a: &a,
            s_new: &s_new,
            r_new: &r_new,
            y: &y,
        };
        let test_vectors = test_vectors(pk, &y);
        let layout = test_layout(traces.len());
        let w = witness(&layout, &traces);
        let mut hp = commitment(0x7A);
        let (outer_proof, outer) = prover::prove(pk, &test_vectors, &traces, &mut hp);
        let side = Side::Prover(&w.data);
        let (proved, values) = claims(
            pk,
            &test_vectors,
            &layout,
            &statement,
            &outer,
            side,
            &mut hp,
        );
        let (proof, _) = prove_claims(&w, &proved, &mut hp);
        let mut hv = commitment(0x7A);
        let outer = verifier::verify(&outer_proof, layout.bootstraps, &mut hv);
        let side = Side::Verifier(&values);
        let (verified, _) = claims(
            pk,
            &test_vectors,
            &layout,
            &statement,
            &outer,
            side,
            &mut hv,
        );
        verify_claims((layout.height, layout.width), &verified, &proof, &mut hv);
        assert_eq!(hp.sample_u64(), hv.sample_u64(), "transcripts diverged");
    }
}
