use super::transcript::{key, transcript, Key};
use super::{witness_len, Proof, Stages};
use crate::application::Application;
use crate::proof::inner_sumcheck;
use crate::proof::inner_sumcheck::Side;
use crate::proof::instantiation;
use crate::proof::layout::Layout;
use crate::proof::outer_sumcheck;
use crate::proof::Statement;
use crate::PublicKey;
use rokoko::protocol::config::SumcheckConfig;
use rokoko::protocol::crs::{VerifierCRS, CRS};
use rokoko::protocol::parties::verifier::verifier_round;
use rokoko::protocol::snark::verify_claims;
use rokoko::protocol::sumchecks::builder_verifier::init_verifier;

pub struct Verifier<'a> {
    pub config: SumcheckConfig,
    pub layout: Layout,
    pub stages: Stages,
    crs: VerifierCRS,
    pk: &'a PublicKey,
    application: &'a Application,
    key: Key,
}

impl<'a> Verifier<'a> {
    pub fn new(pk: &'a PublicKey, application: &'a Application) -> Self {
        let bootstraps = application.bootstraps();
        let config = instantiation::config(witness_len(bootstraps));
        let crs = CRS::gen_verifier_crs(&config);
        let layout = Layout::new(bootstraps, config.witness_height, config.witness_width);
        Verifier {
            config,
            layout,
            stages: Stages::default(),
            crs,
            pk,
            application,
            key: key(pk, application),
        }
    }

    pub fn verify(&mut self, proof: &Proof, statement: &Statement) {
        let (crs, config, layout) = (&self.crs, &self.config, &self.layout);
        let mut ctx = init_verifier(crs, config);
        let mut transcript = transcript(&self.key, statement, &proof.rc_commitment);
        let outer_claims = self.stages.time("outer", || {
            outer_sumcheck::verifier::verify(&proof.outer, layout.bootstraps, &mut transcript)
        });
        let inputs = self.stages.time("inner", || {
            let test_vectors = self.application.test_vectors(self.pk, statement);
            let (claims, _) = inner_sumcheck::claims(
                self.pk,
                &test_vectors,
                layout,
                statement,
                &outer_claims,
                Side::Verifier(&proof.values),
                &mut transcript,
            );
            let shape = (config.witness_height, config.witness_width);
            verify_claims(shape, &claims, &proof.claims, &mut transcript)
        });
        self.stages.time("open", || {
            verifier_round(
                crs,
                config,
                &proof.rc_commitment,
                &proof.round,
                &inputs.evaluation_points_inner,
                &inputs.evaluation_points_outer,
                &inputs.claims,
                &mut ctx,
                Some(transcript),
                None,
            )
        });
    }
}
