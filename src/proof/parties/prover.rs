use super::transcript::{key, transcript, Key};
use super::{witness_len, Proof, Stages};
use crate::application::Application;
use crate::proof::inner_sumcheck;
use crate::proof::inner_sumcheck::shortness::norm::slack::{place_slack, trace_slack};
use crate::proof::inner_sumcheck::Side;
use crate::proof::instantiation;
use crate::proof::layout::{place, Layout};
use crate::proof::outer_sumcheck;
use crate::proof::Statement;
use crate::trace::Trace;
use crate::PublicKey;
use rokoko::protocol::config::SumcheckConfig;
use rokoko::protocol::crs::CRS;
use rokoko::protocol::parties::{commiter::commit, prover::prover_round};
use rokoko::protocol::snark::prove_claims;
use rokoko::protocol::sumcheck::init_sumcheck;

pub struct Prover<'a> {
    pub config: SumcheckConfig,
    pub layout: Layout,
    pub stages: Stages,
    crs: CRS,
    pk: &'a PublicKey,
    application: &'a Application,
    key: Key,
}

impl<'a> Prover<'a> {
    pub fn new(pk: &'a PublicKey, application: &'a Application) -> Self {
        let bootstraps = application.bootstraps();
        let config = instantiation::config(witness_len(bootstraps));
        let crs = CRS::gen_prover_crs(&config);
        let layout = Layout::new(bootstraps, config.witness_height, config.witness_width);
        Prover {
            config,
            layout,
            stages: Stages::default(),
            crs,
            pk,
            application,
            key: key(pk, application),
        }
    }

    pub fn prove(&mut self, traces: Vec<Trace>, statement: &Statement) -> Proof {
        let (crs, config, layout) = (&self.crs, &self.config, &self.layout);
        let mut ctx = init_sumcheck(crs, config);
        let witness = &self.stages.time("place", || {
            let mut witness = place(layout, &traces);
            place_slack(layout, &mut witness, &trace_slack(&traces));
            witness
        });
        let (commitment, rc_commitment) =
            self.stages.time("commit", || commit(crs, config, witness));
        let mut transcript = transcript(&self.key, statement, &rc_commitment);
        let (outer, outer_claims, test_vectors) = self.stages.time("outer", || {
            let test_vectors = self.application.test_vectors(self.pk, statement);
            let (proof, claims) =
                outer_sumcheck::prover::prove(self.pk, &test_vectors, &traces, &mut transcript);
            (proof, claims, test_vectors)
        });
        drop(traces);
        let (values, claims, inputs) = self.stages.time("inner", || {
            let (claims, values) = inner_sumcheck::claims(
                self.pk,
                &test_vectors,
                layout,
                statement,
                &outer_claims,
                Side::Prover(&witness.data),
                &mut transcript,
            );
            let (proof, inputs) = prove_claims(witness, &claims, &mut transcript);
            (values, proof, inputs)
        });
        let (round, _) = self.stages.time("open", || {
            prover_round(
                crs,
                config,
                &commitment,
                witness,
                &inputs.evaluation_points_inner,
                &inputs.evaluation_points_outer,
                &mut ctx,
                false,
                Some(transcript),
                None,
            )
        });
        Proof {
            rc_commitment,
            outer,
            values,
            claims,
            round,
        }
    }
}
