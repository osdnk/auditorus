use crate::application::transfer::pack::{boxes, E_X};
use crate::application::transfer::{sign_polynomial, Block, BLOCKS, HALF};
use crate::application::Application;
use crate::gadget::Gadget;
use crate::lift;
use crate::params::{BS, CONDUCTOR, K, KS, K_S, MS_ROUND, MS_SHIFT, N, PACK, RING_DEGREE};
use crate::proof::inner_sumcheck::shortness::norm::caps::CAPS;
use crate::proof::Statement;
use crate::PublicKey;
use rokoko::common::config::{DEGREE, MOD_Q};
use rokoko::common::ring_arithmetic::RingElement;
use rokoko::protocol::snark::Transcript;

pub type Key = [u8; 32];

fn gadget(g: &Gadget) -> impl Iterator<Item = u64> + '_ {
    let bases = g.log_bases.iter().map(|&b| b as u64);
    [g.len() as u64]
        .into_iter()
        .chain(bases)
        .chain([g.log_cutoff as u64])
}

fn program(blocks: &[Block], e_x: &[&[i64]]) -> Vec<u64> {
    let table = blocks.iter().flat_map(|b| {
        let (carry, sigma) = match b.sigma {
            Some(sigma) => (1, sigma),
            None => (0, 0),
        };
        [b.s, b.r, b.a, b.v, sigma]
            .map(lift)
            .into_iter()
            .chain([carry])
    });
    let sets = e_x.iter().flat_map(|e| {
        [e.len() as u64]
            .into_iter()
            .chain(e.iter().map(|&k| lift(k)))
    });
    [blocks.len() as u64]
        .into_iter()
        .chain(table)
        .chain([e_x.len() as u64])
        .chain(sets)
        .collect()
}

pub fn key(pk: &PublicKey, application: &Application) -> Key {
    key_with(pk, application, &BLOCKS, &E_X)
}

fn key_with(pk: &PublicKey, application: &Application, blocks: &[Block], e_x: &[&[i64]]) -> Key {
    let mut transcript = Transcript::new();
    transcript.update_with_bytes(b"vfhe key");
    let bootstraps = application.bootstraps();
    let shape = [DEGREE, RING_DEGREE, K, N, K_S, CONDUCTOR, bootstraps].map(|x| x as u64);
    shape
        .into_iter()
        .chain([MOD_Q, MS_SHIFT as u64, MS_ROUND])
        .chain(gadget(&BS))
        .chain(gadget(&KS))
        .chain(CAPS)
        .for_each(|x| transcript.update_with_u64(x));
    for x in pk.bk.iter().chain(&pk.ksk) {
        transcript.update_with_ring_element_slice(&x.0);
    }
    match application {
        Application::Rounds { v, .. } => {
            transcript.update_with_bytes(b"rounds");
            transcript.update_with_ring_element_slice(&v.0);
        }
        &Application::Transfer { digits } => {
            transcript.update_with_bytes(b"transfer");
            [digits as u64, HALF]
                .into_iter()
                .chain(gadget(&PACK))
                .chain(program(blocks, e_x))
                .for_each(|x| transcript.update_with_u64(x));
            let polynomials = [sign_polynomial()].into_iter().chain(boxes());
            for x in polynomials.collect::<Vec<_>>().iter().chain(&pk.pck) {
                transcript.update_with_ring_element_slice(&x.0);
            }
        }
    }
    transcript
        .sample_bytes(size_of::<Key>())
        .try_into()
        .unwrap()
}

pub fn transcript(key: &Key, statement: &Statement, rc_commitment: &[RingElement]) -> Transcript {
    let mut transcript = Transcript::new();
    transcript.update_with_bytes(key);
    for ct in statement.ciphertexts() {
        ct.0.iter()
            .for_each(|x| transcript.update_with_ring_element_slice(&x.0));
    }
    transcript.update_with_ring_element_slice(rc_commitment);
    transcript
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::params::{Ring, P};
    use crate::proof::layout::tests::{IDENTITY, KEYS, SIGN};
    use crate::{encrypt, test_polynomial, Ciphertext, NTT};
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    fn bumped(keys: &[Ring], at: usize) -> Vec<Ring> {
        let mut keys = keys.to_vec();
        keys[at].0[1] += &RingElement::constant(1, NTT);
        keys
    }

    fn rounds(g: &[i64; P as usize], bootstraps: usize) -> Application {
        Application::Rounds {
            v: test_polynomial(g),
            bootstraps,
        }
    }

    #[test]
    fn the_key_binds_the_bootstraps_the_test_polynomial_bk_and_ksk() {
        let pk = &KEYS.0;
        let honest = key(pk, &rounds(&IDENTITY, 2));
        assert_eq!(key(pk, &rounds(&IDENTITY, 2)), honest);
        let other_bk = PublicKey {
            bk: bumped(&pk.bk, 1000),
            ksk: pk.ksk.clone(),
            pck: pk.pck.clone(),
        };
        let other_ksk = PublicKey {
            bk: pk.bk.clone(),
            ksk: bumped(&pk.ksk, 7),
            pck: pk.pck.clone(),
        };
        let others = [
            key(pk, &rounds(&IDENTITY, 4)),
            key(pk, &rounds(&SIGN, 2)),
            key(&other_bk, &rounds(&IDENTITY, 2)),
            key(&other_ksk, &rounds(&IDENTITY, 2)),
        ];
        for (i, other) in others.iter().enumerate() {
            assert_ne!(*other, honest, "change {i}");
        }
    }

    #[test]
    fn the_transfer_key_binds_the_digits_the_program_and_pck() {
        let pk = &KEYS.0;
        let transfer = Application::Transfer { digits: 8 };
        let honest = key(pk, &transfer);
        assert_eq!(key(pk, &transfer), honest);
        let other_pck = PublicKey {
            bk: pk.bk.clone(),
            ksk: pk.ksk.clone(),
            pck: bumped(&pk.pck, 500),
        };
        let mut table = BLOCKS;
        table[3].sigma = Some(-1);
        let others = [
            key(pk, &Application::Transfer { digits: 16 }),
            key(pk, &rounds(&IDENTITY, 32)),
            key(&other_pck, &transfer),
            key_with(pk, &transfer, &table, &E_X),
            key_with(pk, &transfer, &BLOCKS, &[&[0], &[0, 1], &[0, 1, 2]]),
        ];
        for (i, other) in others.iter().enumerate() {
            assert_ne!(*other, honest, "change {i}");
        }
    }

    #[test]
    fn the_transcript_starts_from_the_key() {
        let pk = &KEYS.0;
        let ct = encrypt(&KEYS.1, 1, &mut StdRng::seed_from_u64(0x4C));
        let statement = Statement::Rounds {
            input: &ct,
            output: &ct,
        };
        let draw = |key: &Key| transcript(key, &statement, &[]).sample_u64();
        assert_ne!(
            draw(&key(pk, &rounds(&IDENTITY, 2))),
            draw(&key(pk, &rounds(&IDENTITY, 4)))
        );
    }

    #[test]
    fn the_transcript_absorbs_every_transfer_ciphertext() {
        let mut rng = StdRng::seed_from_u64(0x4D);
        let cts: Vec<Ciphertext> = (0..11).map(|x| encrypt(&KEYS.1, x & 3, &mut rng)).collect();
        let other = encrypt(&KEYS.1, 1, &mut rng);
        let key = key(&KEYS.0, &Application::Transfer { digits: 2 });
        let draw = |cts: &[Ciphertext]| {
            let statement = Statement::Transfer {
                s: &cts[0..2],
                r: &cts[2..4],
                a: &cts[4..6],
                s_new: &cts[6..8],
                r_new: &cts[8..10],
                y: &cts[10],
            };
            transcript(&key, &statement, &[]).sample_u64()
        };
        let honest = draw(&cts);
        for i in 0..cts.len() {
            let mut changed = cts.clone();
            changed[i] = other.clone();
            assert_ne!(draw(&changed), honest, "ciphertext {i}");
        }
    }
}
