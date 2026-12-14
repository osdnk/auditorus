use crate::application::transfer::{BASE, BLOCKS};
use crate::application::{rounds, transfer, Application};
use crate::params::P;
use crate::proof::parties::prover::Prover;
use crate::proof::parties::verifier::Verifier;
use crate::proof::Statement;
use crate::trace::Trace;
use crate::utils::{ms, report, timed};
use crate::{decrypt, encrypt, test_polynomial, trivial, Ciphertext, PublicKey, SecretKey};
use rand::rngs::StdRng;
use rand::Rng;
use std::time::Duration;

const IDENTITY: [i64; P as usize] = [0, 1, 2, 3, 0, -1, -2, -3];

fn circuit(plain: Duration, traced: Duration) {
    println!("{:<8} {:<6} {:>9.1} ms", "circuit", "plain", ms(plain));
    println!("{:<8} {:<6} {:>9.1} ms", "circuit", "traces", ms(traced));
}

fn prove_and_verify(
    pk: &PublicKey,
    application: &Application,
    traces: Vec<Trace>,
    statement: &Statement,
) {
    let mut prover = Prover::new(pk, application);
    let mut verifier = Verifier::new(pk, application);
    let proof = prover.prove(traces, statement);
    verifier.verify(&proof, statement);
    report("prover", &prover.stages);
    report("verifier", &verifier.stages);
    println!("proof {:.1} KB, accepted", proof.bytes() as f64 / 1024.0);
}

pub fn rounds(pk: &PublicKey, sk: &SecretKey, rng: &mut StdRng, bootstraps: usize) {
    let x = rng.random_range(0..P as i64 / 2);
    let ct = encrypt(sk, x, rng);
    let v = test_polynomial(&IDENTITY);
    let start = trivial(&v);
    let (plain, plain_time) = timed(|| rounds::repeated(pk, &start, ct.clone(), bootstraps));
    let (traces, time) = timed(|| rounds::repeated_traces(pk, &start, ct, bootstraps));
    assert!(traces.iter().all(|t| decrypt(sk, &t.output) == x));
    assert!(plain == traces[bootstraps - 1].output);
    println!("x = {x} bootstrapped {bootstraps} times");
    circuit(plain_time, time);
    let (input, output) = (
        traces[0].input.clone(),
        traces[bootstraps - 1].output.clone(),
    );
    let statement = Statement::Rounds {
        input: &input,
        output: &output,
    };
    prove_and_verify(
        pk,
        &Application::Rounds { v, bootstraps },
        traces,
        &statement,
    );
}

fn value(digits: &[i64]) -> u128 {
    digits
        .iter()
        .rev()
        .fold(0, |sum, &d| sum * BASE as u128 + d as u128)
}

pub fn transfer(pk: &PublicKey, sk: &SecretKey, rng: &mut StdRng, bootstraps: usize) {
    let digits = bootstraps / BLOCKS.len();
    let mut number = |top: std::ops::Range<i64>| -> Vec<i64> {
        (0..digits)
            .map(|i| match i + 1 < digits {
                true => rng.random_range(0..BASE as i64),
                false => rng.random_range(top.clone()),
            })
            .collect()
    };
    let (s, r, a) = (number(2..4), number(0..2), number(0..2));
    let encrypted = |x: &[i64], rng: &mut StdRng| -> Vec<Ciphertext> {
        x.iter().map(|&d| encrypt(sk, d, rng)).collect()
    };
    let (s_ct, r_ct, a_ct) = (encrypted(&s, rng), encrypted(&r, rng), encrypted(&a, rng));
    let (plain, plain_time) = timed(|| transfer::transfer(pk, &s_ct, &r_ct, &a_ct));
    let ((traces, [s_new, r_new]), time) =
        timed(|| transfer::transfer_traces(pk, &s_ct, &r_ct, &a_ct));
    assert!(plain == [s_new.clone(), r_new.clone()]);
    let decrypted =
        |cts: &[Ciphertext]| -> Vec<i64> { cts.iter().map(|c| decrypt(sk, c)).collect() };
    let (s, r, a) = (value(&s), value(&r), value(&a));
    assert_eq!(value(&decrypted(&s_new)), s - a);
    assert_eq!(value(&decrypted(&r_new)), r + a);
    println!(
        "{a} moved from {s} to {r} in {digits} digits, {} bootstraps plain, {bootstraps} traced",
        bootstraps - 2
    );
    circuit(plain_time, time);
    let y = traces[digits - 1].output.clone();
    let statement = Statement::Transfer {
        s: &s_ct,
        r: &r_ct,
        a: &a_ct,
        s_new: &s_new,
        r_new: &r_new,
        y: &y,
    };
    prove_and_verify(pk, &Application::Transfer { digits }, traces, &statement);
}
