pub mod pack;

use crate::params::{Ring, K, P};
use crate::trace::{bootstrap_trace, Trace};
use crate::{bootstrap, linear_combination, trivial, Ciphertext, PublicKey, NTT};
use pack::pack;
use rokoko::common::config::MOD_Q;
use std::array::from_fn;
use std::slice::from_ref;

pub const HALF: u64 = (MOD_Q + P) / (2 * P);
pub const BASE: usize = P as usize / 2;

#[derive(Clone, Copy)]
pub struct Block {
    pub s: i64,
    pub r: i64,
    pub a: i64,
    pub v: i64,
    pub sigma: Option<i64>,
}

pub const BLOCKS: [Block; 4] = [
    Block {
        s: 1,
        r: 0,
        a: -1,
        v: 0,
        sigma: Some(-1),
    },
    Block {
        s: 0,
        r: 0,
        a: 1,
        v: 0,
        sigma: None,
    },
    Block {
        s: 1,
        r: 0,
        a: 0,
        v: -1,
        sigma: Some(-1),
    },
    Block {
        s: 0,
        r: 1,
        a: 0,
        v: 1,
        sigma: Some(1),
    },
];

pub const COMPARE: usize = 0;
pub const SELECT: usize = 1;
pub const SUB: usize = 2;
pub const ADD: usize = 3;
pub const OUTPUTS: [usize; 2] = [SUB, ADD];

pub fn sign_polynomial() -> Ring {
    Ring::from_coefficients(|_| HALF)
}

fn zero() -> Ciphertext {
    Ciphertext(from_fn(|_| Ring::new(NTT)))
}

fn plus(mut ct: Ciphertext, constant: u64) -> Ciphertext {
    ct.0[K] += &Ring::constant(constant);
    ct
}

fn carry(out: &Ciphertext) -> Ciphertext {
    plus(linear_combination(&[-1], from_ref(out)), HALF)
}

pub trait Bootstrapped {
    fn output(&self) -> &Ciphertext;
}

impl Bootstrapped for Trace {
    fn output(&self) -> &Ciphertext {
        &self.output
    }
}

impl Bootstrapped for Ciphertext {
    fn output(&self) -> &Ciphertext {
        self
    }
}

fn block_bootstraps<T: Bootstrapped>(
    block: &Block,
    test_vector: &[Ring; K + 1],
    x: impl Fn(usize) -> [Ciphertext; 4],
    (digits, bootstrapped): (usize, usize),
    bootstrap: &impl Fn(&[Ring; K + 1], &Ciphertext) -> T,
) -> (Vec<Ciphertext>, Vec<T>) {
    let mut sums = Vec::with_capacity(digits);
    let mut outs: Vec<T> = Vec::with_capacity(bootstrapped);
    for i in 0..digits {
        let [s, r, a, v] = x(i);
        let w = [block.s, block.r, block.a, block.v];
        let (sum, offset) = match block.sigma {
            None => (linear_combination(&w, &[s, r, a, v]), 0),
            Some(sigma) => {
                let c = outs.last().map_or_else(zero, |t| carry(t.output()));
                let w = [w.as_slice(), &[sigma]].concat();
                (linear_combination(&w, &[s, r, a, v, c]), HALF)
            }
        };
        if i < bootstrapped {
            outs.push(bootstrap(test_vector, &plus(sum.clone(), offset)));
        }
        sums.push(sum);
    }
    (sums, outs)
}

fn results<T: Bootstrapped>(block: &Block, sums: &[Ciphertext], outs: &[T]) -> Vec<Ciphertext> {
    let sigma = block.sigma.expect("only a carry block has output digits");
    let w = [1, -(BASE as i64) * sigma];
    sums.iter()
        .enumerate()
        .map(|(i, sum)| {
            let next = match i + 1 < sums.len() {
                true => carry(outs[i].output()),
                false => zero(),
            };
            linear_combination(&w, &[sum.clone(), next])
        })
        .collect()
}

pub fn test_vectors(pk: &PublicKey, y: &Ciphertext) -> Vec<[Ring; K + 1]> {
    let sign = trivial(&sign_polynomial());
    let packed = pack(pk, y);
    BLOCKS
        .iter()
        .map(|block| match block.sigma {
            Some(_) => sign.clone(),
            None => packed.clone(),
        })
        .collect()
}

fn transfer_with<T: Bootstrapped>(
    pk: &PublicKey,
    (s, r, a): (&[Ciphertext], &[Ciphertext], &[Ciphertext]),
    padded: bool,
    bootstrap: impl Fn(&[Ring; K + 1], &Ciphertext) -> T,
) -> (Vec<T>, [Vec<Ciphertext>; 2]) {
    let d = s.len();
    assert!(
        d.is_power_of_two() && r.len() == d && a.len() == d,
        "s, r and a need the same power-of-two number of digits, got {}, {} and {}",
        d,
        r.len(),
        a.len()
    );
    let [compare, select, sub, add] = [COMPARE, SELECT, SUB, ADD].map(|k| &BLOCKS[k]);
    let fresh = |i: usize, v: Ciphertext| [s[i].clone(), r[i].clone(), a[i].clone(), v];
    let tail = match padded {
        true => (d, d),
        false => (d, d - 1),
    };
    let sign = trivial(&sign_polynomial());
    let (_, mut outs) = block_bootstraps(compare, &sign, |i| fresh(i, zero()), (d, d), &bootstrap);
    let test_vectors = test_vectors(pk, outs[COMPARE * d + d - 1].output());
    assert!(test_vectors[COMPARE] == sign);
    let packed = &test_vectors[SELECT];
    outs.extend(block_bootstraps(select, packed, |i| fresh(i, zero()), (d, d), &bootstrap).1);
    let selected = |i: usize| fresh(i, outs[SELECT * d + i].output().clone());
    let (differences, subtracted) =
        block_bootstraps(sub, &test_vectors[SUB], selected, tail, &bootstrap);
    let (sums, added) = block_bootstraps(add, &test_vectors[ADD], selected, tail, &bootstrap);
    let outputs = [
        results(sub, &differences, &subtracted),
        results(add, &sums, &added),
    ];
    outs.extend(subtracted);
    outs.extend(added);
    (outs, outputs)
}

pub fn transfer(
    pk: &PublicKey,
    s: &[Ciphertext],
    r: &[Ciphertext],
    a: &[Ciphertext],
) -> [Vec<Ciphertext>; 2] {
    transfer_with(pk, (s, r, a), false, |v, ct| bootstrap(pk, v, ct)).1
}

pub fn transfer_traces(
    pk: &PublicKey,
    s: &[Ciphertext],
    r: &[Ciphertext],
    a: &[Ciphertext],
) -> (Vec<Trace>, [Vec<Ciphertext>; 2]) {
    transfer_with(pk, (s, r, a), true, |v, ct| bootstrap_trace(pk, v, ct))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::layout::tests::KEYS;
    use crate::{decrypt, encrypt};
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    const D: usize = 4;

    fn value(digits: &[Ciphertext]) -> i64 {
        digits.iter().rev().fold(0, |sum, ct| {
            let digit = decrypt(&KEYS.1, ct);
            assert!((0..BASE as i64).contains(&digit), "digit {digit}");
            sum * BASE as i64 + digit
        })
    }

    #[test]
    fn the_transfer_moves_the_amount_only_when_it_is_covered() {
        rokoko::common::init_common();
        let (pk, sk) = (&KEYS.0, &KEYS.1);
        let mut rng = StdRng::seed_from_u64(0x7F);
        let mut encrypted = |x: i64| -> Vec<Ciphertext> {
            (0..D)
                .map(|i| encrypt(sk, (x >> (2 * i)) & (BASE as i64 - 1), &mut rng))
                .collect()
        };
        for (s, r, a) in [(200, 99, 57), (200, 55, 200), (57, 99, 200), (0, 255, 0)] {
            let (s_ct, r_ct, a_ct) = (encrypted(s), encrypted(r), encrypted(a));
            let (traces, [s_new, r_new]) = transfer_traces(pk, &s_ct, &r_ct, &a_ct);
            assert_eq!(traces.len(), BLOCKS.len() * D);
            let plain = transfer(pk, &s_ct, &r_ct, &a_ct);
            assert!(
                plain == [s_new.clone(), r_new.clone()],
                "plain for s = {s}, a = {a}"
            );
            let v = if a <= s { a } else { 0 };
            let selected: Vec<Ciphertext> =
                traces[D..2 * D].iter().map(|t| t.output.clone()).collect();
            assert_eq!(value(&selected), v, "v for s = {s}, a = {a}");
            assert_eq!(value(&s_new), s - v, "s' for s = {s}, a = {a}");
            assert_eq!(value(&r_new), r + v, "r' for r = {r}, a = {a}");
        }
    }
}
