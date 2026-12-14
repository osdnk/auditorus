use super::weights::{ciphertext_value, element_weights, geometric};
use crate::application::transfer::{BASE, BLOCKS, COMPARE, HALF, OUTPUTS, SELECT};
use crate::params::K;
use crate::proof::layout::{Layout, COMPONENTS};
use crate::{lift, Ciphertext, NTT};
use rokoko::common::ring_arithmetic::{FieldExtension, RingElement};
use rokoko::common::sumcheck_element::SumcheckElement;
use rokoko::protocol::snark::{
    challenge_point, embed_fe, eq, table, witness_in, Claim, ClaimExpr, Region, Transcript, Weight,
};
use std::iter::successors;

fn field(x: i64) -> FieldExtension {
    FieldExtension::from_base(lift(x))
}

fn fresh_weights(k: usize) -> [i64; 3] {
    [BLOCKS[k].s, BLOCKS[k].r, BLOCKS[k].a]
}

struct Challenges {
    alpha: Vec<FieldExtension>,
    gamma: Vec<FieldExtension>,
    rho: FieldExtension,
    lambda: Vec<FieldExtension>,
    mu: Vec<FieldExtension>,
    nu: FieldExtension,
}

impl Challenges {
    fn draw(transcript: &mut Transcript) -> Challenges {
        let alpha = challenge_point(transcript, K + 1);
        let gamma = challenge_point(transcript, COMPONENTS);
        let rho = challenge_point(transcript, 1)[0];
        let lambda = challenge_point(transcript, BLOCKS.len());
        let mut mu = vec![FieldExtension::zero(); BLOCKS.len()];
        for (k, m) in OUTPUTS
            .into_iter()
            .zip(challenge_point(transcript, OUTPUTS.len()))
        {
            mu[k] = m;
        }
        let nu = challenge_point(transcript, 1)[0];
        Challenges {
            alpha,
            gamma,
            rho,
            lambda,
            mu,
            nu,
        }
    }

    fn sigma(k: usize) -> FieldExtension {
        field(BLOCKS[k].sigma.unwrap_or(0))
    }

    fn expr(&self, layout: &Layout, d: usize) -> ClaimExpr {
        let geometric = geometric(self.rho, d.ilog2() as usize);
        let powers: Vec<FieldExtension> =
            successors(Some(FieldExtension::one()), |p| Some(*p * self.rho))
                .take(d + 1)
                .collect();
        let four = field(BASE as i64);
        let mut select = FieldExtension::zero();
        (0..BLOCKS.len()).for_each(|k| select += &(field(BLOCKS[k].v) * self.lambda[k]));
        let mut inputs = Vec::with_capacity(BLOCKS.len());
        let mut outputs = Vec::with_capacity(BLOCKS.len());
        let mut corners = Vec::with_capacity(BLOCKS.len());
        for k in 0..BLOCKS.len() {
            let (lambda, mu, sigma) = (self.lambda[k], self.mu[k], Self::sigma(k));
            let mut input = lambda;
            input -= &mu;
            inputs.push(input);
            let mut output = FieldExtension::zero();
            output += &(sigma * lambda * self.rho);
            output -= &(four * sigma * mu);
            if k == SELECT {
                output -= &select;
            }
            outputs.push(output);
            let mut corner = FieldExtension::zero();
            corner -= &(sigma * lambda * powers[d]);
            corner += &(four * sigma * mu * powers[d - 1]);
            if k == COMPARE {
                corner -= &self.nu;
            }
            corners.push(corner);
        }
        let side = |region: Region, top: Vec<FieldExtension>, low: Weight, factor| {
            let (b, index) = region.vars().split_at(layout.bootstraps.ilog2() as usize);
            let (top_vars, low_vars) = b.split_at(BLOCKS.len().ilog2() as usize);
            table(top).on(top_vars)
                * low.on(low_vars)
                * table(element_weights(&self.alpha, &self.gamma, factor)).on(index)
                * witness_in(region)
        };
        let ones = vec![FieldExtension::one(); d.ilog2() as usize];
        let geo = || eq(geometric.layers.clone());
        side(layout.input, inputs, geo(), &geometric.scale)
            + side(layout.output, outputs, geo(), &geometric.scale)
            + side(layout.output, corners, eq(ones), &FieldExtension::one())
    }

    fn value(
        &self,
        fresh: [&[Ciphertext]; 3],
        targets: [&[Ciphertext]; 2],
        y: &Ciphertext,
    ) -> RingElement {
        let d = fresh[0].len();
        let four = field(BASE as i64);
        let mut sums = [FieldExtension::zero(); 3];
        for (k, lambda) in self.lambda.iter().enumerate() {
            for (sum, w) in sums.iter_mut().zip(fresh_weights(k)) {
                *sum += &(*lambda * field(w));
            }
        }
        let mut value = RingElement::zero(NTT);
        let mut units = FieldExtension::zero();
        let mut power = FieldExtension::one();
        for i in 0..d {
            for (x, sum) in fresh.iter().zip(&sums) {
                value += &ciphertext_value(&self.alpha, &self.gamma, &x[i], &(*sum * power));
            }
            for (&k, target) in OUTPUTS.iter().zip(targets) {
                let mut minus = FieldExtension::zero();
                minus -= &(self.mu[k] * power);
                value += &ciphertext_value(&self.alpha, &self.gamma, &target[i], &minus);
                let sigma = Self::sigma(k);
                let mut offset = FieldExtension::one();
                if i + 1 < d {
                    offset += &(four * sigma);
                }
                units -= &(self.mu[k] * power * offset);
            }
            for (k, lambda) in self.lambda.iter().enumerate() {
                if BLOCKS[k].sigma.is_some() {
                    let mut offset = FieldExtension::one();
                    if i > 0 {
                        offset += &Self::sigma(k);
                    }
                    units += &(*lambda * power * offset);
                }
            }
            power *= &self.rho;
        }
        let mut minus_nu = FieldExtension::zero();
        minus_nu -= &self.nu;
        value += &ciphertext_value(&self.alpha, &self.gamma, y, &minus_nu);
        let mut body = FieldExtension::zero();
        body *= (&self.alpha[K], &self.gamma[0]);
        body *= &units;
        value += &(&embed_fe(&body) * &RingElement::constant(HALF, NTT));
        value
    }
}

fn wiring(
    layout: &Layout,
    fresh: [&[Ciphertext]; 3],
    targets: [&[Ciphertext]; 2],
    y: &Ciphertext,
    transcript: &mut Transcript,
) -> (ClaimExpr, RingElement) {
    let d = layout.bootstraps / BLOCKS.len();
    assert!(
        d * BLOCKS.len() == layout.bootstraps && fresh.iter().chain(&targets).all(|x| x.len() == d),
        "a transfer over {} bootstraps needs {d} digits in each of s, r, a, s' and r'",
        layout.bootstraps
    );
    let challenges = Challenges::draw(transcript);
    (
        challenges.expr(layout, d),
        challenges.value(fresh, targets, y),
    )
}

pub fn claim(
    layout: &Layout,
    fresh: [&[Ciphertext]; 3],
    targets: [&[Ciphertext]; 2],
    y: &Ciphertext,
    transcript: &mut Transcript,
) -> Claim {
    let (expr, value) = wiring(layout, fresh, targets, y, transcript);
    Claim::sums_to(expr, value)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::application::transfer::{sign_polynomial, transfer_traces, SUB};
    use crate::encrypt;
    use crate::proof::inner_sumcheck::fixtures::Witness;
    use crate::proof::layout::place;
    use crate::proof::layout::tests::{test_layout, KEYS};
    use crate::trace::bootstrap_trace;
    use crate::trivial;
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    fn holds(
        (layout, witness): (&Layout, &Witness),
        fresh: [&[Ciphertext]; 3],
        targets: [&[Ciphertext]; 2],
        y: &Ciphertext,
    ) -> bool {
        let (expr, value) = wiring(layout, fresh, targets, y, &mut Transcript::new());
        expr.sum(witness) == value
    }

    #[test]
    fn the_wiring_holds_exactly_on_honest_transfers_and_binds_every_part() {
        rokoko::common::init_common();
        let (pk, sk) = (&KEYS.0, &KEYS.1);
        let mut rng = StdRng::seed_from_u64(0x7C);
        for (d, (s, r, a)) in [(1, (3, 0, 2)), (2, (9, 4, 6)), (4, (200, 55, 57))] {
            let mut digits = |x: i64| -> Vec<Ciphertext> {
                (0..d)
                    .map(|i| encrypt(sk, (x >> (2 * i)) & 3, &mut rng))
                    .collect()
            };
            let (s, r, a) = (digits(s), digits(r), digits(a));
            let other = digits(1).remove(0);
            let (traces, [s_new, r_new]) = transfer_traces(pk, &s, &r, &a);
            let y = traces[COMPARE * d + d - 1].output.clone();
            let layout = test_layout(traces.len());
            let witness = place(&layout, &traces);
            let w = (&layout, &witness);
            assert!(holds(w, [&s, &r, &a], [&s_new, &r_new], &y), "d = {d}");
            let mut changed = s.clone();
            changed[d - 1] = other.clone();
            assert!(
                !holds(w, [&changed, &r, &a], [&s_new, &r_new], &y),
                "s, d = {d}"
            );
            let mut changed = r_new.clone();
            changed[0] = other.clone();
            assert!(
                !holds(w, [&s, &r, &a], [&s_new, &changed], &y),
                "r', d = {d}"
            );
            assert!(
                !holds(w, [&s, &r, &a], [&r_new, &s_new], &y),
                "swapped, d = {d}"
            );
            let wrong = &traces[SELECT * d].output;
            assert!(
                !holds(w, [&s, &r, &a], [&s_new, &r_new], wrong),
                "y, d = {d}"
            );
            let mut broken = traces.clone();
            broken[SUB * d] = bootstrap_trace(pk, &trivial(&sign_polynomial()), &other);
            let witness = place(&layout, &broken);
            let w = (&layout, &witness);
            assert!(
                !holds(w, [&s, &r, &a], [&s_new, &r_new], &y),
                "carry, d = {d}"
            );
        }
    }
}
