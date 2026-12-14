use super::weights::{ciphertext_value, element_weights, geometric, Geometric};
use crate::params::K;
use crate::proof::layout::{Layout, COMPONENTS};
use crate::{Ciphertext, NTT};
use rokoko::common::ring_arithmetic::{FieldExtension, RingElement};
use rokoko::common::sumcheck_element::SumcheckElement;
use rokoko::protocol::snark::{
    challenge_point, eq, table, witness_in, Claim, ClaimExpr, Region, Transcript,
};

struct Challenges {
    alpha: Vec<FieldExtension>,
    gamma: Vec<FieldExtension>,
    rho: FieldExtension,
    geometric: Geometric,
}

impl Challenges {
    fn draw(bootstraps: usize, transcript: &mut Transcript) -> Challenges {
        let alpha = challenge_point(transcript, K + 1);
        let gamma = challenge_point(transcript, COMPONENTS);
        let rho = challenge_point(transcript, 1)[0];
        let geometric = geometric(rho, bootstraps.ilog2() as usize);
        Challenges {
            alpha,
            gamma,
            rho,
            geometric,
        }
    }

    fn expr(&self, layout: &Layout) -> ClaimExpr {
        let Geometric { layers, scale, .. } = &self.geometric;
        let side = |region: Region, factor: &FieldExtension| {
            let (b, index) = region.vars().split_at(layers.len());
            eq(layers.clone()).on(b)
                * table(element_weights(&self.alpha, &self.gamma, factor)).on(index)
                * witness_in(region)
        };
        let mut negated = FieldExtension::zero();
        negated -= &(self.rho * *scale);
        side(layout.input, scale) + side(layout.output, &negated)
    }

    fn value(&self, input: &Ciphertext, output: &Ciphertext) -> RingElement {
        let mut last = FieldExtension::zero();
        last -= &self.geometric.last;
        let mut value = RingElement::zero(NTT);
        value += &ciphertext_value(&self.alpha, &self.gamma, input, &FieldExtension::one());
        value += &ciphertext_value(&self.alpha, &self.gamma, output, &last);
        value
    }
}

pub fn claim(
    layout: &Layout,
    input: &Ciphertext,
    output: &Ciphertext,
    transcript: &mut Transcript,
) -> Claim {
    let challenges = Challenges::draw(layout.bootstraps, transcript);
    Claim::sums_to(challenges.expr(layout), challenges.value(input, output))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::application::rounds::repeated_traces;
    use crate::params::P;
    use crate::proof::layout::{extent, place};
    use crate::trace::{bootstrap_trace, Trace};
    use crate::{encrypt, keygen, test_polynomial, trivial};
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    const IDENTITY: [i64; P as usize] = [0, 1, 2, 3, 0, -1, -2, -3];

    fn layout(bootstraps: usize) -> Layout {
        let n = extent(bootstraps).next_power_of_two();
        Layout::new(bootstraps, n >> 6, 1 << 6)
    }

    fn holds(traces: &[Trace], input: &Ciphertext, output: &Ciphertext) -> bool {
        let layout = layout(traces.len());
        let witness = place(&layout, traces);
        let challenges = Challenges::draw(layout.bootstraps, &mut Transcript::new());
        challenges.expr(&layout).sum(&witness) == challenges.value(input, output)
    }

    #[test]
    fn the_wiring_holds_exactly_on_repeated_bootstraps() {
        rokoko::common::init_common();
        let mut rng = StdRng::seed_from_u64(0x31);
        let (pk, sk) = keygen(&mut rng);
        let ct = encrypt(&sk, 2, &mut rng);
        let v = trivial(&test_polynomial(&IDENTITY));
        let traces = repeated_traces(&pk, &v, ct.clone(), 4);
        let (input, output) = (&traces[0].input, &traces[3].output);
        assert!(holds(&traces, input, output));
        assert!(!holds(&traces, input, &traces[2].output));
        let other = encrypt(&sk, 2, &mut rng);
        assert!(!holds(&traces, &other, output));
        let mut broken = traces.clone();
        broken[2] = bootstrap_trace(&pk, &v, &other);
        assert!(!holds(&broken, input, output));
    }
}
