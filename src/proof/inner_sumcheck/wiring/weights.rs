use crate::params::K;
use crate::proof::layout::{BASE_LOG, COMPONENTS, CT_DIGITS, CT_ELEMENTS, CT_SLOTS};
use crate::{Ciphertext, NTT};
use rokoko::common::ring_arithmetic::{FieldExtension, RingElement};
use rokoko::common::sumcheck_element::SumcheckElement;
use rokoko::protocol::snark::embed_fe;

pub struct Geometric {
    pub layers: Vec<FieldExtension>,
    pub scale: FieldExtension,
    pub last: FieldExtension,
}

pub fn geometric(rho: FieldExtension, vars: usize) -> Geometric {
    let mut squares = vec![rho];
    for t in 0..vars {
        squares.push(squares[t] * squares[t]);
    }
    let last = squares.pop().unwrap();
    let mut scale = FieldExtension::one();
    let layers = squares
        .iter()
        .rev()
        .map(|&w| {
            let one_plus = FieldExtension::one() + w;
            scale *= &one_plus;
            w * one_plus.inverse()
        })
        .collect();
    Geometric {
        layers,
        scale,
        last,
    }
}

pub fn element_weights(
    alpha: &[FieldExtension],
    gamma: &[FieldExtension],
    factor: &FieldExtension,
) -> Vec<FieldExtension> {
    let mut weights = Vec::with_capacity(CT_ELEMENTS * CT_SLOTS * COMPONENTS);
    for o in 0..CT_ELEMENTS {
        for d in 0..CT_SLOTS {
            for gamma in gamma {
                let mut w = FieldExtension::zero();
                if o <= K && d < CT_DIGITS {
                    w *= (&alpha[o], gamma);
                    w *= factor;
                    w *= &FieldExtension::from_base(1 << (BASE_LOG as usize * d));
                }
                weights.push(w);
            }
        }
    }
    weights
}

pub fn ciphertext_value(
    alpha: &[FieldExtension],
    gamma: &[FieldExtension],
    ct: &Ciphertext,
    coefficient: &FieldExtension,
) -> RingElement {
    let mut value = RingElement::zero(NTT);
    for (o, alpha) in alpha.iter().enumerate() {
        for (c, gamma) in gamma.iter().enumerate() {
            let mut w = FieldExtension::zero();
            w *= (alpha, gamma);
            w *= coefficient;
            value += &(&embed_fe(&w) * &ct.0[o].0[c]);
        }
    }
    value
}
