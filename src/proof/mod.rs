pub mod inner_sumcheck;
pub mod instantiation;
pub mod layout;
pub mod outer_sumcheck;
pub mod parties;

use crate::Ciphertext;

#[derive(Clone, Copy)]
pub enum Statement<'a> {
    Rounds {
        input: &'a Ciphertext,
        output: &'a Ciphertext,
    },
    Transfer {
        s: &'a [Ciphertext],
        r: &'a [Ciphertext],
        a: &'a [Ciphertext],
        s_new: &'a [Ciphertext],
        r_new: &'a [Ciphertext],
        y: &'a Ciphertext,
    },
}

impl Statement<'_> {
    pub fn ciphertexts(&self) -> Vec<&Ciphertext> {
        match *self {
            Statement::Rounds { input, output } => vec![input, output],
            Statement::Transfer {
                s,
                r,
                a,
                s_new,
                r_new,
                y,
            } => [s, r, a, s_new, r_new]
                .into_iter()
                .flatten()
                .chain([y])
                .collect(),
        }
    }
}
