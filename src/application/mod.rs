pub mod rounds;
pub mod transfer;

use crate::params::{Ring, K};
use crate::proof::Statement;
use crate::{trivial, PublicKey};
use transfer::BLOCKS;

pub enum Application {
    Rounds { v: Ring, bootstraps: usize },
    Transfer { digits: usize },
}

impl Application {
    pub fn bootstraps(&self) -> usize {
        match *self {
            Application::Rounds { bootstraps, .. } => bootstraps,
            Application::Transfer { digits } => BLOCKS.len() * digits,
        }
    }

    pub fn test_vectors(&self, pk: &PublicKey, statement: &Statement) -> Vec<[Ring; K + 1]> {
        match (self, *statement) {
            (Application::Rounds { v, .. }, Statement::Rounds { .. }) => vec![trivial(v)],
            (
                &Application::Transfer { digits },
                Statement::Transfer {
                    s,
                    r,
                    a,
                    s_new,
                    r_new,
                    y,
                },
            ) => {
                let lengths = [s, r, a, s_new, r_new].map(<[_]>::len);
                assert!(
                    lengths.iter().all(|&l| l == digits),
                    "a transfer of {digits} digits got statement digits {lengths:?}"
                );
                transfer::test_vectors(pk, y)
            }
            _ => panic!("the statement is not one of this application"),
        }
    }
}
