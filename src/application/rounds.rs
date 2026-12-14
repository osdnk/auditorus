use crate::params::{Ring, K};
use crate::trace::{bootstrap_trace, Trace};
use crate::{bootstrap, Ciphertext, PublicKey};

pub fn repeated(pk: &PublicKey, v: &[Ring; K + 1], ct: Ciphertext, times: usize) -> Ciphertext {
    (0..times).fold(ct, |ct, _| bootstrap(pk, v, &ct))
}

pub fn repeated_traces(
    pk: &PublicKey,
    v: &[Ring; K + 1],
    mut ct: Ciphertext,
    times: usize,
) -> Vec<Trace> {
    (0..times)
        .map(|_| {
            let trace = bootstrap_trace(pk, v, &ct);
            ct = trace.output.clone();
            trace
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::encrypt;
    use crate::proof::layout::tests::{KEYS, TEST_VECTOR};
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    #[test]
    fn plain_rounds_end_where_the_traces_end() {
        rokoko::common::init_common();
        let (pk, v) = (&KEYS.0, &*TEST_VECTOR);
        let ct = encrypt(&KEYS.1, 3, &mut StdRng::seed_from_u64(0x51));
        let traces = repeated_traces(pk, v, ct.clone(), 3);
        assert_eq!(repeated(pk, v, ct, 3), traces[2].output);
    }
}
