use super::constant_term::*;
use crate::proof::inner_sumcheck::helpers::eq_table;
use crate::proof::layout::{MASKS, PLANES};

pub(super) const TARGET: u64 = 0;

/// x_{b,j} read from the one-hot (e0 + e1)·v + 256·e1 equals the top 9 bits of π at entry j.
pub(super) fn push(
    groups: &mut Groups,
    blocks: &Blocks,
    at: At,
    rep: &Repetition,
    polys: &Polys,
    mu: u64,
) {
    let (b, entry) = rep.link.split_at(blocks.bootstrap_vars);
    let (m, t) = entry.split_at(M_VARS);
    let entries = vec![(blocks.j, Factor::Eq(entry.to_vec()))];
    groups
        .e
        .push(at, times(&polys.conj_v, mu), b, entries.clone());
    let mut upper = entries;
    upper.push((blocks.h, Factor::Table(unit(1, 2))));
    groups
        .e
        .push(at, times(&polys.degree_conj_theta, mu), b, upper);
    let positions = eq_table(t);
    let z = conjugated(|k| positions[k]);
    let lanes = vec![
        (blocks.m, Factor::Table(padded_eq(m, MASKS))),
        (blocks.p, Factor::Table((0..PLANES).map(top_bit).collect())),
    ];
    groups.pi.push(at, times(&z, negated(mu)), b, lanes);
}

#[cfg(test)]
mod tests {
    use super::super::constant_term::tests::*;
    use crate::params::*;
    use crate::proof::inner_sumcheck::fixtures::*;
    use crate::proof::layout::PLANES;

    #[test]
    fn mask_one_hots_with_two_hot_entries_none_or_a_moved_one_are_refused() {
        let mut x = placed(2, 0x5B);
        let b = 1;
        let j = (0..K_S * RING_DEGREE)
            .find(|&j| inside(x.traces[b].x[j]))
            .unwrap();
        let (h, t) = hot(x.traces[b].x[j]);
        let layout = x.layout;
        let entry = |h| mask_entry(&layout, b, j, h);
        let cases: [(&[Change], &[usize]); 5] = [
            (&[(entry(0), 0, 1)], &[SUMS]),
            (&[(entry(h), t - 1, 1)], &[LINK, SUMS]),
            (&[(entry(h), t, 0)], &[LINK, SUMS]),
            (&[(entry(h), t, 0), (entry(h), t + 1, 1)], &[LINK]),
            (&[(entry(h), t, 0), (entry(1 - h), t, 1)], &[LINK]),
        ];
        for (changes, broken) in cases {
            refuses(&mut x, changes, broken);
        }
        expect(&x.layout, &x.w, &[]);
    }

    #[test]
    fn live_plane_bits_are_bound_by_the_link_and_lower_ones_are_left_to_mask_bits() {
        let mut x = placed(2, 0x5D);
        let shift = MS_SHIFT as usize;
        let live = [
            (0, 0, shift, 0),
            (1, 2, shift + 4, 77),
            (0, K_S - 1, LOG_Q as usize - 1, LAST),
        ];
        for (b, m, p, t) in live {
            let change = flipped(&x.w, plane(&x.layout, b, m, p), t);
            refuses(&mut x, &[change], &[LINK]);
        }
        for (b, m, p, t) in [(1, 1, shift - 1, 5), (0, 3, 0, 200), (1, 0, PLANES - 1, 9)] {
            let change = flipped(&x.w, plane(&x.layout, b, m, p), t);
            refuses(&mut x, &[change], &[]);
        }
    }
}
