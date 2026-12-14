use super::constant_term::*;

pub(super) const TARGET: u64 = 0;

/// b̃ read from the body one-hot (eb0 + eb1)·v + 256·eb1 equals the top 9 bits of π_b.
pub(super) fn push(
    groups: &mut Groups,
    blocks: &Blocks,
    at: At,
    rep: &Repetition,
    polys: &Polys,
    mu: u64,
) {
    groups
        .eb
        .push(at, times(&polys.conj_v, mu), &rep.body, vec![]);
    let upper = vec![(blocks.eb_h, Factor::Table(unit(1, 2)))];
    groups
        .eb
        .push(at, times(&polys.degree_conj_theta, mu), &rep.body, upper);
    let top = times(&polys.conj_w_top, negated(mu));
    groups.pi.push(at, top, &rep.body, body_word(blocks));
}

#[cfg(test)]
mod tests {
    use super::super::constant_term::tests::*;
    use crate::proof::inner_sumcheck::fixtures::*;

    #[test]
    fn body_one_hots_with_two_hot_entries_none_or_a_moved_one_are_refused() {
        let mut x = placed(4, 0x5C);
        let b = (0..4).find(|&b| inside(x.traces[b].b_tilde)).unwrap();
        let (h, t) = hot(x.traces[b].b_tilde);
        let layout = x.layout;
        let half = |h| at(&layout, layout.eb, b, h);
        let cases: [(&[Change], &[usize]); 5] = [
            (&[(half(0), 0, 1)], &[BODY_SUM]),
            (&[(half(h), t + 1, 1)], &[BODY_SUM, BODY_LINK]),
            (&[(half(h), t, 0)], &[BODY_SUM, BODY_LINK]),
            (&[(half(h), t, 0), (half(h), t - 1, 1)], &[BODY_LINK]),
            (&[(half(h), t, 0), (half(1 - h), t, 1)], &[BODY_LINK]),
        ];
        for (changes, broken) in cases {
            refuses(&mut x, changes, broken);
        }
        expect(&x.layout, &x.w, &[]);
    }
}
