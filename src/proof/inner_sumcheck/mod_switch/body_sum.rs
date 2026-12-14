use super::constant_term::*;

pub(super) const TARGET: u64 = 1;

/// The body one-hot eb0 + eb1 has coefficient sum 1.
pub(super) fn push(
    groups: &mut Groups,
    _: &Blocks,
    at: At,
    rep: &Repetition,
    polys: &Polys,
    mu: u64,
) {
    groups
        .eb
        .push(at, times(&polys.conj_theta, mu), &rep.body, vec![]);
}
