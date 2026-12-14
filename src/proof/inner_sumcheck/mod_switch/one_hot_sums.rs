use super::constant_term::*;

pub(super) const TARGET: u64 = 1;

/// Every mask one-hot e0 + e1 has coefficient sum 1.
pub(super) fn push(
    groups: &mut Groups,
    blocks: &Blocks,
    at: At,
    rep: &Repetition,
    polys: &Polys,
    mu: u64,
) {
    let (b, entry) = rep.sums.split_at(blocks.bootstrap_vars);
    let entries = vec![(blocks.j, Factor::Eq(entry.to_vec()))];
    groups.e.push(at, times(&polys.conj_theta, mu), b, entries);
}
