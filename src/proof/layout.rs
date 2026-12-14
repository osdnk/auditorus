use crate::lift;
use crate::params::*;
use crate::trace::Trace;
use rokoko::common::arithmetic::centered_i64_from_u64_mod_q_scalar;
use rokoko::common::matrix::VerticallyAlignedMatrix;
use rokoko::common::ring_arithmetic::{Representation, RingElement};
use rokoko::protocol::project_coarse::Signed16RingElement;
use rokoko::protocol::snark::Region;
use std::array::from_fn;
use std::mem::MaybeUninit;

pub const SLOTS: usize = 64;
pub const ROWS: usize = (K + 1) * BS.len();
pub const U_DIGITS: usize = 4;
pub const RHO_DIGITS: usize = 3;
pub const ROW_SLOTS: usize = U_DIGITS + RHO_DIGITS;
pub const STEPS: [(usize, usize); 3] = [(0, 512), (512, 256), (768, 128)];
pub const ELEMENTS: usize = 8;
pub const CT_ELEMENTS: usize = 16;
pub const CT_DIGITS: usize = 7;
pub const CT_SLOTS: usize = 8;
pub const KS_SLOTS: usize = 8;
pub const KR_DIGITS: usize = 4;
pub const MASKS: usize = 8;
pub const PLANES: usize = 64;
pub const GROUPS: usize = 16;
pub const BASE_LOG: u32 = 8;
pub const COMPONENTS: usize = E;

const _: () = assert!(
    BS.len() == 1
        && ROW_SLOTS * ROWS < SLOTS
        && STEPS[2].0 + STEPS[2].1 >= N
        && K_S < ELEMENTS
        && K < CT_ELEMENTS
        && K_S < MASKS
        && KS.len() <= KS_SLOTS
        && LOG_Q as usize <= PLANES
        && CT_DIGITS < CT_SLOTS
        && K.is_power_of_two()
        && K_S.is_power_of_two()
);

const REGIONS: usize = 12;

pub const SIZES: [usize; REGIONS] = [
    COMPONENTS * SLOTS * STEPS[0].1,
    COMPONENTS * SLOTS * STEPS[1].1,
    COMPONENTS * SLOTS * STEPS[2].1,
    COMPONENTS * K_S * RING_DEGREE * 2,
    COMPONENTS * MASKS * PLANES,
    COMPONENTS * CT_ELEMENTS * CT_SLOTS,
    COMPONENTS * CT_ELEMENTS * CT_SLOTS,
    COMPONENTS * ELEMENTS * CT_SLOTS,
    COMPONENTS * K * KS_SLOTS,
    COMPONENTS * K * KR_DIGITS,
    COMPONENTS * GROUPS,
    COMPONENTS * 2,
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub bootstraps: usize,
    pub height: usize,
    pub width: usize,
    pub u: [Region; 3],
    pub e: Region,
    pub pi: Region,
    pub input: Region,
    pub output: Region,
    pub switched: Region,
    pub kd: Region,
    pub kr: Region,
    pub s: Region,
    pub eb: Region,
    pub extent: usize,
}

fn starts(bootstraps: usize) -> ([usize; REGIONS], usize) {
    let mut cursor = 0usize;
    let starts = SIZES.map(|size| {
        let len = bootstraps * size;
        let start = cursor.next_multiple_of(len);
        cursor = start + len;
        start
    });
    (starts, cursor)
}

pub fn extent(bootstraps: usize) -> usize {
    starts(bootstraps).1
}

impl Layout {
    pub fn new(bootstraps: usize, height: usize, width: usize) -> Layout {
        assert!(
            bootstraps.is_power_of_two(),
            "{bootstraps} bootstraps are not a power of two"
        );
        let (n, (starts, extent)) = (height * width, starts(bootstraps));
        assert!(
            extent <= n,
            "{bootstraps} bootstraps need {extent} elements, the witness has {n}"
        );
        let [u1, u2, u3, e, pi, input, output, switched, kd, kr, s, eb] =
            from_fn(|r| Region::new(starts[r], bootstraps * SIZES[r], n));
        Layout {
            bootstraps,
            height,
            width,
            u: [u1, u2, u3],
            e,
            pi,
            input,
            output,
            switched,
            kd,
            kr,
            s,
            eb,
            extent,
        }
    }

    pub fn regions(&self) -> [Region; REGIONS] {
        let [u1, u2, u3] = self.u;
        [
            u1,
            u2,
            u3,
            self.e,
            self.pi,
            self.input,
            self.output,
            self.switched,
            self.kd,
            self.kr,
            self.s,
            self.eb,
        ]
    }

    pub fn live_cols(&self) -> usize {
        self.extent.div_ceil(self.height)
    }
}

pub const HALF: i64 = 1 << (BASE_LOG - 1);
pub const MASK: i64 = (1 << BASE_LOG) - 1;

pub const fn offset(radix: usize) -> i64 {
    let mut offset = 0;
    let mut k = 0;
    while k < radix {
        offset += HALF << (BASE_LOG as usize * k);
        k += 1;
    }
    offset
}

pub fn digit(x: i64, radix: usize, k: usize) -> i64 {
    let y = (x + offset(radix)) >> (BASE_LOG as usize * k);
    if k + 1 < radix {
        (y & MASK) - HALF
    } else {
        y - HALF
    }
}

pub fn split<const R: usize>(x: i64) -> [i64; R] {
    from_fn(|k| digit(x, R, k))
}

fn digits<const R: usize>(
    out: &mut [Signed16RingElement],
    at: usize,
    stride: usize,
    value: impl Fn(usize) -> i64,
) {
    for t in 0..RING_DEGREE {
        let (c, p) = Ring::position(t);
        for (k, d) in split::<R>(value(t)).into_iter().enumerate() {
            out[COMPONENTS * (at + k * stride) + c].0[p] = d as i16;
        }
    }
}

fn one_hot(out: &mut [Signed16RingElement], x: u16) {
    let x = x as usize;
    let (c, p) = Ring::position(x & (RING_DEGREE - 1));
    out[COMPONENTS * (x / RING_DEGREE) + c].0[p] = 1;
}

fn fill(t: &Trace, out: &mut [&mut [Signed16RingElement]]) {
    let [u1, u2, u3, e, pi, input, output, switched, kd, kr, _, eb] = out else {
        unreachable!()
    };
    for (u, (offset, steps)) in [u1, u2, u3].into_iter().zip(STEPS) {
        for (i, step) in (offset..N.min(offset + steps)).zip(0..) {
            for c in 0..ROWS {
                let s = ROW_SLOTS * c;
                digits::<U_DIGITS>(u, s * steps + step, steps, |q| t.u[i][c][q].into());
                digits::<RHO_DIGITS>(u, (s + U_DIGITS) * steps + step, steps, |q| {
                    t.rho[i][c][q].into()
                });
            }
        }
    }
    for (j, &x) in t.x.iter().enumerate() {
        one_hot(&mut e[COMPONENTS * 2 * j..], x);
    }
    one_hot(eb, t.b_tilde);
    for (m, words) in t.pi.iter().enumerate() {
        for p in 0..LOG_Q as usize {
            digits::<1>(pi, m * PLANES + p, 1, |q| (words[q] >> p & 1) as i64);
        }
    }
    let body = |q: usize| match q < LOG_Q as usize {
        true => (t.pi_b >> q & 1) as i64,
        false => 0,
    };
    digits::<1>(pi, K_S * PLANES, 1, body);
    let cts = [
        (&t.input.0[..], input),
        (&t.output.0[..], output),
        (&t.switched.0[..], switched),
    ];
    for (ct, out) in cts {
        for (o, x) in ct.iter().enumerate() {
            let coefficients = x.coefficients();
            digits::<CT_DIGITS>(out, o * CT_SLOTS, 1, |q| {
                centered_i64_from_u64_mod_q_scalar(coefficients[q])
            });
        }
    }
    for j in 0..K {
        for l in 0..KS.len() {
            digits::<1>(kd, j * KS_SLOTS + l, 1, |q| t.d[j][l][q].into());
        }
        digits::<KR_DIGITS>(kr, j * KR_DIGITS, 1, |q| t.rho_ks[j][q].into());
    }
}

fn transform(narrow: &[Signed16RingElement], data: &mut [MaybeUninit<RingElement>]) {
    assert_eq!(narrow.len(), data.len(), "one narrow element per element");
    for (small, x) in narrow.iter().zip(data.iter_mut()) {
        let x = x.write(RingElement::zero(Representation::IncompleteNTT));
        if small.0.iter().any(|&c| c != 0) {
            x.v.iter_mut()
                .zip(&small.0)
                .for_each(|(v, &c)| *v = lift(c.into()));
            x.representation = Representation::StridedCoefficients;
            x.from_strided_coefficients_to_incomplete_ntt_representation();
        }
    }
}

fn carve<'a, T>(mut rest: &'a mut [T], layout: &Layout) -> Vec<Vec<&'a mut [T]>> {
    let len = rest.len();
    let mut parts: Vec<Vec<&mut [T]>> = (0..layout.bootstraps)
        .map(|_| Vec::with_capacity(REGIONS))
        .collect();
    let mut at = 0;
    for r in layout.regions() {
        assert_eq!(r.start(), at, "the regions leave a gap before {r:?}");
        let (region, tail) = std::mem::take(&mut rest).split_at_mut(r.len());
        let chunks = region.chunks_exact_mut(r.len() >> layout.bootstraps.ilog2());
        parts.iter_mut().zip(chunks).for_each(|(p, c)| p.push(c));
        (rest, at) = (tail, r.start() + r.len());
    }
    let carved: usize = parts.iter().flatten().map(|c| c.len()).sum();
    assert!(
        carved == len && parts.iter().all(|p| p.len() == REGIONS),
        "the regions carve {carved} of the {len} elements into whole bootstraps"
    );
    parts
}

fn bootstrap_regions<T>(mut rest: &mut [T]) -> Vec<&mut [T]> {
    SIZES
        .iter()
        .map(|&size| {
            let (region, tail) = std::mem::take(&mut rest).split_at_mut(size);
            rest = tail;
            region
        })
        .collect()
}

fn zeroed(n: usize) -> Vec<Signed16RingElement> {
    if n == 0 {
        return Vec::new();
    }
    let layout =
        std::alloc::Layout::array::<Signed16RingElement>(n).expect("the narrow witness fits");
    unsafe {
        let ptr = std::alloc::alloc_zeroed(layout).cast::<Signed16RingElement>();
        if ptr.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        Vec::from_raw_parts(ptr, n, n)
    }
}

pub fn place(layout: &Layout, traces: &[Trace]) -> VerticallyAlignedMatrix<RingElement> {
    assert_eq!(
        traces.len(),
        layout.bootstraps,
        "the layout holds {} bootstraps",
        layout.bootstraps
    );
    let (height, width) = (layout.height, layout.width);
    let n = height * width;
    let mut data: Vec<RingElement> = Vec::with_capacity(n);
    let (live, tail) = data.spare_capacity_mut()[..n].split_at_mut(layout.extent);
    tail.iter_mut().for_each(|x| {
        x.write(RingElement::zero(Representation::IncompleteNTT));
    });
    let mut narrow = zeroed(SIZES.iter().sum());
    for (t, data) in traces.iter().zip(carve(live, layout)) {
        narrow.iter_mut().for_each(|x| x.0.fill(0));
        let mut regions = bootstrap_regions(&mut narrow);
        fill(t, &mut regions);
        regions.iter().zip(data).for_each(|(n, d)| transform(n, d));
    }
    unsafe { data.set_len(n) };
    VerticallyAlignedMatrix {
        data,
        width,
        height,
        used_cols: layout.live_cols(),
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::extension::Dot;
    use crate::extension::Extension;
    use crate::proof::instantiation;
    use crate::proof::parties::witness_len;
    use crate::trace::bootstrap_trace;
    use crate::{encrypt, glwe_zero, keygen, test_polynomial, trivial, PublicKey, SecretKey};
    use rand::rngs::StdRng;
    use rand::SeedableRng;
    use rokoko::common::config::DEGREE;
    use std::slice::from_ref;
    use std::sync::LazyLock;

    const NTT: Representation = Representation::IncompleteNTT;
    pub(crate) const IDENTITY: [i64; P as usize] = [0, 1, 2, 3, 0, -1, -2, -3];
    pub(crate) const SIGN: [i64; P as usize] = [0, 1, 1, 1, 0, -1, -1, -1];

    pub(crate) static KEYS: LazyLock<(PublicKey, SecretKey)> =
        LazyLock::new(|| keygen(&mut StdRng::seed_from_u64(0x1A7)));

    pub(crate) static TEST_VECTOR: LazyLock<[Ring; K + 1]> =
        LazyLock::new(|| trivial(&test_polynomial(&IDENTITY)));

    fn shape(bootstraps: usize) -> (usize, usize) {
        let config = instantiation::config(witness_len(bootstraps));
        (config.witness_height, config.witness_width)
    }

    pub(crate) fn encrypted_test_vector(g: &[i64; P as usize], seed: u64) -> [Ring; K + 1] {
        rokoko::common::init_common();
        let mut rng = StdRng::seed_from_u64(seed);
        let mut v: [Ring; K + 1] = glwe_zero(&mut rng, &KEYS.1.z, &mut Dot::new(K), SIGMA_BK)
            .try_into()
            .unwrap();
        v[K] += &test_polynomial(g);
        v
    }

    pub(crate) fn traces_in_blocks(
        test_vectors: &[[Ring; K + 1]],
        messages: &[i64],
        seed: u64,
    ) -> Vec<Trace> {
        rokoko::common::init_common();
        let mut rng = StdRng::seed_from_u64(seed);
        let per_block = messages.len() / test_vectors.len();
        messages
            .iter()
            .enumerate()
            .map(|(b, &x)| {
                let ct = encrypt(&KEYS.1, x, &mut rng);
                bootstrap_trace(&KEYS.0, &test_vectors[b / per_block], &ct)
            })
            .collect()
    }

    pub(crate) fn instance_in_blocks(
        test_vectors: &[[Ring; K + 1]],
        bootstraps: usize,
        seed: u64,
    ) -> (Layout, Vec<Trace>) {
        let messages: Vec<i64> = (0..bootstraps as i64)
            .map(|b| ((3 * b + 1) & 7) - 4)
            .collect();
        let traces = traces_in_blocks(test_vectors, &messages, seed);
        (test_layout(bootstraps), traces)
    }

    pub(crate) fn test_layout(bootstraps: usize) -> Layout {
        let height = (extent(bootstraps).next_power_of_two() >> 6).max(1 << 12);
        Layout::new(bootstraps, height, 1 << 6)
    }

    pub(crate) fn instance(bootstraps: usize, seed: u64) -> (Layout, Vec<Trace>) {
        instance_in_blocks(from_ref(&*TEST_VECTOR), bootstraps, seed)
    }

    pub(crate) fn one_hot_elements(x: u16) -> [Ring; 2] {
        let x = x as usize;
        from_fn(|h| {
            Ring::from_coefficients(|t| (t == x & (RING_DEGREE - 1) && x / RING_DEGREE == h) as u64)
        })
    }

    struct Check<'a> {
        w: &'a VerticallyAlignedMatrix<RingElement>,
        seen: Vec<bool>,
    }

    impl Check<'_> {
        fn digits(&mut self, at: usize, stride: usize, radix: usize, want: impl Fn(usize) -> i64) {
            let parts: Vec<Vec<i64>> = (0..radix)
                .map(|k| {
                    let x = at + k * stride;
                    (0..COMPONENTS).for_each(|c| self.seen[COMPONENTS * x + c] = true);
                    let element: Ring =
                        Extension(from_fn(|c| self.w.data[COMPONENTS * x + c].clone()));
                    let coefficients = element.coefficients().into_iter();
                    coefficients
                        .map(centered_i64_from_u64_mod_q_scalar)
                        .collect()
                })
                .collect();
            for t in 0..RING_DEGREE {
                let d: Vec<i64> = parts.iter().map(|p| p[t]).collect();
                assert!(
                    d[..radix - 1].iter().all(|x| (-HALF..HALF).contains(x)),
                    "{d:?}"
                );
                let recomposed = d.iter().rev().fold(0, |acc, &x| (acc << BASE_LOG) + x);
                assert_eq!(recomposed, want(t));
            }
        }

        fn element(&mut self, at: usize, want: &Ring) {
            for (c, want) in want.0.iter().enumerate() {
                self.seen[COMPONENTS * at + c] = true;
                assert_eq!(&self.w.data[COMPONENTS * at + c], want);
            }
        }
    }

    fn reproduces(layout: &Layout, traces: &[Trace], w: &VerticallyAlignedMatrix<RingElement>) {
        let mut check = Check {
            w,
            seen: vec![false; layout.height * layout.width],
        };
        let base = |r: Region, b: usize| {
            (r.start() + b * (r.len() >> layout.bootstraps.ilog2())) / COMPONENTS
        };
        for (b, t) in traces.iter().enumerate() {
            for (r, (offset, steps)) in layout.u.into_iter().zip(STEPS) {
                for i in offset..N.min(offset + steps) {
                    for c in 0..ROWS {
                        let at = base(r, b) + ROW_SLOTS * c * steps + i - offset;
                        check.digits(at, steps, U_DIGITS, |x| t.u[i][c][x].into());
                        let at = at + U_DIGITS * steps;
                        check.digits(at, steps, RHO_DIGITS, |x| t.rho[i][c][x].into());
                    }
                }
            }
            for (j, &x) in t.x.iter().enumerate() {
                for (h, e) in one_hot_elements(x).iter().enumerate() {
                    check.element(base(layout.e, b) + 2 * j + h, e);
                }
            }
            for (h, e) in one_hot_elements(t.b_tilde).iter().enumerate() {
                check.element(base(layout.eb, b) + h, e);
            }
            for (m, words) in t.pi.iter().enumerate() {
                for p in 0..LOG_Q as usize {
                    let plane = Ring::from_coefficients(|q| words[q] >> p & 1);
                    check.element(base(layout.pi, b) + m * PLANES + p, &plane);
                }
            }
            let body = Ring::from_coefficients(|q| match q < LOG_Q as usize {
                true => t.pi_b >> q & 1,
                false => 0,
            });
            check.element(base(layout.pi, b) + K_S * PLANES, &body);
            let cts = [
                (&t.input.0[..], layout.input),
                (&t.output.0[..], layout.output),
                (&t.switched.0[..], layout.switched),
            ];
            for (ct, r) in cts {
                for (o, x) in ct.iter().enumerate() {
                    let c = x.coefficients();
                    let want = |t: usize| centered_i64_from_u64_mod_q_scalar(c[t]);
                    check.digits(base(r, b) + o * CT_SLOTS, 1, CT_DIGITS, want);
                }
            }
            for j in 0..K {
                for l in 0..KS.len() {
                    check.digits(base(layout.kd, b) + j * KS_SLOTS + l, 1, 1, |x| {
                        t.d[j][l][x].into()
                    });
                }
                check.digits(base(layout.kr, b) + j * KR_DIGITS, 1, KR_DIGITS, |x| {
                    t.rho_ks[j][x].into()
                });
            }
        }
        let zero = RingElement::zero(NTT);
        for (x, seen) in check.seen.iter().enumerate() {
            if !seen {
                assert_eq!(w.data[x], zero, "element {x}");
            }
        }
    }

    #[test]
    fn place_reproduces_the_trace() {
        for (bootstraps, seed) in [(2, 0x2A), (4, 0x4A)] {
            let (layout, traces) = instance(bootstraps, seed);
            let w = place(&layout, &traces);
            assert_eq!(w.used_cols, layout.live_cols());
            reproduces(&layout, &traces, &w);
        }
    }

    #[test]
    fn the_narrow_allocation_is_zero_and_sized() {
        assert!(zeroed(0).is_empty());
        let narrow = zeroed(5);
        assert_eq!(narrow.len(), 5);
        assert!(narrow.iter().all(|x| x.0 == [0; DEGREE]));
    }

    #[test]
    fn regions_are_disjoint_aligned_and_inside_the_extent() {
        let per_bootstrap: usize = SIZES.iter().sum();
        assert_eq!(per_bootstrap, COMPONENTS * 60338);
        for (bootstraps, height_log, width_log) in [(32, 14, 8), (64, 15, 8), (128, 17, 7)] {
            let (height, width) = shape(bootstraps);
            assert_eq!((height, width), (1 << height_log, 1 << width_log));
            let layout = Layout::new(bootstraps, height, width);
            let regions = layout.regions();
            assert_eq!(layout.extent, bootstraps * per_bootstrap);
            for (r, size) in regions.iter().zip(SIZES) {
                assert_eq!(r.len(), bootstraps * size);
                assert_eq!(r.start() & (r.len() - 1), 0);
            }
            assert_eq!(regions[0].start(), 0);
            assert!(regions.windows(2).all(|p| p[0].range().end == p[1].start()));
            assert_eq!(regions[REGIONS - 1].range().end, layout.extent);
            assert!(layout.extent <= height * width && height * width < 2 * layout.extent);
        }
        assert_eq!(extent(32), 3_861_632);
        assert_eq!(extent(128), 15_446_528);
    }

    #[test]
    #[should_panic(expected = "4 bootstraps need 482704 elements, the witness has 131072")]
    fn a_witness_too_small_is_refused() {
        Layout::new(4, 1 << 13, 1 << 4);
    }

    #[test]
    fn an_inconsistent_layout_is_refused_before_its_witness_is_exposed() {
        let (layout, traces) = instance(4, 0x4C);
        let past = Layout {
            extent: layout.extent + 1,
            ..layout
        };
        let odd = Layout {
            bootstraps: 3,
            ..layout
        };
        let short = Layout {
            eb: Region::new(layout.eb.start(), 4, layout.height * layout.width),
            ..layout
        };
        for (bad, traces) in [
            (past, &traces[..]),
            (odd, &traces[..3]),
            (short, &traces[..]),
        ] {
            let refused = std::panic::catch_unwind(|| place(&bad, traces)).err();
            let message = refused.and_then(|p| p.downcast::<String>().ok());
            assert!(
                message
                    .as_ref()
                    .is_some_and(|m| m.contains("into whole bootstraps")),
                "{message:?}"
            );
        }
    }
}
