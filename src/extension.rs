use rokoko::common::config::{DEGREE, MOD_Q, NUM_SLOTS, SLOT_DEGREE};
use rokoko::common::ring_arithmetic::{Representation, RingElement, SHIFT_FACTORS};
use rokoko::hexl::bindings::{eltwise_fma_mod, eltwise_mult_mod, multiply_mod, SlotRing};
use std::array::from_fn;
use std::mem::size_of;
use std::ops::{Add, AddAssign, Mul, Sub, SubAssign};
use std::slice::{from_mut, from_ref};
use std::sync::LazyLock;

const NTT: Representation = Representation::IncompleteNTT;
const ELEMENT: usize = size_of::<RingElement>() / size_of::<u64>();

#[derive(Clone, Debug, PartialEq)]
#[repr(C)]
pub struct Extension<const E: usize>(pub [RingElement; E]);

static SLOT_RING: LazyLock<SlotRing> = LazyLock::new(|| SlotRing::new(DEGREE, MOD_Q));

static ZETA_POWERS: LazyLock<Vec<[u64; NUM_SLOTS]>> = LazyLock::new(|| {
    let mut power = [1u64; NUM_SLOTS];
    (0..2 * NUM_SLOTS)
        .map(|_| {
            let current = power;
            for (p, &z) in power.iter_mut().zip(SHIFT_FACTORS.iter()) {
                *p = unsafe { multiply_mod(*p, z, MOD_Q) };
            }
            current
        })
        .collect()
});

pub(crate) fn power_into(result: &mut RingElement, k: usize, a: &RingElement) {
    debug_assert!(k < 2 * DEGREE);
    let (m, s) = (k / SLOT_DEGREE, k & (SLOT_DEGREE - 1));
    for r in 0..SLOT_DEGREE {
        let (source, e) = if r >= s {
            (r - s, m)
        } else {
            (r + SLOT_DEGREE - s, m + 1)
        };
        let target = &mut result.v[r * NUM_SLOTS..][..NUM_SLOTS];
        let source = &a.v[source * NUM_SLOTS..][..NUM_SLOTS];
        match e & (2 * NUM_SLOTS - 1) {
            0 => target.copy_from_slice(source),
            e => unsafe {
                eltwise_mult_mod(
                    target.as_mut_ptr(),
                    source.as_ptr(),
                    ZETA_POWERS[e].as_ptr(),
                    NUM_SLOTS as u64,
                    MOD_Q,
                )
            },
        }
    }
    result.representation = a.representation;
}

impl<const E: usize> Extension<E> {
    pub const DEGREE: usize = {
        assert!(E.is_power_of_two());
        E * DEGREE
    };

    pub const fn position(t: usize) -> (usize, usize) {
        let k = t / E;
        (
            t & (E - 1),
            k / SLOT_DEGREE + (k & (SLOT_DEGREE - 1)) * NUM_SLOTS,
        )
    }

    pub fn new(representation: Representation) -> Self {
        Self(from_fn(|_| RingElement::new(representation)))
    }

    pub fn constant(value: u64) -> Self {
        let mut x = Self::new(NTT);
        x.0[0] = RingElement::constant(value, NTT);
        x
    }

    pub fn from_coefficients(mut coefficient: impl FnMut(usize) -> u64) -> Self {
        let mut x = Self::new(Representation::StridedCoefficients);
        for t in 0..Self::DEGREE {
            let (c, k) = Self::position(t);
            x.0[c].v[k] = coefficient(t);
        }
        x.from_strided_coefficients_to_incomplete_ntt_representation();
        x
    }

    pub fn coefficients(&self) -> Vec<u64> {
        let mut strided = Self::new(Representation::StridedCoefficients);
        self.strided_coefficients_into(&mut strided);
        (0..Self::DEGREE)
            .map(|t| {
                let (c, k) = Self::position(t);
                strided.0[c].v[k]
            })
            .collect()
    }

    pub fn strided_coefficients_into(&self, result: &mut Self) {
        for (r, c) in result.0.iter_mut().zip(&self.0) {
            c.strided_coefficients_into(&mut r.v);
            r.representation = Representation::StridedCoefficients;
        }
    }

    pub fn from_strided_coefficients_to_incomplete_ntt_representation(&mut self) {
        self.0
            .iter_mut()
            .for_each(RingElement::from_strided_coefficients_to_incomplete_ntt_representation);
    }

    pub fn constant_term_from_incomplete_ntt(&self) -> u64 {
        self.0[0].constant_term_from_incomplete_ntt()
    }

    pub fn conjugate(&self) -> Self {
        let mut result = Self::new(NTT);
        self.0[0].conjugate_into(&mut result.0[0]);
        for c in 1..E {
            power_into(&mut result.0[E - c], 2 * DEGREE - 1, &self.0[c].conjugate());
        }
        result
    }

    pub fn scale(&self, x: &RingElement) -> Self {
        Extension(from_fn(|c| &self.0[c] * x))
    }

    pub fn fma(&mut self, x: &Self, scalar: u64) {
        for (acc, x) in self.0.iter_mut().zip(&x.0) {
            unsafe {
                eltwise_fma_mod(
                    acc.v.as_mut_ptr(),
                    x.v.as_ptr(),
                    scalar,
                    acc.v.as_ptr(),
                    DEGREE as u64,
                    MOD_Q,
                )
            };
        }
    }

    pub fn monomial_minus_one_into(&mut self, x: usize, a: &Self) {
        debug_assert!(x < 2 * Self::DEGREE);
        for (c, a) in a.0.iter().enumerate() {
            let t = c + x;
            power_into(&mut self.0[t & (E - 1)], (t / E) & (2 * DEGREE - 1), a);
        }
        *self -= a;
    }
}

fn component<const E: usize>(x: &[Extension<E>], c: usize) -> *const u64 {
    unsafe { (x.as_ptr() as *const u64).add(c * ELEMENT) }
}

pub struct Dot<const E: usize> {
    transposed: bool,
    shifted: Vec<Extension<E>>,
    sums: Vec<RingElement>,
    products: Vec<RingElement>,
}

impl<const E: usize> Dot<E> {
    pub fn new(count: usize) -> Self {
        assert!(count > 0);
        Self {
            transposed: false,
            shifted: vec![Extension::new(NTT); count],
            sums: Vec::new(),
            products: Vec::new(),
        }
    }

    pub fn transposed(count: usize) -> Self {
        Self {
            transposed: true,
            ..Self::new(count)
        }
    }

    pub fn many_into(
        &mut self,
        results: &mut [Extension<E>],
        a: &[Extension<E>],
        b: &[Extension<E>],
    ) {
        let (count, outputs) = (self.shifted.len(), results.len());
        assert!(outputs > 0 && a.len() == count && b.len() == count * outputs);
        let strides = match self.transposed {
            false => (outputs, 1),
            true => (1, count),
        };
        if E == 2 {
            return self.karatsuba_into(results, a, b, strides);
        }
        for (s, x) in self.shifted.iter_mut().zip(a) {
            (1..E).for_each(|i| power_into(&mut s.0[i], 1, &x.0[i]));
        }
        let extension = E * ELEMENT;
        let r = results.as_mut_ptr() as *mut u64;
        for o in 0..E {
            for i in 0..E {
                let (source, j) = match i <= o {
                    true => (a, o - i),
                    false => (&self.shifted[..], o + E - i),
                };
                unsafe {
                    SLOT_RING.dot_many(
                        r.add(o * ELEMENT),
                        extension,
                        outputs,
                        component(source, i),
                        extension,
                        component(b, j),
                        strides.0 * extension,
                        strides.1 * extension,
                        count,
                        true,
                    )
                };
            }
        }
    }

    fn karatsuba_into(
        &mut self,
        results: &mut [Extension<E>],
        a: &[Extension<E>],
        b: &[Extension<E>],
        (k_stride, o_stride): (usize, usize),
    ) {
        let (count, outputs) = (a.len(), results.len());
        let zero = RingElement::zero(NTT);
        self.sums.resize(count * (outputs + 1), zero.clone());
        self.products.resize(3 * outputs, zero);
        for (s, x) in self.sums.iter_mut().zip(a.iter().chain(b)) {
            s.set_from(&x.0[0]);
            *s += &x.0[1];
        }
        let sums = self.sums.as_ptr() as *const u64;
        let products = self.products.as_mut_ptr() as *mut u64;
        let factors = [
            (component(a, 0), component(b, 0), 2),
            (component(a, 1), component(b, 1), 2),
            (sums, unsafe { sums.add(count * ELEMENT) }, 1),
        ];
        for (p, (a, b, e)) in factors.into_iter().enumerate() {
            unsafe {
                SLOT_RING.dot_many(
                    products.add(p * outputs * ELEMENT),
                    ELEMENT,
                    outputs,
                    a,
                    e * ELEMENT,
                    b,
                    k_stride * e * ELEMENT,
                    o_stride * e * ELEMENT,
                    count,
                    false,
                )
            };
        }
        let (low, rest) = self.products.split_at_mut(outputs);
        let (high, mixed) = rest.split_at(outputs);
        for (o, r) in results.iter_mut().enumerate() {
            r.0[1] += &mixed[o];
            r.0[1] -= &low[o];
            r.0[1] -= &high[o];
            r.0[0] += &low[o];
            power_into(&mut low[o], 1, &high[o]);
            r.0[0] += &low[o];
        }
    }
}

impl<const E: usize> Add for &Extension<E> {
    type Output = Extension<E>;

    fn add(self, other: Self) -> Extension<E> {
        Extension(from_fn(|c| &self.0[c] + &other.0[c]))
    }
}

impl<const E: usize> Sub for &Extension<E> {
    type Output = Extension<E>;

    fn sub(self, other: Self) -> Extension<E> {
        Extension(from_fn(|c| &self.0[c] - &other.0[c]))
    }
}

impl<const E: usize> Mul for &Extension<E> {
    type Output = Extension<E>;

    fn mul(self, other: Self) -> Extension<E> {
        let mut result = Extension::new(NTT);
        Dot::new(1).many_into(from_mut(&mut result), from_ref(self), from_ref(other));
        result
    }
}

impl<const E: usize> AddAssign<&Extension<E>> for Extension<E> {
    fn add_assign(&mut self, other: &Extension<E>) {
        self.0.iter_mut().zip(&other.0).for_each(|(x, y)| *x += y);
    }
}

impl<const E: usize> SubAssign<&Extension<E>> for Extension<E> {
    fn sub_assign(&mut self, other: &Extension<E>) {
        self.0.iter_mut().zip(&other.0).for_each(|(x, y)| *x -= y);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::rngs::StdRng;
    use rand::{Rng, SeedableRng};
    use rokoko::hexl::bindings::{add_mod, sub_mod};

    fn random<const E: usize>(rng: &mut impl Rng) -> Extension<E> {
        Extension::from_coefficients(|_| rng.random_range(0..MOD_Q))
    }

    fn negacyclic(a: &[u64], b: &[u64]) -> Vec<u64> {
        let d = a.len();
        let mut c = vec![0; d];
        for (i, &x) in a.iter().enumerate() {
            for (j, &y) in b.iter().enumerate() {
                let t = unsafe { multiply_mod(x, y, MOD_Q) };
                let k = (i + j) & (d - 1);
                c[k] = unsafe {
                    match i + j < d {
                        true => add_mod(c[k], t, MOD_Q),
                        false => sub_mod(c[k], t, MOD_Q),
                    }
                };
            }
        }
        c
    }

    fn monomial<const E: usize>(x: usize) -> Extension<E> {
        let d = Extension::<E>::DEGREE;
        Extension::from_coefficients(|t| match (t == x & (d - 1), x < d) {
            (true, true) => 1,
            (true, false) => MOD_Q - 1,
            _ => 0,
        })
    }

    fn coefficients_interleave<const E: usize>(seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        let c: Vec<u64> = (0..Extension::<E>::DEGREE)
            .map(|_| rng.random_range(0..MOD_Q))
            .collect();
        let a = Extension::<E>::from_coefficients(|t| c[t]);
        assert_eq!(a.coefficients(), c);
        assert_eq!(a.constant_term_from_incomplete_ntt(), c[0]);
        for (part, a) in a.0.iter().enumerate() {
            let mut a = a.clone();
            a.to_representation(Representation::Coefficients);
            assert!((0..DEGREE).all(|k| a.v[k] == c[k * E + part]));
        }
    }

    fn products_are_negacyclic<const E: usize>(seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        for _ in 0..3 {
            let (a, b) = (random::<E>(&mut rng), random::<E>(&mut rng));
            let expected = negacyclic(&a.coefficients(), &b.coefficients());
            assert_eq!((&a * &b).coefficients(), expected);
        }
    }

    fn conjugation_inverts_y<const E: usize>(seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        let (a, b) = (random::<E>(&mut rng), random::<E>(&mut rng));
        let c = a.coefficients();
        let d = c.len();
        let expected: Vec<u64> = (0..d)
            .map(|t| match t {
                0 => c[0],
                t => unsafe { sub_mod(0, c[d - t], MOD_Q) },
            })
            .collect();
        assert_eq!(a.conjugate().coefficients(), expected);
        assert_eq!((&a * &b).conjugate(), &a.conjugate() * &b.conjugate());
    }

    fn monomials_minus_one<const E: usize>(seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        let a = random::<E>(&mut rng);
        let one = Extension::<E>::constant(1);
        let mut product = Extension::new(NTT);
        for x in 0..2 * Extension::<E>::DEGREE {
            product.monomial_minus_one_into(x, &a);
            assert_eq!(product, &(&monomial::<E>(x) - &one) * &a, "x = {x}");
        }
    }

    fn dot_accumulates_the_products<const E: usize>(seed: u64) {
        let mut rng = StdRng::seed_from_u64(seed);
        let (count, outputs) = (5, 3);
        let a: Vec<Extension<E>> = (0..count).map(|_| random(&mut rng)).collect();
        let b: Vec<Extension<E>> = (0..count * outputs).map(|_| random(&mut rng)).collect();
        let chunks: Vec<Extension<E>> = (0..outputs)
            .flat_map(|o| (0..count).map(move |k| k * outputs + o))
            .map(|x| b[x].clone())
            .collect();
        let mut results: Vec<Extension<E>> = (0..outputs).map(|_| random(&mut rng)).collect();
        let mut expected = results.clone();
        let mut chunked = results.clone();
        let (mut dot, mut transposed) = (Dot::new(count), Dot::transposed(count));
        for _ in 0..2 {
            for (o, e) in expected.iter_mut().enumerate() {
                (0..count).for_each(|k| *e += &(&a[k] * &b[k * outputs + o]));
            }
            dot.many_into(&mut results, &a, &b);
            transposed.many_into(&mut chunked, &a, &chunks);
            assert_eq!(results, expected);
            assert_eq!(chunked, expected);
        }
    }

    #[test]
    fn coefficients_interleave_across_the_components() {
        coefficients_interleave::<1>(1);
        coefficients_interleave::<2>(2);
        coefficients_interleave::<4>(3);
    }

    #[test]
    fn products_are_the_negacyclic_products() {
        products_are_negacyclic::<1>(4);
        products_are_negacyclic::<2>(5);
        products_are_negacyclic::<4>(6);
    }

    #[test]
    fn conjugation_maps_y_to_its_inverse() {
        conjugation_inverts_y::<1>(7);
        conjugation_inverts_y::<2>(8);
        conjugation_inverts_y::<4>(9);
    }

    #[test]
    fn monomials_minus_one_match_their_products() {
        monomials_minus_one::<1>(10);
        monomials_minus_one::<2>(11);
        monomials_minus_one::<4>(12);
    }

    #[test]
    fn dot_accumulates_the_sum_of_products() {
        dot_accumulates_the_products::<1>(13);
        dot_accumulates_the_products::<2>(14);
        dot_accumulates_the_products::<4>(15);
    }
}
