use crate::params::{Ring, LOG_Q};
use rokoko::common::config::{DEGREE, MOD_Q};
use rokoko::common::ring_arithmetic::{Representation, RingElement};
use rokoko::hexl::bindings::eltwise_fma_mod;

pub struct Gadget {
    pub log_bases: &'static [u32],
    pub log_cutoff: u32,
}

impl Gadget {
    pub const fn new(log_bases: &'static [u32], log_cutoff: u32) -> Self {
        let mut total = log_cutoff;
        let mut j = 0;
        while j < log_bases.len() {
            total += log_bases[j];
            j += 1;
        }
        assert!(LOG_Q <= total && total < u64::BITS);
        Self {
            log_bases,
            log_cutoff,
        }
    }

    pub const fn len(&self) -> usize {
        self.log_bases.len()
    }

    pub const fn shift(&self, j: usize) -> u32 {
        let mut shift = self.log_cutoff;
        let mut i = j + 1;
        while i < self.log_bases.len() {
            shift += self.log_bases[i];
            i += 1;
        }
        shift
    }

    pub const fn factor(&self, j: usize) -> u64 {
        1 << self.shift(j)
    }

    const fn offset(&self) -> u64 {
        let mut offset = 1u64 << (self.log_cutoff - 1);
        let mut j = 0;
        while j < self.len() {
            offset += 1 << (self.shift(j) + self.log_bases[j] - 1);
            j += 1;
        }
        if offset >= MOD_Q {
            offset - MOD_Q
        } else {
            offset
        }
    }

    pub fn decompose_into(&self, c: &Ring, digits: &mut [Ring]) {
        for (part, c) in c.0.iter().enumerate() {
            debug_assert_eq!(c.representation, Representation::StridedCoefficients);
            let mut y = RingElement::all(self.offset(), Representation::StridedCoefficients);
            y += c;
            for (j, digit) in digits.iter_mut().map(|d| &mut d.0[part]).enumerate() {
                let shift = self.shift(j);
                let half = 1u64 << (self.log_bases[j] - 1);
                let mask = (half << 1) - 1;
                for (d, &x) in digit.v.iter_mut().zip(y.v.iter()) {
                    let value = (x >> shift) & mask;
                    *d = if value >= half {
                        value - half
                    } else {
                        value + MOD_Q - half
                    };
                }
                digit.representation = Representation::StridedCoefficients;
            }
        }
    }

    pub fn cutoff(&self, c: &Ring, digits: &[Ring]) -> Ring {
        let mut cutoff = c.clone();
        for (part, cutoff) in cutoff.0.iter_mut().enumerate() {
            for (j, digit) in digits.iter().map(|d| &d.0[part]).enumerate() {
                unsafe {
                    eltwise_fma_mod(
                        cutoff.v.as_mut_ptr(),
                        digit.v.as_ptr(),
                        MOD_Q - self.factor(j),
                        cutoff.v.as_ptr(),
                        DEGREE as u64,
                        MOD_Q,
                    )
                };
            }
        }
        cutoff
    }
}
