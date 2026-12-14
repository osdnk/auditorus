use crate::extension::Extension;
use crate::gadget::Gadget;
use rokoko::common::config::{DEGREE, MOD_Q};

pub const RING_DEGREE: usize = 256;
pub const E: usize = RING_DEGREE / DEGREE;
pub type Ring = Extension<E>;

const _: () = assert!(Ring::DEGREE == RING_DEGREE && LOG_Q == 50);

pub const CONDUCTOR: usize = 2 * RING_DEGREE;
pub const K: usize = 8;
pub const N: usize = 800;
pub const K_S: usize = N.div_ceil(RING_DEGREE);
pub const P: u64 = 8;
pub const HW: usize = 1024;
pub const HW_S: usize = 124;
pub const SIGMA_BK: f64 = std::f64::consts::SQRT_2;
pub const SIGMA_KSK: f64 = (1u64 << 33) as f64;

pub const BS: Gadget = Gadget::new(&[29], 21);
pub const KS: Gadget = Gadget::new(&[3, 3, 3, 3, 2, 2, 2, 2], 30);
pub const PACK: Gadget = Gadget::new(&[4, 4, 4, 4, 4], 30);

pub const DELTA: u64 = (MOD_Q + P / 2) / P;
pub const LOG_Q: u32 = u64::BITS - MOD_Q.leading_zeros();
pub const MS_SHIFT: u32 = LOG_Q - CONDUCTOR.trailing_zeros();
pub const MS_ROUND: u64 = 1 << (MS_SHIFT - 1);
