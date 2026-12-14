use rokoko::common::config::{DEGREE, MOD_Q, NOF_BATCHES, SLOT_DEGREE};
use rokoko::common::short_challenge::{TAU, T_OP_NORM_BOUND};
use rokoko::protocol::config::{Config, SimpleConfig, SumcheckConfig};
use rokoko::protocol::config_generator::{
    AuxConfig, AuxProjection, AuxRecursionConfig, AuxSumcheckConfig,
};
use rokoko::protocol::params::assign_norm_bounds;

const _: () = assert!(
    DEGREE == 128
        && SLOT_DEGREE == 4
        && MOD_Q == (1 << 50) - 447
        && NOF_BATCHES == 3
        && TAU == 31
        && T_OP_NORM_BOUND == 11.3,
    "the parameter sets are tuned for the ring of rings/n128_d4.toml"
);

pub const OPENINGS: usize = 2;

type Rec = (usize, usize, usize);

struct Level {
    height_log: u32,
    width_log: u32,
    ratio_log: u32,
    rank: usize,
    trees: usize,
    digits: (usize, usize),
    image: (usize, usize),
    folded: (usize, usize),
    tail: Option<Rec>,
}

const TAIL: Rec = (5, 11, 1);
const SHORT: (usize, usize) = (6, 9);
const WIDE: (usize, usize) = (10, 5);
const WHOLE: (usize, usize) = (1, 16);

const fn tailed(
    (height_log, width_log, ratio_log): (u32, u32, u32),
    rank: usize,
    trees: usize,
    image_base_log: usize,
    folded: (usize, usize),
) -> Level {
    Level {
        height_log,
        width_log,
        ratio_log,
        rank,
        trees,
        digits: SHORT,
        image: (image_base_log, 2),
        folded,
        tail: Some(TAIL),
    }
}

const fn untailed(
    (height_log, width_log, ratio_log): (u32, u32, u32),
    rank: usize,
    image_base_log: usize,
) -> Level {
    Level {
        height_log,
        width_log,
        ratio_log,
        rank,
        trees: 2,
        digits: WIDE,
        image: (image_base_log, 2),
        folded: WHOLE,
        tail: None,
    }
}

const fn root(shape: (u32, u32, u32), rank: usize) -> Level {
    tailed(shape, rank, 4, 7, (2, 6))
}

const ROOT_24: Level = root((17, 7, 9), 7);
const ROOT_23: Level = root((15, 8, 7), 6);
const ROOT_22: Level = root((14, 8, 6), 6);

const FROM_19: Level = tailed((12, 7, 7), 6, 2, 7, (2, 7));
const FROM_18: Level = Level {
    digits: WIDE,
    ..tailed((12, 6, 7), 6, 4, 7, (2, 6))
};
const FROM_15: Level = tailed((11, 4, 5), 5, 2, 6, (2, 6));
const FROM_14_RANK5: Level = tailed((10, 4, 6), 5, 2, 8, (2, 6));
const FROM_13: Level = tailed((10, 3, 5), 4, 2, 6, (2, 5));
const FROM_12: Level = untailed((9, 3, 6), 4, 6);
const FROM_12_IMAGE7: Level = untailed((9, 3, 6), 4, 7);
const FROM_10: Level = untailed((8, 2, 6), 5, 8);
const FROM_10_IMAGE9: Level = untailed((8, 2, 6), 5, 9);

const LAST: SimpleConfig = SimpleConfig {
    witness_height: 1 << 7,
    witness_width: 1 << 2,
    projection_ratio: 1 << 6,
    projection_height: 1 << 8,
    basic_commitment_rank: 5,
    witness_norm_bound: f64::INFINITY,
    projection_norm_bound: f64::INFINITY,
};

const LAST_RANK6: SimpleConfig = SimpleConfig {
    basic_commitment_rank: 6,
    ..LAST
};

struct Instantiation {
    levels: &'static [Level],
    last: SimpleConfig,
    nb: &'static [[f64; 3]],
}

const P_24: Instantiation = Instantiation {
    levels: &[ROOT_24, FROM_19, FROM_15, FROM_13, FROM_12, FROM_10],
    last: LAST,
    nb: &NB_24,
};

const P_23: Instantiation = Instantiation {
    levels: &[
        ROOT_23,
        FROM_18,
        FROM_14_RANK5,
        FROM_12_IMAGE7,
        FROM_10_IMAGE9,
    ],
    last: LAST_RANK6,
    nb: &NB_23,
};

const P_22: Instantiation = Instantiation {
    levels: &[
        ROOT_22,
        FROM_18,
        FROM_14_RANK5,
        FROM_12_IMAGE7,
        FROM_10_IMAGE9,
    ],
    last: LAST_RANK6,
    nb: &NB_22,
};

const SETS: [&Instantiation; 3] = [&P_22, &P_23, &P_24];

const NB_24: [[f64; 3]; 7] = [
    [348830.652265537, 1148.312675189123, f64::INFINITY],
    [51729.96711771621, 937.3553221697736, f64::INFINITY],
    [16824.70698110371, 944.1668284789505, f64::INFINITY],
    [8069.137562342087, 935.0048128218378, f64::INFINITY],
    [74526.93880067798, 59600.120452898416, f64::INFINITY],
    [415065.8907462766, 47534.232527726796, f64::INFINITY],
    [2413887.4858489158, 4888882.020130165, f64::INFINITY],
];

const NB_23: [[f64; 3]; 6] = [
    [259647.70626755015, 1149.6812601760541, f64::INFINITY],
    [181510.03791801707, 1326.8179980690645, f64::INFINITY],
    [24228.4861268714, 942.4706891994042, f64::INFINITY],
    [148848.8271468741, 63620.902610698635, f64::INFINITY],
    [838389.8409039795, 47951.460321871324, f64::INFINITY],
    [5045575.172802701, 9339742.782602742, f64::INFINITY],
];

const NB_22: [[f64; 3]; 6] = [
    [197880.36022051304, 1148.0792655561722, f64::INFINITY],
    [166087.4921871, 1329.6078369203456, f64::INFINITY],
    [22987.19908992829, 942.2091063028419, f64::INFINITY],
    [143862.77775366357, 63902.369486584765, f64::INFINITY],
    [797351.9362301694, 47805.155998072005, f64::INFINITY],
    [4547596.181121957, 9277144.118430305, f64::INFINITY],
];

fn witness_len(inst: &Instantiation) -> usize {
    let root = &inst.levels[0];
    1 << (root.height_log + root.width_log)
}

fn instantiation(witness_len: usize) -> &'static Instantiation {
    assert!(
        witness_len.is_power_of_two(),
        "a parameter set commits a power-of-two witness, not {witness_len}"
    );
    SETS.into_iter()
        .find(|inst| self::witness_len(inst) == witness_len)
        .unwrap_or_else(|| {
            panic!(
                "no parameter set commits a 2^{} witness",
                witness_len.ilog2()
            )
        })
}

pub fn fitting(live: usize) -> usize {
    SETS.iter()
        .map(|inst| witness_len(inst))
        .filter(|&n| n >= live)
        .min()
        .unwrap_or_else(|| panic!("no parameter set commits {live} elements"))
}

fn rec((base_log, chunks): (usize, usize), rank: usize, tail: Option<Rec>) -> AuxRecursionConfig {
    assert!(
        tail.is_none() || rank.is_power_of_two(),
        "a rank-{rank} recursion with a tail fails rokoko's verifier"
    );
    AuxRecursionConfig {
        decomposition_base_log: base_log,
        decomposition_chunks: chunks,
        rank,
        next: tail.map(|(b, c, r)| Box::new(rec((b, c), r, None))),
    }
}

fn aux(level: &Level, coarse: bool, next: AuxConfig) -> AuxSumcheckConfig {
    let r = |digits| rec(digits, level.trees, level.tail);
    AuxSumcheckConfig {
        exact_projection_norm: false,
        witness_height: 1 << level.height_log,
        witness_width: 1 << level.width_log,
        projection_ratio: 1 << level.ratio_log,
        projection_height: 1 << 8,
        basic_commitment_rank: level.rank,
        nof_openings: OPENINGS,
        commitment_recursion: r(level.digits),
        opening_recursion: r(level.digits),
        projection_recursion: if coarse {
            AuxProjection::Coarse(r(level.image))
        } else {
            AuxProjection::Fine {
                recursion_constant_term: r(level.image),
                recursion_batched_projection: r(level.digits),
            }
        },
        witness_decomposition_chunks: level.folded.0,
        witness_decomposition_base_log: level.folded.1,
        next: Some(Box::new(next)),
    }
}

pub fn config(witness_len: usize) -> SumcheckConfig {
    let inst = instantiation(witness_len);
    let root = inst.levels.iter().enumerate().rev().fold(
        AuxConfig::Simple(inst.last.clone()),
        |next, (depth, level)| AuxConfig::Sumcheck(aux(level, depth == 0, next)),
    );
    let AuxConfig::Sumcheck(root) = root else {
        unreachable!()
    };
    let mut config = root.generate_config();
    assign_norm_bounds(&mut config, inst.nb);
    match config {
        Config::Sumcheck(c) => c,
        _ => unreachable!(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rokoko::protocol::config::Projection;

    fn depth(c: &SumcheckConfig) -> usize {
        let (mut level, mut depth) = (c, 1);
        loop {
            assert_eq!(level.nof_openings, OPENINGS);
            assert!(!level.exact_projection_norm && level.projection_norm_scope().is_none());
            match level.projection_recursion {
                Projection::Coarse(_) => {
                    assert_eq!(depth, 1, "only the root projects coarsely");
                    assert!(
                        level.witness_height >= level.projection_ratio * level.projection_height
                    );
                }
                Projection::Fine(_) => {
                    assert!(level.witness_height >= 2 * level.projection_ratio);
                }
                Projection::Skip => panic!("level {}: every level projects", depth - 1),
            }
            let Some(next) = level.next.as_deref() else {
                return depth;
            };
            depth += 1;
            let (h, w) = match next {
                Config::Sumcheck(n) => (n.witness_height, n.witness_width),
                Config::Simple(n) => (n.witness_height, n.witness_width),
                Config::Intermediate(n) => (n.witness_height, n.witness_width),
            };
            assert_eq!(level.composed_witness_length, h * w, "level {}", depth - 2);
            match next {
                Config::Sumcheck(n) => level = n,
                Config::Simple(n) => {
                    assert_eq!(
                        n.witness_height * DEGREE,
                        n.projection_ratio * n.projection_height
                    );
                    return depth;
                }
                Config::Intermediate(_) => unreachable!(),
            }
        }
    }

    #[test]
    fn every_level_composes_into_the_next() {
        for (log, height_log, width_log, levels) in [(22, 14, 8, 6), (23, 15, 8, 6), (24, 17, 7, 7)]
        {
            let c = config(1 << log);
            assert_eq!(
                (c.witness_height, c.witness_width),
                (1 << height_log, 1 << width_log)
            );
            assert!(matches!(c.projection_recursion, Projection::Coarse(_)));
            assert_eq!(depth(&c), levels, "2^{log}");
        }
    }

    #[test]
    #[should_panic(expected = "a rank-3 recursion with a tail fails")]
    fn a_rank_3_recursion_with_a_tail_is_refused() {
        rec(SHORT, 3, Some(TAIL));
    }

    #[test]
    #[should_panic(expected = "no parameter set commits a 2^25 witness")]
    fn a_witness_without_a_parameter_set_is_refused() {
        config(1 << 25);
    }

    #[test]
    fn every_set_has_a_norm_bound_per_level() {
        for inst in SETS {
            assert_eq!(inst.nb.len(), inst.levels.len() + 1);
        }
    }

    #[test]
    fn a_witness_pads_into_the_smallest_set_holding_it() {
        for (live, padded) in [
            (1, 1 << 22),
            (3_849_344, 1 << 22),
            (1 << 22, 1 << 22),
            ((1 << 22) + 1, 1 << 23),
            (7_698_688, 1 << 23),
            (15_397_376, 1 << 24),
            (1 << 24, 1 << 24),
        ] {
            assert_eq!(fitting(live), padded, "{live} elements");
            let c = config(padded);
            assert_eq!(c.witness_height * c.witness_width, padded);
        }
    }

    #[test]
    #[should_panic(expected = "no parameter set commits 16777217 elements")]
    fn a_witness_past_the_largest_set_is_refused() {
        fitting((1 << 24) + 1);
    }
}
