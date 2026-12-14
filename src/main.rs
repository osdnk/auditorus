use rand::rngs::StdRng;
use rand::SeedableRng;
use vfhe::keygen;
use vfhe::run::{rounds, transfer};

#[global_allocator]
static GLOBAL: mimalloc::MiMalloc = mimalloc::MiMalloc;

fn main() {
    let usage = "usage: vfhe [32 | 64 | 128] [transfer]";
    let mut args = std::env::args().skip(1);
    let bootstraps: usize = args.next().map_or(64, |b| b.parse().expect(usage));
    assert!([32, 64, 128].contains(&bootstraps), "{usage}");
    let application = args.next();
    assert!(args.next().is_none(), "{usage}");
    rokoko::common::init_common();
    let mut rng = StdRng::seed_from_u64(0xC00FFE);
    let (pk, sk) = keygen(&mut rng);
    match application.as_deref() {
        None => rounds(&pk, &sk, &mut rng, bootstraps),
        Some("transfer") => transfer(&pk, &sk, &mut rng, bootstraps),
        Some(_) => panic!("{usage}"),
    }
}
