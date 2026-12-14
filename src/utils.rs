use crate::proof::parties::Stages;
use std::time::{Duration, Instant};

pub fn timed<T>(f: impl FnOnce() -> T) -> (T, Duration) {
    let start = Instant::now();
    let out = f();
    (out, start.elapsed())
}

pub fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1e3
}

pub fn report(side: &str, stages: &Stages) {
    for &(stage, time) in &stages.0 {
        println!("{side:<8} {stage:<6} {:>9.1} ms", ms(time));
    }
    println!("{side:<8} {:<6} {:>9.1} ms", "total", ms(stages.total()));
}
