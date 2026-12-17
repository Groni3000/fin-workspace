use std::hint::black_box;

use criterion::{Criterion, criterion_group, criterion_main};
use instrid::mic::{mic_by_code, mic_iso_by_code};

fn lookup(c: &mut Criterion) {
    let mut group = c.benchmark_group("mic");
    group.bench_function("registry record XCME", |b| {
        b.iter(|| mic_iso_by_code(black_box("XCME")))
    });
    group.bench_function("Mic XCME", |b| b.iter(|| mic_by_code(black_box("XCME"))));
    group.bench_function("unknown ZZZZ", |b| {
        b.iter(|| mic_iso_by_code(black_box("ZZZZ")))
    });
    group.finish();
}

criterion_group!(benches, lookup);
criterion_main!(benches);
