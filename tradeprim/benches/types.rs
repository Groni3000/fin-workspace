//! Parsing, printing and arithmetic of the base types.

use std::hint::black_box;
use std::str::FromStr;

use criterion::{Criterion, criterion_group, criterion_main};
use tradeprim::currency::Currency;
use tradeprim::position::Position;
use tradeprim::price::Price;
use tradeprim::quantity::Quantity;
use tradeprim::quote_notional::QuoteNotional;
use tradeprim::volume::Volume;

/// An ES price, a BTC price with every digit, a negative one, and the smallest step.
const PRICES: [&str; 4] = ["6852.25", "97250.123456789", "-37.63", "0.000000001"];
/// A contract count, and a Binance quantity with its trailing zeros.
const QUANTITIES: [&str; 2] = ["3", "0.00020000"];
const NOTIONALS: [&str; 2] = ["20556.75", "-1945.002469135"];
const VOLUMES: [&str; 2] = ["1843", "123456.789"];

fn parse(c: &mut Criterion) {
    let mut group = c.benchmark_group("parse");
    for s in PRICES {
        group.bench_function(format!("Price {s}"), |b| {
            b.iter(|| Price::from_str(black_box(s)))
        });
    }
    for s in PRICES {
        group.bench_function(format!("Price unchecked {s}"), |b| {
            b.iter(|| Price::from_str_unchecked(black_box(s)))
        });
    }
    for s in QUANTITIES {
        group.bench_function(format!("Quantity {s}"), |b| {
            b.iter(|| Quantity::from_str(black_box(s)))
        });
    }
    for s in NOTIONALS {
        group.bench_function(format!("QuoteNotional {s}"), |b| {
            b.iter(|| QuoteNotional::from_str(black_box(s)))
        });
    }
    for s in VOLUMES {
        group.bench_function(format!("Volume {s}"), |b| {
            b.iter(|| Volume::from_str(black_box(s)))
        });
    }
    group.bench_function("Currency USD", |b| {
        b.iter(|| Currency::from_alphabetic_code(black_box("USD")))
    });
    group.finish();
}

fn display(c: &mut Criterion) {
    let mut group = c.benchmark_group("display");
    for s in PRICES {
        let price = Price::from_str(s).unwrap();
        group.bench_function(format!("Price {s}"), |b| {
            b.iter(|| black_box(price).to_string())
        });
    }
    for s in QUANTITIES {
        let quantity = Quantity::from_str(s).unwrap();
        group.bench_function(format!("Quantity {s}"), |b| {
            b.iter(|| black_box(quantity).to_string())
        });
    }
    for s in NOTIONALS {
        let notional = QuoteNotional::from_str(s).unwrap();
        group.bench_function(format!("QuoteNotional {s}"), |b| {
            b.iter(|| black_box(notional).to_string())
        });
    }
    for s in VOLUMES {
        let volume = Volume::from_str(s).unwrap();
        group.bench_function(format!("Volume {s}"), |b| {
            b.iter(|| black_box(volume).to_string())
        });
    }
    group.finish();
}

fn arithmetic(c: &mut Criterion) {
    let mut group = c.benchmark_group("arithmetic");
    let price = Price::from_str("97250.123456789").unwrap();
    let quantity = Quantity::from_str("0.00020000").unwrap();
    group.bench_function("Price * Quantity", |b| {
        b.iter(|| black_box(price) * black_box(quantity))
    });
    group.bench_function("Quantity + Quantity", |b| {
        b.iter(|| black_box(quantity) + black_box(quantity))
    });
    let three = Quantity::from_str("3").unwrap().non_zero().unwrap();
    let two = Quantity::from_str("2").unwrap().non_zero().unwrap();
    for (name, a, b_) in [
        (
            "Position long + long",
            Position::Long(three),
            Position::Long(two),
        ),
        (
            "Position long + short",
            Position::Long(three),
            Position::Short(two),
        ),
        ("Position flat + long", Position::Flat, Position::Long(two)),
    ] {
        group.bench_function(name, |b| b.iter(|| black_box(a) + black_box(b_)));
    }
    let volumes: Vec<Volume> = (0..1000).map(Volume::from_units).collect();
    group.bench_function("Volume sum of 1000", |b| {
        b.iter(|| black_box(&volumes).iter().copied().sum::<Volume>())
    });
    group.finish();
}

criterion_group!(benches, parse, display, arithmetic);
criterion_main!(benches);
