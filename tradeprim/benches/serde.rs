//! The base types to and from JSON, as they come in venue messages: strings.

use std::hint::black_box;
use std::str::FromStr;

use criterion::{Criterion, criterion_group, criterion_main};
use tradeprim::currency::Currency;
use tradeprim::price::Price;
use tradeprim::quantity::Quantity;
use tradeprim::quote_notional::QuoteNotional;

fn to_json(c: &mut Criterion) {
    let mut group = c.benchmark_group("to json");
    let price = Price::from_str("97250.123456789").unwrap();
    let quantity = Quantity::from_str("0.0002").unwrap();
    let notional = QuoteNotional::from_str("19.450024691").unwrap();
    let usd = Currency::from_alphabetic_code("USD").unwrap().unwrap();
    group.bench_function("Price", |b| {
        b.iter(|| serde_json::to_string(black_box(&price)))
    });
    group.bench_function("Quantity", |b| {
        b.iter(|| serde_json::to_string(black_box(&quantity)))
    });
    group.bench_function("QuoteNotional", |b| {
        b.iter(|| serde_json::to_string(black_box(&notional)))
    });
    group.bench_function("Currency", |b| {
        b.iter(|| serde_json::to_string(black_box(&usd)))
    });
    group.finish();
}

fn from_json(c: &mut Criterion) {
    let mut group = c.benchmark_group("from json");
    group.bench_function("Price", |b| {
        b.iter(|| serde_json::from_str::<Price>(black_box(r#""97250.123456789""#)))
    });
    group.bench_function("Quantity", |b| {
        b.iter(|| serde_json::from_str::<Quantity>(black_box(r#""0.00020000""#)))
    });
    group.bench_function("QuoteNotional", |b| {
        b.iter(|| serde_json::from_str::<QuoteNotional>(black_box(r#""19.450024691""#)))
    });
    group.bench_function("Currency", |b| {
        b.iter(|| serde_json::from_str::<Currency>(black_box(r#""USD""#)))
    });
    group.finish();
}

criterion_group!(benches, to_json, from_json);
criterion_main!(benches);
