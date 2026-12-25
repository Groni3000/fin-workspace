use std::sync::{
    Arc,
    atomic::{AtomicBool, Ordering},
};

use foldhash::HashMap;
use lab::{
    formats::custom::{CustomDatabentoAggregatedCandle, CustomDatabentoConsumerMd, KafkaSettings},
    process_md,
};
use mdata::{Candle, HasTimestamp};

fn main() {
    let shutdown = Arc::new(AtomicBool::new(false));
    let handler_flag = shutdown.clone();
    ctrlc::set_handler(move || handler_flag.store(true, Ordering::Relaxed))
        .expect("failed to set Ctrl-C handler");

    let (total_records, last_record) = process_md(&mut init_kafka_md(shutdown)).unwrap();

    println!("Total lines: {}", total_records);
    println!(
        "Last record: {:?}",
        last_record.map(|c| (c.timestamp(), c.close()))
    );
}

fn init_kafka_md(
    shutdown: Arc<AtomicBool>,
) -> CustomDatabentoConsumerMd<CustomDatabentoAggregatedCandle> {
    // --- Connection
    const BOOTSTRAP_SERVERS: &str = "192.168.217.126:9092";
    // const TOPIC: &str = "md.db.GLBX.MDP3.RB.FUT.merged.ohlcv-1s";
    // const TOPIC: &str = "md.db.GLBX.MDP3.GC.FUT.merged.ohlcv-1s";
    const TOPIC: &str = "md.databento.GLBX.MDP3.ohlcv-1s";
    // const TOPIC: &str = "md.databento.GLBX.MDP3.trades";
    const GROUP_ID: &str = "dirty-check";
    const AUTO_OFFSET_RESET: &str = "earliest";
    // ---
    println!("Consuming '{TOPIC}' from {BOOTSTRAP_SERVERS} (offset reset: {AUTO_OFFSET_RESET})");
    CustomDatabentoConsumerMd::new(
        BOOTSTRAP_SERVERS,
        GROUP_ID,
        AUTO_OFFSET_RESET,
        false,
        TOPIC,
        shutdown,
        // Will skip all messages
        HashMap::default(),
        KafkaSettings::default(),
    )
}
