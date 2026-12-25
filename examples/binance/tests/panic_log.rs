//! A panic has to reach the log, Telegram or not. Its own test binary: a panic hook and a global
//! subscriber are process-wide, and here nothing else shares the process.

use std::{
    io,
    sync::{Arc, Mutex},
};

#[derive(Clone, Default)]
struct Buffer(Arc<Mutex<Vec<u8>>>);

impl io::Write for Buffer {
    fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
        self.0.lock().unwrap().extend_from_slice(buf);
        Ok(buf.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[test]
fn a_panic_on_any_thread_is_logged_as_an_error() {
    let buffer = Buffer::default();
    let writer = buffer.clone();
    tracing_subscriber::fmt()
        .with_writer(move || writer.clone())
        .with_ansi(false)
        .without_time()
        .init();
    binance_example::log_panics();

    let main = std::panic::catch_unwind(|| panic!("journal poisoned"));
    assert!(main.is_err());
    let bridge = std::thread::Builder::new()
        .name("bridge".into())
        .spawn(|| panic!("the user data stream closed {} times", 3))
        .unwrap()
        .join();
    assert!(bridge.is_err());

    let logged = String::from_utf8(buffer.0.lock().unwrap().clone()).unwrap();
    assert_eq!(
        logged.lines().collect::<Vec<_>>(),
        [
            "ERROR binance_example::panic: panicked at examples/binance/tests/panic_log.rs:34:44: journal poisoned thread=\"a_panic_on_any_thread_is_logged_as_an_error\"",
            "ERROR binance_example::panic: panicked at examples/binance/tests/panic_log.rs:38:19: the user data stream closed 3 times thread=\"bridge\"",
        ],
    );
}
