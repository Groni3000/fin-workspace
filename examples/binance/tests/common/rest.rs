//! A fake Binance REST API on localhost, over plain HTTP: answers each request as the test
//! says, and hands the test every request it got.

use std::collections::HashMap;
use std::sync::Arc;

use tokio::io::{AsyncReadExt, AsyncWriteExt};
use tokio::net::{TcpListener, TcpStream};
use tokio::sync::mpsc::{UnboundedReceiver, UnboundedSender, unbounded_channel};

#[derive(Debug, Clone)]
pub struct HttpRequest {
    pub method: String,
    pub path: String,
    pub query: HashMap<String, String>,
    pub body: String,
}

pub enum Answer {
    Json(u16, String),
    /// Never answers, and keeps the connection open: the client times out.
    Silent,
}

pub struct Rest {
    pub url: String,
    requests: UnboundedReceiver<HttpRequest>,
}

type Answers = Arc<dyn Fn(&HttpRequest) -> Answer + Send + Sync>;

impl Rest {
    pub async fn start(answer: impl Fn(&HttpRequest) -> Answer + Send + Sync + 'static) -> Self {
        let listener = TcpListener::bind("127.0.0.1:0").await.unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        let (requests_tx, requests) = unbounded_channel();
        let answer: Answers = Arc::new(answer);
        tokio::spawn(async move {
            loop {
                let (tcp, _) = listener.accept().await.unwrap();
                tokio::spawn(connection(tcp, Arc::clone(&answer), requests_tx.clone()));
            }
        });
        Self { url, requests }
    }

    /// The next request for `method` `path`; others before it are skipped. Waits for as long
    /// as it takes.
    pub async fn next(&mut self, method: &str, path: &str) -> HttpRequest {
        loop {
            let request = self.requests.recv().await.unwrap();
            if request.method == method && request.path == path {
                return request;
            }
        }
    }
}

/// Answers the requests of one connection, one after another, as HTTP/1.1 keeps it open.
async fn connection(mut tcp: TcpStream, answer: Answers, requests: UnboundedSender<HttpRequest>) {
    let mut buf = Vec::new();
    loop {
        let head_end = loop {
            if let Some(i) = buf.windows(4).position(|w| w == b"\r\n\r\n") {
                break i + 4;
            }
            if !read_more(&mut tcp, &mut buf).await {
                return;
            }
        };
        let head = String::from_utf8_lossy(&buf[..head_end]).to_string();
        let length = head
            .lines()
            .filter_map(|line| line.split_once(':'))
            .find(|(name, _)| name.eq_ignore_ascii_case("content-length"))
            .map_or(0, |(_, value)| value.trim().parse().unwrap());
        while buf.len() < head_end + length {
            if !read_more(&mut tcp, &mut buf).await {
                return;
            }
        }
        let body = String::from_utf8_lossy(&buf[head_end..head_end + length]).to_string();
        buf.drain(..head_end + length);
        let request = HttpRequest {
            body,
            ..parse(&head)
        };
        let reply = answer(&request);
        let _ = requests.send(request);
        let (status, body) = match reply {
            Answer::Json(status, body) => (status, body),
            Answer::Silent => std::future::pending().await,
        };
        let reason = if status == 200 { "OK" } else { "Bad Request" };
        let response = format!(
            "HTTP/1.1 {status} {reason}\r\ncontent-type: application/json\r\ncontent-length: {}\r\n\r\n{body}",
            body.len()
        );
        if tcp.write_all(response.as_bytes()).await.is_err() {
            return;
        }
    }
}

async fn read_more(tcp: &mut TcpStream, buf: &mut Vec<u8>) -> bool {
    let mut chunk = [0; 4096];
    match tcp.read(&mut chunk).await {
        Ok(0) | Err(_) => false,
        Ok(n) => {
            buf.extend_from_slice(&chunk[..n]);
            true
        }
    }
}

/// `GET /api/v3/order?symbol=BTCUSDT&… HTTP/1.1`, as method, path and query.
fn parse(head: &str) -> HttpRequest {
    let mut first = head.lines().next().unwrap().split(' ');
    let method = first.next().unwrap().to_string();
    let target = first.next().unwrap();
    let (path, query) = target.split_once('?').unwrap_or((target, ""));
    let query = query
        .split('&')
        .filter_map(|pair| pair.split_once('='))
        .map(|(name, value)| (name.to_string(), value.to_string()))
        .collect();
    HttpRequest {
        method,
        path: path.to_string(),
        query,
        body: String::new(),
    }
}
