use std::fs::{File, OpenOptions};
use std::io::{BufRead, BufReader, Write};
use std::time::Instant;

fn send(cmd: &str) {
    let (Ok(ctl), Ok(ack)) = (std::env::var("LPB_PERF_CTL"), std::env::var("LPB_PERF_ACK")) else {
        return;
    };
    let mut c = OpenOptions::new().append(true).open(ctl).expect("perf control fifo");
    writeln!(c, "{cmd}").expect("perf control write");
    let mut reply = String::new();
    BufReader::new(File::open(ack).expect("perf ack fifo"))
        .read_line(&mut reply)
        .expect("perf ack read");
    assert_eq!(reply.trim(), "ack", "perf control: expected ack after {cmd}");
}

pub fn start() -> Instant {
    send("enable");
    Instant::now()
}

pub fn stop(t0: Instant) -> f64 {
    let dt = t0.elapsed().as_secs_f64();
    send("disable");
    dt
}
