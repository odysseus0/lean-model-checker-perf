use std::time::Instant;

#[inline(always)]
fn hash(x: u64) -> u64 {
    let h = x.wrapping_mul(0x9E3779B97F4A7C15);
    h ^ (h >> 29)
}

struct Table {
    slots: Vec<u64>,
    mask: usize,
    has_sentinel: bool,
    count: usize,
}

impl Table {
    const EMPTY: u64 = u64::MAX;

    fn new(cap_bits: u32) -> Self {
        let cap = 1usize << cap_bits;
        Table { slots: vec![Self::EMPTY; cap], mask: cap - 1, has_sentinel: false, count: 0 }
    }

    #[inline(always)]
    fn insert(&mut self, k: u64) -> bool {
        if k == Self::EMPTY {
            let fresh = !self.has_sentinel;
            self.has_sentinel = true;
            self.count += fresh as usize;
            return fresh;
        }
        let mut i = hash(k) as usize & self.mask;
        loop {
            let v = self.slots[i];
            if v == Self::EMPTY {
                self.slots[i] = k;
                self.count += 1;
                return true;
            }
            if v == k {
                return false;
            }
            i = (i + 1) & self.mask;
        }
    }
}

const BATCH: usize = 256;

#[inline(always)]
fn pc_of(s: u64, i: u64) -> u64 {
    (s >> (5 * i)) & 3
}

#[inline(always)]
fn level_of(s: u64, i: u64) -> u64 {
    (s >> (5 * i + 2)) & 7
}

#[inline(always)]
fn victim_of(n: u64, s: u64, l: u64) -> u64 {
    (s >> (5 * n + 3 * (l - 1))) & 7
}

#[inline(always)]
fn set_pc(s: u64, i: u64, v: u64) -> u64 {
    (s & !(3 << (5 * i))) | (v << (5 * i))
}

#[inline(always)]
fn set_level(s: u64, i: u64, v: u64) -> u64 {
    (s & !(7 << (5 * i + 2))) | (v << (5 * i + 2))
}

#[inline(always)]
fn set_victim(n: u64, s: u64, l: u64, v: u64) -> u64 {
    let sh = 5 * n + 3 * (l - 1);
    (s & !(7 << sh)) | (v << sh)
}

#[inline(always)]
fn two_critical(n: u64, s: u64) -> bool {
    (0..n).filter(|&i| pc_of(s, i) == 3).count() > 1
}

#[inline(always)]
fn conflict(n: u64, s: u64, i: u64, l: u64) -> bool {
    (0..n).any(|k| k != i && level_of(s, k) >= l)
}

#[inline(always)]
fn successor(n: u64, s: u64, i: u64) -> Option<u64> {
    match pc_of(s, i) {
        0 => Some(set_pc(set_level(s, i, 1), i, 1)),
        1 => Some(set_pc(set_victim(n, s, level_of(s, i), i), i, 2)),
        2 => {
            let l = level_of(s, i);
            if conflict(n, s, i, l) && victim_of(n, s, l) == i {
                None
            } else if l == n - 1 {
                Some(set_pc(s, i, 3))
            } else {
                Some(set_pc(set_level(s, i, l + 1), i, 1))
            }
        }
        _ => Some(set_pc(set_level(s, i, 0), i, 0)),
    }
}

fn main() {
    let n: u64 = std::env::args().nth(1).map(|a| a.parse().unwrap()).unwrap_or(5);
    let cap_bits: u32 = std::env::args().nth(2).map(|a| a.parse().unwrap()).unwrap_or(26);
    let limit = BATCH - n as usize;
    let t0 = Instant::now();
    let mut table = Table::new(cap_bits);
    table.insert(0);
    let mut frontier: Vec<u64> = Vec::with_capacity(8192);
    let mut next: Vec<u64> = Vec::with_capacity(8192);
    let mut batch = vec![0u64; BATCH];
    frontier.push(0);
    let mut transitions = 0usize;
    let mut violations = 0usize;
    let mut acc = 0u64;
    while !frontier.is_empty() {
        let mut j = 0;
        while j < frontier.len() {
            let mut len = 0usize;
            while j < frontier.len() && len < limit {
                let s = frontier[j];
                violations += two_critical(n, s) as usize;
                for i in 0..n {
                    if let Some(t) = successor(n, s, i) {
                        batch[len] = t;
                        len += 1;
                    }
                }
                j += 1;
            }
            transitions += len;
            for &t in &batch[..len] {
                acc ^= table.slots[hash(t) as usize & table.mask];
            }
            for &t in &batch[..len] {
                if table.insert(t) {
                    next.push(t);
                }
            }
        }
        std::mem::swap(&mut frontier, &mut next);
        next.clear();
    }
    let dt = t0.elapsed().as_secs_f64();
    let count = table.count;
    if count == 0 && acc == 1 {
        println!();
    }
    println!(
        "n={} states={} transitions={} violations={} time={:.3}s ns_per_state={:.1}",
        n, count, transitions, violations, dt, dt * 1e9 / count as f64
    );
}
