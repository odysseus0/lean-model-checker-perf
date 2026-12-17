use std::time::Instant;

#[inline(always)]
fn hash(x: u64) -> u64 {
    let h = x.wrapping_mul(0x9E3779B97F4A7C15);
    h ^ (h >> 29)
}

struct Table {
    slots: Vec<u64>,
    has_sentinel: bool,
    count: usize,
}

impl Table {
    const EMPTY: u64 = u64::MAX;

    fn new(cap_bits: u32) -> Self {
        let cap = 1usize << cap_bits;
        Table { slots: vec![Self::EMPTY; cap], has_sentinel: false, count: 0 }
    }

    #[inline(always)]
    fn insert(&mut self, k: u64) -> bool {
        if k == Self::EMPTY {
            let fresh = !self.has_sentinel;
            self.has_sentinel = true;
            self.count += fresh as usize;
            return fresh;
        }
        let mask = self.slots.len() - 1;
        let mut i = hash(k) as usize & mask;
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
            i = (i + 1) & mask;
        }
    }
}

const BATCH: usize = 256;

#[inline(always)]
fn two_critical(pc_mask: u64, s: u64) -> bool {
    let m = s & (s >> 1) & pc_mask;
    m & m.wrapping_sub(1) != 0
}

#[inline(always)]
fn successor(n: u64, pc_mask: u64, s: u64, i: u64) -> (u64, u64) {
    let sh = 5 * i;
    let pc = (s >> sh) & 3;
    let l = (s >> (sh + 2)) & 7;
    let vsh = (5 * n).wrapping_add(3u64.wrapping_mul(l.wrapping_sub(1))) & 63;
    let vic = (s >> vsh) & 7;
    let others = ((s >> 2) & (pc_mask * 7)) & !(7 << sh);
    let conflict = (others.wrapping_add(pc_mask.wrapping_mul(8u64.wrapping_sub(l)))) & (pc_mask << 3);
    let not_pc2_or_vic = (pc ^ 2) | (vic ^ i);
    let blocked = (not_pc2_or_vic.wrapping_sub(1) & 0u64.wrapping_sub(conflict)) >> 63;
    let t_clear = s & !(31 << sh);
    let t_inc = t_clear | ((((l + 1) << 2) | 1) << sh);
    let t1 = ((s & !(7 << vsh)) | (i << vsh)) ^ (3 << sh);
    let t2 = if l == n - 1 { s | (3 << sh) } else { t_inc };
    let t03 = if pc == 0 { t_inc } else { t_clear };
    let t12 = if pc == 1 { t1 } else { t2 };
    let t = if (pc ^ (pc >> 1)) & 1 == 0 { t03 } else { t12 };
    (t, blocked)
}

fn main() {
    let n: u64 = std::env::args().nth(1).map(|a| a.parse().unwrap()).unwrap_or(5);
    let cap_bits: u32 = std::env::args().nth(2).map(|a| a.parse().unwrap()).unwrap_or(26);
    let pc_mask = (0..n).fold(0u64, |acc, i| acc | (1 << (5 * i)));
    let limit = BATCH - n as usize;
    let t0 = Instant::now();
    let mut table = Table::new(cap_bits);
    table.insert(0);
    let mut frontier: Vec<u64> = Vec::with_capacity(8192);
    let mut next: Vec<u64> = Vec::with_capacity(8192);
    let mut batch = [0u64; BATCH];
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
                violations += two_critical(pc_mask, s) as usize;
                for i in 0..n {
                    let (t, blocked) = successor(n, pc_mask, s, i);
                    batch[len & (BATCH - 1)] = t;
                    len += 1 - blocked as usize;
                }
                j += 1;
            }
            transitions += len;
            for &t in &batch[..len] {
                acc ^= table.slots[hash(t) as usize & (table.slots.len() - 1)];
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
