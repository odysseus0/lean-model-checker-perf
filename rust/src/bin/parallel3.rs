use std::time::Instant;

#[inline(always)]
fn hash(x: u64) -> u64 {
    let h = x.wrapping_mul(0x9E3779B97F4A7C15);
    h ^ (h >> 29)
}

#[inline(always)]
fn shard_of(k: usize, s: u64) -> usize {
    ((hash(s) >> 40) as usize) % k
}

struct Table {
    slots: Vec<u64>,
    has_sentinel: bool,
}

impl Table {
    const EMPTY: u64 = u64::MAX;

    fn new(cap: usize) -> Self {
        Table { slots: vec![Self::EMPTY; cap], has_sentinel: false }
    }

    #[inline(always)]
    fn insert(&mut self, k: u64) -> bool {
        if k == Self::EMPTY {
            let fresh = !self.has_sentinel;
            self.has_sentinel = true;
            return fresh;
        }
        let mask = self.slots.len() - 1;
        let mut i = hash(k) as usize & mask;
        loop {
            let v = self.slots[i];
            if v == Self::EMPTY {
                self.slots[i] = k;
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

fn expand(n: u64, pc_mask: u64, k: usize, chunk: &[u64]) -> (Vec<Vec<u64>>, usize, usize) {
    let mut bufs = vec![Vec::new(); k];
    let mut batch = [0u64; BATCH];
    let limit = BATCH - n as usize;
    let (mut transitions, mut violations) = (0usize, 0usize);
    let mut j = 0;
    while j < chunk.len() {
        let mut len = 0usize;
        while j < chunk.len() && len < limit {
            let s = chunk[j];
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
            bufs[shard_of(k, t)].push(t);
        }
    }
    (bufs, transitions, violations)
}

fn insert_all(table: &mut Table, inputs: &[&[u64]]) -> (Vec<u64>, u64) {
    assert!(table.slots.len().is_power_of_two());
    let mut next = Vec::new();
    let mut acc = 0u64;
    for input in inputs {
        for block in input.chunks(BATCH) {
            for &t in block {
                acc ^= table.slots[hash(t) as usize & (table.slots.len() - 1)];
            }
            for &t in block {
                if table.insert(t) {
                    next.push(t);
                }
            }
        }
    }
    (next, acc)
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n: u64 = a.get(1).map(|x| x.parse().unwrap()).unwrap_or(5);
    let cap_bits: u32 = a.get(2).map(|x| x.parse().unwrap()).unwrap_or(22);
    let k: usize = a.get(3).map(|x| x.parse().unwrap()).unwrap_or(1);
    let pc_mask = (0..n).fold(0u64, |acc, i| acc | (1 << (5 * i)));
    let t0 = Instant::now();
    let shard_cap = ((1usize << cap_bits) / k).next_power_of_two();
    let shard_cap = if shard_cap > (1usize << cap_bits) / k { shard_cap / 2 } else { shard_cap };
    let mut tables: Vec<Table> = (0..k).map(|_| Table::new(shard_cap)).collect();
    tables[shard_of(k, 0)].insert(0);
    let mut count = 1usize;
    let mut transitions = 0usize;
    let mut violations = 0usize;
    let mut acc = 0u64;
    let mut frontier = vec![0u64];
    while !frontier.is_empty() {
        let slice = frontier.len().div_ceil(k);
        let outs: Vec<(Vec<Vec<u64>>, usize, usize)> = std::thread::scope(|sc| {
            let hs: Vec<_> = frontier
                .chunks(slice.max(1))
                .map(|chunk| sc.spawn(move || expand(n, pc_mask, k, chunk)))
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for o in &outs {
            transitions += o.1;
            violations += o.2;
        }
        let nexts: Vec<(Vec<u64>, u64)> = std::thread::scope(|sc| {
            let outs = &outs;
            let hs: Vec<_> = tables
                .iter_mut()
                .enumerate()
                .map(|(j, tbl)| {
                    sc.spawn(move || {
                        let inputs: Vec<&[u64]> = outs.iter().map(|o| o.0.get(j).map_or(&[][..], Vec::as_slice)).collect();
                        insert_all(tbl, &inputs)
                    })
                })
                .collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        frontier = nexts.iter().flat_map(|x| x.0.iter().copied()).collect();
        acc = nexts.iter().fold(acc, |a, x| a ^ x.1);
        count += frontier.len();
    }
    let dt = t0.elapsed().as_secs_f64();
    if count == 0 && acc == 1 {
        println!();
    }
    println!(
        "n={} states={} transitions={} violations={} k={} time={:.3}s ns_per_state={:.1}",
        n, count, transitions, violations, k, dt, dt * 1e9 / count as f64
    );
}
