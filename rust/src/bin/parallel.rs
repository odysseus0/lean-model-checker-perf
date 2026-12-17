use std::time::Instant;

#[inline(always)]
fn hash(x: u64) -> u64 { let h = x.wrapping_mul(0x9E3779B97F4A7C15); h ^ (h >> 29) }
#[inline(always)] fn pc(s: u64, i: u32) -> u64 { (s >> (5 * i)) & 3 }
#[inline(always)] fn level(s: u64, i: u32) -> u64 { (s >> (5 * i + 2)) & 7 }
#[inline(always)] fn victim(n: u32, s: u64, l: u64) -> u64 { (s >> (5 * n as u64 + 3 * (l - 1))) & 7 }
#[inline(always)] fn set_pc(s: u64, i: u32, v: u64) -> u64 { (s & !(3 << (5 * i))) | (v << (5 * i)) }
#[inline(always)] fn set_level(s: u64, i: u32, v: u64) -> u64 { (s & !(7 << (5 * i + 2))) | (v << (5 * i + 2)) }
#[inline(always)] fn set_victim(n: u32, s: u64, l: u64, v: u64) -> u64 {
    let sh = 5 * n as u64 + 3 * (l - 1);
    (s & !(7 << sh)) | (v << sh)
}
#[inline(always)] fn shard_of(k: usize, s: u64) -> usize { ((hash(s) >> 40) as usize) % k }

struct Table { slots: Vec<u64>, mask: usize }
impl Table {
    fn insert(&mut self, s: u64) -> bool {
        let key = s + 1;
        let mut i = (hash(s) as usize) & self.mask;
        loop {
            let v = self.slots[i];
            if v == 0 { self.slots[i] = key; return true; }
            if v == key { return false; }
            i = (i + 1) & self.mask;
        }
    }
}

fn expand(n: u32, k: usize, s: u64, bufs: &mut [Vec<u64>], transitions: &mut usize) {
    for i in 0..n {
        let t = match pc(s, i) {
            0 => Some(set_pc(set_level(s, i, 1), i, 1)),
            1 => { let l = level(s, i); Some(set_pc(set_victim(n, s, l, i as u64), i, 2)) }
            2 => {
                let l = level(s, i);
                let mut conflict = false;
                for q in 0..n { if q != i && level(s, q) >= l { conflict = true; break; } }
                if conflict && victim(n, s, l) == i as u64 { None }
                else if l as u32 == n - 1 { Some(set_pc(s, i, 3)) }
                else { Some(set_pc(set_level(s, i, l + 1), i, 1)) }
            }
            _ => Some(set_pc(set_level(s, i, 0), i, 0)),
        };
        if let Some(t) = t { *transitions += 1; bufs[shard_of(k, t)].push(t); }
    }
}

fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n: u32 = a.get(1).map(|x| x.parse().unwrap()).unwrap_or(5);
    let cap_bits: u32 = a.get(2).map(|x| x.parse().unwrap()).unwrap_or(22);
    let k: usize = a.get(3).map(|x| x.parse().unwrap()).unwrap_or(1);
    let t0 = Instant::now();
    let shard_cap = ((1usize << cap_bits) / k).next_power_of_two();
    let shard_cap = if shard_cap > (1usize << cap_bits) / k { shard_cap / 2 } else { shard_cap };
    let mut tables: Vec<Table> = (0..k).map(|_| Table { slots: vec![0; shard_cap], mask: shard_cap - 1 }).collect();
    tables[shard_of(k, 0)].insert(0);
    let mut count = 1usize;
    let mut transitions = 0usize;
    let mut violations = 0usize;
    let mut frontier = vec![0u64];
    while !frontier.is_empty() {
        let slice = (frontier.len() + k - 1) / k;
        let outs: Vec<(Vec<Vec<u64>>, usize, usize)> = std::thread::scope(|sc| {
            let hs: Vec<_> = frontier.chunks(slice.max(1)).map(|chunk| sc.spawn(move || {
                let mut bufs = vec![Vec::new(); k];
                let (mut tr, mut viol) = (0usize, 0usize);
                for &s in chunk {
                    let crit = (0..n).filter(|&i| pc(s, i) == 3).count();
                    if crit > 1 { viol += 1; }
                    expand(n, k, s, &mut bufs, &mut tr);
                }
                (bufs, tr, viol)
            })).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        for o in &outs { transitions += o.1; violations += o.2; }
        let nexts: Vec<Vec<u64>> = std::thread::scope(|sc| {
            let outs = &outs;
            let hs: Vec<_> = tables.iter_mut().enumerate().map(|(j, tbl)| sc.spawn(move || {
                let mut next = Vec::new();
                for o in outs { for &t in &o.0[j] { if tbl.insert(t) { next.push(t); } } }
                next
            })).collect();
            hs.into_iter().map(|h| h.join().unwrap()).collect()
        });
        frontier = nexts.concat();
        count += frontier.len();
    }
    let dt = t0.elapsed().as_secs_f64();
    println!("n={} states={} transitions={} violations={} k={} time={:.3}s ns_per_state={:.1}", n, count, transitions, violations, k, dt, dt * 1e9 / count as f64);
}
