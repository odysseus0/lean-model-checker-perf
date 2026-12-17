use std::time::Instant;

struct Layout { n: u32 }
impl Layout {
    fn pc(&self, s: u64, i: u32) -> u64 { (s >> (5 * i)) & 3 }
    fn level(&self, s: u64, i: u32) -> u64 { (s >> (5 * i + 2)) & 7 }
    fn victim(&self, s: u64, l: u64) -> u64 { (s >> (5 * self.n as u64 + 3 * (l - 1))) & 7 }
    fn set_pc(&self, s: u64, i: u32, v: u64) -> u64 { (s & !(3 << (5 * i))) | (v << (5 * i)) }
    fn set_level(&self, s: u64, i: u32, v: u64) -> u64 { (s & !(7 << (5 * i + 2))) | (v << (5 * i + 2)) }
    fn set_victim(&self, s: u64, l: u64, v: u64) -> u64 {
        let sh = 5 * self.n as u64 + 3 * (l - 1);
        (s & !(7 << sh)) | (v << sh)
    }
}

#[inline(always)]
fn hash(x: u64) -> u64 { let h = x.wrapping_mul(0x9E3779B97F4A7C15); h ^ (h >> 29) }

fn main() {
    let n: u32 = std::env::args().nth(1).map(|a| a.parse().unwrap()).unwrap_or(5);
    let lay = Layout { n };
    let cap_bits: u32 = std::env::args().nth(2).map(|a| a.parse().unwrap()).unwrap_or(26);
    let cap = 1usize << cap_bits;
    let mask = cap - 1;
    let mut table = vec![0u64; cap];
    let mut count = 0usize;
    let insert = |table: &mut Vec<u64>, count: &mut usize, s: u64| -> bool {
        let key = s + 1;
        let mut i = (hash(s) as usize) & mask;
        loop {
            let v = table[i];
            if v == 0 { table[i] = key; *count += 1; return true; }
            if v == key { return false; }
            i = (i + 1) & mask;
        }
    };
    let t0 = Instant::now();
    let init = 0u64;
    insert(&mut table, &mut count, init);
    let mut frontier = vec![init];
    let mut next = Vec::new();
    let mut transitions = 0usize;
    let mut violations = 0usize;
    while !frontier.is_empty() {
        for &s in &frontier {
            let mut crit = 0;
            for i in 0..n { if lay.pc(s, i) == 3 { crit += 1; } }
            if crit > 1 { violations += 1; }
            for i in 0..n {
                let pc = lay.pc(s, i);
                let t = match pc {
                    0 => Some(lay.set_pc(lay.set_level(s, i, 1), i, 1)),
                    1 => { let l = lay.level(s, i); Some(lay.set_pc(lay.set_victim(s, l, i as u64), i, 2)) }
                    2 => {
                        let l = lay.level(s, i);
                        let mut conflict = false;
                        for k in 0..n { if k != i && lay.level(s, k) >= l { conflict = true; break; } }
                        if conflict && lay.victim(s, l) == i as u64 { None }
                        else if l as u32 == n - 1 { Some(lay.set_pc(s, i, 3)) }
                        else { Some(lay.set_pc(lay.set_level(s, i, l + 1), i, 1)) }
                    }
                    _ => Some(lay.set_pc(lay.set_level(s, i, 0), i, 0)),
                };
                if let Some(t) = t {
                    transitions += 1;
                    if insert(&mut table, &mut count, t) { next.push(t); }
                }
            }
        }
        std::mem::swap(&mut frontier, &mut next);
        next.clear();
    }
    let dt = t0.elapsed().as_secs_f64();
    println!("n={} states={} transitions={} violations={} time={:.3}s ns_per_state={:.1}", n, count, transitions, violations, dt, dt * 1e9 / count as f64);
}
