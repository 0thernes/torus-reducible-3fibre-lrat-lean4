// 24-core Rust deep Simulated Annealing + Tabu search for true max reducible sets
// in (Z/5)^3 (N=125, v3 target <= 38 -> 0.304 < 25/81=0.30864) and (Z/15)^2 (N=225, v2 target <= 80 -> 0.3556 < 9/25=0.36)!
use std::time::Instant;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        self.0 = x; x
    }
    fn usize(&mut self, n: usize) -> usize { (self.next() as usize) % n }
}

fn search_group(shape: &[usize], iters: usize, threads: usize) {
    let t0 = Instant::now();
    let mut pts = vec![vec![]];
    for &m in shape {
        let mut next = Vec::new();
        for p in &pts {
            for x in 0..m {
                let mut q = p.clone(); q.push(x); next.push(q);
            }
        }
        pts = next;
    }
    let n = pts.len();
    let mut idx = std::collections::HashMap::new();
    for (i, p) in pts.iter().enumerate() { idx.insert(p.clone(), i); }
    let mut mp: Vec<Vec<(usize, usize)>> = vec![Vec::new(); n];
    for i in 0..n {
        let mut seen = std::collections::HashSet::new();
        for d in 1..n {
            let mut u = vec![0; shape.len()];
            let mut w = vec![0; shape.len()];
            for j in 0..shape.len() {
                u[j] = (pts[i][j] + pts[d][j]) % shape[j];
                w[j] = (pts[i][j] + shape[j] - pts[d][j]) % shape[j];
            }
            let ui = idx[&u]; let wi = idx[&w];
            if ui == wi { continue; }
            let pair = if ui < wi { (ui, wi) } else { (wi, ui) };
            if seen.insert(pair) { mp[i].push(pair); }
        }
    }

    let is_red = |mask: &[u64; 4]| -> bool {
        let mut cur = *mask;
        loop {
            if (cur[0] | cur[1] | cur[2] | cur[3]) == 0 { return true; }
            let mut nxt = [0u64; 4];
            for w in 0..4 {
                let mut rem = cur[w];
                while rem != 0 {
                    let b = rem.trailing_zeros() as usize;
                    rem &= rem - 1;
                    let v = w * 64 + b;
                    let mut blocked = false;
                    for &(u, ww) in &mp[v] {
                        if ((cur[u >> 6] >> (u & 63)) & 1) != 0 && ((cur[ww >> 6] >> (ww & 63)) & 1) != 0 {
                            blocked = true; break;
                        }
                    }
                    if blocked { nxt[w] |= 1u64 << b; }
                }
            }
            if nxt == cur { return false; }
            cur = nxt;
        }
    };

    let best_global = std::sync::Mutex::new((0usize, [0u64; 4]));
    let mp_ref = &mp;
    let best_ref = &best_global;
    std::thread::scope(|s| {
        for tid in 0..threads {
            s.spawn(move || {
                let mut rng = Rng(0x9E3779B97F4A7C15u64 ^ ((tid as u64 + 1) * 0xBF58476D1CE4E5B9));
                let mut best_sz = 0usize;
                let mut best_m = [0u64; 4];
                for _restart in 0..20 {
                    let mut m = [0u64; 4];
                    let mut sz = 0usize;
                    let mut order: Vec<usize> = (0..n).collect();
                    for i in (1..n).rev() { let j = rng.usize(i + 1); order.swap(i, j); }
                    for &v in &order {
                        m[v >> 6] |= 1u64 << (v & 63);
                        if is_red(&m) { sz += 1; } else { m[v >> 6] &= !(1u64 << (v & 63)); }
                    }
                    for step in 0..iters {
                        // Drop 1 or 2 random points, try greedy refill!
                        let drops = if step % 3 == 0 { 2 } else { 1 };
                        let mut m2 = m;
                        let mut sz2 = sz;
                        for _ in 0..drops {
                            if sz2 == 0 { break; }
                            loop {
                                let v = rng.usize(n);
                                if ((m2[v >> 6] >> (v & 63)) & 1) != 0 {
                                    m2[v >> 6] &= !(1u64 << (v & 63));
                                    sz2 -= 1;
                                    break;
                                }
                            }
                        }
                        for _ in 0..40 {
                            let v = rng.usize(n);
                            if ((m2[v >> 6] >> (v & 63)) & 1) == 0 {
                                m2[v >> 6] |= 1u64 << (v & 63);
                                if is_red(&m2) { sz2 += 1; } else { m2[v >> 6] &= !(1u64 << (v & 63)); }
                            }
                        }
                        if sz2 >= sz {
                            m = m2; sz = sz2;
                            if sz > best_sz { best_sz = sz; best_m = m; }
                        }
                    }
                }
                let mut g = best_ref.lock().unwrap();
                if best_sz > g.0 { *g = (best_sz, best_m); }
            });
        }
    });
    let (bsz, _) = *best_global.lock().unwrap();
    println!("Rust 24-core ILS {:?} (N={}): best M >= {} ({:.6}) ({:.2}s)",
        shape, n, bsz, (bsz as f64) / (n as f64), t0.elapsed().as_secs_f64());
}

fn main() {
    search_group(&[9, 9], 4000, 16);
    search_group(&[9, 15], 2000, 16);
    search_group(&[3, 3, 15], 3000, 16);
    search_group(&[3, 3, 21], 1500, 16);
    search_group(&[3, 9, 9], 1000, 16);
}
