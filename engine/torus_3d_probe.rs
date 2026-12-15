// Ultra-fast 16-core Rust ILS for 2D & 3D abelian group reducibility M(G) (Dossier Point 22).
// Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
// SPDX-License-Identifier: Apache-2.0
use std::time::Instant;

struct Group {
    dims: Vec<usize>,
    n: usize,
    mid_pairs: Vec<Vec<(usize, usize)>>,
}

impl Group {
    fn new(dims: Vec<usize>) -> Self {
        let n: usize = dims.iter().product();
        let d = dims.len();
        let decode = |mut idx: usize| -> Vec<usize> {
            let mut c = vec![0; d];
            for i in (0..d).rev() { c[i] = idx % dims[i]; idx /= dims[i]; }
            c
        };
        let encode = |c: &[usize]| -> usize {
            let mut idx = 0;
            for i in 0..d { idx = idx * dims[i] + c[i]; }
            idx
        };
        let mut mid_pairs = vec![Vec::new(); n];
        for v in 0..n {
            let cv = decode(v);
            for u in 0..n {
                if u == v { continue; }
                let cu = decode(u);
                let mut cw = vec![0; d];
                for i in 0..d { cw[i] = (2 * cv[i] + dims[i] - cu[i]) % dims[i]; }
                let w = encode(&cw);
                if u < w && w != v {
                    mid_pairs[v].push((u, w));
                }
            }
        }
        Group { dims, n, mid_pairs }
    }

    fn is_reducible(&self, active_in: &[bool]) -> bool {
        let mut cur = active_in.to_vec();
        let mut alive: Vec<usize> = (0..self.n).filter(|&i| cur[i]).collect();
        while !alive.is_empty() {
            let mut next_alive = Vec::with_capacity(alive.len());
            for &v in &alive {
                let mut blocked = false;
                for &(u, w) in &self.mid_pairs[v] {
                    if cur[u] && cur[w] { blocked = true; break; }
                }
                if blocked { next_alive.push(v); }
            }
            if next_alive.len() == alive.len() { return false; }
            for &v in &alive { cur[v] = false; }
            for &v in &next_alive { cur[v] = true; }
            alive = next_alive;
        }
        true
    }
}

fn ils_group(dims: Vec<usize>, trials: usize) {
    let g = Group::new(dims.clone());
    let n = g.n;
    let best_all = std::sync::atomic::AtomicUsize::new(0);
    let n_threads = std::thread::available_parallelism().map(|x| x.get()).unwrap_or(8);
    let per = (trials + n_threads - 1) / n_threads;
    let t0 = Instant::now();
    std::thread::scope(|s| {
        for tid in 0..n_threads {
            let g_ref = &g;
            let best_ref = &best_all;
            s.spawn(move || {
                let mut rng = 0x9E3779B97F4A7C15u64 ^ ((tid as u64 + 1) * 0xBF58476D1CE4E5B9);
                let mut next_u64 = || -> u64 {
                    rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; rng
                };
                for _ in 0..per {
                    let mut cur = vec![false; n];
                    let mut size = 0usize;
                    let mut order: Vec<usize> = (0..n).collect();
                    // Greedy random fill
                    for i in (1..n).rev() {
                        let j = (next_u64() as usize) % (i + 1);
                        order.swap(i, j);
                    }
                    for &v in &order {
                        cur[v] = true;
                        if g_ref.is_reducible(&cur) { size += 1; } else { cur[v] = false; }
                    }
                    // Local search (1-out 2-in)
                    for _step in 0..80 {
                        let mut improved = false;
                        let in_pts: Vec<usize> = (0..n).filter(|&i| cur[i]).collect();
                        let out_pts: Vec<usize> = (0..n).filter(|&i| !cur[i]).collect();
                        for _ in 0..30 {
                            if in_pts.is_empty() || out_pts.len() < 2 { break; }
                            let r = in_pts[(next_u64() as usize) % in_pts.len()];
                            cur[r] = false;
                            let a = out_pts[(next_u64() as usize) % out_pts.len()];
                            cur[a] = true;
                            if g_ref.is_reducible(&cur) {
                                // Try adding a second point!
                                let mut added2 = false;
                                for _ in 0..20 {
                                    let b = out_pts[(next_u64() as usize) % out_pts.len()];
                                    if b == a { continue; }
                                    cur[b] = true;
                                    if g_ref.is_reducible(&cur) { size += 1; added2 = true; improved = true; break; }
                                    cur[b] = false;
                                }
                                if added2 { break; }
                                // Keep 1-for-1 swap with 30% prob
                                if (next_u64() & 3) == 0 { break; }
                                cur[a] = false; cur[r] = true;
                            } else {
                                cur[a] = false; cur[r] = true;
                            }
                        }
                        if !improved { break; }
                    }
                    best_ref.fetch_max(size, std::sync::atomic::Ordering::Relaxed);
                }
            });
        }
    });
    let b = best_all.load(std::sync::atomic::Ordering::Relaxed);
    println!("Group {:14?} (n={:3}): LB >= {:3} ({:.6})  [25/81=0.308642, 9/25=0.360000] ({:.2}s)",
        dims, n, b, b as f64 / n as f64, t0.elapsed().as_secs_f64());
}

fn main() {
    for (dims, tr) in [
        (vec![3, 3, 3], 400),
        (vec![3, 3, 5], 400),
        (vec![3, 3, 7], 300),
        (vec![3, 5, 5], 300),
        (vec![3, 3, 9], 300),
        (vec![3, 3, 15], 160),
        (vec![5, 5, 5], 160),
        (vec![3, 9], 400),
        (vec![9, 9], 300),
        (vec![3, 15], 400),
        (vec![5, 15], 300),
    ] {
        ils_group(dims, tr);
    }
}
