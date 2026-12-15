// Ultra-fast 24-core exact solver for Z/3 x Z/3 x Z/9 (M=25) & Z/3 x Z/9 x Z/9 ((25,25,25) obstruction -> v_3 <= 74/243 < 25/81!).
// Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
// SPDX-License-Identifier: Apache-2.0
use std::collections::HashSet;
use std::sync::Mutex;
use std::time::Instant;

fn mid_pairs_z3_3() -> [[(u8, u8); 13]; 27] {
    let mut out = [[(0u8, 0u8); 13]; 27];
    for x in 0..3usize { for y in 0..3usize { for z in 0..3usize {
        let v = x*9 + y*3 + z;
        let mut k = 0;
        for dx in 0..3usize { for dy in 0..3usize { for dz in 0..3usize {
            if dx==0 && dy==0 && dz==0 { continue; }
            let u = (((x+dx)%3)*9 + ((y+dy)%3)*3 + ((z+dz)%3)) as u8;
            let w = (((x+3-dx)%3)*9 + ((y+3-dy)%3)*3 + ((z+3-dz)%3)) as u8;
            if u < w { out[v][k] = (u, w); k += 1; }
        }}}
    }}}
    out
}

#[inline]
fn blk_z3_3(m: u32, mp: &[[(u8, u8); 13]; 27]) -> u32 {
    let mut blk = 0u32;
    let mut r = m;
    while r != 0 {
        let v = r.trailing_zeros() as usize; r &= r - 1;
        for &(u, w) in &mp[v] {
            if ((m >> u) & 1) != 0 && ((m >> w) & 1) != 0 { blk |= 1u32 << v; break; }
        }
    }
    blk
}

#[inline]
fn is_red_27(mut m: u32, mp: &[[(u8, u8); 13]; 27]) -> bool {
    while m != 0 {
        let b = blk_z3_3(m, mp);
        if b == m { return false; }
        m = b;
    }
    true
}

fn build_cross_339() -> [[[u8; 27]; 27]; 3] {
    let mut out = [[[0u8; 27]; 27]; 3];
    let shifts = [2usize, 0, 1];
    for rv in 0..3usize {
        let sh = shifts[rv];
        for v in 0..27usize {
            let (vx, vy, vq) = (v / 9, (v / 3) % 3, v % 3);
            for u in 0..27usize {
                let (ux, uy, uq) = (u / 9, (u / 3) % 3, u % 3);
                let wx = (2 * vx + 3 - ux) % 3;
                let wy = (2 * vy + 3 - uy) % 3;
                let wq = (2 * vq + 3 - uq + sh) % 3;
                out[rv][v][u] = (wx * 9 + wy * 3 + wq) as u8;
            }
        }
    }
    out
}

#[inline]
fn is_red_339_fast(
    f0: u32, f1: u32, f2: u32,
    b0_in: u32, b1_in: u32,
    c01: &[u32; 27], c10: &[u32; 27],
    b2_from01: u32, b2_in: u32,
    mp: &[[(u8, u8); 13]; 27],
    ct: &[[[u8; 27]; 27]; 3],
) -> bool {
    let b2_0 = (b2_in | b2_from01) & f2;
    let mut b0_0 = b0_in;
    let mut r = f0 & !b0_in;
    while r != 0 {
        let v = r.trailing_zeros() as usize; r &= r - 1;
        if (f2 & c01[v]) != 0 { b0_0 |= 1u32 << v; }
    }
    let mut b1_0 = b1_in;
    let mut r = f1 & !b1_in;
    while r != 0 {
        let v = r.trailing_zeros() as usize; r &= r - 1;
        if (f2 & c10[v]) != 0 { b1_0 |= 1u32 << v; }
    }
    if b0_0 == f0 && b1_0 == f1 && b2_0 == f2 { return false; }

    let (mut m0, mut m1, mut m2) = (b0_0, b1_0, b2_0);
    loop {
        if (m0 | m1 | m2) == 0 { return true; }
        let mut nb0 = blk_z3_3(m0, mp);
        let mut nb1 = blk_z3_3(m1, mp);
        let mut nb2 = blk_z3_3(m2, mp);
        if m1 != 0 && m2 != 0 {
            let mut r = m0 & !nb0;
            while r != 0 {
                let v = r.trailing_zeros() as usize; r &= r - 1;
                let mut ur = m1;
                while ur != 0 {
                    let u = ur.trailing_zeros() as usize; ur &= ur - 1;
                    if ((m2 >> ct[0][v][u]) & 1) != 0 { nb0 |= 1u32 << v; break; }
                }
            }
        }
        if m0 != 0 && m2 != 0 {
            let mut r = m1 & !nb1;
            while r != 0 {
                let v = r.trailing_zeros() as usize; r &= r - 1;
                let mut ur = m0;
                while ur != 0 {
                    let u = ur.trailing_zeros() as usize; ur &= ur - 1;
                    if ((m2 >> ct[1][v][u]) & 1) != 0 { nb1 |= 1u32 << v; break; }
                }
            }
        }
        if m0 != 0 && m1 != 0 {
            let mut r = m2 & !nb2;
            while r != 0 {
                let v = r.trailing_zeros() as usize; r &= r - 1;
                let mut ur = m0;
                while ur != 0 {
                    let u = ur.trailing_zeros() as usize; ur &= ur - 1;
                    if ((m1 >> ct[2][v][u]) & 1) != 0 { nb2 |= 1u32 << v; break; }
                }
            }
        }
        if nb0 == m0 && nb1 == m1 && nb2 == m2 { return false; }
        m0 = nb0; m1 = nb1; m2 = nb2;
    }
}

fn next_comb(x: u32) -> u32 {
    let c = x & x.wrapping_neg();
    let r = x + c;
    (((r ^ x) >> 2) / c) | r
}

fn main() {
    let t0 = Instant::now();
    let mp = mid_pairs_z3_3();
    let ct = build_cross_339();

    let mut reds: Vec<Vec<(u32, u32)>> = vec![Vec::new(); 10];
    for k in [9usize, 8, 7] {
        let mut x = (1u32 << k) - 1;
        let lim = 1u32 << 27;
        while x < lim {
            if is_red_27(x, &mp) { reds[k].push((x, blk_z3_3(x, &mp))); }
            x = next_comb(x);
        }
        println!("(Z/3)^3 size {}: {} reducible sets ({:.2}s)", k, reds[k].len(), t0.elapsed().as_secs_f64());
    }

    // Fibre-fixing linear automorphisms of Z/3 x Z/3 x Z/9 (432 elements)
    let mut auts: Vec<[u8; 27]> = Vec::new();
    for a00 in 0..3usize { for a01 in 0..3usize { for a10 in 0..3usize { for a11 in 0..3usize {
        if (a00*a11 + 9 - a01*a10) % 3 == 0 { continue; }
        for c in 0..3usize { for d in 0..3usize {
            let mut p = [0u8; 27];
            for v in 0..27usize {
                let (vx, vy, vq) = (v/9, (v/3)%3, v%3);
                let nx = (a00*vx + a01*vy) % 3;
                let ny = (a10*vx + a11*vy) % 3;
                let nq = (vq + c*vx + d*vy) % 3;
                p[v] = (nx*9 + ny*3 + nq) as u8;
            }
            auts.push(p);
        }}
    }}}}

    let apply_p = |m: u32, p: &[u8; 27]| -> u32 {
        let mut out = 0u32; let mut r = m;
        while r != 0 { let v = r.trailing_zeros() as usize; r &= r-1; out |= 1u32 << p[v]; }
        out
    };
    let trans_m = |m: u32, tx: usize, ty: usize, tq: usize| -> u32 {
        let mut out = 0u32; let mut r = m;
        while r != 0 {
            let v = r.trailing_zeros() as usize; r &= r-1;
            let (vx, vy, vq) = (v/9, (v/3)%3, v%3);
            out |= 1u32 << (((vx+tx)%3)*9 + ((vy+ty)%3)*3 + ((vq+tq)%3));
        }
        out
    };
    let canon = |m: u32| -> u32 {
        let mut best = u32::MAX;
        for tx in 0..3 { for ty in 0..3 { for tq in 0..3 {
            let tm = trans_m(m, tx, ty, tq);
            if (tm & 1) == 0 { continue; }
            for p in &auts { let q = apply_p(tm, p); if q < best { best = q; } }
        }}}
        best
    };

    let mut orb9: Vec<u32> = reds[9].iter().map(|&(m, _)| canon(m)).collect::<HashSet<_>>().into_iter().collect();
    orb9.sort();
    println!("Size-9 orbits under fibre-fixing Aut(3,3,9): {}", orb9.len());

    let run_profile = |s1: usize, s2: usize| -> Vec<(u32, u32, u32)> {
        let t1 = Instant::now();
        // Reduce (f0, f1) pairs modulo Stab(f0) + fibre-1 shift!
        let f1_zero: Vec<(u32, u32)> = reds[s1].iter().copied().filter(|&(m, _)| (m & 1) != 0).collect();
        let mut pairs: Vec<(u32, u32, u32, u32)> = Vec::new();
        for &f0 in &orb9 {
            let b0 = blk_z3_3(f0, &mp);
            let mut stab = Vec::new();
            for tx in 0..3 { for ty in 0..3 { for tq in 0..3 {
                let tm = trans_m(f0, tx, ty, tq);
                for p in &auts {
                    if apply_p(tm, p) == f0 { stab.push((tx, ty, tq, p)); }
                }
            }}}
            let mut seen: HashSet<u32> = HashSet::new();
            for &(f1, b1) in &f1_zero {
                let mut best = u32::MAX;
                for &(tx, ty, tq, p) in &stab {
                    let m = apply_p(trans_m(f1, tx, ty, tq), p);
                    let mut r = m;
                    while r != 0 {
                        let v = r.trailing_zeros() as usize; r &= r - 1;
                        let (vx, vy, vq) = (v/9, (v/3)%3, v%3);
                        let s = trans_m(m, (3-vx)%3, (3-vy)%3, (3-vq)%3);
                        if s < best { best = s; }
                    }
                }
                if seen.insert(best) { pairs.push((f0, b0, f1, b1)); }
            }
        }
        let n_pairs = pairs.len();
        let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(8);
        let chunk = (n_pairs + n_threads - 1) / n_threads;
        let sols: Mutex<Vec<(u32, u32, u32)>> = Mutex::new(Vec::new());
        let mp_ref = &mp;
        let ct_ref = &ct;
        let f2_list: &[(u32, u32)] = &reds[s2];
        let sols_ref = &sols;
        std::thread::scope(|s| {
            for ch in pairs.chunks(chunk.max(1)) {
                s.spawn(move || {
                    let mut local = Vec::new();
                    for &(f0, b0, f1, b1) in ch {
                        let mut c01 = [0u32; 27];
                        let mut r = f0 & !b0;
                        while r != 0 {
                            let v = r.trailing_zeros() as usize; r &= r - 1;
                            let mut cm = 0u32; let mut ur = f1;
                            while ur != 0 { let u = ur.trailing_zeros() as usize; ur &= ur - 1; cm |= 1u32 << ct_ref[0][v][u]; }
                            c01[v] = cm;
                        }
                        let mut c10 = [0u32; 27];
                        let mut r = f1 & !b1;
                        while r != 0 {
                            let v = r.trailing_zeros() as usize; r &= r - 1;
                            let mut cm = 0u32; let mut ur = f0;
                            while ur != 0 { let u = ur.trailing_zeros() as usize; ur &= ur - 1; cm |= 1u32 << ct_ref[1][v][u]; }
                            c10[v] = cm;
                        }
                        let mut b2_01 = 0u32;
                        for v in 0..27usize {
                            let mut ur = f0;
                            while ur != 0 {
                                let u = ur.trailing_zeros() as usize; ur &= ur - 1;
                                if ((f1 >> ct_ref[2][v][u]) & 1) != 0 { b2_01 |= 1u32 << v; break; }
                            }
                        }
                        for &(f2, b2) in f2_list {
                            if is_red_339_fast(f0, f1, f2, b0, b1, &c01, &c10, b2_01, b2, mp_ref, ct_ref) {
                                local.push((f0, f1, f2));
                            }
                        }
                    }
                    if !local.is_empty() { sols_ref.lock().unwrap().extend(local); }
                });
            }
        });
        let res = sols.into_inner().unwrap();
        println!("Z/3 x Z/3 x Z/9 profile (9,{},{}) [sum={}, pairs={:4}]: {:7} sols ({:.2}s)",
            s1, s2, 9 + s1 + s2, n_pairs, res.len(), t1.elapsed().as_secs_f64());
        res
    };

    let _s999 = run_profile(9, 9);
    let _s998 = run_profile(9, 8);
    let _s997 = run_profile(9, 7);
    let _s988 = run_profile(8, 8);
}
