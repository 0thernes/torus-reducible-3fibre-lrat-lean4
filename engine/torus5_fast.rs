// Ultra-fast multi-threaded exact 3-fibre obstruction solver for Z/3 x (Z/5)^2 (Dossier Point 22).
// Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
// SPDX-License-Identifier: Apache-2.0
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

fn build_mid_pairs_z5() -> [[(u8, u8); 12]; 25] {
    let mut out = [[(0u8, 0u8); 12]; 25];
    for x in 0..5usize {
        for y in 0..5usize {
            let v = x * 5 + y;
            let mut k = 0;
            for dx in 0..5usize {
                for dy in 0..5usize {
                    if dx == 0 && dy == 0 { continue; }
                    let u = (((x + dx) % 5) * 5 + ((y + dy) % 5)) as u8;
                    let w = (((x + 5 - dx) % 5) * 5 + ((y + 5 - dy) % 5)) as u8;
                    if u < w { out[v][k] = (u, w); k += 1; }
                }
            }
        }
    }
    out
}

// cross_tbl[v][u] = 2v - u mod 5
fn build_cross_tbl() -> [[u8; 25]; 25] {
    let mut out = [[0u8; 25]; 25];
    for vx in 0..5usize {
        for vy in 0..5usize {
            let v = vx * 5 + vy;
            for ux in 0..5usize {
                for uy in 0..5usize {
                    let u = ux * 5 + uy;
                    out[v][u] = (((2 * vx + 5 - ux) % 5) * 5 + ((2 * vy + 5 - uy) % 5)) as u8;
                }
            }
        }
    }
    out
}

#[inline]
fn blocked_in_z5(mask: u32, mp: &[[(u8, u8); 12]; 25]) -> u32 {
    let mut blk = 0u32;
    let mut rem = mask;
    while rem != 0 {
        let v = rem.trailing_zeros() as usize;
        rem &= rem - 1;
        for &(u, w) in &mp[v] {
            if ((mask >> u) & 1) != 0 && ((mask >> w) & 1) != 0 {
                blk |= 1u32 << v;
                break;
            }
        }
    }
    blk
}

#[inline]
fn is_reducible_z5(mut mask: u32, mp: &[[(u8, u8); 12]; 25]) -> bool {
    while mask != 0 {
        let blk = blocked_in_z5(mask, mp);
        if blk == mask { return false; }
        mask = blk;
    }
    true
}

// Fast 3-fibre check using precomputed first-round bitmasks (c01, c10, blk2_from_01, blk0_in, blk1_in)!
#[inline]
fn is_reducible_3fibres_fast(
    f0: u32, f1: u32, f2: u32,
    blk0_in: u32, blk1_in: u32,
    c01: &[u32; 25], c10: &[u32; 25],
    blk2_from_01: u32,
    blk2_in: u32,
    mp: &[[(u8, u8); 12]; 25],
    ct: &[[u8; 25]; 25],
) -> bool {
    // Round 0 O(1) check!
    // Point v in f2 is blocked iff v in blk2_in OR v in blk2_from_01:
    let b2_0 = (blk2_in | blk2_from_01) & f2;
    let mut b0_0 = blk0_in;
    let mut rem = f0 & !blk0_in;
    while rem != 0 {
        let v = rem.trailing_zeros() as usize;
        rem &= rem - 1;
        if (f2 & c01[v]) != 0 { b0_0 |= 1u32 << v; }
    }
    let mut b1_0 = blk1_in;
    let mut rem = f1 & !blk1_in;
    while rem != 0 {
        let v = rem.trailing_zeros() as usize;
        rem &= rem - 1;
        if (f2 & c10[v]) != 0 { b1_0 |= 1u32 << v; }
    }
    if b0_0 == f0 && b1_0 == f1 && b2_0 == f2 {
        return false; // Immediately dead at Round 0 (catches >98% of cases in ~20ns!)
    }

    // Subsequent rounds (rare survivors!)
    let (mut m0, mut m1, mut m2) = (b0_0, b1_0, b2_0);
    loop {
        if (m0 | m1 | m2) == 0 { return true; }
        let mut nb0 = blocked_in_z5(m0, mp);
        let mut nb1 = blocked_in_z5(m1, mp);
        let mut nb2 = blocked_in_z5(m2, mp);
        if m1 != 0 && m2 != 0 {
            let mut r = m0 & !nb0;
            while r != 0 {
                let v = r.trailing_zeros() as usize; r &= r - 1;
                let mut urem = m1;
                while urem != 0 {
                    let u = urem.trailing_zeros() as usize; urem &= urem - 1;
                    if ((m2 >> ct[v][u]) & 1) != 0 { nb0 |= 1u32 << v; break; }
                }
            }
        }
        if m0 != 0 && m2 != 0 {
            let mut r = m1 & !nb1;
            while r != 0 {
                let v = r.trailing_zeros() as usize; r &= r - 1;
                let mut urem = m0;
                while urem != 0 {
                    let u = urem.trailing_zeros() as usize; urem &= urem - 1;
                    if ((m2 >> ct[v][u]) & 1) != 0 { nb1 |= 1u32 << v; break; }
                }
            }
        }
        if m0 != 0 && m1 != 0 {
            let mut r = m2 & !nb2;
            while r != 0 {
                let v = r.trailing_zeros() as usize; r &= r - 1;
                let mut urem = m0;
                while urem != 0 {
                    let u = urem.trailing_zeros() as usize; urem &= urem - 1;
                    if ((m1 >> ct[v][u]) & 1) != 0 { nb2 |= 1u32 << v; break; }
                }
            }
        }
        if nb0 == m0 && nb1 == m1 && nb2 == m2 { return false; }
        m0 = nb0; m1 = nb1; m2 = nb2;
    }
}

fn build_gl2_5() -> Vec<[u8; 25]> {
    let mut perms = Vec::new();
    for a in 0..5usize {
        for b in 0..5usize {
            for c in 0..5usize {
                for d in 0..5usize {
                    if (a * d + 25 - b * c) % 5 == 0 { continue; }
                    let mut p = [0u8; 25];
                    for x in 0..5usize {
                        for y in 0..5usize {
                            p[x * 5 + y] = (((a * x + b * y) % 5) * 5 + ((c * x + d * y) % 5)) as u8;
                        }
                    }
                    perms.push(p);
                }
            }
        }
    }
    perms
}

#[inline]
fn apply_perm(mask: u32, p: &[u8; 25]) -> u32 {
    let mut out = 0u32;
    let mut rem = mask;
    while rem != 0 { let v = rem.trailing_zeros() as usize; rem &= rem - 1; out |= 1u32 << p[v]; }
    out
}

#[inline]
fn translate_mask(mask: u32, tx: usize, ty: usize) -> u32 {
    let mut out = 0u32;
    let mut rem = mask;
    while rem != 0 {
        let v = rem.trailing_zeros() as usize; rem &= rem - 1;
        out |= 1u32 << (((v / 5 + tx) % 5) * 5 + ((v % 5 + ty) % 5));
    }
    out
}

fn canonical_agl2_5(mask: u32, gl: &[[u8; 25]]) -> u32 {
    let mut best = u32::MAX;
    for tx in 0..5usize {
        for ty in 0..5usize {
            let tm = translate_mask(mask, tx, ty);
            if (tm & 1) == 0 { continue; }
            for p in gl {
                let q = apply_perm(tm, p);
                if q < best { best = q; }
            }
        }
    }
    best
}

fn next_comb(x: u32) -> u32 {
    let c = x & x.wrapping_neg();
    let r = x + c;
    (((r ^ x) >> 2) / c) | r
}

fn main() {
    let t0 = Instant::now();
    let mp = build_mid_pairs_z5();
    let ct = build_cross_tbl();
    let gl = build_gl2_5();

    let mut reds: HashMap<usize, Vec<(u32, u32)>> = HashMap::new(); // (mask, blk_in)
    for k in [10usize, 9, 8, 7] {
        let mut list = Vec::new();
        let mut x = (1u32 << k) - 1;
        let limit = 1u32 << 25;
        while x < limit {
            if is_reducible_z5(x, &mp) {
                list.push((x, blocked_in_z5(x, &mp)));
            }
            x = next_comb(x);
        }
        println!("Size {:2}: {:7} reducible sets in (Z/5)^2 ({:.2}s)", k, list.len(), t0.elapsed().as_secs_f64());
        reds.insert(k, list);
    }

    let mut orb10: Vec<u32> = reds[&10].iter().map(|&(m, _)| canonical_agl2_5(m, &gl)).collect::<HashSet<_>>().into_iter().collect();
    orb10.sort();
    let mut orb9: Vec<u32> = reds[&9].iter().map(|&(m, _)| canonical_agl2_5(m, &gl)).collect::<HashSet<_>>().into_iter().collect();
    orb9.sort();
    println!("Orbits: |orb10|={}, |orb9|={}", orb10.len(), orb9.len());

    let check_triple = |a: usize, b: usize, c: usize, orbs_a: &[u32]| {
        let t1 = Instant::now();
        let f1_list: Vec<(u32, u32)> = reds[&b].iter().copied().filter(|&(m, _)| (m & 1) != 0).collect();
        let f2_list: &[(u32, u32)] = &reds[&c];
        // Build unique (f0, f1) pairs mod Stab(f0) + shift
        let mut pairs: Vec<(u32, u32, u32, u32)> = Vec::new(); // (f0, blk0, f1, blk1)
        for &f0 in orbs_a {
            let blk0 = blocked_in_z5(f0, &mp);
            let mut stab = Vec::new();
            for tx in 0..5usize {
                for ty in 0..5usize {
                    let tm = translate_mask(f0, tx, ty);
                    for p in &gl {
                        if apply_perm(tm, p) == f0 { stab.push((tx, ty, p)); }
                    }
                }
            }
            let mut seen: HashSet<u32> = HashSet::new();
            for &(f1, blk1) in &f1_list {
                let mut best = u32::MAX;
                for &(tx, ty, p) in &stab {
                    let m = apply_perm(translate_mask(f1, tx, ty), p);
                    let mut rem = m;
                    while rem != 0 {
                        let v = rem.trailing_zeros() as usize; rem &= rem - 1;
                        let s = translate_mask(m, (5 - v / 5) % 5, (5 - v % 5) % 5);
                        if s < best { best = s; }
                    }
                }
                if seen.insert(best) {
                    pairs.push((f0, blk0, f1, blk1));
                }
            }
        }
        let n_pairs = pairs.len();
        let found = AtomicBool::new(false);
        let n_threads = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(8);
        let chunk = (n_pairs + n_threads - 1) / n_threads;
        let witness = std::sync::Mutex::new(None::<(u32, u32, u32)>);

        let found_ref = &found;
        let witness_ref = &witness;
        let mp_ref = &mp;
        let ct_ref = &ct;
        std::thread::scope(|s| {
            for ch in pairs.chunks(chunk.max(1)) {
                s.spawn(move || {
                    for &(f0, blk0, f1, blk1) in ch {
                        if found_ref.load(Ordering::Relaxed) { return; }
                        let mut c01 = [0u32; 25];
                        let mut r = f0 & !blk0;
                        while r != 0 {
                            let v = r.trailing_zeros() as usize; r &= r - 1;
                            let mut cm = 0u32;
                            let mut urem = f1;
                            while urem != 0 { let u = urem.trailing_zeros() as usize; urem &= urem - 1; cm |= 1u32 << ct_ref[v][u]; }
                            c01[v] = cm;
                        }
                        let mut c10 = [0u32; 25];
                        let mut r = f1 & !blk1;
                        while r != 0 {
                            let v = r.trailing_zeros() as usize; r &= r - 1;
                            let mut cm = 0u32;
                            let mut urem = f0;
                            while urem != 0 { let u = urem.trailing_zeros() as usize; urem &= urem - 1; cm |= 1u32 << ct_ref[v][u]; }
                            c10[v] = cm;
                        }
                        let mut blk2_from_01 = 0u32;
                        for v in 0..25usize {
                            let mut urem = f0;
                            while urem != 0 {
                                let u = urem.trailing_zeros() as usize; urem &= urem - 1;
                                if ((f1 >> ct_ref[v][u]) & 1) != 0 { blk2_from_01 |= 1u32 << v; break; }
                            }
                        }
                        for &(f2, blk2) in f2_list {
                            if is_reducible_3fibres_fast(f0, f1, f2, blk0, blk1, &c01, &c10, blk2_from_01, blk2, mp_ref, ct_ref) {
                                found_ref.store(true, Ordering::Relaxed);
                                *witness_ref.lock().unwrap() = Some((f0, f1, f2));
                                return;
                            }
                        }
                    }
                });
            }
        });
        let w = *witness.lock().unwrap();
        println!("3-fibre ({:2},{:2},{:2}) [sum={:2}, pairs={:6}]: {} ({:.2}s)",
            a, b, c, a + b + c, n_pairs,
            if let Some((x, y, z)) = w { format!("EXISTS ({},{},{})", x, y, z) } else { "IMPOSSIBLE!!".to_string() },
            t1.elapsed().as_secs_f64());
    };

    check_triple(10, 10, 10, &orb10);
    check_triple(10, 10, 9, &orb10);
    check_triple(10, 10, 8, &orb10);
    check_triple(10, 10, 7, &orb10);
    check_triple(10, 9, 9, &orb10);
    check_triple(9, 9, 9, &orb9);
    check_triple(10, 9, 8, &orb10);
    check_triple(9, 9, 8, &orb9);
}
