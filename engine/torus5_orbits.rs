// Fast exact enumerator for reducible sets in (Z/5)^2 and 3-fibre obstructions in Z/3 x (Z/5)^2.
// Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
// SPDX-License-Identifier: Apache-2.0
use std::collections::{HashMap, HashSet};
use std::time::Instant;

// 25 points in (Z/5)^2 indexed as x*5 + y.
fn build_mid_pairs_z5() -> [[(u8, u8); 12]; 25] {
    let mut out = [[(0u8, 0u8); 12]; 25];
    for x in 0..5usize {
        for y in 0..5usize {
            let v = x * 5 + y;
            let mut k = 0;
            for dx in 0..5usize {
                for dy in 0..5usize {
                    if dx == 0 && dy == 0 { continue; }
                    let ux = (x + dx) % 5;
                    let uy = (y + dy) % 5;
                    let wx = (x + 5 - dx) % 5;
                    let wy = (y + 5 - dy) % 5;
                    let u = (ux * 5 + uy) as u8;
                    let w = (wx * 5 + wy) as u8;
                    if u < w {
                        out[v][k] = (u, w);
                        k += 1;
                    }
                }
            }
            assert_eq!(k, 12);
        }
    }
    out
}

// For cross-fibre midpoints: given v in F_a, all ordered pairs (u in F_b, w in F_c) with u + w = 2v mod 5.
// There are 25 such pairs (one for each u in (Z/5)^2, uniquely determining w = 2v - u mod 5!).
fn build_cross_map() -> [[u8; 25]; 25] {
    let mut out = [[0u8; 25]; 25];
    for vx in 0..5usize {
        for vy in 0..5usize {
            let v = vx * 5 + vy;
            for ux in 0..5usize {
                for uy in 0..5usize {
                    let u = ux * 5 + uy;
                    let wx = (2 * vx + 5 - ux) % 5;
                    let wy = (2 * vy + 5 - uy) % 5;
                    out[v][u] = (wx * 5 + wy) as u8;
                }
            }
        }
    }
    out
}

#[inline]
fn is_reducible_z5(mut mask: u32, mp: &[[(u8, u8); 12]; 25]) -> bool {
    while mask != 0 {
        let mut to_remove = 0u32;
        let mut rem = mask;
        while rem != 0 {
            let v = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            let mut blocked = false;
            for &(u, w) in &mp[v] {
                if ((mask >> u) & 1) != 0 && ((mask >> w) & 1) != 0 {
                    blocked = true;
                    break;
                }
            }
            if !blocked {
                to_remove |= 1u32 << v;
            }
        }
        if to_remove == 0 {
            return false;
        }
        mask &= !to_remove;
    }
    true
}

#[inline]
fn is_reducible_3fibres(mut m0: u32, mut m1: u32, mut m2: u32, mp: &[[(u8, u8); 12]; 25], cm: &[[u8; 25]; 25]) -> bool {
    loop {
        if (m0 | m1 | m2) == 0 { return true; }
        let mut r0 = 0u32;
        let mut r1 = 0u32;
        let mut r2 = 0u32;

        // Check F0
        let mut rem = m0;
        while rem != 0 {
            let v = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            let mut blocked = false;
            for &(u, w) in &mp[v] {
                if ((m0 >> u) & 1) != 0 && ((m0 >> w) & 1) != 0 { blocked = true; break; }
            }
            if !blocked && m1 != 0 && m2 != 0 {
                let mut urem = m1;
                while urem != 0 {
                    let u = urem.trailing_zeros() as usize;
                    urem &= urem - 1;
                    let w = cm[v][u];
                    if ((m2 >> w) & 1) != 0 { blocked = true; break; }
                }
            }
            if !blocked { r0 |= 1u32 << v; }
        }
        // Check F1
        let mut rem = m1;
        while rem != 0 {
            let v = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            let mut blocked = false;
            for &(u, w) in &mp[v] {
                if ((m1 >> u) & 1) != 0 && ((m1 >> w) & 1) != 0 { blocked = true; break; }
            }
            if !blocked && m0 != 0 && m2 != 0 {
                let mut urem = m0;
                while urem != 0 {
                    let u = urem.trailing_zeros() as usize;
                    urem &= urem - 1;
                    let w = cm[v][u];
                    if ((m2 >> w) & 1) != 0 { blocked = true; break; }
                }
            }
            if !blocked { r1 |= 1u32 << v; }
        }
        // Check F2
        let mut rem = m2;
        while rem != 0 {
            let v = rem.trailing_zeros() as usize;
            rem &= rem - 1;
            let mut blocked = false;
            for &(u, w) in &mp[v] {
                if ((m2 >> u) & 1) != 0 && ((m2 >> w) & 1) != 0 { blocked = true; break; }
            }
            if !blocked && m0 != 0 && m1 != 0 {
                let mut urem = m0;
                while urem != 0 {
                    let u = urem.trailing_zeros() as usize;
                    urem &= urem - 1;
                    let w = cm[v][u];
                    if ((m1 >> w) & 1) != 0 { blocked = true; break; }
                }
            }
            if !blocked { r2 |= 1u32 << v; }
        }

        if (r0 | r1 | r2) == 0 { return false; }
        m0 &= !r0; m1 &= !r1; m2 &= !r2;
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
                            let nx = (a * x + b * y) % 5;
                            let ny = (c * x + d * y) % 5;
                            p[x * 5 + y] = (nx * 5 + ny) as u8;
                        }
                    }
                    perms.push(p);
                }
            }
        }
    }
    perms
}

fn apply_perm(mask: u32, p: &[u8; 25]) -> u32 {
    let mut out = 0u32;
    let mut rem = mask;
    while rem != 0 {
        let v = rem.trailing_zeros() as usize;
        rem &= rem - 1;
        out |= 1u32 << p[v];
    }
    out
}

fn translate_mask(mask: u32, tx: usize, ty: usize) -> u32 {
    let mut out = 0u32;
    let mut rem = mask;
    while rem != 0 {
        let v = rem.trailing_zeros() as usize;
        rem &= rem - 1;
        let nx = (v / 5 + tx) % 5;
        let ny = (v % 5 + ty) % 5;
        out |= 1u32 << (nx * 5 + ny);
    }
    out
}

fn canonical_agl2_5(mask: u32, gl: &[[u8; 25]]) -> u32 {
    let mut best = u32::MAX;
    for tx in 0..5usize {
        for ty in 0..5usize {
            let tm = translate_mask(mask, tx, ty);
            if (tm & 1) == 0 { continue; } // WLOG 0 in translated mask!
            for p in gl {
                let q = apply_perm(tm, p);
                if q < best { best = q; }
            }
        }
    }
    best
}

// Gosper's hack to iterate all k-subsets of 25 bits:
fn next_comb(x: u32) -> u32 {
    let c = x & x.wrapping_neg();
    let r = x + c;
    (((r ^ x) >> 2) / c) | r
}

fn main() {
    let t0 = Instant::now();
    let mp = build_mid_pairs_z5();
    let cm = build_cross_map();
    let gl = build_gl2_5();
    println!("|GL(2,5)| = {}", gl.len());

    let mut reds: HashMap<usize, Vec<u32>> = HashMap::new();
    for k in [10usize, 9, 8] {
        let mut list = Vec::new();
        let mut x = (1u32 << k) - 1;
        let limit = 1u32 << 25;
        while x < limit {
            if is_reducible_z5(x, &mp) {
                list.push(x);
            }
            x = next_comb(x);
        }
        let mut orbits: HashSet<u32> = HashSet::new();
        for &m in &list {
            orbits.insert(canonical_agl2_5(m, &gl));
        }
        println!("Size {:2}: {:7} reducible sets in (Z/5)^2, {:4} AGL(2,5) orbits ({:.2}s)",
            k, list.len(), orbits.len(), t0.elapsed().as_secs_f64());
        reds.insert(k, list);
    }

    // Collect canonical orbits for sizes 10 and 9:
    let mut orb10: Vec<u32> = reds[&10].iter().map(|&m| canonical_agl2_5(m, &gl)).collect::<HashSet<_>>().into_iter().collect();
    orb10.sort();
    let mut orb9: Vec<u32> = reds[&9].iter().map(|&m| canonical_agl2_5(m, &gl)).collect::<HashSet<_>>().into_iter().collect();
    orb9.sort();

    // Check 3-fibre triples (a, b, c) in Z/3 x (Z/5)^2!
    // By affine symmetry in (Z/3) x (Z/5)^2:
    //   1. Fix F0 to an AGL(2,5) orbit rep of size a.
    //   2. Translate F1 by (tx, ty) -> fixes 0 in F1? Actually affine map (t, v) -> (t, A v + b + t*c)
    //      preserves lines in Z/3 x (Z/5)^2! Fixing F0 uses (A, b), AND STILL LEAVES c in (Z/5)^2 FREE to
    //      shift F1 by +c (and F2 by +2c)! So we can require 0 in F1 (or min translation rep of F1)!
    //      Even better: mod Stab(F0) on F1 too!
    let check_triple = |a: usize, b: usize, c: usize, orbs_a: &[u32]| {
        let t1 = Instant::now();
        // Filter F1 to contain 0 (25x reduction by shift t*c!)
        let f1_list: Vec<u32> = reds[&b].iter().copied().filter(|&m| (m & 1) != 0).collect();
        let f2_list: &Vec<u32> = &reds[&c];
        let mut found = None;
        'outer: for &f0 in orbs_a {
            // Compute Stab(f0) inside AGL(2,5) to dedup f1!
            let mut stab = Vec::new();
            for tx in 0..5usize {
                for ty in 0..5usize {
                    let tm = translate_mask(f0, tx, ty);
                    for p in &gl {
                        if apply_perm(tm, p) == f0 {
                            stab.push((tx, ty, p));
                        }
                    }
                }
            }
            // Also dedup f1 by Stab(f0) + shift:
            let mut seen_f1: HashSet<u32> = HashSet::new();
            let mut uniq_f1 = Vec::new();
            for &f1 in &f1_list {
                let mut best = u32::MAX;
                for &(tx, ty, p) in &stab {
                    let m = apply_perm(translate_mask(f1, tx, ty), p);
                    // shift m so min bit is 0? Check all 25 shifts where bit 0 is set!
                    let mut rem = m;
                    while rem != 0 {
                        let v = rem.trailing_zeros() as usize;
                        rem &= rem - 1;
                        let s = translate_mask(m, (5 - v / 5) % 5, (5 - v % 5) % 5);
                        if s < best { best = s; }
                    }
                }
                if seen_f1.insert(best) {
                    uniq_f1.push(f1);
                }
            }
            for &f1 in &uniq_f1 {
                // Fast necessary filter on F2: can we even peel F0, F1? We just test f2_list directly!
                for &f2 in f2_list {
                    if is_reducible_3fibres(f0, f1, f2, &mp, &cm) {
                        found = Some((f0, f1, f2));
                        break 'outer;
                    }
                }
            }
        }
        println!("3-fibre ({:2},{:2},{:2}) [sum={:2}]: {} ({:.2}s)",
            a, b, c, a + b + c,
            if let Some((x,y,z)) = found { format!("EXISTS ({},{},{})", x, y, z) } else { "IMPOSSIBLE!!".to_string() },
            t1.elapsed().as_secs_f64());
    };

    check_triple(10, 10, 10, &orb10);
    check_triple(10, 10, 9, &orb10);
    check_triple(10, 10, 8, &orb10);
    check_triple(10, 9, 9, &orb10);
    check_triple(9, 9, 9, &orb9);
    check_triple(10, 9, 8, &orb10);
    check_triple(9, 9, 8, &orb9);
}
