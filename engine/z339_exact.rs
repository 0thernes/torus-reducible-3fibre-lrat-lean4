// Exact enumeration of ALL reducible sets of size 9, 8, 7 in (Z/3)^3 and ALL size-25..27 sets in Z/3 x Z/3 x Z/9!
// Goal: Prove M(3,3,9) = 25 AND check whether (25,25,25) is IMPOSSIBLE in Z/3 x Z/9 x Z/9 -> v_3 <= 74/243 < 25/81!
use std::collections::HashSet;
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

// In Z/3 x Z/3 x Z/9: coordinates (x, y, z) with x,y in Z/3, z = r + 3*q (r in {0,1,2} is fibre index, q in {0,1,2} is 3rd coord of (Z/3)^3).
// Midpoint equation 2*(x_v, y_v, r_v + 3*q_v) = (x_u, y_u, r_u + 3*q_u) + (x_w, y_w, r_w + 3*q_w) mod (3, 3, 9):
// For cross-fibre 3-APs (r_u != r_w, so {r_u, r_v, r_w} = {0, 1, 2}):
//   r_v = 0: r_u=1, r_w=2 => 2*3*q_v = (1+3*q_u)+(2+3*q_w) = 3 + 3*(q_u+q_w) (mod 9) => 2*q_v = 1 + q_u + q_w (mod 3) => q_w = 2*q_v - q_u - 1 (mod 3)
//   r_v = 1: r_u=0, r_w=2 => 2*(1+3*q_v) = 3*q_u + (2+3*q_w) (mod 9) => 2*q_v = q_u + q_w (mod 3) => q_w = 2*q_v - q_u (mod 3)
//   r_v = 2: r_u=0, r_w=1 => 2*(2+3*q_v) = 3*q_u + (1+3*q_w) (mod 9) => 4 + 6*q_v = 1 + 3*(q_u+q_w) => 1 + 2*q_v = q_u + q_w => q_w = 2*q_v - q_u + 1 (mod 3)
// Notice the carry shift s(r_v) = -1 for r_v=0, 0 for r_v=1, +1 for r_v=2!!
fn build_cross_339() -> [[[u8; 27]; 27]; 3] {
    let mut out = [[[0u8; 27]; 27]; 3];
    let shifts = [2usize, 0, 1]; // -1, 0, +1 mod 3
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
fn is_red_339(mut m0: u32, mut m1: u32, mut m2: u32, mp: &[[(u8, u8); 13]; 27], ct: &[[[u8; 27]; 27]; 3]) -> bool {
    loop {
        if (m0 | m1 | m2) == 0 { return true; }
        let mut b0 = blk_z3_3(m0, mp);
        let mut b1 = blk_z3_3(m1, mp);
        let mut b2 = blk_z3_3(m2, mp);
        if m1 != 0 && m2 != 0 {
            let mut r = m0 & !b0;
            while r != 0 {
                let v = r.trailing_zeros() as usize; r &= r - 1;
                let mut ur = m1;
                while ur != 0 {
                    let u = ur.trailing_zeros() as usize; ur &= ur - 1;
                    if ((m2 >> ct[0][v][u]) & 1) != 0 { b0 |= 1u32 << v; break; }
                }
            }
        }
        if m0 != 0 && m2 != 0 {
            let mut r = m1 & !b1;
            while r != 0 {
                let v = r.trailing_zeros() as usize; r &= r - 1;
                let mut ur = m0;
                while ur != 0 {
                    let u = ur.trailing_zeros() as usize; ur &= ur - 1;
                    if ((m2 >> ct[1][v][u]) & 1) != 0 { b1 |= 1u32 << v; break; }
                }
            }
        }
        if m0 != 0 && m1 != 0 {
            let mut r = m2 & !b2;
            while r != 0 {
                let v = r.trailing_zeros() as usize; r &= r - 1;
                let mut ur = m0;
                while ur != 0 {
                    let u = ur.trailing_zeros() as usize; ur &= ur - 1;
                    if ((m1 >> ct[2][v][u]) & 1) != 0 { b2 |= 1u32 << v; break; }
                }
            }
        }
        if b0 == m0 && b1 == m1 && b2 == m2 { return false; }
        m0 = b0; m1 = b1; m2 = b2;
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

    let mut reds: Vec<Vec<u32>> = vec![Vec::new(); 10];
    for k in [9usize, 8, 7] {
        let mut x = (1u32 << k) - 1;
        let lim = 1u32 << 27;
        while x < lim {
            if is_red_27(x, &mp) { reds[k].push(x); }
            x = next_comb(x);
        }
        println!("(Z/3)^3 size {}: {} reducible sets ({:.2}s)", k, reds[k].len(), t0.elapsed().as_secs_f64());
    }

    // Aut(Z/3 x Z/3 x Z/9) preserves the subgroup Z/3 x Z/3 x 3Z/9 (fibre 0)!
    // Specifically, GL(2,3) acts on (x,y), plus (x,y,q) -> (x,y, ±q + ax + by), plus translations in (Z/3)^3!
    // Build subgroup of affine automorphisms of Z/3 x Z/3 x Z/9 preserving fibre 0!
    // Every (x,y,z) -> (A*(x,y) + t_xy, u*z + 3*(c*x + d*y) + 3*t_q) where A in GL(2,3), u in {1, 2} (mod 3 -> 1,2,4,5,7,8 mod 9; wait u=1,4,7 fixes r=0,1,2!)
    // Actually ANY u in {1, 4, 7} fixes r mod 3 AND adds (u-1)/3 * r to q!
    // Let's just use fibre-0 stabilizer: A in GL(2,3) (48), c,d in Z/3 (9), translations (27), u in {1, -1} (wait: -1 swaps r=1,2).
    // Even simpler: compute orbits of size-9 sets in (Z/3)^3 under (x,y,q) -> (A*(x,y) + t_xy, q + c*x + d*y + t_q) (48 * 9 * 27 = 11,664 elements, ALL lift to Aut(Z/3 x Z/3 x Z/9) fixing r=0,1,2!!).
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
    println!("Linear fibre-fixing Aut(3,3,9) size: {} (x27 trans = {})", auts.len(), auts.len()*27);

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

    let mut orb9: Vec<u32> = reds[9].iter().map(|&m| canon(m)).collect::<HashSet<_>>().into_iter().collect();
    orb9.sort();
    println!("Size-9 orbits in (Z/3)^3 under Aut(3,3,9): {}", orb9.len());

    // Now test (9, 9, 9) and (9, 9, 8) and (9, 9, 7) in Z/3 x Z/3 x Z/9!!
    for (s1, s2) in [(9usize, 9usize), (9, 8), (9, 7)] {
        let t1 = Instant::now();
        let mut total_sols = 0usize;
        for &f0 in &orb9 {
            for &f1 in &reds[s1] {
                // Only check f1 with bit 0? Wait: shifting (x,y,q) on fibre 1 relative to fibre 0 uses shift (x,y,z) -> (x,y,z) + r*(dx,dy,dq)!
                // That shifts f1 by (dx,dy,dq) and f2 by 2*(dx,dy,dq) while fixing f0!! So WLOG f1 contains 0!
                if (f1 & 1) == 0 { continue; }
                for &f2 in &reds[s2] {
                    if is_red_339(f0, f1, f2, &mp, &ct) {
                        total_sols += 1;
                    }
                }
            }
        }
        println!("Z/3 x Z/3 x Z/9 profile (9, {}, {}) [sum={}]: {} sols (mod orb9 & shift) ({:.2}s)",
            s1, s2, 9 + s1 + s2, total_sols, t1.elapsed().as_secs_f64());
    }
}
