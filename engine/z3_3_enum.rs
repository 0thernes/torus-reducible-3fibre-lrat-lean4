// Exact enumeration of reducible sets in (Z/3)^3 (27 vertices) and check of (Z/9)^2!
use std::time::Instant;

fn mid_pairs(dims: &[usize]) -> Vec<Vec<(usize, usize)>> {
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
    let mut mp = vec![Vec::new(); n];
    for v in 0..n {
        let cv = decode(v);
        for u in 0..n {
            if u == v { continue; }
            let cu = decode(u);
            let mut cw = vec![0; d];
            for i in 0..d { cw[i] = (2 * cv[i] + dims[i] - cu[i]) % dims[i]; }
            let w = encode(&cw);
            if u < w && w != v { mp[v].push((u, w)); }
        }
    }
    mp
}

#[inline]
fn is_red_27(mut m: u32, mp: &[Vec<(usize, usize)>]) -> bool {
    while m != 0 {
        let mut blk = 0u32;
        let mut r = m;
        while r != 0 {
            let v = r.trailing_zeros() as usize; r &= r - 1;
            for &(u, w) in &mp[v] {
                if ((m >> u) & 1) != 0 && ((m >> w) & 1) != 0 { blk |= 1u32 << v; break; }
            }
        }
        if blk == m { return false; }
        m = blk;
    }
    true
}

fn next_comb(x: u32) -> u32 {
    let c = x & x.wrapping_neg();
    let r = x + c;
    (((r ^ x) >> 2) / c) | r
}

fn main() {
    let t0 = Instant::now();
    let mp = mid_pairs(&[3, 3, 3]);
    for k in [10usize, 9] {
        let mut cnt = 0usize;
        let mut x = (1u32 << k) - 1;
        let lim = 1u32 << 27;
        while x < lim {
            if is_red_27(x, &mp) { cnt += 1; }
            x = next_comb(x);
        }
        println!("(Z/3)^3 size {:2}: {:8} reducible sets ({:.2}s)", k, cnt, t0.elapsed().as_secs_f64());
    }
}
