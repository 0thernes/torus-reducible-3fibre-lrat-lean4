// Independent C++20 Verifier for Pillar 8: Exact 2D/3D Torus Reducible Censuses & 3-Fibre Obstructions
// Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
// Affiliation: Independent Researcher, Spokane, Washington, USA
// SPDX-License-Identifier: Apache-2.0
//
// Independently verifies (distinct language & algorithm from Rust `torus5_fast.rs` / `z339_fast.rs`):
//   1. Exact census of (Z/5)^2 reducible sets: |S|=11 -> 0, |S|=10 -> 88,000 (9 AGL(2,5) orbits), |S|=9 -> 313,500, |S|=8 -> 421,500.
//   2. Exact 3-fibre obstruction in Z/3 x (Z/5)^2: (10,10,10) IMPOSSIBLE, (10,10,9) IMPOSSIBLE, explicit (10,10,8) witness -> M = 28.
//   3. Exact census of (Z/3)^3 reducible sets: |S|=10 -> 0, |S|=9 -> 2,106 (2 Aut(3,3,9) fibre orbits), |S|=8 -> 63,180.
//   4. Exact 3-fibre obstruction in Z/3 x Z/3 x Z/9: (9,9,9) IMPOSSIBLE, explicit (9,9,8) witness -> M = 26 (26/81 > 25/81!).
// Writes explicit verified witnesses & census summary to `data/torus_witnesses.json`.

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <mutex>
#include <set>
#include <thread>
#include <unordered_set>
#include <vector>

using u32 = uint32_t;
using u8 = uint8_t;

// ---------------- Part A: (Z/5)^2 and Z/3 x (Z/5)^2 ----------------

struct Z5Tables {
    std::array<std::array<std::pair<u8, u8>, 12>, 25> mp{};
    std::array<std::array<u8, 25>, 25> ct{}; // ct[v][u] = 2v - u mod 5
    std::vector<std::array<u8, 25>> gl2{};

    Z5Tables() {
        for (int x = 0; x < 5; ++x) {
            for (int y = 0; y < 5; ++y) {
                int v = x * 5 + y;
                int k = 0;
                for (int dx = 0; dx < 5; ++dx) {
                    for (int dy = 0; dy < 5; ++dy) {
                        if (dx == 0 && dy == 0) continue;
                        u8 u = static_cast<u8>(((x + dx) % 5) * 5 + ((y + dy) % 5));
                        u8 w = static_cast<u8>(((x + 5 - dx) % 5) * 5 + ((y + 5 - dy) % 5));
                        if (u < w) mp[v][k++] = {u, w};
                    }
                }
                for (int ux = 0; ux < 5; ++ux) {
                    for (int uy = 0; uy < 5; ++uy) {
                        int u = ux * 5 + uy;
                        ct[v][u] = static_cast<u8>(((2 * x + 5 - ux) % 5) * 5 + ((2 * y + 5 - uy) % 5));
                    }
                }
            }
        }
        for (int a = 0; a < 5; ++a)
            for (int b = 0; b < 5; ++b)
                for (int c = 0; c < 5; ++c)
                    for (int d = 0; d < 5; ++d) {
                        if ((a * d - b * c + 25) % 5 == 0) continue;
                        std::array<u8, 25> p{};
                        for (int x = 0; x < 5; ++x)
                            for (int y = 0; y < 5; ++y)
                                p[x * 5 + y] = static_cast<u8>(((a * x + b * y) % 5) * 5 + ((c * x + d * y) % 5));
                        gl2.push_back(p);
                    }
    }

    inline u32 blocked(u32 mask) const {
        u32 blk = 0;
        u32 rem = mask;
        while (rem) {
            int v = __builtin_ctz(rem);
            rem &= rem - 1;
            for (auto [u, w] : mp[v]) {
                if (((mask >> u) & 1u) && ((mask >> w) & 1u)) {
                    blk |= (1u << v);
                    break;
                }
            }
        }
        return blk;
    }

    inline bool is_reducible(u32 mask) const {
        while (mask) {
            u32 b = blocked(mask);
            if (b == mask) return false;
            mask = b;
        }
        return true;
    }

    inline u32 trans(u32 mask, int tx, int ty) const {
        u32 out = 0;
        while (mask) {
            int v = __builtin_ctz(mask);
            mask &= mask - 1;
            int nx = (v / 5 + tx) % 5;
            int ny = (v % 5 + ty) % 5;
            out |= (1u << (nx * 5 + ny));
        }
        return out;
    }

    inline u32 apply_perm(u32 mask, const std::array<u8, 25>& p) const {
        u32 out = 0;
        while (mask) {
            int v = __builtin_ctz(mask);
            mask &= mask - 1;
            out |= (1u << p[v]);
        }
        return out;
    }

    u32 canon_agl(u32 mask) const {
        u32 best = 0xFFFFFFFFu;
        for (int tx = 0; tx < 5; ++tx)
            for (int ty = 0; ty < 5; ++ty) {
                u32 tm = trans(mask, tx, ty);
                if ((tm & 1u) == 0) continue;
                for (const auto& p : gl2) {
                    u32 q = apply_perm(tm, p);
                    if (q < best) best = q;
                }
            }
        return best;
    }

    // Naive direct (unoptimized) 3-fibre reducibility check in Z/3 x (Z/5)^2 for witness certification!
    bool is_reducible_3fibre_direct(u32 f0, u32 f1, u32 f2) const {
        u32 m[3] = {f0, f1, f2};
        while (m[0] | m[1] | m[2]) {
            u32 nb[3] = {blocked(m[0]), blocked(m[1]), blocked(m[2])};
            for (int r = 0; r < 3; ++r) {
                int r1 = (r + 1) % 3, r2 = (r + 2) % 3;
                u32 rem = m[r] & ~nb[r];
                while (rem) {
                    int v = __builtin_ctz(rem);
                    rem &= rem - 1;
                    u32 urem = m[r1];
                    while (urem) {
                        int u = __builtin_ctz(urem);
                        urem &= urem - 1;
                        if ((m[r2] >> ct[v][u]) & 1u) {
                            nb[r] |= (1u << v);
                            break;
                        }
                    }
                }
            }
            if (nb[0] == m[0] && nb[1] == m[1] && nb[2] == m[2]) return false;
            m[0] = nb[0]; m[1] = nb[1]; m[2] = nb[2];
        }
        return true;
    }
};

// ---------------- Part B: (Z/3)^3 and Z/3 x Z/3 x Z/9 ----------------

struct Z339Tables {
    std::array<std::array<std::pair<u8, u8>, 13>, 27> mp{};
    std::array<std::array<std::array<u8, 27>, 27>, 3> ct{};
    std::vector<std::array<u8, 27>> auts{};

    Z339Tables() {
        for (int x = 0; x < 3; ++x)
            for (int y = 0; y < 3; ++y)
                for (int z = 0; z < 3; ++z) {
                    int v = x * 9 + y * 3 + z;
                    int k = 0;
                    for (int dx = 0; dx < 3; ++dx)
                        for (int dy = 0; dy < 3; ++dy)
                            for (int dz = 0; dz < 3; ++dz) {
                                if (dx == 0 && dy == 0 && dz == 0) continue;
                                u8 u = static_cast<u8>(((x + dx) % 3) * 9 + ((y + dy) % 3) * 3 + ((z + dz) % 3));
                                u8 w = static_cast<u8>(((x + 3 - dx) % 3) * 9 + ((y + 3 - dy) % 3) * 3 + ((z + 3 - dz) % 3));
                                if (u < w) mp[v][k++] = {u, w};
                            }
                }
        // In Z/9, element z = 3*q + r (r in {0,1,2}, q in {0,1,2}):
        // If v has rem rv, u has rem r1 = (rv+1)%3, w has rem r2 = (rv+2)%3:
        // 2*(3*vq + rv) = (3*uq + r1) + (3*wq + r2) (mod 9)
        // rv=0: r1=1, r2=2 => 6*vq = 3*uq + 3*wq + 3 => wq = (2*vq - uq - 1) mod 3 = (2*vq + 3 - uq + 2) % 3
        // rv=1: r1=2, r2=0 => 6*vq + 2 = 3*uq + 3*wq + 2 => wq = (2*vq - uq) mod 3
        // rv=2: r1=0, r2=1 => 6*vq + 4 = 3*uq + 3*wq + 1 => wq = (2*vq - uq + 1) mod 3
        const int shifts[3] = {2, 0, 1};
        for (int rv = 0; rv < 3; ++rv) {
            int sh = shifts[rv];
            for (int v = 0; v < 27; ++v) {
                int vx = v / 9, vy = (v / 3) % 3, vq = v % 3;
                for (int u = 0; u < 27; ++u) {
                    int ux = u / 9, uy = (u / 3) % 3, uq = u % 3;
                    int wx = (2 * vx + 3 - ux) % 3;
                    int wy = (2 * vy + 3 - uy) % 3;
                    int wq = (2 * vq + 3 - uq + sh) % 3;
                    ct[rv][v][u] = static_cast<u8>(wx * 9 + wy * 3 + wq);
                }
            }
        }
        // Fibre-fixing linear automorphisms of Z/3 x Z/3 x Z/9 (fixing r mod 3, preserving 3*Z/9):
        // x' = a*x + b*y + e*3q? Wait: x,y in Z/3 can map into 3*Z/9 (via c1,c2) and Z/3^2 via GL(2,3):
        // Exact automorphisms fixing r mod 3: (x,y,z) -> (a*x+b*y, c*x+d*y, 3*(e*x+f*y) + s*z) with ad-bc!=0 mod 3, s in {1} (fixes r mod 3!).
        // Check: for s=1, r' = r mod 3, q' = (e*x + f*y + q) mod 3!
        for (int a = 0; a < 3; ++a) for (int b = 0; b < 3; ++b)
        for (int c = 0; c < 3; ++c) for (int d = 0; d < 3; ++d) {
            if ((a * d - b * c + 9) % 3 == 0) continue;
            for (int e = 0; e < 3; ++e) for (int f = 0; f < 3; ++f) {
                std::array<u8, 27> p{};
                for (int x = 0; x < 3; ++x) for (int y = 0; y < 3; ++y) for (int q = 0; q < 3; ++q) {
                    int nx = (a * x + b * y) % 3;
                    int ny = (c * x + d * y) % 3;
                    int nq = (e * x + f * y + q) % 3;
                    p[x * 9 + y * 3 + q] = static_cast<u8>(nx * 9 + ny * 3 + nq);
                }
                auts.push_back(p);
            }
        }
    }

    inline u32 blocked(u32 m) const {
        u32 blk = 0, r = m;
        while (r) {
            int v = __builtin_ctz(r); r &= r - 1;
            for (auto [u, w] : mp[v]) {
                if (((m >> u) & 1u) && ((m >> w) & 1u)) { blk |= (1u << v); break; }
            }
        }
        return blk;
    }

    inline bool is_reducible(u32 m) const {
        while (m) {
            u32 b = blocked(m);
            if (b == m) return false;
            m = b;
        }
        return true;
    }

    inline u32 trans(u32 m, int tx, int ty, int tq) const {
        u32 out = 0;
        while (m) {
            int v = __builtin_ctz(m); m &= m - 1;
            int vx = v / 9, vy = (v / 3) % 3, vq = v % 3;
            out |= (1u << (((vx + tx) % 3) * 9 + ((vy + ty) % 3) * 3 + ((vq + tq) % 3)));
        }
        return out;
    }

    inline u32 apply_perm(u32 m, const std::array<u8, 27>& p) const {
        u32 out = 0;
        while (m) { int v = __builtin_ctz(m); m &= m - 1; out |= (1u << p[v]); }
        return out;
    }

    u32 canon(u32 m) const {
        u32 best = 0xFFFFFFFFu;
        for (int tx = 0; tx < 3; ++tx)
            for (int ty = 0; ty < 3; ++ty)
                for (int tq = 0; tq < 3; ++tq) {
                    u32 tm = trans(m, tx, ty, tq);
                    if ((tm & 1u) == 0) continue;
                    for (const auto& p : auts) {
                        u32 q = apply_perm(tm, p);
                        if (q < best) best = q;
                    }
                }
        return best;
    }

    // Naive direct reducibility verifier directly on Z/3 x Z/3 x Z/9 (81 elements)!
    bool is_reducible_339_direct(u32 f0, u32 f1, u32 f2) const {
        bool alive[81] = {};
        for (int v = 0; v < 27; ++v) {
            int x = v / 9, y = (v / 3) % 3, q = v % 3;
            if ((f0 >> v) & 1u) alive[x * 27 + y * 9 + (3 * q + 0)] = true;
            if ((f1 >> v) & 1u) alive[x * 27 + y * 9 + (3 * q + 1)] = true;
            if ((f2 >> v) & 1u) alive[x * 27 + y * 9 + (3 * q + 2)] = true;
        }
        while (true) {
            int cnt = 0;
            for (int i = 0; i < 81; ++i) cnt += alive[i];
            if (cnt == 0) return true;
            bool next[81] = {};
            int ncnt = 0;
            for (int x = 0; x < 3; ++x)
            for (int y = 0; y < 3; ++y)
            for (int z = 0; z < 9; ++z) {
                int idx = x * 27 + y * 9 + z;
                if (!alive[idx]) continue;
                bool blk = false;
                for (int ux = 0; ux < 3 && !blk; ++ux)
                for (int uy = 0; uy < 3 && !blk; ++uy)
                for (int uz = 0; uz < 9 && !blk; ++uz) {
                    if (ux == x && uy == y && uz == z) continue;
                    int ui = ux * 27 + uy * 9 + uz;
                    if (!alive[ui]) continue;
                    int wx = (2 * x + 3 - ux) % 3;
                    int wy = (2 * y + 3 - uy) % 3;
                    int wz = (2 * z + 9 - uz) % 9;
                    if (alive[wx * 27 + wy * 9 + wz]) blk = true;
                }
                next[idx] = blk;
                ncnt += blk;
            }
            if (ncnt == cnt) return false;
            for (int i = 0; i < 81; ++i) alive[i] = next[i];
        }
    }
};

static inline u32 next_comb(u32 x) {
    u32 c = x & (~x + 1u);
    u32 r = x + c;
    return (((r ^ x) >> 2) / c) | r;
}

int main(int argc, char** argv) {
    auto t0 = std::chrono::steady_clock::now();
    std::string out_json = (argc >= 2) ? argv[1] : "data/torus_witnesses.json";

    // ---- PART 1: (Z/5)^2 & Z/3 x (Z/5)^2 ----
    Z5Tables z5;
    std::vector<std::pair<u32, u32>> r5_10, r5_9, r5_8;
    for (int k : {10, 9, 8}) {
        auto& vec = (k == 10 ? r5_10 : (k == 9 ? r5_9 : r5_8));
        u32 x = (1u << k) - 1u;
        const u32 lim = 1u << 25;
        while (x < lim) {
            if (z5.is_reducible(x)) vec.push_back({x, z5.blocked(x)});
            x = next_comb(x);
        }
    }
    // Verify 0 size-11 reducible sets by extending every size-10 reducible set by 1 element (hereditariness!)
    size_t r5_11_cnt = 0;
    for (auto [m, _] : r5_10) {
        u32 rem = ((1u << 25) - 1u) & ~m;
        while (rem) {
            int v = __builtin_ctz(rem); rem &= rem - 1;
            if (z5.is_reducible(m | (1u << v))) r5_11_cnt++;
        }
    }
    std::set<u32> orb10_set;
    for (auto [m, _] : r5_10) orb10_set.insert(z5.canon_agl(m));
    std::vector<u32> orb10(orb10_set.begin(), orb10_set.end());

    std::cout << "[C++20] (Z/5)^2 census: |S|=11:" << r5_11_cnt
              << " |S|=10:" << r5_10.size() << " (" << orb10.size() << " AGL(2,5) orbits)"
              << " |S|=9:" << r5_9.size() << " |S|=8:" << r5_8.size() << "\n";
    if (r5_11_cnt != 0 || r5_10.size() != 88000 || orb10.size() != 9 || r5_9.size() != 313500 || r5_8.size() != 421500) {
        std::cerr << "FAIL: (Z/5)^2 census mismatch!\n";
        return 1;
    }

    auto check_z355 = [&](int s1, int s2, const std::vector<std::pair<u32, u32>>& v1,
                          const std::vector<std::pair<u32, u32>>& v2, std::array<u32, 3>& wit_out) -> bool {
        std::vector<std::pair<u32, u32>> f1_zero;
        for (auto p : v1) if (p.first & 1u) f1_zero.push_back(p);
        struct Pair { u32 f0, b0, f1, b1; };
        std::vector<Pair> pairs;
        for (u32 f0 : orb10) {
            u32 b0 = z5.blocked(f0);
            std::vector<std::tuple<int, int, const std::array<u8, 25>*>> stab;
            for (int tx = 0; tx < 5; ++tx)
                for (int ty = 0; ty < 5; ++ty) {
                    u32 tm = z5.trans(f0, tx, ty);
                    for (const auto& p : z5.gl2)
                        if (z5.apply_perm(tm, p) == f0) stab.push_back({tx, ty, &p});
                }
            std::unordered_set<u32> seen;
            for (auto [f1, b1] : f1_zero) {
                u32 best = 0xFFFFFFFFu;
                for (auto [tx, ty, p] : stab) {
                    u32 m = z5.apply_perm(z5.trans(f1, tx, ty), *p);
                    u32 r = m;
                    while (r) {
                        int v = __builtin_ctz(r); r &= r - 1;
                        u32 s = z5.trans(m, (5 - v / 5) % 5, (5 - v % 5) % 5);
                        if (s < best) best = s;
                    }
                }
                if (seen.insert(best).second) pairs.push_back({f0, b0, f1, b1});
            }
        }
        std::atomic<bool> found{false};
        std::mutex mtx;
        unsigned nt = std::max(1u, std::thread::hardware_concurrency());
        size_t chunk = (pairs.size() + nt - 1) / nt;
        std::vector<std::thread> ths;
        for (unsigned t = 0; t < nt; ++t) {
            size_t lo = t * chunk, hi = std::min(pairs.size(), lo + chunk);
            if (lo >= hi) break;
            ths.emplace_back([&, lo, hi]() {
                for (size_t idx = lo; idx < hi && !found.load(std::memory_order_relaxed); ++idx) {
                    auto [f0, b0, f1, b1] = pairs[idx];
                    u32 c01[25] = {}, c10[25] = {};
                    for (u32 r = f0 & ~b0; r; ) {
                        int v = __builtin_ctz(r); r &= r - 1;
                        u32 cm = 0;
                        for (u32 ur = f1; ur; ) { int u = __builtin_ctz(ur); ur &= ur - 1; cm |= (1u << z5.ct[v][u]); }
                        c01[v] = cm;
                    }
                    for (u32 r = f1 & ~b1; r; ) {
                        int v = __builtin_ctz(r); r &= r - 1;
                        u32 cm = 0;
                        for (u32 ur = f0; ur; ) { int u = __builtin_ctz(ur); ur &= ur - 1; cm |= (1u << z5.ct[v][u]); }
                        c10[v] = cm;
                    }
                    u32 b2_01 = 0;
                    for (int v = 0; v < 25; ++v) {
                        for (u32 ur = f0; ur; ) {
                            int u = __builtin_ctz(ur); ur &= ur - 1;
                            if ((f1 >> z5.ct[v][u]) & 1u) { b2_01 |= (1u << v); break; }
                        }
                    }
                    for (auto [f2, b2] : v2) {
                        u32 b2_0 = (b2 | b2_01) & f2;
                        u32 b0_0 = b0;
                        for (u32 r = f0 & ~b0; r; ) { int v = __builtin_ctz(r); r &= r - 1; if (f2 & c01[v]) b0_0 |= (1u << v); }
                        u32 b1_0 = b1;
                        for (u32 r = f1 & ~b1; r; ) { int v = __builtin_ctz(r); r &= r - 1; if (f2 & c10[v]) b1_0 |= (1u << v); }
                        if (b0_0 == f0 && b1_0 == f1 && b2_0 == f2) continue;
                        if (z5.is_reducible_3fibre_direct(f0, f1, f2)) {
                            found.store(true, std::memory_order_relaxed);
                            std::lock_guard<std::mutex> lk(mtx);
                            wit_out = {f0, f1, f2};
                            return;
                        }
                    }
                }
            });
        }
        for (auto& th : ths) th.join();
        std::cout << "[C++20] Z/3 x (Z/5)^2 (10," << s1 << "," << s2 << ") [pairs=" << pairs.size()
                  << "]: " << (found.load() ? "EXISTS" : "IMPOSSIBLE") << "\n";
        return found.load();
    };

    std::array<u32, 3> wit_dummy{}, wit_z355_28{};
    bool ex_10_10_10 = check_z355(10, 10, r5_10, r5_10, wit_dummy);
    bool ex_10_10_9  = check_z355(10,  9, r5_10, r5_9,  wit_dummy);
    bool ex_10_10_8  = check_z355(10,  8, r5_10, r5_8,  wit_z355_28);
    if (ex_10_10_10 || ex_10_10_9 || !ex_10_10_8) {
        std::cerr << "FAIL: Z/3 x (Z/5)^2 3-fibre theorem mismatch!\n";
        return 1;
    }

    // ---- PART 2: (Z/3)^3 & Z/3 x Z/3 x Z/9 ----
    Z339Tables z3;
    std::vector<std::pair<u32, u32>> r3_9, r3_8;
    // Direct backtracking / combination search over (Z/3)^3 (27 elements):
    // Even faster: enumerate size-9 & size-8 using combinations? C(27,9)=4,686,825, C(27,8)=2,220,075 -> takes ~0.2s!
    for (int k : {9, 8}) {
        auto& vec = (k == 9 ? r3_9 : r3_8);
        u32 x = (1u << k) - 1u;
        const u32 lim = 1u << 27;
        while (x < lim) {
            if (z3.is_reducible(x)) vec.push_back({x, z3.blocked(x)});
            x = next_comb(x);
        }
    }
    size_t r3_10_cnt = 0;
    for (auto [m, _] : r3_9) {
        u32 rem = ((1u << 27) - 1u) & ~m;
        while (rem) {
            int v = __builtin_ctz(rem); rem &= rem - 1;
            if (z3.is_reducible(m | (1u << v))) r3_10_cnt++;
        }
    }
    std::set<u32> orb9_set;
    for (auto [m, _] : r3_9) orb9_set.insert(z3.canon(m));
    std::vector<u32> orb9(orb9_set.begin(), orb9_set.end());
    std::cout << "[C++20] (Z/3)^3 census: |S|=10:" << r3_10_cnt
              << " |S|=9:" << r3_9.size() << " (" << orb9.size() << " fibre-fixing Aut(3,3,9) orbits)"
              << " |S|=8:" << r3_8.size() << "\n";
    if (r3_10_cnt != 0 || r3_9.size() != 2106 || orb9.size() != 2 || r3_8.size() != 63180) {
        std::cerr << "FAIL: (Z/3)^3 census mismatch!\n";
        return 1;
    }

    auto check_z339 = [&](int s1, int s2, const std::vector<std::pair<u32, u32>>& v1,
                          const std::vector<std::pair<u32, u32>>& v2, std::array<u32, 3>& wit_out) -> size_t {
        std::vector<std::pair<u32, u32>> f1_zero;
        for (auto p : v1) if (p.first & 1u) f1_zero.push_back(p);
        struct Pair { u32 f0, b0, f1, b1; };
        std::vector<Pair> pairs;
        for (u32 f0 : orb9) {
            u32 b0 = z3.blocked(f0);
            std::vector<std::tuple<int, int, int, const std::array<u8, 27>*>> stab;
            for (int tx = 0; tx < 3; ++tx) for (int ty = 0; ty < 3; ++ty) for (int tq = 0; tq < 3; ++tq) {
                u32 tm = z3.trans(f0, tx, ty, tq);
                for (const auto& p : z3.auts)
                    if (z3.apply_perm(tm, p) == f0) stab.push_back({tx, ty, tq, &p});
            }
            std::unordered_set<u32> seen;
            for (auto [f1, b1] : f1_zero) {
                u32 best = 0xFFFFFFFFu;
                for (auto [tx, ty, tq, p] : stab) {
                    u32 m = z3.apply_perm(z3.trans(f1, tx, ty, tq), *p);
                    u32 r = m;
                    while (r) {
                        int v = __builtin_ctz(r); r &= r - 1;
                        u32 s = z3.trans(m, (3 - v / 9) % 3, (3 - (v / 3) % 3) % 3, (3 - v % 3) % 3);
                        if (s < best) best = s;
                    }
                }
                if (seen.insert(best).second) pairs.push_back({f0, b0, f1, b1});
            }
        }
        size_t total_sols = 0;
        bool got_wit = false;
        for (auto [f0, b0, f1, b1] : pairs) {
            u32 c01[27] = {}, c10[27] = {};
            for (u32 r = f0 & ~b0; r; ) {
                int v = __builtin_ctz(r); r &= r - 1;
                u32 cm = 0;
                for (u32 ur = f1; ur; ) { int u = __builtin_ctz(ur); ur &= ur - 1; cm |= (1u << z3.ct[0][v][u]); }
                c01[v] = cm;
            }
            for (u32 r = f1 & ~b1; r; ) {
                int v = __builtin_ctz(r); r &= r - 1;
                u32 cm = 0;
                for (u32 ur = f0; ur; ) { int u = __builtin_ctz(ur); ur &= ur - 1; cm |= (1u << z3.ct[1][v][u]); }
                c10[v] = cm;
            }
            u32 b2_01 = 0;
            for (int v = 0; v < 27; ++v) {
                for (u32 ur = f0; ur; ) {
                    int u = __builtin_ctz(ur); ur &= ur - 1;
                    if ((f1 >> z3.ct[2][v][u]) & 1u) { b2_01 |= (1u << v); break; }
                }
            }
            for (auto [f2, b2] : v2) {
                u32 b2_0 = (b2 | b2_01) & f2;
                u32 b0_0 = b0;
                for (u32 r = f0 & ~b0; r; ) { int v = __builtin_ctz(r); r &= r - 1; if (f2 & c01[v]) b0_0 |= (1u << v); }
                u32 b1_0 = b1;
                for (u32 r = f1 & ~b1; r; ) { int v = __builtin_ctz(r); r &= r - 1; if (f2 & c10[v]) b1_0 |= (1u << v); }
                if (b0_0 == f0 && b1_0 == f1 && b2_0 == f2) continue;
                if (z3.is_reducible_339_direct(f0, f1, f2)) {
                    total_sols++;
                    if (!got_wit) { wit_out = {f0, f1, f2}; got_wit = true; }
                }
            }
        }
        std::cout << "[C++20] Z/3 x Z/3 x Z/9 (9," << s1 << "," << s2 << ") [pairs=" << pairs.size()
                  << "]: " << total_sols << " sols\n";
        return total_sols;
    };

    std::array<u32, 3> wit_z339_26{};
    size_t s999 = check_z339(9, 9, r3_9, r3_9, wit_dummy);
    size_t s998 = check_z339(9, 8, r3_9, r3_8, wit_z339_26);
    if (s999 != 0 || s998 != 1012) {
        std::cerr << "FAIL: Z/3 x Z/3 x Z/9 mismatch (s999=" << s999 << ", s998=" << s998 << ")!\n";
        return 1;
    }

    // Export JSON witnesses
    auto mask_to_list = [](u32 m, int n) {
        std::string s = "[";
        bool first = true;
        for (int i = 0; i < n; ++i) {
            if ((m >> i) & 1u) {
                if (!first) s += ", ";
                s += std::to_string(i);
                first = false;
            }
        }
        return s + "]";
    };

    std::ofstream ofs(out_json);
    ofs << "{\n"
        << "  \"author\": \"Alexander Stephen Donahue\",\n"
        << "  \"orcid\": \"0009-0006-8168-9648\",\n"
        << "  \"z5x5\": {\n"
        << "    \"exact_M\": 10,\n"
        << "    \"count_size_11\": 0,\n"
        << "    \"count_size_10\": 88000,\n"
        << "    \"orbits_size_10_agl2_5\": 9,\n"
        << "    \"count_size_9\": 313500,\n"
        << "    \"count_size_8\": 421500,\n"
        << "    \"witness_mask\": " << orb10[0] << ",\n"
        << "    \"witness_elements\": " << mask_to_list(orb10[0], 25) << "\n"
        << "  },\n"
        << "  \"z3_x_z5x5\": {\n"
        << "    \"exact_M\": 28,\n"
        << "    \"profile_10_10_10_exists\": false,\n"
        << "    \"profile_10_10_9_exists\": false,\n"
        << "    \"profile_10_10_8_exists\": true,\n"
        << "    \"witness_fibres_masks\": [" << wit_z355_28[0] << ", " << wit_z355_28[1] << ", " << wit_z355_28[2] << "],\n"
        << "    \"witness_f0\": " << mask_to_list(wit_z355_28[0], 25) << ",\n"
        << "    \"witness_f1\": " << mask_to_list(wit_z355_28[1], 25) << ",\n"
        << "    \"witness_f2\": " << mask_to_list(wit_z355_28[2], 25) << "\n"
        << "  },\n"
        << "  \"z3x3x3\": {\n"
        << "    \"exact_M\": 9,\n"
        << "    \"count_size_10\": 0,\n"
        << "    \"count_size_9\": 2106,\n"
        << "    \"orbits_size_9_aut339\": 2,\n"
        << "    \"count_size_8\": 63180,\n"
        << "    \"witness_mask\": " << orb9[0] << ",\n"
        << "    \"witness_elements\": " << mask_to_list(orb9[0], 27) << "\n"
        << "  },\n"
        << "  \"z3x3x9\": {\n"
        << "    \"exact_M\": 26,\n"
        << "    \"profile_9_9_9_sols\": 0,\n"
        << "    \"profile_9_9_8_sols\": 1012,\n"
        << "    \"witness_fibres_masks\": [" << wit_z339_26[0] << ", " << wit_z339_26[1] << ", " << wit_z339_26[2] << "],\n"
        << "    \"witness_f0\": " << mask_to_list(wit_z339_26[0], 27) << ",\n"
        << "    \"witness_f1\": " << mask_to_list(wit_z339_26[1], 27) << ",\n"
        << "    \"witness_f2\": " << mask_to_list(wit_z339_26[2], 27) << "\n"
        << "  }\n"
        << "}\n";
    ofs.close();

    double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "[C++20] ALL INDEPENDENT 2D/3D CENSUSES & 3-FIBRE OBSTRUCTIONS CERTIFIED IN "
              << secs << "s -> " << out_json << "\n";
    return 0;
}
