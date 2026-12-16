# Replication Guide — Pillar 8 (`08_Torus_Reducible_3Fibre_LRAT_Lean4`)

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)
- **Toolchain:** `leanprover/lean4:v4.35.0` (zero Mathlib dependencies), Python 3.12+, WSL `g++` (C++20) & `cake_lpr` (HOL4-verified LRAT checker)

## 1. Build & Audit Lean 4.35.0 Formalization (Local Checker Suite)

```powershell
lake build TorusLRAT PalomarSolution VerifyAxioms
lake env lean VerifyAxioms.lean
python scripts/verify_six_kernels.py
```

Expected: `6/6` local checker runs PASS across 4 distinct typechecker implementations (`lean`, `leanchecker --fresh`, and `leanchecker-paranoid --fresh` sharing Lean's kernel, plus independent external checkers `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`) with `18/18` audited declarations strictly within `[propext, Classical.choice, Quot.sound]` (all 4 compared `PalomarSolution` declarations depend on `[propext, Classical.choice, Quot.sound]`). Palomar's separate sandboxed workflow independently verifies Lean's kernel, `con-ron --verified`, and `nanoda_bin`.

## 2. Independent Python Oracle, Live HOL4 `cake_lpr` Replay & Tamper Suite

```powershell
python scripts/verify_oracle.py
python scripts/tamper_test.py
```

Expected: both exit `0`, certifying all 4 concrete witnesses (`10, 9, 28, 26`), exact DIMACS clause audit, live `cake_lpr` `s VERIFIED UNSAT` on BOTH `.lrat` proofs, `(Z/15)^2` profile enumeration, and clean rejection of all 4 negative tamper tests (including `cake_lpr` rejecting a corrupted LRAT proof!).

## 3. Dual Independent C++20 Exhaustive Replay (3-Fibre Obstructions)

```bash
g++ -O3 -std=c++20 -pthread engine/torus_verify.cpp -o /tmp/torus_verify
/tmp/torus_verify data/torus_witnesses.json
```

Expected (`~10s`): confirms `(Z/5)^2` (`88,000` size-10, `9` orbits), `Z/3 x (Z/5)^2` (`(10,10,10)` & `(10,10,9)` IMPOSSIBLE, `(10,10,8)` EXISTS -> `M = 28`), `(Z/3)^3` (`2,106` size-9, `2` orbits), and `Z/3 x Z/3 x Z/9` (`(9,9,9)` IMPOSSIBLE, `(9,9,8)` `1,012` sols -> `M = 26`).
