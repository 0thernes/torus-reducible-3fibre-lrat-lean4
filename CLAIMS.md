# Claims Register — Pillar 8 (`08_Torus_Reducible_3Fibre_LRAT_Lean4`)

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, Washington, USA
- **License:** Apache-2.0
- **Erdős Problem #142 Status:** **OPEN.** This pillar resolves Dossier Point 22 & Structural Hole #37 (2D/3D torus reducible set bounds, HOL4/`cake_lpr` LRAT base certificates, exact 3-fibre obstructions, and `(Z/15)^2` quotient rigidity); it does not resolve Erdős Problem #142.

## Machine-Checked Lean 4.35.0 Theorems (Zero Mathlib, Standard Axioms Only)

| Claim ID | Lean Theorem | Exact Mathematical Statement | Verification Boundary |
|---|---|---|---|
| C1 | `TorusLRAT.reducible_hereditary`, `reducible_exact_size_subset`, `peel_rounds_le_card_sub_one` | Reducibility is hereditary; every reducible set of size `>= K` contains a reducible subset of exact size `K`; every reducible set of size `K >= 2` under any irreflexive midpoint relation peels completely within `R = K - 1` parallel rounds. | Lean 4.35.0 (`lean`, `leanchecker`, `leanchecker-paranoid`) + independent external checkers (`con-leche`, `con-ron`, `nanoda_bin`) |
| C2 | `TorusLRAT.uncond_sat_encoding_sound`, `sat_sound_z5x5_K11`, `sat_sound_z3x3x3_K10` | **Unconditional SAT Encoding Soundness:** If any reducible subset of `(Z/5)^2` of size `>= 11` (resp. `(Z/3)^3` of size `>= 10`) existed, there would exist a subset of exact size `11` (resp. `10`) with `0` free at Round `0` emptying in `<= 10` (resp. `<= 9`) rounds — bridging the mathematical problem to our `cake_lpr`-verified CNFs. | Lean 4.35.0 (`lean`, `leanchecker`, `leanchecker-paranoid`) + independent external checkers (`con-leche`, `con-ron`, `nanoda_bin`) |
| C3 | `TorusLRAT.witness_z5x5_certified`, `witness_z3x3x3_certified`, `witness_z3_x_z5x5_certified`, `witness_z3x3x9_certified` | Kernel-certified concrete maximal reducible witnesses: size `10` in `(Z/5)^2`, size `9` in `(Z/3)^3`, size `28` in `Z/3 x (Z/5)^2`, and size `26` in `Z/3 x Z/3 x Z/9` (`26/81 > 25/81`). | Lean 4.35.0 (`lean`, `leanchecker`, `leanchecker-paranoid`) + independent external checkers (`con-leche`, `con-ron`, `nanoda_bin`) |
| C4 | `TorusLRAT.torus15_upper_82`, `torus15_size82_classification`, `torus15_size81_ten_le_3` | **Quotient Rigidity on `(Z/15)^2 = (Z/3)^2 x (Z/5)^2`:** Under per-fibre cap `<= 10` and 3-fibre affine-line cap `<= 28` on all 12 affine lines of `(Z/3)^2`, proves `M(15, 2) <= 82`, classifies ALL size-`82` fibre profiles to `(10, 9x8)` or `(10, 10, 8, 9x6)`, and proves every size-`81` profile has `<= 3` tens. | Lean 4.35.0 (`lean`, `leanchecker`, `leanchecker-paranoid`) + independent external checkers (`con-leche`, `con-ron`, `nanoda_bin`) |

## HOL4/`cake_lpr` Machine-Checked UNSAT Proofs & Dual Independent Engine Censuses

| Claim ID | Artifact | Exact Mathematical Statement | Verification Boundary |
|---|---|---|---|
| C5 | `certs/z5x5_K11_uncond.cnf` + `.lrat` | Unconditional `R = 10`, `K = 11` SAT refutation (`525` vars, `3,744` clauses, `1.88 MB` ASCII LRAT) $\implies$ **`M(5, 2) = 10`**. | HOL4-verified `cake_lpr`: `s VERIFIED UNSAT` (`0.43s`) + Rust & C++20 exhaustive censuses (`88,000` size-10, `9` `AGL(2,5)` orbits, `0` size-11) |
| C6 | `certs/z3x3x3_K10_uncond.cnf` + `.lrat` | Unconditional `R = 9`, `K = 10` SAT refutation (`513` vars, `3,883` clauses, `721 KB` ASCII LRAT) $\implies$ **`M(3, 3, 3) = 9`**. | HOL4-verified `cake_lpr`: `s VERIFIED UNSAT` (`0.29s`) + Rust & C++20 exhaustive censuses (`2,106` size-9, `2` `Aut(3,3,9)` orbits, `0` size-10) |
| C7 | `engine/torus5_fast.rs` + `engine/torus_verify.cpp` | Exact 3-fibre obstruction in `Z/3 x (Z/5)^2`: `(10, 10, 10)` IMPOSSIBLE, `(10, 10, 9)` IMPOSSIBLE, `(10, 10, 8)` EXISTS $\implies$ **`M(Z/3 x (Z/5)^2) = 28`**. | Dual independent engines: Rust (`torus5_fast.rs`, `3.73s`) AND C++20 (`torus_verify.cpp`, `10.16s` total) exact orbit enumeration |
| C8 | `engine/z339_fast.rs` + `engine/torus_verify.cpp` | Exact 3-fibre obstruction in `Z/3 x Z/3 x Z/9`: `(9, 9, 9)` IMPOSSIBLE (`0` sols), `(9, 9, 8)` has `1,012` sols $\implies$ **`M(Z/3 x Z/3 x Z/9) = 26`** (`26/81 = 0.320988 > 25/81`). | Dual independent engines: Rust (`z339_fast.rs`, `0.06s`) AND C++20 (`torus_verify.cpp`) exact orbit enumeration |
