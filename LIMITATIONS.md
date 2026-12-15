# Limitations & Honest Verification Boundaries — Pillar 8 (`08_Torus_Reducible_3Fibre_LRAT_Lean4`)

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, Washington, USA
- **License:** Apache-2.0

## Explicit Scope Boundaries

1. **Erdős Problem #142 remains OPEN.** This pillar certifies exact finite 2D/3D torus reducible-set capacities (`M(5,2) = 10`, `M(3,3,3) = 9`, `M(Z/3 x (Z/5)^2) = 28`, `M(Z/3 x Z/3 x Z/9) = 26`) and structural quotient bounds on `(Z/15)^2` (Dossier Point 22 & Structural Hole #37). It does not improve the asymptotic density constants `v_2 <= 9/25` or `v_3 <= 25/81` of Çıracıoğlu.
2. **Exact split of verification boundaries:**
   - **Inside Lean 4.35.0 (6/6 independent kernels):** Unconditional hereditariness, exact-size downward closure, the `R = K - 1` parallel-peeling round bound, translation-to-0 SAT soundness instantiated directly on `(Z/5)^2` (`K=11, R=10`) and `(Z/3)^3` (`K=10, R=9`), all four concrete maximal reducible witnesses (sizes `10, 9, 28, 26`), and the complete `(Z/15)^2` quotient upper bound (`<= 82`) and fibre-profile rigidity classifications.
   - **Inside HOL4-verified `cake_lpr`:** Machine-checked UNSAT certificates (`s VERIFIED UNSAT`) for `certs/z5x5_K11_uncond.cnf` (`M(5,2) <= 10`) and `certs/z3x3x3_K10_uncond.cnf` (`M(3,3,3) <= 9`).
   - **Dual Independent Exhaustive Engines (Rust + C++20):** The two 3-fibre upper bounds — `(10, 10, 10)` & `(10, 10, 9)` impossible in `Z/3 x (Z/5)^2` (`M = 28`), and `(9, 9, 9)` impossible in `Z/3 x Z/3 x Z/9` (`M = 26`) — are verified by two completely independent implementations in distinct languages (`engine/torus5_fast.rs` / `engine/z339_fast.rs` in Rust and `engine/torus_verify.cpp` in C++20). Monolithic SAT/LRAT proofs for those 75- and 81-element 3-fibre products remain an open SAT-solving frontier (single-threaded CaDiCaL exceeded 25s without terminating on the raw monolithic encodings).
3. **Open 2D/3D Asymptotic Thresholds (`v_2 < 9/25` and `v_3 < 25/81`):** Our exact theorem `M(Z/3 x Z/3 x Z/9) = 26` (`26/81 > 25/81`) proves that `Z/3 x Z/3 x Z/9` cannot beat Çıracıoğlu's `25/81` 3D density, and our ILS census (`M(9,9) >= 30`, `M(11,11) >= 44`, `M(9,15) >= 56`, `M(3,3,15) >= 42`) rules out those intermediate tori as well; the next 2D/3D breaking targets remain `(Z/15)^2` (eliminating `82` and `81` via our rigid profile classification) and `(Z/5)^3` (`M <= 38`, density `38/125 = 0.304 < 25/81`).
4. **AI-Assistance Disclosure:** Rust/C++20 orbit solvers, SAT encoding generators, Lean 4 proof scaffolding, and LaTeX formatting were developed with AI-agent assistance; every Lean theorem passes 6 independent proof checkers, both base upper bounds pass HOL4-verified `cake_lpr`, and both 3-fibre obstructions pass dual independent Rust and C++20 verifiers.
