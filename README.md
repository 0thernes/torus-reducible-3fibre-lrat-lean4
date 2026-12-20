# Pillar 8: HOL4/`cake_lpr`-Certified 2D/3D Torus Reducible Bounds, Exact 3-Fibre Obstructions, Unconditional SAT Soundness, and `(Z/15)^2` Quotient Rigidity

## Verify the Lean dependencies

Four auxiliary declarations use only `propext` and `Quot.sound`. The other 14, including all four comparator targets, also use `Classical.choice`.

Run these commands from the repository root with Lean 4.35.0 and Python 3.11 or later.

```sh
lake build TorusLRAT PalomarSolution VerifyAxioms
python3 -B scripts/test_dependencies.py
python3 -B scripts/check_dependencies.py
```

The [checker](scripts/check_dependencies.py) requires one exact report for each of 18 declarations in [VerifyAxioms.lean](VerifyAxioms.lean), including the 4 targets in [comparator.json](comparator.json). It fails on a missing or repeated report, a changed dependency set or a failed Lean process. This checks dependencies of these named declarations. Statement comparison and the mathematical interpretation of the hypotheses require separate review.

## Reproduce the cited edition

[Release v1.0.2](https://github.com/0thernes/torus-reducible-3fibre-lrat-lean4/releases/tag/v1.0.2) corresponds to [commit 9ed513d2b7](https://github.com/0thernes/torus-reducible-3fibre-lrat-lean4/tree/9ed513d2b76a5ba75d1120140f8a1d5c95bb5021). The [citation](CITATION.cff) and [release version](VERSION) identify that edition. The version in [lakefile.toml](lakefile.toml) identifies the Lean package and remains 1.0.0. A later checkout can contain editorial changes. For a modified source tree, include its actual commit when reporting a replay.

The deposit links below describe their own archived versions. Automated checks cover the inputs and declarations specified by each verifier. They do not establish research priority or independent peer review.

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)
- **Affiliation:** Independent Researcher, Spokane, Washington, USA
- **License:** Apache-2.0
- **Archival Provenance:** Zenodo Concept DOI [`10.5281/zenodo.25246177`](https://doi.org/10.5281/zenodo.25246177) (v1.0.1 Version DOI [`10.5281/zenodo.25246178`](https://doi.org/10.5281/zenodo.25246178), archiving the GitHub release bundle with Lean sources, HOL4/`cake_lpr` UNSAT proofs, Rust/C++20 verifiers, and unrefereed PDF/LaTeX preprint) · Software Heritage `swh:1:snp:6d22ab9499a7c01cba6e65cf022b2989081613db` · OpenAIRE `od______2659::1afcebef290762b8a13304cf96b82206`
- **Dossier Target:** Point 22 & Structural Hole #37 (2D/3D torus reducible sets `v_2`, `v_3` and `(Z/15)^2` frontier)
- **Erdős Problem #142 Status:** **OPEN.** Unrefereed preprint and machine-checked formalization (no peer-reviewed journal DOI). This standalone artifact certifies exact finite 2D/3D torus reducible capacities, formal SAT soundness, HOL4/`cake_lpr` UNSAT proofs, and `(Z/15)^2` quotient rigidity; it does not resolve Erdős Problem #142.

## Breakthrough Summary

| Group `G` | Order `|G|` | Exact `M(G)` | Density `M(G)/|G|` | Certification Stack |
|---|---:|---:|---:|---|
| `(Z/5)^2` | `25` | **`10`** | `0.400000` | Lean 4 witness + Lean 4 SAT soundness + **HOL4 `cake_lpr` `s VERIFIED UNSAT`** + Rust & C++20 censuses (`88,000` sets, `9` `AGL(2,5)` orbits) |
| `Z/3 x (Z/5)^2` | `75` | **`28`** | `0.373333` | Lean 4 size-`28` witness + Dual independent Rust & C++20 orbit proofs (`(10,10,10)` & `(10,10,9)` IMPOSSIBLE) |
| `(Z/3)^3` | `27` | **`9`** | `0.333333` | Lean 4 witness + Lean 4 SAT soundness + **HOL4 `cake_lpr` `s VERIFIED UNSAT`** + Rust & C++20 censuses (`2,106` sets, `2` `Aut(3,3,9)` orbits) |
| `Z/3 x Z/3 x Z/9` | `81` | **`26`** | **`0.320988 > 25/81`** | Lean 4 size-`26` witness (`26/81 > 25/81`) + Dual independent Rust & C++20 orbit proofs (`(9,9,9)` IMPOSSIBLE, `(9,9,8)` `1,012` sols) |
| `(Z/15)^2` quotient | `225` | `<= 82` | `<= 0.364444` | **Lean 4.35.0 Quotient Rigidity:** `M(15, 2) <= 82`; ONLY two size-`82` fibre profiles `(10, 9x8)` and `(10, 10, 8, 9x6)`; `<= 3` tens at size `81` |

## Repository Contents

- `TorusLRAT/PeelingSoundness.lean` — Unconditional zero-Mathlib Lean 4.35.0 proofs of hereditariness, exact-size downward closure, the `R = K - 1` parallel-peeling round bound, and translation-to-0 SAT soundness.
- `TorusLRAT/WitnessesAndQuotient.lean` — Direct SAT soundness instances for `(Z/5)^2` & `(Z/3)^3`, kernel-certified maximal reducible witnesses of sizes `10, 9, 28, 26`, and exact `(Z/15)^2` quotient rigidity theorems (`<= 82`, size-`82` classification, size-`81` `c10 <= 3`).
- `TorusLRAT.lean`, `PalomarChallenge.lean`, `PalomarSolution.lean`, `VerifyAxioms.lean`, `comparator.json`, `kernel_audit_6kernels.json` — Palomar-ready formalization (4 compared declarations in zero-import `PalomarChallenge.lean`, 150 lines). Comparator allowlist is `[propext, Classical.choice, Quot.sound]`; live `#print axioms` confirms all 4 compared `PalomarSolution` declarations depend on exact axioms `[propext, Classical.choice, Quot.sound]` (`18` total declarations in `VerifyAxioms.lean`, 4 companion lemmas using `[propext, Quot.sound]` and 14 using `[propext, Classical.choice, Quot.sound]`). Locally verified by Lean 4.35.0 (`lean`, `leanchecker --fresh`, `leanchecker-paranoid --fresh`, sharing Lean's kernel) plus three independent external typecheckers (`con-leche`, `con-ron`, `nanoda_bin`); separately verified in Palomar's sandboxed workflow by Lean's kernel, `con-ron`, and `nanoda_bin`.
- `certs/z5x5_K11_uncond.{cnf,lrat}` & `certs/z3x3x3_K10_uncond.{cnf,lrat}` — HOL4/`cake_lpr`-verified (`s VERIFIED UNSAT`) unconditional refutation proofs.
- `engine/torus_verify.cpp`, `engine/torus5_fast.rs`, `engine/z339_fast.rs`, `engine/torus_ils.rs` — Dual independent C++20 and Rust exact orbit engines + ILS lower-bound census.
- `data/torus_witnesses.json` — Complete machine-readable witness & census record.
- `scripts/verify_six_kernels.py`, `scripts/verify_oracle.py`, `scripts/tamper_test.py` — Independent verification, live `cake_lpr` replay, and negative tamper suites.
- `paper/main.tex`, `dist/Donahue_2026_torus_reducible_3fibre_lrat_lean4.pdf`, `dist/arxiv_submission.tar.gz` — Publication-ready AMS-LaTeX white paper and clean-room arXiv source bundle.
