# Statement Fidelity Audit — Pillar 8 (`08_Torus_Reducible_3Fibre_LRAT_Lean4`)

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`)
- **License:** Apache-2.0

## Literal Fidelity to Standard Torus Reducible-Set Definitions

1. **Reducibility (`TorusLRAT/PeelingSoundness.lean`):**
   - A subset `S ⊆ G` of a finite odd-order abelian group `G` is reducible iff iterating the parallel-peeling operator `peelStep(S) = {v in S : exists u != w in S, u + w = 2v}` reaches the empty set in finitely many steps.
   - `TorusLRAT.IrreflMid` explicitly enforces pairwise distinctness (`u != v`, `w != v`, `u != w`), matching standard nontrivial 3-AP midpoints in odd-order abelian groups (proved for `(Z/5)^2`, `(Z/3)^3`, `Z/3 x (Z/5)^2`, and `Z/3 x Z/3 x Z/9`).
2. **DIMACS CNF <-> Lean 4 Soundness Alignment:**
   - `sat_sound_z5x5_K11` proves that any reducible subset of `(Z/5)^2` of size `>= 11` yields a subset `T'` of exact size `11` with `T' 0 = true`, `peelStep midZ5x5 T' 0 = false`, and `IsEmpty (peelIter midZ5x5 10 T')`.
   - `scripts/verify_oracle.py` audits every clause of `certs/z5x5_K11_uncond.cnf` (`525` vars, `3,744` clauses) and `certs/z3x3x3_K10_uncond.cnf` (`513` vars, `3,883` clauses) confirming 1-to-1 fidelity with those exact conditions (including `r = 0..R-2` survival transitions and `r = R-1` direct 3-AP-free clauses).
3. **Quotient Fibre Profile Fidelity (`TorusLRAT/WitnessesAndQuotient.lean`):**
   - `ValidZ15FibreProfile` encodes the exact 9 fibres of `(Z/15)^2 = (Z/3)^2 x (Z/5)^2` and all 12 affine lines of `AG(2, 3) = (Z/3)^2` (3 rows, 3 columns, 3 main diagonals, 3 anti-diagonals), each isomorphic as a group-theoretic slice to `Z/3 x (Z/5)^2`.
4. **Palomar Challenge/Solution Parity (`PalomarChallenge.lean` <-> `PalomarSolution.lean` <-> `comparator.json`):**
   - All 4 theorem signatures match verbatim under `namespace PalomarChallenge` and pass all 6 independent Lean 4.35.0 kernels with standard axioms only.
