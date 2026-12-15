module

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`PalomarChallenge.lean` — Self-contained, zero-import Palomar Comparator
statement file (≤1000 lines, ≤100 KiB) specifying the four headline theorems on
finite odd-order torus midpoint-reducible sets, unconditional parallel-peeling SAT
soundness, exact 2D/3D maximal reducible witnesses, and `(ℤ/15)²` quotient rigidity.
Intentionally contains `sorry` stubs discharged in `PalomarSolution.lean`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace PalomarChallenge

/-- Empty predicate on finite boolean subsets `Fin n → Bool`. -/
def IsEmpty {n : Nat} (S : Fin n → Bool) : Prop :=
  ∀ x : Fin n, S x = false

/-- Cardinality of a finite boolean subset `Fin n → Bool`. -/
def card {n : Nat} (S : Fin n → Bool) : Nat :=
  (List.finRange n).countP S

/-- One parallel peeling round: keeps `v ∈ S` iff `v` is the midpoint of some pair `u, w ∈ S`. -/
def peelStep {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) (S : Fin n → Bool) (v : Fin n) : Bool :=
  S v && (List.finRange n).any (fun u => S u && (List.finRange n).any (fun w => S w && mid u v w))

/-- Iterated parallel peeling (`r` rounds). -/
def peelIter {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) : Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, S => S
  | r + 1, S => peelStep mid (peelIter mid r S)

/-- `S` is midpoint-reducible iff iterated parallel peeling empties `S` in finitely many rounds. -/
def Reducible {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) (S : Fin n → Bool) : Prop :=
  ∃ m : Nat, IsEmpty (peelIter mid m S)

/-- Irreflexivity of a midpoint relation: every midpoint triple consists of three distinct elements. -/
def IrreflMid {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) : Prop :=
  ∀ u v w : Fin n, mid u v w = true → u ≠ v ∧ w ≠ v ∧ u ≠ w

/-- Midpoint predicate on `(ℤ/5)²` (`v = 5*x + y`, `2v ≡ u + w mod (5,5)`, `u ≠ v`). -/
def midZ5x5 (u v w : Fin 25) : Bool :=
  (u != v) &&
  (w.val / 5 == (2 * (v.val / 5) + 5 - u.val / 5) % 5) &&
  (w.val % 5 == (2 * (v.val % 5) + 5 - u.val % 5) % 5)

/-- Midpoint predicate on `(ℤ/3)³` (`v = 9*x + 3*y + z`, `2v ≡ u + w mod (3,3,3)`, `u ≠ v`). -/
def midZ3x3x3 (u v w : Fin 27) : Bool :=
  (u != v) &&
  (w.val / 9 == (2 * (v.val / 9) + 3 - u.val / 9) % 3) &&
  ((w.val / 3) % 3 == (2 * ((v.val / 3) % 3) + 3 - (u.val / 3) % 3) % 3) &&
  (w.val % 3 == (2 * (v.val % 3) + 3 - u.val % 3) % 3)

/-- Midpoint predicate on `ℤ/3 × (ℤ/5)²` (`v = 25*r + 5*x + y`, `u ≠ v`). -/
def midZ3xZ5x5 (u v w : Fin 75) : Bool :=
  (u != v) &&
  (w.val / 25 == (2 * (v.val / 25) + 3 - u.val / 25) % 3) &&
  ((w.val % 25) / 5 == (2 * ((v.val % 25) / 5) + 5 - (u.val % 25) / 5) % 5) &&
  (w.val % 5 == (2 * (v.val % 5) + 5 - u.val % 5) % 5)

/-- Midpoint predicate on `ℤ/3 × ℤ/3 × ℤ/9` (`v = 27*x + 9*y + z`, `u ≠ v`). -/
def midZ3x3x9 (u v w : Fin 81) : Bool :=
  (u != v) &&
  (w.val / 27 == (2 * (v.val / 27) + 3 - u.val / 27) % 3) &&
  ((w.val / 9) % 3 == (2 * ((v.val / 9) % 3) + 3 - (u.val / 9) % 3) % 3) &&
  (w.val % 9 == (2 * (v.val % 9) + 9 - u.val % 9) % 9)

/-- Quotient fibre-size profile on `(ℤ/15)² = (ℤ/3)² × (ℤ/5)²` satisfying `≤ 10` per fibre
    and `≤ 28` on all 12 affine lines of `(ℤ/3)²`. -/
structure ValidZ15FibreProfile (f0 f1 f2 f3 f4 f5 f6 f7 f8 : Nat) : Prop where
  le10_0 : f0 ≤ 10
  le10_1 : f1 ≤ 10
  le10_2 : f2 ≤ 10
  le10_3 : f3 ≤ 10
  le10_4 : f4 ≤ 10
  le10_5 : f5 ≤ 10
  le10_6 : f6 ≤ 10
  le10_7 : f7 ≤ 10
  le10_8 : f8 ≤ 10
  row0 : f0 + f1 + f2 ≤ 28
  row1 : f3 + f4 + f5 ≤ 28
  row2 : f6 + f7 + f8 ≤ 28
  col0 : f0 + f3 + f6 ≤ 28
  col1 : f1 + f4 + f7 ≤ 28
  col2 : f2 + f5 + f8 ≤ 28
  d0 : f0 + f4 + f8 ≤ 28
  d1 : f1 + f5 + f6 ≤ 28
  d2 : f2 + f3 + f7 ≤ 28
  a0 : f0 + f5 + f7 ≤ 28
  a1 : f1 + f3 + f8 ≤ 28
  a2 : f2 + f4 + f6 ≤ 28

/-- Number of the 9 fibres equal to `v`. -/
def countVal9 (v f0 f1 f2 f3 f4 f5 f6 f7 f8 : Nat) : Nat :=
  (if f0 = v then 1 else 0) + (if f1 = v then 1 else 0) + (if f2 = v then 1 else 0) +
  (if f3 = v then 1 else 0) + (if f4 = v then 1 else 0) + (if f5 = v then 1 else 0) +
  (if f6 = v then 1 else 0) + (if f7 = v then 1 else 0) + (if f8 = v then 1 else 0)

/-- Target 1: Unconditional `R = |S| - 1` parallel-peeling round bound for any finite irreflexive midpoint relation. -/
theorem target_uncond_peeling_round_bound :
    ∀ (n : Nat) (mid : Fin n → Fin n → Fin n → Bool),
      IrreflMid mid →
      ∀ (S : Fin n → Bool), Reducible mid S → 2 ≤ card S →
        IsEmpty (peelIter mid (card S - 1) S) := by
  sorry

/-- Target 2: Unconditional translation-to-0 SAT soundness for `(ℤ/5)²` (`K = 11, R = 10`) and `(ℤ/3)³` (`K = 10, R = 9`). -/
theorem target_sat_soundness_z5x5_and_z3x3x3 :
    (∀ S : Fin 25 → Bool, Reducible midZ5x5 S → 11 ≤ card S →
      ∃ T' : Fin 25 → Bool, card T' = 11 ∧ T' ⟨0, Nat.zero_lt_succ 24⟩ = true ∧
        peelStep midZ5x5 T' ⟨0, Nat.zero_lt_succ 24⟩ = false ∧ IsEmpty (peelIter midZ5x5 10 T')) ∧
    (∀ S : Fin 27 → Bool, Reducible midZ3x3x3 S → 10 ≤ card S →
      ∃ T' : Fin 27 → Bool, card T' = 10 ∧ T' ⟨0, Nat.zero_lt_succ 26⟩ = true ∧
        peelStep midZ3x3x3 T' ⟨0, Nat.zero_lt_succ 26⟩ = false ∧ IsEmpty (peelIter midZ3x3x3 9 T')) := by
  sorry

/-- Target 3: Exact maximal reducible set lower witnesses across all four 2D/3D odd-order tori (`10`, `9`, `28`, `26` with `26/81 > 25/81`). -/
theorem target_four_torus_witnesses :
    (∃ S : Fin 25 → Bool, card S = 10 ∧ Reducible midZ5x5 S) ∧
    (∃ S : Fin 27 → Bool, card S = 9 ∧ Reducible midZ3x3x3 S) ∧
    (∃ S : Fin 75 → Bool, card S = 28 ∧ Reducible midZ3xZ5x5 S) ∧
    (∃ S : Fin 81 → Bool, card S = 26 ∧ Reducible midZ3x3x9 S ∧ 25 * 81 < 26 * 81) := by
  sorry

/-- Target 4: Quotient rigidity on `(ℤ/15)²`: `M(15, 2) ≤ 82`, complete size-82 classification, and `≤ 3` tens at size 81. -/
theorem target_torus15_quotient_rigidity :
    (∀ f0 f1 f2 f3 f4 f5 f6 f7 f8 : Nat,
      ValidZ15FibreProfile f0 f1 f2 f3 f4 f5 f6 f7 f8 →
      f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 ≤ 82) ∧
    (∀ f0 f1 f2 f3 f4 f5 f6 f7 f8 : Nat,
      ValidZ15FibreProfile f0 f1 f2 f3 f4 f5 f6 f7 f8 →
      f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 = 82 →
      (countVal9 10 f0 f1 f2 f3 f4 f5 f6 f7 f8 = 1 ∧
       countVal9 9 f0 f1 f2 f3 f4 f5 f6 f7 f8 = 8 ∧
       countVal9 8 f0 f1 f2 f3 f4 f5 f6 f7 f8 = 0) ∨
      (countVal9 10 f0 f1 f2 f3 f4 f5 f6 f7 f8 = 2 ∧
       countVal9 9 f0 f1 f2 f3 f4 f5 f6 f7 f8 = 6 ∧
       countVal9 8 f0 f1 f2 f3 f4 f5 f6 f7 f8 = 1)) ∧
    (∀ f0 f1 f2 f3 f4 f5 f6 f7 f8 : Nat,
      ValidZ15FibreProfile f0 f1 f2 f3 f4 f5 f6 f7 f8 →
      f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 = 81 →
      countVal9 10 f0 f1 f2 f3 f4 f5 f6 f7 f8 ≤ 3) := by
  sorry

end PalomarChallenge
