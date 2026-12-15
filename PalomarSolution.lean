module

public import TorusLRAT

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

`PalomarSolution.lean` — Verified zero-`sorry` proofs discharging every zero-import
target signature in `PalomarChallenge.lean` via `TorusLRAT`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace PalomarChallenge

def IsEmpty {n : Nat} (S : Fin n → Bool) : Prop :=
  ∀ x : Fin n, S x = false

def card {n : Nat} (S : Fin n → Bool) : Nat :=
  (List.finRange n).countP S

def peelStep {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) (S : Fin n → Bool) (v : Fin n) : Bool :=
  S v && (List.finRange n).any (fun u => S u && (List.finRange n).any (fun w => S w && mid u v w))

def peelIter {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) : Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, S => S
  | r + 1, S => peelStep mid (peelIter mid r S)

def Reducible {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) (S : Fin n → Bool) : Prop :=
  ∃ m : Nat, IsEmpty (peelIter mid m S)

def IrreflMid {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) : Prop :=
  ∀ u v w : Fin n, mid u v w = true → u ≠ v ∧ w ≠ v ∧ u ≠ w

def midZ5x5 (u v w : Fin 25) : Bool :=
  (u != v) &&
  (w.val / 5 == (2 * (v.val / 5) + 5 - u.val / 5) % 5) &&
  (w.val % 5 == (2 * (v.val % 5) + 5 - u.val % 5) % 5)

def midZ3x3x3 (u v w : Fin 27) : Bool :=
  (u != v) &&
  (w.val / 9 == (2 * (v.val / 9) + 3 - u.val / 9) % 3) &&
  ((w.val / 3) % 3 == (2 * ((v.val / 3) % 3) + 3 - (u.val / 3) % 3) % 3) &&
  (w.val % 3 == (2 * (v.val % 3) + 3 - u.val % 3) % 3)

def midZ3xZ5x5 (u v w : Fin 75) : Bool :=
  (u != v) &&
  (w.val / 25 == (2 * (v.val / 25) + 3 - u.val / 25) % 3) &&
  ((w.val % 25) / 5 == (2 * ((v.val % 25) / 5) + 5 - (u.val % 25) / 5) % 5) &&
  (w.val % 5 == (2 * (v.val % 5) + 5 - u.val % 5) % 5)

def midZ3x3x9 (u v w : Fin 81) : Bool :=
  (u != v) &&
  (w.val / 27 == (2 * (v.val / 27) + 3 - u.val / 27) % 3) &&
  ((w.val / 9) % 3 == (2 * ((v.val / 9) % 3) + 3 - (u.val / 9) % 3) % 3) &&
  (w.val % 9 == (2 * (v.val % 9) + 9 - u.val % 9) % 9)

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

def countVal9 (v f0 f1 f2 f3 f4 f5 f6 f7 f8 : Nat) : Nat :=
  (if f0 = v then 1 else 0) + (if f1 = v then 1 else 0) + (if f2 = v then 1 else 0) +
  (if f3 = v then 1 else 0) + (if f4 = v then 1 else 0) + (if f5 = v then 1 else 0) +
  (if f6 = v then 1 else 0) + (if f7 = v then 1 else 0) + (if f8 = v then 1 else 0)

private theorem peelIter_eq {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) :
    ∀ r S, peelIter mid r S = TorusLRAT.peelIter mid r S := by
  intro r
  induction r with
  | zero => intro _; rfl
  | succ r ih =>
    intro S
    change peelStep mid (peelIter mid r S) = TorusLRAT.peelStep mid (TorusLRAT.peelIter mid r S)
    rw [ih S]; rfl

private theorem reducible_iff {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) (S : Fin n → Bool) :
    Reducible mid S ↔ TorusLRAT.Reducible mid S := by
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, by rwa [← peelIter_eq]⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by rwa [peelIter_eq]⟩

private theorem midZ5x5_eq : midZ5x5 = TorusLRAT.midZ5x5 := by
  funext u v w
  apply Bool.eq_iff_iff.mpr
  simp only [midZ5x5, TorusLRAT.midZ5x5, TorusLRAT.reflZ5x5, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Fin.ext_iff]
  have h1 : (2 * (v.val / 5) + 5 - u.val / 5) % 5 < 5 := Nat.mod_lt _ (by decide)
  have h2 : (2 * (v.val % 5) + 5 - u.val % 5) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hw := w.isLt
  constructor
  · rintro ⟨⟨huv, ha⟩, hb⟩; exact ⟨huv, by omega⟩
  · rintro ⟨huv, heq⟩; exact ⟨⟨huv, by omega⟩, by omega⟩

private theorem midZ3x3x3_eq : midZ3x3x3 = TorusLRAT.midZ3x3x3 := by
  funext u v w
  apply Bool.eq_iff_iff.mpr
  simp only [midZ3x3x3, TorusLRAT.midZ3x3x3, TorusLRAT.reflZ3x3x3, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Fin.ext_iff]
  have h1 : (2 * (v.val / 9) + 3 - u.val / 9) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h2 : (2 * ((v.val / 3) % 3) + 3 - (u.val / 3) % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h3 : (2 * (v.val % 3) + 3 - u.val % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hw := w.isLt
  constructor
  · rintro ⟨⟨⟨huv, ha⟩, hb⟩, hc⟩; exact ⟨huv, by omega⟩
  · rintro ⟨huv, heq⟩; exact ⟨⟨⟨huv, by omega⟩, by omega⟩, by omega⟩

private theorem midZ3xZ5x5_eq : midZ3xZ5x5 = TorusLRAT.midZ3xZ5x5 := by
  funext u v w
  apply Bool.eq_iff_iff.mpr
  simp only [midZ3xZ5x5, TorusLRAT.midZ3xZ5x5, TorusLRAT.reflZ3xZ5x5, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Fin.ext_iff]
  have h1 : (2 * (v.val / 25) + 3 - u.val / 25) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h2 : (2 * ((v.val % 25) / 5) + 5 - (u.val % 25) / 5) % 5 < 5 := Nat.mod_lt _ (by decide)
  have h3 : (2 * (v.val % 5) + 5 - u.val % 5) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hw := w.isLt
  constructor
  · rintro ⟨⟨⟨huv, ha⟩, hb⟩, hc⟩; exact ⟨huv, by omega⟩
  · rintro ⟨huv, heq⟩; exact ⟨⟨⟨huv, by omega⟩, by omega⟩, by omega⟩

private theorem midZ3x3x9_eq : midZ3x3x9 = TorusLRAT.midZ3x3x9 := by
  funext u v w
  apply Bool.eq_iff_iff.mpr
  simp only [midZ3x3x9, TorusLRAT.midZ3x3x9, TorusLRAT.reflZ3x3x9, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Fin.ext_iff]
  have h1 : (2 * (v.val / 27) + 3 - u.val / 27) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h2 : (2 * ((v.val / 9) % 3) + 3 - (u.val / 9) % 3) % 3 < 3 := Nat.mod_lt _ (by decide)
  have h3 : (2 * (v.val % 9) + 9 - u.val % 9) % 9 < 9 := Nat.mod_lt _ (by decide)
  have hw := w.isLt
  constructor
  · rintro ⟨⟨⟨huv, ha⟩, hb⟩, hc⟩; exact ⟨huv, by omega⟩
  · rintro ⟨huv, heq⟩; exact ⟨⟨⟨huv, by omega⟩, by omega⟩, by omega⟩

private theorem toLibProfile {f0 f1 f2 f3 f4 f5 f6 f7 f8 : Nat}
    (h : ValidZ15FibreProfile f0 f1 f2 f3 f4 f5 f6 f7 f8) :
    TorusLRAT.ValidZ15FibreProfile f0 f1 f2 f3 f4 f5 f6 f7 f8 :=
  ⟨h.le10_0, h.le10_1, h.le10_2, h.le10_3, h.le10_4, h.le10_5, h.le10_6, h.le10_7, h.le10_8,
   h.row0, h.row1, h.row2, h.col0, h.col1, h.col2, h.d0, h.d1, h.d2, h.a0, h.a1, h.a2⟩

theorem target_uncond_peeling_round_bound :
    ∀ (n : Nat) (mid : Fin n → Fin n → Fin n → Bool),
      IrreflMid mid →
      ∀ (S : Fin n → Bool), Reducible mid S → 2 ≤ card S →
        IsEmpty (peelIter mid (card S - 1) S) := by
  intro n mid hirr S hred hge2
  rw [peelIter_eq]
  exact TorusLRAT.peel_rounds_le_card_sub_one hirr ((reducible_iff mid S).mp hred) hge2

theorem target_sat_soundness_z5x5_and_z3x3x3 :
    (∀ S : Fin 25 → Bool, Reducible midZ5x5 S → 11 ≤ card S →
      ∃ T' : Fin 25 → Bool, card T' = 11 ∧ T' ⟨0, Nat.zero_lt_succ 24⟩ = true ∧
        peelStep midZ5x5 T' ⟨0, Nat.zero_lt_succ 24⟩ = false ∧ IsEmpty (peelIter midZ5x5 10 T')) ∧
    (∀ S : Fin 27 → Bool, Reducible midZ3x3x3 S → 10 ≤ card S →
      ∃ T' : Fin 27 → Bool, card T' = 10 ∧ T' ⟨0, Nat.zero_lt_succ 26⟩ = true ∧
        peelStep midZ3x3x3 T' ⟨0, Nat.zero_lt_succ 26⟩ = false ∧ IsEmpty (peelIter midZ3x3x3 9 T')) := by
  rw [midZ5x5_eq, midZ3x3x3_eq]
  constructor
  · intro S hred hge
    obtain ⟨T', hc, h0, hp0, hemp⟩ := TorusLRAT.sat_sound_z5x5_K11 S ((reducible_iff _ S).mp hred) hge
    exact ⟨T', hc, h0, hp0, by rwa [peelIter_eq]⟩
  · intro S hred hge
    obtain ⟨T', hc, h0, hp0, hemp⟩ := TorusLRAT.sat_sound_z3x3x3_K10 S ((reducible_iff _ S).mp hred) hge
    exact ⟨T', hc, h0, hp0, by rwa [peelIter_eq]⟩

theorem target_four_torus_witnesses :
    (∃ S : Fin 25 → Bool, card S = 10 ∧ Reducible midZ5x5 S) ∧
    (∃ S : Fin 27 → Bool, card S = 9 ∧ Reducible midZ3x3x3 S) ∧
    (∃ S : Fin 75 → Bool, card S = 28 ∧ Reducible midZ3xZ5x5 S) ∧
    (∃ S : Fin 81 → Bool, card S = 26 ∧ Reducible midZ3x3x9 S ∧ 25 * 81 < 26 * 81) := by
  rw [midZ5x5_eq, midZ3x3x3_eq, midZ3xZ5x5_eq, midZ3x3x9_eq]
  refine ⟨⟨TorusLRAT.ofList TorusLRAT.witZ5x5, TorusLRAT.witness_z5x5_certified.1,
           (reducible_iff _ _).mpr TorusLRAT.witness_z5x5_certified.2⟩,
          ⟨TorusLRAT.ofList TorusLRAT.witZ3x3x3, TorusLRAT.witness_z3x3x3_certified.1,
           (reducible_iff _ _).mpr TorusLRAT.witness_z3x3x3_certified.2⟩,
          ⟨TorusLRAT.ofList TorusLRAT.witZ3xZ5x5, TorusLRAT.witness_z3_x_z5x5_certified.1,
           (reducible_iff _ _).mpr TorusLRAT.witness_z3_x_z5x5_certified.2⟩,
          ⟨TorusLRAT.ofList TorusLRAT.witZ3x3x9, TorusLRAT.witness_z3x3x9_certified.1,
           (reducible_iff _ _).mpr TorusLRAT.witness_z3x3x9_certified.2.1,
           TorusLRAT.witness_z3x3x9_certified.2.2⟩⟩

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
      countVal9 10 f0 f1 f2 f3 f4 f5 f6 f7 f8 ≤ 3) :=
  ⟨fun _ _ _ _ _ _ _ _ _ h => TorusLRAT.torus15_upper_82 (toLibProfile h),
   fun _ _ _ _ _ _ _ _ _ h hs => (TorusLRAT.torus15_size82_classification (toLibProfile h) hs).2,
   fun _ _ _ _ _ _ _ _ _ h hs => TorusLRAT.torus15_size81_ten_le_3 (toLibProfile h) hs⟩

end PalomarChallenge
