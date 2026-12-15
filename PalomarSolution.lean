import TorusLRAT

/-!
# Palomar Solution — Pillar 8: Certified 2D/3D Torus Reducible Bounds & SAT Soundness

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace PalomarChallenge

open TorusLRAT

theorem target_uncond_peeling_round_bound :
    ∀ (n : Nat) (mid : Fin n → Fin n → Fin n → Bool),
      IrreflMid mid →
      ∀ (S : Fin n → Bool), Reducible mid S → 2 ≤ card S →
        IsEmpty (peelIter mid (card S - 1) S) :=
  fun _ _ hirr _ hred hge2 => peel_rounds_le_card_sub_one hirr hred hge2

theorem target_sat_soundness_z5x5_and_z3x3x3 :
    (∀ S : Fin 25 → Bool, Reducible midZ5x5 S → 11 ≤ card S →
      ∃ T' : Fin 25 → Bool, card T' = 11 ∧ T' ⟨0, by decide⟩ = true ∧
        peelStep midZ5x5 T' ⟨0, by decide⟩ = false ∧ IsEmpty (peelIter midZ5x5 10 T')) ∧
    (∀ S : Fin 27 → Bool, Reducible midZ3x3x3 S → 10 ≤ card S →
      ∃ T' : Fin 27 → Bool, card T' = 10 ∧ T' ⟨0, by decide⟩ = true ∧
        peelStep midZ3x3x3 T' ⟨0, by decide⟩ = false ∧ IsEmpty (peelIter midZ3x3x3 9 T')) :=
  ⟨sat_sound_z5x5_K11, sat_sound_z3x3x3_K10⟩

theorem target_four_torus_witnesses :
    (card (ofList witZ5x5) = 10 ∧ Reducible midZ5x5 (ofList witZ5x5)) ∧
    (card (ofList witZ3x3x3) = 9 ∧ Reducible midZ3x3x3 (ofList witZ3x3x3)) ∧
    (card (ofList witZ3xZ5x5) = 28 ∧ Reducible midZ3xZ5x5 (ofList witZ3xZ5x5)) ∧
    (card (ofList witZ3x3x9) = 26 ∧ Reducible midZ3x3x9 (ofList witZ3x3x9) ∧ 25 * 81 < 26 * 81) :=
  ⟨witness_z5x5_certified, witness_z3x3x3_certified, witness_z3_x_z5x5_certified, witness_z3x3x9_certified⟩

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
  ⟨fun _ _ _ _ _ _ _ _ _ h => torus15_upper_82 h,
   fun _ _ _ _ _ _ _ _ _ h hs => (torus15_size82_classification h hs).2,
   fun _ _ _ _ _ _ _ _ _ h hs => torus15_size81_ten_le_3 h hs⟩

end PalomarChallenge
