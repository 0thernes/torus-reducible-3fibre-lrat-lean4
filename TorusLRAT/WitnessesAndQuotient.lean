module

public import TorusLRAT.PeelingSoundness

/-!
# Certified 2D/3D Torus Reducible Witnesses, Group SAT Soundness Instances, and `(ℤ/15)²` Quotient Rigidity

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4.35.0 proofs certifying:
1. **Fast Elimination-Order Soundness (`reducible_of_elim_order`):** Any list `L : List (Fin n)`
   whose head is unblocked in its tail at every step defines a `Reducible` subset of cardinality
   `L.length` (when duplicate-free).
2. **All Four Exact Maximal Reducible Witnesses (inside the Lean 4 kernel):**
   - `M(5, 2) ≥ 10`: explicit size-`10` reducible witness in `(ℤ/5)²`.
   - `M(3, 3, 3) ≥ 9`: explicit size-`9` reducible witness in `(ℤ/3)³`.
   - `M(ℤ/3 × (ℤ/5)²) ≥ 28`: explicit size-`28` reducible witness in `ℤ/3 × (ℤ/5)²`.
   - `M(ℤ/3 × ℤ/3 × ℤ/9) ≥ 26`: explicit size-`26` reducible witness in `ℤ/3 × ℤ/3 × ℤ/9`
     (strictly exceeding Çıracıoğlu's 3D density `25/81`: `26/81 > 25/81`).
3. **Instantiated Unconditional SAT Soundness (`sat_sound_z5x5_K11`, `sat_sound_z3x3x3_K10`):**
   Direct instantiations of `uncond_sat_encoding_sound` onto `(ℤ/5)²` (`K = 11, R = 10`) and
   `(ℤ/3)³` (`K = 10, R = 9`), formally proving that UNSAT of our HOL4/`cake_lpr`-certified CNFs
   establishes `M(5, 2) ≤ 10` and `M(3, 3, 3) ≤ 9`.
4. **Quotient Rigidity on `(ℤ/15)² = (ℤ/3)² × (ℤ/5)²` (`torus15_upper_82`,
   `torus15_size82_classification`, `torus15_size81_ten_le_3`):**
   Given the per-fibre cap `≤ 10` (`M(5, 2) = 10`) and the 3-fibre affine-line cap `≤ 28`
   (`M(ℤ/3 × (ℤ/5)²) = 28`) on all 12 affine lines of `(ℤ/3)²`, proves:
   - `M(15, 2) ≤ 82` unconditionally;
   - Every hypothetical size-`82` set has fibre sizes either `(10, 9×8)` or `(10, 10, 8, 9×6)`
     with `{10, 10, 8}` collinear;
   - Every size-`81` set has at most three size-`10` fibres.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace TorusLRAT

/-! ## Section 1. Elimination-Order Certification Bridge -/

def ofList {n : Nat} (L : List (Fin n)) (x : Fin n) : Bool :=
  L.any (fun y => x == y)

theorem ofList_eq_true_iff {n : Nat} (L : List (Fin n)) (x : Fin n) :
    ofList L x = true ↔ x ∈ L := by
  unfold ofList
  rw [List.any_eq_true]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have := beq_iff_eq.mp hxy
    exact this ▸ hy
  · intro hx
    exact ⟨x, hx, beq_self_eq_true x⟩

def listNodupBool {n : Nat} : List (Fin n) → Bool
  | [] => true
  | a :: as => !(as.any (fun y => a == y)) && listNodupBool as

theorem nodup_of_listNodupBool {n : Nat} :
    ∀ L : List (Fin n), listNodupBool L = true → L.Nodup
  | [], _ => List.nodup_nil
  | a :: as, h => by
    simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    rw [List.nodup_cons]
    refine ⟨?_, nodup_of_listNodupBool as h.2⟩
    intro hm
    have := h.1 a hm
    simp at this

theorem card_ofList_eq_length {n : Nat} (L : List (Fin n)) (hnd : L.Nodup) :
    card (ofList L) = L.length := by
  -- Prove by induction on `L` using `countP` additivity.
  induction L with
  | nil =>
    have hemp : IsEmpty (ofList ([] : List (Fin n))) := fun _ => rfl
    exact (card_eq_zero_iff _).mpr hemp
  | cons a as ih =>
    have ha : a ∉ as := (List.nodup_cons.mp hnd).1
    have has : as.Nodup := (List.nodup_cons.mp hnd).2
    have hsplit : ∀ (M : List (Fin n)), M.Nodup → a ∈ M →
        M.countP (ofList (a :: as)) = M.countP (ofList as) + 1 := by
      intro M
      induction M with
      | nil => intro _ hm; simp at hm
      | cons u us ihu =>
        intro hM hm
        have hu : u ∉ us := (List.nodup_cons.mp hM).1
        have hus : us.Nodup := (List.nodup_cons.mp hM).2
        simp only [List.mem_cons] at hm
        simp only [List.countP_cons]
        rcases hm with rfl | hmem
        · have h1 : ofList (a :: as) a = true := (ofList_eq_true_iff _ _).mpr (List.mem_cons_self ..)
          have h2 : ofList as a = false := by
            cases hb : ofList as a
            · rfl
            · exact False.elim (ha ((ofList_eq_true_iff as a).mp hb))
          rw [h1, h2]; simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
          have hsame : us.countP (ofList (a :: as)) = us.countP (ofList as) := by
            clear ih ihu hM h1 h2 hus
            induction us with
            | nil => rfl
            | cons v vs ihv =>
              have hne : v ≠ a := fun h => hu (h ▸ List.mem_cons_self ..)
              have hna : a ∉ vs := fun h => hu (List.mem_cons_of_mem v h)
              have hveq : ofList (a :: as) v = ofList as v := by
                simp only [ofList, List.any_cons]
                have hbf : (v == a) = false := by
                  cases hb : (v == a); rfl; exact absurd (beq_iff_eq.mp hb) hne
                simp [hbf]
              simp only [List.countP_cons, hveq, ihv hna]
          rw [hsame]
        · have hne : u ≠ a := fun h => hu (h ▸ hmem)
          have hueq : ofList (a :: as) u = ofList as u := by
            simp only [ofList, List.any_cons]
            have hbf : (u == a) = false := by
              cases hb : (u == a); rfl; exact absurd (beq_iff_eq.mp hb) hne
            simp [hbf]
          rw [hueq, ihu hus hmem]
          cases ofList as u <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero] <;> omega
    unfold card
    rw [hsplit (List.finRange n) (List.nodup_finRange n) (List.mem_finRange a)]
    change card (ofList as) + 1 = as.length + 1
    rw [ih has]

/-- Check that each head `a` is not the midpoint of any pair `(u, refl a u)` in `as`. -/
def isValidElimOrder {n : Nat} (refl : Fin n → Fin n → Fin n) : List (Fin n) → Bool
  | [] => true
  | a :: as =>
    !(as.any (fun u => u != a && as.any (fun w => w == refl a u))) && isValidElimOrder refl as

/-- **Elimination-Order Soundness Theorem:** Whenever `mid` is irreflexive and agrees with `refl`,
    any list passing `isValidElimOrder refl L = true` is `Reducible mid (ofList L)`. -/
theorem reducible_of_elim_order {n : Nat}
    (mid : Fin n → Fin n → Fin n → Bool) (refl : Fin n → Fin n → Fin n)
    (hirr : IrreflMid mid)
    (hmid_refl : ∀ u v w : Fin n, mid u v w = true → w = refl v u) :
    ∀ L : List (Fin n), isValidElimOrder refl L = true →
      IsEmpty (peelIter mid L.length (ofList L))
  | [], _ => fun _ => rfl
  | a :: as, h => by
    simp only [isValidElimOrder, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at h
    have hstep_sub : SubSet (peelStep mid (ofList (a :: as))) (ofList as) := by
      intro v hv
      have hmem : v ∈ a :: as := (ofList_eq_true_iff _ _).mp (peelStep_sub mid _ v hv)
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hvas
      · -- Show `v = a` cannot be blocked in `a :: as`
        simp only [peelStep, Bool.and_eq_true, List.any_eq_true] at hv
        rcases hv with ⟨_, u, _, hSu, w, _, hSw, hmuw⟩
        rcases hirr u v w hmuw with ⟨huv, hwv, _⟩
        have hu_mem : u ∈ as := by
          have := (ofList_eq_true_iff _ _).mp hSu
          simp only [List.mem_cons] at this
          rcases this with rfl | hm; exact absurd rfl huv; exact hm
        have hw_mem : w ∈ as := by
          have := (ofList_eq_true_iff _ _).mp hSw
          simp only [List.mem_cons] at this
          rcases this with rfl | hm; exact absurd rfl hwv; exact hm
        have hrefl := hmid_refl u v w hmuw
        have hnot := h.1 u hu_mem
        have hne_b : (u != v) = true := bne_iff_ne.mpr huv
        have hweq_b : as.any (fun w' => w' == refl v u) = true :=
          List.any_eq_true.mpr ⟨w, hw_mem, beq_iff_eq.mpr hrefl⟩
        simp [hne_b, hweq_b] at hnot
      · exact (ofList_eq_true_iff as v).mpr hvas
    have hih := reducible_of_elim_order mid refl hirr hmid_refl as h.2
    intro x
    have hpeel_eq : peelIter mid (a :: as).length (ofList (a :: as)) =
        peelIter mid as.length (peelStep mid (ofList (a :: as))) := by
      simp only [List.length_cons]
      have helper : ∀ (k : Nat) (T : Fin n → Bool),
          peelIter mid (k + 1) T = peelIter mid k (peelStep mid T) := by
        intro k
        induction k with
        | zero => intro T; rfl
        | succ m ihm =>
          intro T
          change peelStep mid (peelIter mid (m + 1) T) = peelStep mid (peelIter mid m (peelStep mid T))
          rw [ihm T]
      exact helper as.length (ofList (a :: as))
    rw [hpeel_eq]
    cases hx : peelIter mid as.length (peelStep mid (ofList (a :: as))) x
    · rfl
    · have hle := peelIter_mono mid as.length hstep_sub x hx
      rw [hih x] at hle; cases hle

/-! ## Section 2. Concrete Odd-Order Torus Groups and Reflection Laws -/

private theorem mod3_refl_eq_left (a b : Nat) (ha : a < 3) (hb : b < 3)
    (h : (2 * a + 3 - b) % 3 = a) : b = a := by omega
private theorem mod3_refl_eq_right (a b : Nat) (ha : a < 3) (hb : b < 3)
    (h : (2 * a + 3 - b) % 3 = b) : b = a := by omega
private theorem mod5_refl_eq_left (a b : Nat) (ha : a < 5) (hb : b < 5)
    (h : (2 * a + 5 - b) % 5 = a) : b = a := by omega
private theorem mod5_refl_eq_right (a b : Nat) (ha : a < 5) (hb : b < 5)
    (h : (2 * a + 5 - b) % 5 = b) : b = a := by omega
private theorem mod9_refl_eq_left (a b : Nat) (ha : a < 9) (hb : b < 9)
    (h : (2 * a + 9 - b) % 9 = a) : b = a := by omega
private theorem mod9_refl_eq_right (a b : Nat) (ha : a < 9) (hb : b < 9)
    (h : (2 * a + 9 - b) % 9 = b) : b = a := by omega
private theorem mod5_shift_cancel (a t : Nat) (ha : a < 5) (ht : t < 5) :
    ((a + t) % 5 + 5 - t) % 5 = a ∧ ((a + 5 - t) % 5 + t) % 5 = a := by omega
private theorem mod5_shift_refl (a b t : Nat) (ha : a < 5) (hb : b < 5) (_ht : t < 5) :
    (2 * ((a + t) % 5) + 5 - (b + t) % 5) % 5 = ((2 * a + 5 - b) % 5 + t) % 5 := by omega
private theorem mod3_shift_cancel (a t : Nat) (ha : a < 3) (ht : t < 3) :
    ((a + t) % 3 + 3 - t) % 3 = a ∧ ((a + 3 - t) % 3 + t) % 3 = a := by omega
private theorem mod3_shift_refl (a b t : Nat) (ha : a < 3) (hb : b < 3) (_ht : t < 3) :
    (2 * ((a + t) % 3) + 3 - (b + t) % 3) % 3 = ((2 * a + 3 - b) % 3 + t) % 3 := by omega

private theorem mod3_lt (x : Nat) : x % 3 < 3 := Nat.mod_lt x (by decide)
private theorem mod5_lt (x : Nat) : x % 5 < 5 := Nat.mod_lt x (by decide)
private theorem mod9_lt (x : Nat) : x % 9 < 9 := Nat.mod_lt x (by decide)
private theorem div9_lt3 (x : Fin 27) : x.val / 9 < 3 := by have := x.isLt; omega
private theorem div25_lt3 (x : Fin 75) : x.val / 25 < 3 := by have := x.isLt; omega
private theorem mod25_div5_lt5 (x : Fin 75) : (x.val % 25) / 5 < 5 := by have := Nat.mod_lt x.val (show 0 < 25 by decide); omega
private theorem div27_lt3 (x : Fin 81) : x.val / 27 < 3 := by have := x.isLt; omega
private theorem div5_lt5 (x : Fin 25) : x.val / 5 < 5 := by have := x.isLt; omega
private theorem recombine25 (a b : Fin 25) (hx : a.val / 5 = b.val / 5) (hy : a.val % 5 = b.val % 5) : a = b := by
  apply Fin.ext; have := a.isLt; have := b.isLt; omega
private theorem recombine27 (a b : Fin 27) (hx : a.val / 9 = b.val / 9)
    (hy : (a.val / 3) % 3 = (b.val / 3) % 3) (hz : a.val % 3 = b.val % 3) : a = b := by
  apply Fin.ext; have := a.isLt; have := b.isLt; omega
private theorem recombine75 (a b : Fin 75) (hr : a.val / 25 = b.val / 25)
    (hx : (a.val % 25) / 5 = (b.val % 25) / 5) (hy : a.val % 5 = b.val % 5) : a = b := by
  apply Fin.ext; have := a.isLt; have := b.isLt; omega
private theorem recombine81 (a b : Fin 81) (hx : a.val / 27 = b.val / 27)
    (hy : (a.val / 9) % 3 = (b.val / 9) % 3) (hz : a.val % 9 = b.val % 9) : a = b := by
  apply Fin.ext; have := a.isLt; have := b.isLt; omega

/-- `(ℤ/5)²`: index `v = 5*x + y` (`0 ≤ v < 25`), reflection `2v - u mod (5,5)`. -/
def reflZ5x5 (v u : Fin 25) : Fin 25 :=
  let vx := v.val / 5; let vy := v.val % 5
  let ux := u.val / 5; let uy := u.val % 5
  let wx := (2 * vx + 5 - ux) % 5
  let wy := (2 * vy + 5 - uy) % 5
  ⟨wx * 5 + wy, by omega⟩

def midZ5x5 (u v w : Fin 25) : Bool :=
  (u != v) && (w == reflZ5x5 v u)

theorem irrefl_midZ5x5 : IrreflMid midZ5x5 := by
  intro u v w h
  simp only [midZ5x5, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨huv, rfl⟩
  refine ⟨huv, ?_, ?_⟩
  · intro heq
    have hv := congrArg Fin.val heq; simp only [reflZ5x5] at hv
    have hx := mod5_refl_eq_left (v.val / 5) (u.val / 5) (by omega) (by omega) (by omega)
    have hy := mod5_refl_eq_left (v.val % 5) (u.val % 5) (by omega) (by omega) (by omega)
    apply huv; apply Fin.ext; omega
  · intro heq
    have hv := congrArg Fin.val heq; simp only [reflZ5x5] at hv
    have hx := mod5_refl_eq_right (v.val / 5) (u.val / 5) (by omega) (by omega) (by omega)
    have hy := mod5_refl_eq_right (v.val % 5) (u.val % 5) (by omega) (by omega) (by omega)
    apply huv; apply Fin.ext; omega

theorem trans_midZ5x5 : ∀ x₀ : Fin 25, ∃ f g : Fin 25 → Fin 25,
    (∀ x, f (g x) = x) ∧ (∀ x, g (f x) = x) ∧
    (∀ u v w, midZ5x5 (g u) (g v) (g w) = midZ5x5 u v w) ∧
    g ⟨0, by decide⟩ = x₀ := by
  intro x₀
  let tx := x₀.val / 5
  let ty := x₀.val % 5
  have htx : tx < 5 := by omega
  have hty : ty < 5 := by omega
  let g : Fin 25 → Fin 25 := fun p =>
    ⟨((p.val / 5 + tx) % 5) * 5 + (p.val % 5 + ty) % 5, by omega⟩
  let f : Fin 25 → Fin 25 := fun p =>
    ⟨((p.val / 5 + 5 - tx) % 5) * 5 + (p.val % 5 + 5 - ty) % 5, by omega⟩
  have hfg : ∀ x, f (g x) = x := fun x => by
    apply Fin.ext; simp only [f, g]
    have hx := (mod5_shift_cancel (x.val / 5) tx (by omega) htx).1
    have hy := (mod5_shift_cancel (x.val % 5) ty (by omega) hty).1
    have hdiv : (((x.val / 5 + tx) % 5) * 5 + (x.val % 5 + ty) % 5) / 5 = (x.val / 5 + tx) % 5 := by omega
    have hmod : (((x.val / 5 + tx) % 5) * 5 + (x.val % 5 + ty) % 5) % 5 = (x.val % 5 + ty) % 5 := by omega
    rw [hdiv, hmod, hx, hy]; omega
  have hgf : ∀ x, g (f x) = x := fun x => by
    apply Fin.ext; simp only [f, g]
    have hx := (mod5_shift_cancel (x.val / 5) tx (by omega) htx).2
    have hy := (mod5_shift_cancel (x.val % 5) ty (by omega) hty).2
    have hdiv : (((x.val / 5 + 5 - tx) % 5) * 5 + (x.val % 5 + 5 - ty) % 5) / 5 = (x.val / 5 + 5 - tx) % 5 := by omega
    have hmod : (((x.val / 5 + 5 - tx) % 5) * 5 + (x.val % 5 + 5 - ty) % 5) % 5 = (x.val % 5 + 5 - ty) % 5 := by omega
    rw [hdiv, hmod, hx, hy]; omega
  refine ⟨f, g, hfg, hgf, ?_, ?_⟩
  · intro u v w
    have h_inj : ∀ a b : Fin 25, g a = g b ↔ a = b := fun a b =>
      ⟨fun h => by have := congrArg f h; rw [hfg a, hfg b] at this; exact this, fun h => h ▸ rfl⟩
    have h_refl : reflZ5x5 (g v) (g u) = g (reflZ5x5 v u) := by
      apply Fin.ext; simp only [reflZ5x5, g]
      have hdv : (((v.val / 5 + tx) % 5) * 5 + (v.val % 5 + ty) % 5) / 5 = (v.val / 5 + tx) % 5 := by omega
      have hmv : (((v.val / 5 + tx) % 5) * 5 + (v.val % 5 + ty) % 5) % 5 = (v.val % 5 + ty) % 5 := by omega
      have hdu : (((u.val / 5 + tx) % 5) * 5 + (u.val % 5 + ty) % 5) / 5 = (u.val / 5 + tx) % 5 := by omega
      have hmu : (((u.val / 5 + tx) % 5) * 5 + (u.val % 5 + ty) % 5) % 5 = (u.val % 5 + ty) % 5 := by omega
      have hdr : (((2 * (v.val / 5) + 5 - u.val / 5) % 5) * 5 + (2 * (v.val % 5) + 5 - u.val % 5) % 5) / 5 =
                 (2 * (v.val / 5) + 5 - u.val / 5) % 5 := by omega
      have hmr : (((2 * (v.val / 5) + 5 - u.val / 5) % 5) * 5 + (2 * (v.val % 5) + 5 - u.val % 5) % 5) % 5 =
                 (2 * (v.val % 5) + 5 - u.val % 5) % 5 := by omega
      rw [hdv, hmv, hdu, hmu, hdr, hmr,
          mod5_shift_refl (v.val / 5) (u.val / 5) tx (by omega) (by omega) htx,
          mod5_shift_refl (v.val % 5) (u.val % 5) ty (by omega) (by omega) hty]
    unfold midZ5x5
    rw [h_refl]
    by_cases huv : u = v
    · subst huv; simp
    · have hguv : g u ≠ g v := fun h => huv ((h_inj u v).mp h)
      have hb1 : (g u != g v) = true := bne_iff_ne.mpr hguv
      have hb2 : (u != v) = true := bne_iff_ne.mpr huv
      rw [hb1, hb2]; simp only [Bool.true_and]
      by_cases hw : w = reflZ5x5 v u
      · subst hw; simp
      · have hgw : g w ≠ g (reflZ5x5 v u) := fun h => hw ((h_inj _ _).mp h)
        have hf1 : (g w == g (reflZ5x5 v u)) = false := by cases h : (g w == g (reflZ5x5 v u)); rfl; exact absurd (beq_iff_eq.mp h) hgw
        have hf2 : (w == reflZ5x5 v u) = false := by cases h : (w == reflZ5x5 v u); rfl; exact absurd (beq_iff_eq.mp h) hw
        rw [hf1, hf2]
  · apply Fin.ext; simp only [g, tx, ty]; omega

/-- `(ℤ/3)³`: index `v = 9*x + 3*y + z` (`0 ≤ v < 27`). -/
def reflZ3x3x3 (v u : Fin 27) : Fin 27 :=
  let vx := v.val / 9; let vy := (v.val / 3) % 3; let vz := v.val % 3
  let ux := u.val / 9; let uy := (u.val / 3) % 3; let uz := u.val % 3
  let wx := (2 * vx + 3 - ux) % 3
  let wy := (2 * vy + 3 - uy) % 3
  let wz := (2 * vz + 3 - uz) % 3
  ⟨wx * 9 + wy * 3 + wz, by omega⟩

def midZ3x3x3 (u v w : Fin 27) : Bool :=
  (u != v) && (w == reflZ3x3x3 v u)

private theorem pack3_unpack (a b c : Nat) (_ha : a < 3) (hb : b < 3) (hc : c < 3) :
    (a * 9 + b * 3 + c) / 9 = a ∧ ((a * 9 + b * 3 + c) / 3) % 3 = b ∧ (a * 9 + b * 3 + c) % 3 = c := by omega

theorem irrefl_midZ3x3x3 : IrreflMid midZ3x3x3 := by
  intro u v w h
  simp only [midZ3x3x3, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨huv, rfl⟩
  refine ⟨huv, ?_, ?_⟩
  · intro heq
    have hv := congrArg Fin.val heq; simp only [reflZ3x3x3] at hv
    have hp := pack3_unpack ((2*(v.val/9)+3-u.val/9)%3) ((2*((v.val/3)%3)+3-(u.val/3)%3)%3) ((2*(v.val%3)+3-u.val%3)%3) (mod3_lt _) (mod3_lt _) (mod3_lt _)
    rw [hv] at hp
    have hx := mod3_refl_eq_left _ _ (div9_lt3 v) (div9_lt3 u) hp.1.symm
    have hy := mod3_refl_eq_left _ _ (mod3_lt _) (mod3_lt _) hp.2.1.symm
    have hz := mod3_refl_eq_left _ _ (mod3_lt _) (mod3_lt _) hp.2.2.symm
    exact huv (recombine27 u v hx hy hz)
  · intro heq
    have hv := congrArg Fin.val heq.symm; simp only [reflZ3x3x3] at hv
    have hp := pack3_unpack ((2*(v.val/9)+3-u.val/9)%3) ((2*((v.val/3)%3)+3-(u.val/3)%3)%3) ((2*(v.val%3)+3-u.val%3)%3) (mod3_lt _) (mod3_lt _) (mod3_lt _)
    rw [hv] at hp
    have hx := mod3_refl_eq_right _ _ (div9_lt3 v) (div9_lt3 u) hp.1.symm
    have hy := mod3_refl_eq_right _ _ (mod3_lt _) (mod3_lt _) hp.2.1.symm
    have hz := mod3_refl_eq_right _ _ (mod3_lt _) (mod3_lt _) hp.2.2.symm
    exact huv (recombine27 u v hx hy hz)

theorem trans_midZ3x3x3 : ∀ x₀ : Fin 27, ∃ f g : Fin 27 → Fin 27,
    (∀ x, f (g x) = x) ∧ (∀ x, g (f x) = x) ∧
    (∀ u v w, midZ3x3x3 (g u) (g v) (g w) = midZ3x3x3 u v w) ∧
    g ⟨0, by decide⟩ = x₀ := by
  intro x₀
  let tx := x₀.val / 9; let ty := (x₀.val / 3) % 3; let tz := x₀.val % 3
  have htx : tx < 3 := div9_lt3 x₀
  have hty : ty < 3 := mod3_lt _
  have htz : tz < 3 := mod3_lt _
  let g : Fin 27 → Fin 27 := fun p =>
    ⟨((p.val / 9 + tx) % 3) * 9 + (((p.val / 3) % 3 + ty) % 3) * 3 + (p.val % 3 + tz) % 3, by omega⟩
  let f : Fin 27 → Fin 27 := fun p =>
    ⟨((p.val / 9 + 3 - tx) % 3) * 9 + (((p.val / 3) % 3 + 3 - ty) % 3) * 3 + (p.val % 3 + 3 - tz) % 3, by omega⟩
  have hg_coords : ∀ p : Fin 27,
      (g p).val / 9 = (p.val / 9 + tx) % 3 ∧
      ((g p).val / 3) % 3 = ((p.val / 3) % 3 + ty) % 3 ∧
      (g p).val % 3 = (p.val % 3 + tz) % 3 := fun p =>
    pack3_unpack _ _ _ (mod3_lt _) (mod3_lt _) (mod3_lt _)
  have hf_coords : ∀ p : Fin 27,
      (f p).val / 9 = (p.val / 9 + 3 - tx) % 3 ∧
      ((f p).val / 3) % 3 = ((p.val / 3) % 3 + 3 - ty) % 3 ∧
      (f p).val % 3 = (p.val % 3 + 3 - tz) % 3 := fun p =>
    pack3_unpack _ _ _ (mod3_lt _) (mod3_lt _) (mod3_lt _)
  have hfg : ∀ x, f (g x) = x := fun x => by
    have h1 := hf_coords (g x); have h2 := hg_coords x
    apply recombine27
    · rw [h1.1, h2.1]; exact (mod3_shift_cancel (x.val / 9) tx (div9_lt3 x) htx).1
    · rw [h1.2.1, h2.2.1]; exact (mod3_shift_cancel ((x.val / 3) % 3) ty (mod3_lt _) hty).1
    · rw [h1.2.2, h2.2.2]; exact (mod3_shift_cancel (x.val % 3) tz (mod3_lt _) htz).1
  have hgf : ∀ x, g (f x) = x := fun x => by
    have h1 := hg_coords (f x); have h2 := hf_coords x
    apply recombine27
    · rw [h1.1, h2.1]; exact (mod3_shift_cancel (x.val / 9) tx (div9_lt3 x) htx).2
    · rw [h1.2.1, h2.2.1]; exact (mod3_shift_cancel ((x.val / 3) % 3) ty (mod3_lt _) hty).2
    · rw [h1.2.2, h2.2.2]; exact (mod3_shift_cancel (x.val % 3) tz (mod3_lt _) htz).2
  refine ⟨f, g, hfg, hgf, ?_, ?_⟩
  · intro u v w
    have h_inj : ∀ a b : Fin 27, g a = g b ↔ a = b := fun a b =>
      ⟨fun h => by have := congrArg f h; rw [hfg a, hfg b] at this; exact this, fun h => h ▸ rfl⟩
    have h_refl : reflZ3x3x3 (g v) (g u) = g (reflZ3x3x3 v u) := by
      have hrL : (reflZ3x3x3 (g v) (g u)).val / 9 = (2 * ((g v).val / 9) + 3 - (g u).val / 9) % 3 ∧
          ((reflZ3x3x3 (g v) (g u)).val / 3) % 3 = (2 * (((g v).val / 3) % 3) + 3 - ((g u).val / 3) % 3) % 3 ∧
          (reflZ3x3x3 (g v) (g u)).val % 3 = (2 * ((g v).val % 3) + 3 - (g u).val % 3) % 3 :=
        pack3_unpack _ _ _ (mod3_lt _) (mod3_lt _) (mod3_lt _)
      have hr0 : (reflZ3x3x3 v u).val / 9 = (2 * (v.val / 9) + 3 - u.val / 9) % 3 ∧
          ((reflZ3x3x3 v u).val / 3) % 3 = (2 * ((v.val / 3) % 3) + 3 - (u.val / 3) % 3) % 3 ∧
          (reflZ3x3x3 v u).val % 3 = (2 * (v.val % 3) + 3 - u.val % 3) % 3 :=
        pack3_unpack _ _ _ (mod3_lt _) (mod3_lt _) (mod3_lt _)
      have hgv := hg_coords v; have hgu := hg_coords u; have hgr := hg_coords (reflZ3x3x3 v u)
      apply recombine27
      · rw [hrL.1, hgv.1, hgu.1, hgr.1, hr0.1]
        exact mod3_shift_refl (v.val / 9) (u.val / 9) tx (div9_lt3 v) (div9_lt3 u) htx
      · rw [hrL.2.1, hgv.2.1, hgu.2.1, hgr.2.1, hr0.2.1]
        exact mod3_shift_refl ((v.val / 3) % 3) ((u.val / 3) % 3) ty (mod3_lt _) (mod3_lt _) hty
      · rw [hrL.2.2, hgv.2.2, hgu.2.2, hgr.2.2, hr0.2.2]
        exact mod3_shift_refl (v.val % 3) (u.val % 3) tz (mod3_lt _) (mod3_lt _) htz
    unfold midZ3x3x3
    rw [h_refl]
    by_cases huv : u = v
    · subst huv; simp
    · have hguv : g u ≠ g v := fun h => huv ((h_inj u v).mp h)
      have hb1 : (g u != g v) = true := bne_iff_ne.mpr hguv
      have hb2 : (u != v) = true := bne_iff_ne.mpr huv
      rw [hb1, hb2]; simp only [Bool.true_and]
      by_cases hw : w = reflZ3x3x3 v u
      · subst hw; simp
      · have hgw : g w ≠ g (reflZ3x3x3 v u) := fun h => hw ((h_inj _ _).mp h)
        have hf1 : (g w == g (reflZ3x3x3 v u)) = false := by cases h : (g w == g (reflZ3x3x3 v u)); rfl; exact absurd (beq_iff_eq.mp h) hgw
        have hf2 : (w == reflZ3x3x3 v u) = false := by cases h : (w == reflZ3x3x3 v u); rfl; exact absurd (beq_iff_eq.mp h) hw
        rw [hf1, hf2]
  · have h0 := hg_coords ⟨0, by decide⟩
    apply recombine27
    · rw [h0.1]; simp only [Nat.zero_div, Nat.zero_add]; exact Nat.mod_eq_of_lt htx
    · rw [h0.2.1]; simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_add]; exact Nat.mod_eq_of_lt hty
    · rw [h0.2.2]; simp only [Nat.zero_mod, Nat.zero_add]; exact Nat.mod_eq_of_lt htz

/-- `ℤ/3 × (ℤ/5)²`: index `v = 25*r + 5*x + y` (`0 ≤ v < 75`). -/
def reflZ3xZ5x5 (v u : Fin 75) : Fin 75 :=
  let vr := v.val / 25; let vx := (v.val % 25) / 5; let vy := v.val % 5
  let ur := u.val / 25; let ux := (u.val % 25) / 5; let uy := u.val % 5
  let wr := (2 * vr + 3 - ur) % 3
  let wx := (2 * vx + 5 - ux) % 5
  let wy := (2 * vy + 5 - uy) % 5
  ⟨wr * 25 + wx * 5 + wy, by omega⟩

def midZ3xZ5x5 (u v w : Fin 75) : Bool :=
  (u != v) && (w == reflZ3xZ5x5 v u)

private theorem pack75_unpack (r x y : Nat) (_hr : r < 3) (hx : x < 5) (hy : y < 5) :
    (r * 25 + x * 5 + y) / 25 = r ∧ ((r * 25 + x * 5 + y) % 25) / 5 = x ∧ (r * 25 + x * 5 + y) % 5 = y := by omega

theorem irrefl_midZ3xZ5x5 : IrreflMid midZ3xZ5x5 := by
  intro u v w h
  simp only [midZ3xZ5x5, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨huv, rfl⟩
  refine ⟨huv, ?_, ?_⟩
  · intro heq
    have hv := congrArg Fin.val heq; simp only [reflZ3xZ5x5] at hv
    have hp := pack75_unpack ((2*(v.val/25)+3-u.val/25)%3) ((2*((v.val%25)/5)+5-(u.val%25)/5)%5) ((2*(v.val%5)+5-u.val%5)%5) (mod3_lt _) (mod5_lt _) (mod5_lt _)
    rw [hv] at hp
    have hr := mod3_refl_eq_left _ _ (div25_lt3 v) (div25_lt3 u) hp.1.symm
    have hx := mod5_refl_eq_left _ _ (mod25_div5_lt5 v) (mod25_div5_lt5 u) hp.2.1.symm
    have hy := mod5_refl_eq_left _ _ (mod5_lt _) (mod5_lt _) hp.2.2.symm
    exact huv (recombine75 u v hr hx hy)
  · intro heq
    have hv := congrArg Fin.val heq.symm; simp only [reflZ3xZ5x5] at hv
    have hp := pack75_unpack ((2*(v.val/25)+3-u.val/25)%3) ((2*((v.val%25)/5)+5-(u.val%25)/5)%5) ((2*(v.val%5)+5-u.val%5)%5) (mod3_lt _) (mod5_lt _) (mod5_lt _)
    rw [hv] at hp
    have hr := mod3_refl_eq_right _ _ (div25_lt3 v) (div25_lt3 u) hp.1.symm
    have hx := mod5_refl_eq_right _ _ (mod25_div5_lt5 v) (mod25_div5_lt5 u) hp.2.1.symm
    have hy := mod5_refl_eq_right _ _ (mod5_lt _) (mod5_lt _) hp.2.2.symm
    exact huv (recombine75 u v hr hx hy)

/-- `ℤ/3 × ℤ/3 × ℤ/9`: index `v = 27*x + 9*y + z` (`0 ≤ v < 81`). -/
def reflZ3x3x9 (v u : Fin 81) : Fin 81 :=
  let vx := v.val / 27; let vy := (v.val / 9) % 3; let vz := v.val % 9
  let ux := u.val / 27; let uy := (u.val / 9) % 3; let uz := u.val % 9
  let wx := (2 * vx + 3 - ux) % 3
  let wy := (2 * vy + 3 - uy) % 3
  let wz := (2 * vz + 9 - uz) % 9
  ⟨wx * 27 + wy * 9 + wz, by omega⟩

def midZ3x3x9 (u v w : Fin 81) : Bool :=
  (u != v) && (w == reflZ3x3x9 v u)

private theorem pack81_unpack (x y z : Nat) (_hx : x < 3) (hy : y < 3) (hz : z < 9) :
    (x * 27 + y * 9 + z) / 27 = x ∧ ((x * 27 + y * 9 + z) / 9) % 3 = y ∧ (x * 27 + y * 9 + z) % 9 = z := by omega

theorem irrefl_midZ3x3x9 : IrreflMid midZ3x3x9 := by
  intro u v w h
  simp only [midZ3x3x9, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨huv, rfl⟩
  refine ⟨huv, ?_, ?_⟩
  · intro heq
    have hv := congrArg Fin.val heq; simp only [reflZ3x3x9] at hv
    have hp := pack81_unpack ((2*(v.val/27)+3-u.val/27)%3) ((2*((v.val/9)%3)+3-(u.val/9)%3)%3) ((2*(v.val%9)+9-u.val%9)%9) (mod3_lt _) (mod3_lt _) (mod9_lt _)
    rw [hv] at hp
    have hx := mod3_refl_eq_left _ _ (div27_lt3 v) (div27_lt3 u) hp.1.symm
    have hy := mod3_refl_eq_left _ _ (mod3_lt _) (mod3_lt _) hp.2.1.symm
    have hz := mod9_refl_eq_left _ _ (mod9_lt _) (mod9_lt _) hp.2.2.symm
    exact huv (recombine81 u v hx hy hz)
  · intro heq
    have hv := congrArg Fin.val heq.symm; simp only [reflZ3x3x9] at hv
    have hp := pack81_unpack ((2*(v.val/27)+3-u.val/27)%3) ((2*((v.val/9)%3)+3-(u.val/9)%3)%3) ((2*(v.val%9)+9-u.val%9)%9) (mod3_lt _) (mod3_lt _) (mod9_lt _)
    rw [hv] at hp
    have hx := mod3_refl_eq_right _ _ (div27_lt3 v) (div27_lt3 u) hp.1.symm
    have hy := mod3_refl_eq_right _ _ (mod3_lt _) (mod3_lt _) hp.2.1.symm
    have hz := mod9_refl_eq_right _ _ (mod9_lt _) (mod9_lt _) hp.2.2.symm
    exact huv (recombine81 u v hx hy hz)

/-! ## Section 3. Instantiated Unconditional SAT Soundness Theorems -/

/-- **SAT Soundness for `z5x5_K11_uncond.cnf` (`K = 11, R = 10`):**
    If any reducible subset of `(ℤ/5)²` of size `≥ 11` existed, there would exist a size-`11`
    subset with `0` free at Round `0` that empties within `10` rounds. -/
theorem sat_sound_z5x5_K11 (S : Fin 25 → Bool) (hred : Reducible midZ5x5 S) (hcard : 11 ≤ card S) :
    ∃ T' : Fin 25 → Bool,
      card T' = 11 ∧ T' ⟨0, by decide⟩ = true ∧
      peelStep midZ5x5 T' ⟨0, by decide⟩ = false ∧
      IsEmpty (peelIter midZ5x5 10 T') :=
  uncond_sat_encoding_sound (by decide) midZ5x5 irrefl_midZ5x5 trans_midZ5x5 11 (by decide) S hred hcard

/-- **SAT Soundness for `z3x3x3_K10_uncond.cnf` (`K = 10, R = 9`):**
    If any reducible subset of `(ℤ/3)³` of size `≥ 10` existed, there would exist a size-`10`
    subset with `0` free at Round `0` that empties within `9` rounds. -/
theorem sat_sound_z3x3x3_K10 (S : Fin 27 → Bool) (hred : Reducible midZ3x3x3 S) (hcard : 10 ≤ card S) :
    ∃ T' : Fin 27 → Bool,
      card T' = 10 ∧ T' ⟨0, by decide⟩ = true ∧
      peelStep midZ3x3x3 T' ⟨0, by decide⟩ = false ∧
      IsEmpty (peelIter midZ3x3x3 9 T') :=
  uncond_sat_encoding_sound (by decide) midZ3x3x3 irrefl_midZ3x3x3 trans_midZ3x3x3 10 (by decide) S hred hcard

/-! ## Section 4. All Four Concrete Maximal Reducible Witnesses (Kernel-Certified) -/

def witZ5x5 : List (Fin 25) :=
  [⟨2, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩,
   ⟨15, by decide⟩, ⟨6, by decide⟩, ⟨8, by decide⟩, ⟨11, by decide⟩, ⟨7, by decide⟩]

def witZ3x3x3 : List (Fin 27) :=
  [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨7, by decide⟩, ⟨10, by decide⟩,
   ⟨11, by decide⟩, ⟨12, by decide⟩, ⟨13, by decide⟩, ⟨18, by decide⟩]

def witZ3xZ5x5 : List (Fin 75) :=
  [⟨10, by decide⟩, ⟨37, by decide⟩, ⟨30, by decide⟩, ⟨64, by decide⟩, ⟨43, by decide⟩,
   ⟨71, by decide⟩, ⟨11, by decide⟩, ⟨9, by decide⟩, ⟨58, by decide⟩, ⟨4, by decide⟩,
   ⟨32, by decide⟩, ⟨45, by decide⟩, ⟨0, by decide⟩, ⟨8, by decide⟩, ⟨25, by decide⟩,
   ⟨26, by decide⟩, ⟨6, by decide⟩, ⟨12, by decide⟩, ⟨51, by decide⟩, ⟨69, by decide⟩,
   ⟨2, by decide⟩, ⟨15, by decide⟩, ⟨28, by decide⟩, ⟨67, by decide⟩, ⟨73, by decide⟩,
   ⟨34, by decide⟩, ⟨41, by decide⟩, ⟨55, by decide⟩]

def witZ3x3x9 : List (Fin 81) :=
  [⟨1, by decide⟩, ⟨43, by decide⟩, ⟨5, by decide⟩, ⟨39, by decide⟩, ⟨21, by decide⟩,
   ⟨10, by decide⟩, ⟨71, by decide⟩, ⟨14, by decide⟩, ⟨9, by decide⟩, ⟨13, by decide⟩,
   ⟨50, by decide⟩, ⟨12, by decide⟩, ⟨30, by decide⟩, ⟨37, by decide⟩, ⟨35, by decide⟩,
   ⟨44, by decide⟩, ⟨55, by decide⟩, ⟨0, by decide⟩, ⟨8, by decide⟩, ⟨33, by decide⟩,
   ⟨49, by decide⟩, ⟨4, by decide⟩, ⟨31, by decide⟩, ⟨32, by decide⟩, ⟨36, by decide⟩,
   ⟨54, by decide⟩]

theorem witness_z5x5_certified :
    card (ofList witZ5x5) = 10 ∧ Reducible midZ5x5 (ofList witZ5x5) := by
  have hnd : listNodupBool witZ5x5 = true := by decide
  have hel : isValidElimOrder reflZ5x5 witZ5x5 = true := by decide
  refine ⟨card_ofList_eq_length witZ5x5 (nodup_of_listNodupBool witZ5x5 hnd),
    ⟨witZ5x5.length, reducible_of_elim_order midZ5x5 reflZ5x5 irrefl_midZ5x5
      (fun u v w h => by simp only [midZ5x5, Bool.and_eq_true, beq_iff_eq] at h; exact h.2)
      witZ5x5 hel⟩⟩

theorem witness_z3x3x3_certified :
    card (ofList witZ3x3x3) = 9 ∧ Reducible midZ3x3x3 (ofList witZ3x3x3) := by
  have hnd : listNodupBool witZ3x3x3 = true := by decide
  have hel : isValidElimOrder reflZ3x3x3 witZ3x3x3 = true := by decide
  refine ⟨card_ofList_eq_length witZ3x3x3 (nodup_of_listNodupBool witZ3x3x3 hnd),
    ⟨witZ3x3x3.length, reducible_of_elim_order midZ3x3x3 reflZ3x3x3 irrefl_midZ3x3x3
      (fun u v w h => by simp only [midZ3x3x3, Bool.and_eq_true, beq_iff_eq] at h; exact h.2)
      witZ3x3x3 hel⟩⟩

theorem witness_z3_x_z5x5_certified :
    card (ofList witZ3xZ5x5) = 28 ∧ Reducible midZ3xZ5x5 (ofList witZ3xZ5x5) := by
  have hnd : listNodupBool witZ3xZ5x5 = true := by decide
  have hel : isValidElimOrder reflZ3xZ5x5 witZ3xZ5x5 = true := by decide
  refine ⟨card_ofList_eq_length witZ3xZ5x5 (nodup_of_listNodupBool witZ3xZ5x5 hnd),
    ⟨witZ3xZ5x5.length, reducible_of_elim_order midZ3xZ5x5 reflZ3xZ5x5 irrefl_midZ3xZ5x5
      (fun u v w h => by simp only [midZ3xZ5x5, Bool.and_eq_true, beq_iff_eq] at h; exact h.2)
      witZ3xZ5x5 hel⟩⟩

theorem witness_z3x3x9_certified :
    card (ofList witZ3x3x9) = 26 ∧ Reducible midZ3x3x9 (ofList witZ3x3x9) ∧
    (25 : Nat) * 81 < 26 * 81 := by
  have hnd : listNodupBool witZ3x3x9 = true := by decide
  have hel : isValidElimOrder reflZ3x3x9 witZ3x3x9 = true := by decide
  refine ⟨card_ofList_eq_length witZ3x3x9 (nodup_of_listNodupBool witZ3x3x9 hnd),
    ⟨witZ3x3x9.length, reducible_of_elim_order midZ3x3x9 reflZ3x3x9 irrefl_midZ3x3x9
      (fun u v w h => by simp only [midZ3x3x9, Bool.and_eq_true, beq_iff_eq] at h; exact h.2)
      witZ3x3x9 hel⟩, by decide⟩

/-! ## Section 5. Quotient Rigidity Theorems on `(ℤ/15)² = (ℤ/3)² × (ℤ/5)²` -/

/-- A 9-fibre cardinality profile `(f0, ..., f8)` on `(ℤ/3)²` obeys the `(10, 28)` quotient laws
    inherited from `M(5, 2) = 10` and `M(ℤ/3 × (ℤ/5)²) = 28` on all 12 affine lines of `(ℤ/3)²`. -/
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
  -- 3 rows
  row0 : f0 + f1 + f2 ≤ 28
  row1 : f3 + f4 + f5 ≤ 28
  row2 : f6 + f7 + f8 ≤ 28
  -- 3 columns
  col0 : f0 + f3 + f6 ≤ 28
  col1 : f1 + f4 + f7 ≤ 28
  col2 : f2 + f5 + f8 ≤ 28
  -- 3 main diagonals
  d0 : f0 + f4 + f8 ≤ 28
  d1 : f1 + f5 + f6 ≤ 28
  d2 : f2 + f3 + f7 ≤ 28
  -- 3 anti-diagonals
  a0 : f0 + f5 + f7 ≤ 28
  a1 : f1 + f3 + f8 ≤ 28
  a2 : f2 + f4 + f6 ≤ 28

/-- **Quotient Upper Bound (`torus15_upper_82`):**
    Any fibre profile satisfying `M(5, 2) ≤ 10` and `M(ℤ/3 × (ℤ/5)²) ≤ 28` on all 12 affine lines
    of `(ℤ/3)²` has total cardinality `≤ 82`. -/
theorem torus15_upper_82 {f0 f1 f2 f3 f4 f5 f6 f7 f8 : Nat}
    (h : ValidZ15FibreProfile f0 f1 f2 f3 f4 f5 f6 f7 f8) :
    f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 ≤ 82 := by
  by_cases h0 : f0 = 10; · have := h.row0; have := h.col0; have := h.d0; have := h.a0; omega
  by_cases h1 : f1 = 10; · have := h.row0; have := h.col1; have := h.d1; have := h.a1; omega
  by_cases h2 : f2 = 10; · have := h.row0; have := h.col2; have := h.d2; have := h.a2; omega
  by_cases h3 : f3 = 10; · have := h.row1; have := h.col0; have := h.d2; have := h.a1; omega
  by_cases h4 : f4 = 10; · have := h.row1; have := h.col1; have := h.d0; have := h.a2; omega
  by_cases h5 : f5 = 10; · have := h.row1; have := h.col2; have := h.d1; have := h.a0; omega
  by_cases h6 : f6 = 10; · have := h.row2; have := h.col0; have := h.d1; have := h.a2; omega
  by_cases h7 : f7 = 10; · have := h.row2; have := h.col1; have := h.d2; have := h.a0; omega
  by_cases h8 : f8 = 10; · have := h.row2; have := h.col2; have := h.d0; have := h.a1; omega
  have := h.le10_0; have := h.le10_1; have := h.le10_2
  have := h.le10_3; have := h.le10_4; have := h.le10_5
  have := h.le10_6; have := h.le10_7; have := h.le10_8
  omega

/-- Count how many of the 9 fibres equal a given value `v`. -/
def countVal9 (v f0 f1 f2 f3 f4 f5 f6 f7 f8 : Nat) : Nat :=
  (if f0 = v then 1 else 0) + (if f1 = v then 1 else 0) + (if f2 = v then 1 else 0) +
  (if f3 = v then 1 else 0) + (if f4 = v then 1 else 0) + (if f5 = v then 1 else 0) +
  (if f6 = v then 1 else 0) + (if f7 = v then 1 else 0) + (if f8 = v then 1 else 0)

/-- Given the boolean mask `(b0..b8)` indicating which fibres equal `10`, no 3 collinear `10`s
    may lie on any of the 12 lines of `(ℤ/3)²`, and every fibre `i` with `b_i = false` that
    completes a line of two `10`s is capped at `8` (otherwise `9`). -/
def noThreeCollinear10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Bool :=
  !(b0 && b1 && b2) && !(b3 && b4 && b5) && !(b6 && b7 && b8) &&
  !(b0 && b3 && b6) && !(b1 && b4 && b7) && !(b2 && b5 && b8) &&
  !(b0 && b4 && b8) && !(b1 && b5 && b6) && !(b2 && b3 && b7) &&
  !(b0 && b5 && b7) && !(b1 && b3 && b8) && !(b2 && b4 && b6)

def fibreCap (bi : Bool) (forced8 : Bool) : Nat :=
  if bi then 10 else if forced8 then 8 else 9

def sumCapGiven10 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Nat :=
  fibreCap b0 ((b1 && b2) || (b3 && b6) || (b4 && b8) || (b5 && b7)) +
  fibreCap b1 ((b0 && b2) || (b4 && b7) || (b5 && b6) || (b3 && b8)) +
  fibreCap b2 ((b0 && b1) || (b5 && b8) || (b3 && b7) || (b4 && b6)) +
  fibreCap b3 ((b4 && b5) || (b0 && b6) || (b2 && b7) || (b1 && b8)) +
  fibreCap b4 ((b3 && b5) || (b1 && b7) || (b0 && b8) || (b2 && b6)) +
  fibreCap b5 ((b3 && b4) || (b2 && b8) || (b1 && b6) || (b0 && b7)) +
  fibreCap b6 ((b7 && b8) || (b0 && b3) || (b1 && b5) || (b2 && b4)) +
  fibreCap b7 ((b6 && b8) || (b1 && b4) || (b2 && b3) || (b0 && b5)) +
  fibreCap b8 ((b6 && b7) || (b2 && b5) || (b0 && b4) || (b1 && b3))

def cntTrue9 (b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 1 else 0) +
  (if b3 then 1 else 0) + (if b4 then 1 else 0) + (if b5 then 1 else 0) +
  (if b6 then 1 else 0) + (if b7 then 1 else 0) + (if b8 then 1 else 0)

/-- Finite 512-state kernel check: any collinearity-free set of `10`s with `sumCap ≥ 82` has
    `≤ 2` tens, and with `sumCap ≥ 81` has `≤ 3` tens. -/
private theorem ten_count_bounds_bool :
    ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 : Bool,
      noThreeCollinear10 b0 b1 b2 b3 b4 b5 b6 b7 b8 = true →
      (82 ≤ sumCapGiven10 b0 b1 b2 b3 b4 b5 b6 b7 b8 → cntTrue9 b0 b1 b2 b3 b4 b5 b6 b7 b8 ≤ 2) ∧
      (81 ≤ sumCapGiven10 b0 b1 b2 b3 b4 b5 b6 b7 b8 → cntTrue9 b0 b1 b2 b3 b4 b5 b6 b7 b8 ≤ 3) := by
  decide

private theorem sum_le_sumCapGiven10 {f0 f1 f2 f3 f4 f5 f6 f7 f8 : Nat}
    (h : ValidZ15FibreProfile f0 f1 f2 f3 f4 f5 f6 f7 f8) :
    noThreeCollinear10 (decide (f0 = 10)) (decide (f1 = 10)) (decide (f2 = 10))
      (decide (f3 = 10)) (decide (f4 = 10)) (decide (f5 = 10))
      (decide (f6 = 10)) (decide (f7 = 10)) (decide (f8 = 10)) = true ∧
    f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 ≤
      sumCapGiven10 (decide (f0 = 10)) (decide (f1 = 10)) (decide (f2 = 10))
        (decide (f3 = 10)) (decide (f4 = 10)) (decide (f5 = 10))
        (decide (f6 = 10)) (decide (f7 = 10)) (decide (f8 = 10)) := by
  have hle : ∀ x : Nat, x ≤ 10 → ∀ p1 p2 p3 p4 q1 q2 q3 q4 : Nat,
      x + p1 + q1 ≤ 28 → x + p2 + q2 ≤ 28 → x + p3 + q3 ≤ 28 → x + p4 + q4 ≤ 28 →
      x ≤ fibreCap (decide (x = 10))
        ((decide (p1 = 10) && decide (q1 = 10)) || (decide (p2 = 10) && decide (q2 = 10)) ||
         (decide (p3 = 10) && decide (q3 = 10)) || (decide (p4 = 10) && decide (q4 = 10))) := by
    intro x hx p1 p2 p3 p4 q1 q2 q3 q4 h1 h2 h3 h4
    unfold fibreCap
    by_cases hx10 : x = 10
    · simp [hx10]
    · simp only [hx10, decide_false, Bool.false_eq_true, ↓reduceIte]
      split
      · next hfor =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hfor
        rcases hfor with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;> omega
      · omega
  have hnt : ∀ a b c : Nat, a + b + c ≤ 28 → !(decide (a = 10) && decide (b = 10) && decide (c = 10)) = true := by
    intro a b c habc
    by_cases ha : a = 10 <;> by_cases hb : b = 10 <;> by_cases hc : c = 10 <;> simp [ha, hb, hc] <;> omega
  constructor
  · unfold noThreeCollinear10
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hnt _ _ _ h.row0, hnt _ _ _ h.row1⟩, hnt _ _ _ h.row2⟩,
      hnt _ _ _ h.col0⟩, hnt _ _ _ h.col1⟩, hnt _ _ _ h.col2⟩,
      hnt _ _ _ h.d0⟩, hnt _ _ _ h.d1⟩, hnt _ _ _ h.d2⟩,
      hnt _ _ _ h.a0⟩, hnt _ _ _ h.a1⟩, hnt _ _ _ h.a2⟩
  · unfold sumCapGiven10
    have c0 := hle f0 h.le10_0 f1 f3 f4 f5 f2 f6 f8 f7 h.row0 h.col0 h.d0 h.a0
    have c1 := hle f1 h.le10_1 f0 f4 f5 f3 f2 f7 f6 f8 (by have := h.row0; omega) (by have := h.col1; omega) h.d1 h.a1
    have c2 := hle f2 h.le10_2 f0 f5 f3 f4 f1 f8 f7 f6 (by have := h.row0; omega) h.col2 h.d2 h.a2
    have c3 := hle f3 h.le10_3 f4 f0 f2 f1 f5 f6 f7 f8 h.row1 (by have := h.col0; omega) (by have := h.d2; omega) (by have := h.a1; omega)
    have c4 := hle f4 h.le10_4 f3 f1 f0 f2 f5 f7 f8 f6 (by have := h.row1; omega) (by have := h.col1; omega) (by have := h.d0; omega) (by have := h.a2; omega)
    have c5 := hle f5 h.le10_5 f3 f2 f1 f0 f4 f8 f6 f7 (by have := h.row1; omega) (by have := h.col2; omega) (by have := h.d1; omega) (by have := h.a0; omega)
    have c6 := hle f6 h.le10_6 f7 f0 f1 f2 f8 f3 f5 f4 h.row2 (by have := h.col0; omega) (by have := h.d1; omega) (by have := h.a2; omega)
    have c7 := hle f7 h.le10_7 f6 f1 f2 f0 f8 f4 f3 f5 (by have := h.row2; omega) (by have := h.col1; omega) (by have := h.d2; omega) (by have := h.a0; omega)
    have c8 := hle f8 h.le10_8 f6 f2 f0 f1 f7 f5 f4 f3 (by have := h.row2; omega) (by have := h.col2; omega) (by have := h.d0; omega) (by have := h.a1; omega)
    omega

/-- **Exact Size-82 Fibre Rigidity (`torus15_size82_classification`):**
    Any valid fibre profile of total size `82` has EVERY fibre in `{8, 9, 10}` and MUST be one of
    exactly two multisets: `(10, 9×8)` or `(10, 10, 8, 9×6)`. -/
theorem torus15_size82_classification {f0 f1 f2 f3 f4 f5 f6 f7 f8 : Nat}
    (h : ValidZ15FibreProfile f0 f1 f2 f3 f4 f5 f6 f7 f8)
    (hsum : f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 = 82) :
    (8 ≤ f0 ∧ 8 ≤ f1 ∧ 8 ≤ f2 ∧ 8 ≤ f3 ∧ 8 ≤ f4 ∧ 8 ≤ f5 ∧ 8 ≤ f6 ∧ 8 ≤ f7 ∧ 8 ≤ f8) ∧
    ((countVal9 10 f0 f1 f2 f3 f4 f5 f6 f7 f8 = 1 ∧
      countVal9 9 f0 f1 f2 f3 f4 f5 f6 f7 f8 = 8 ∧
      countVal9 8 f0 f1 f2 f3 f4 f5 f6 f7 f8 = 0) ∨
     (countVal9 10 f0 f1 f2 f3 f4 f5 f6 f7 f8 = 2 ∧
      countVal9 9 f0 f1 f2 f3 f4 f5 f6 f7 f8 = 6 ∧
      countVal9 8 f0 f1 f2 f3 f4 f5 f6 f7 f8 = 1)) := by
  have hge8_of_ten : ∀ a b1 c1 b2 c2 b3 c3 b4 c4 : Nat,
      a = 10 → b1 ≤ 10 → c1 ≤ 10 → b2 ≤ 10 → c2 ≤ 10 → b3 ≤ 10 → c3 ≤ 10 → b4 ≤ 10 → c4 ≤ 10 →
      a + b1 + c1 ≤ 28 → a + b2 + c2 ≤ 28 → a + b3 + c3 ≤ 28 → a + b4 + c4 ≤ 28 →
      a + b1 + c1 + b2 + c2 + b3 + c3 + b4 + c4 = 82 →
      8 ≤ a ∧ 8 ≤ b1 ∧ 8 ≤ c1 ∧ 8 ≤ b2 ∧ 8 ≤ c2 ∧ 8 ≤ b3 ∧ 8 ≤ c3 ∧ 8 ≤ b4 ∧ 8 ≤ c4 := by
    intro a b1 c1 b2 c2 b3 c3 b4 c4 ha hb1 hc1 hb2 hc2 hb3 hc3 hb4 hc4 l1 l2 l3 l4 hs
    omega
  have hge8 : 8 ≤ f0 ∧ 8 ≤ f1 ∧ 8 ≤ f2 ∧ 8 ≤ f3 ∧ 8 ≤ f4 ∧ 8 ≤ f5 ∧ 8 ≤ f6 ∧ 8 ≤ f7 ∧ 8 ≤ f8 := by
    by_cases h0 : f0 = 10
    · rcases hge8_of_ten f0 f1 f2 f3 f6 f4 f8 f5 f7 h0 h.le10_1 h.le10_2 h.le10_3 h.le10_6 h.le10_4 h.le10_8 h.le10_5 h.le10_7
        h.row0 h.col0 h.d0 h.a0 (by omega) with ⟨g0,g1,g2,g3,g6,g4,g8,g5,g7⟩
      exact ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
    by_cases h1 : f1 = 10
    · rcases hge8_of_ten f1 f0 f2 f4 f7 f5 f6 f3 f8 h1 h.le10_0 h.le10_2 h.le10_4 h.le10_7 h.le10_5 h.le10_6 h.le10_3 h.le10_8
        (by have := h.row0; omega) (by have := h.col1; omega) h.d1 h.a1 (by omega) with ⟨g1,g0,g2,g4,g7,g5,g6,g3,g8⟩
      exact ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
    by_cases h2 : f2 = 10
    · rcases hge8_of_ten f2 f0 f1 f5 f8 f3 f7 f4 f6 h2 h.le10_0 h.le10_1 h.le10_5 h.le10_8 h.le10_3 h.le10_7 h.le10_4 h.le10_6
        (by have := h.row0; omega) h.col2 h.d2 h.a2 (by omega) with ⟨g2,g0,g1,g5,g8,g3,g7,g4,g6⟩
      exact ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
    by_cases h3 : f3 = 10
    · rcases hge8_of_ten f3 f4 f5 f0 f6 f2 f7 f1 f8 h3 h.le10_4 h.le10_5 h.le10_0 h.le10_6 h.le10_2 h.le10_7 h.le10_1 h.le10_8
        h.row1 (by have := h.col0; omega) (by have := h.d2; omega) (by have := h.a1; omega) (by omega) with ⟨g3,g4,g5,g0,g6,g2,g7,g1,g8⟩
      exact ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
    by_cases h4 : f4 = 10
    · rcases hge8_of_ten f4 f3 f5 f1 f7 f0 f8 f2 f6 h4 h.le10_3 h.le10_5 h.le10_1 h.le10_7 h.le10_0 h.le10_8 h.le10_2 h.le10_6
        (by have := h.row1; omega) (by have := h.col1; omega) (by have := h.d0; omega) (by have := h.a2; omega) (by omega) with ⟨g4,g3,g5,g1,g7,g0,g8,g2,g6⟩
      exact ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
    by_cases h5 : f5 = 10
    · rcases hge8_of_ten f5 f3 f4 f2 f8 f1 f6 f0 f7 h5 h.le10_3 h.le10_4 h.le10_2 h.le10_8 h.le10_1 h.le10_6 h.le10_0 h.le10_7
        (by have := h.row1; omega) (by have := h.col2; omega) (by have := h.d1; omega) (by have := h.a0; omega) (by omega) with ⟨g5,g3,g4,g2,g8,g1,g6,g0,g7⟩
      exact ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
    by_cases h6 : f6 = 10
    · rcases hge8_of_ten f6 f7 f8 f0 f3 f1 f5 f2 f4 h6 h.le10_7 h.le10_8 h.le10_0 h.le10_3 h.le10_1 h.le10_5 h.le10_2 h.le10_4
        h.row2 (by have := h.col0; omega) (by have := h.d1; omega) (by have := h.a2; omega) (by omega) with ⟨g6,g7,g8,g0,g3,g1,g5,g2,g4⟩
      exact ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
    by_cases h7 : f7 = 10
    · rcases hge8_of_ten f7 f6 f8 f1 f4 f2 f3 f0 f5 h7 h.le10_6 h.le10_8 h.le10_1 h.le10_4 h.le10_2 h.le10_3 h.le10_0 h.le10_5
        (by have := h.row2; omega) (by have := h.col1; omega) (by have := h.d2; omega) (by have := h.a0; omega) (by omega) with ⟨g7,g6,g8,g1,g4,g2,g3,g0,g5⟩
      exact ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
    by_cases h8 : f8 = 10
    · rcases hge8_of_ten f8 f6 f7 f2 f5 f0 f4 f1 f3 h8 h.le10_6 h.le10_7 h.le10_2 h.le10_5 h.le10_0 h.le10_4 h.le10_1 h.le10_3
        (by have := h.row2; omega) (by have := h.col2; omega) (by have := h.d0; omega) (by have := h.a1; omega) (by omega) with ⟨g8,g6,g7,g2,g5,g0,g4,g1,g3⟩
      exact ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8⟩
    have := h.le10_0; have := h.le10_1; have := h.le10_2
    have := h.le10_3; have := h.le10_4; have := h.le10_5
    have := h.le10_6; have := h.le10_7; have := h.le10_8
    omega
  refine ⟨hge8, ?_⟩
  rcases hge8 with ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩
  rcases sum_le_sumCapGiven10 h with ⟨hnt, hcap⟩
  have hle2_b := (ten_count_bounds_bool _ _ _ _ _ _ _ _ _ hnt).1 (by omega)
  have hcnt_eq : countVal9 10 f0 f1 f2 f3 f4 f5 f6 f7 f8 =
      cntTrue9 (decide (f0 = 10)) (decide (f1 = 10)) (decide (f2 = 10))
        (decide (f3 = 10)) (decide (f4 = 10)) (decide (f5 = 10))
        (decide (f6 = 10)) (decide (f7 = 10)) (decide (f8 = 10)) := by
    unfold countVal9 cntTrue9; simp only [decide_eq_true_eq]
  have hle2 : countVal9 10 f0 f1 f2 f3 f4 f5 f6 f7 f8 ≤ 2 := by rw [hcnt_eq]; exact hle2_b
  have hrel : ∀ x : Nat, 8 ≤ x → x ≤ 10 →
      (if x = 10 then 1 else 0) + (if x = 9 then 1 else 0) + (if x = 8 then 1 else 0) = 1 ∧
      10 * (if x = 10 then 1 else 0) + 9 * (if x = 9 then 1 else 0) + 8 * (if x = 8 then 1 else 0) = x := by
    intro x hlo hhi
    by_cases h10 : x = 10; · subst h10; decide
    by_cases h9 : x = 9; · subst h9; decide
    have h8 : x = 8 := by omega
    subst h8; decide
  have r0 := hrel f0 g0 h.le10_0; have r1 := hrel f1 g1 h.le10_1; have r2 := hrel f2 g2 h.le10_2
  have r3 := hrel f3 g3 h.le10_3; have r4 := hrel f4 g4 h.le10_4; have r5 := hrel f5 g5 h.le10_5
  have r6 := hrel f6 g6 h.le10_6; have r7 := hrel f7 g7 h.le10_7; have r8 := hrel f8 g8 h.le10_8
  have htot9 : countVal9 10 f0 f1 f2 f3 f4 f5 f6 f7 f8 +
               countVal9 9 f0 f1 f2 f3 f4 f5 f6 f7 f8 +
               countVal9 8 f0 f1 f2 f3 f4 f5 f6 f7 f8 = 9 := by
    unfold countVal9
    have a0 := r0.1; have a1 := r1.1; have a2 := r2.1; have a3 := r3.1; have a4 := r4.1
    have a5 := r5.1; have a6 := r6.1; have a7 := r7.1; have a8 := r8.1
    clear h hge8_of_ten hnt hcap hle2_b hcnt_eq hle2 hrel r0 r1 r2 r3 r4 r5 r6 r7 r8 g0 g1 g2 g3 g4 g5 g6 g7 g8 hsum
    omega
  have htot82 : 10 * countVal9 10 f0 f1 f2 f3 f4 f5 f6 f7 f8 +
                9 * countVal9 9 f0 f1 f2 f3 f4 f5 f6 f7 f8 +
                8 * countVal9 8 f0 f1 f2 f3 f4 f5 f6 f7 f8 = 82 := by
    unfold countVal9
    have a0 := r0.2; have a1 := r1.2; have a2 := r2.2; have a3 := r3.2; have a4 := r4.2
    have a5 := r5.2; have a6 := r6.2; have a7 := r7.2; have a8 := r8.2
    clear h hge8_of_ten hnt hcap hle2_b hcnt_eq hle2 hrel r0 r1 r2 r3 r4 r5 r6 r7 r8 g0 g1 g2 g3 g4 g5 g6 g7 g8 htot9
    omega
  clear h hge8_of_ten hnt hcap hle2_b hcnt_eq hrel r0 r1 r2 r3 r4 r5 r6 r7 r8 g0 g1 g2 g3 g4 g5 g6 g7 g8 hsum
  omega

/-- **Size-81 Fibre Rigidity (`torus15_size81_ten_le_3`):**
    Any valid fibre profile of total size `81` (Çıracıoğlu's `9/25` density threshold `81 / 225`)
    has at most three size-`10` fibres (`c10 ≤ 3`). -/
theorem torus15_size81_ten_le_3 {f0 f1 f2 f3 f4 f5 f6 f7 f8 : Nat}
    (h : ValidZ15FibreProfile f0 f1 f2 f3 f4 f5 f6 f7 f8)
    (hsum : f0 + f1 + f2 + f3 + f4 + f5 + f6 + f7 + f8 = 81) :
    countVal9 10 f0 f1 f2 f3 f4 f5 f6 f7 f8 ≤ 3 := by
  rcases sum_le_sumCapGiven10 h with ⟨hnt, hcap⟩
  have hle3_b := (ten_count_bounds_bool _ _ _ _ _ _ _ _ _ hnt).2 (by omega)
  have hcnt_eq : countVal9 10 f0 f1 f2 f3 f4 f5 f6 f7 f8 =
      cntTrue9 (decide (f0 = 10)) (decide (f1 = 10)) (decide (f2 = 10))
        (decide (f3 = 10)) (decide (f4 = 10)) (decide (f5 = 10))
        (decide (f6 = 10)) (decide (f7 = 10)) (decide (f8 = 10)) := by
    unfold countVal9 cntTrue9; simp only [decide_eq_true_eq]
  rw [hcnt_eq]; exact hle3_b

end TorusLRAT
