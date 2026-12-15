module

/-!
# Unconditional Parallel-Peeling Soundness & Translation-to-0 SAT Reduction Theorem

Author: Alexander Stephen Donahue (ORCID: 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, Washington, USA
SPDX-License-Identifier: Apache-2.0

Zero-Mathlib, zero-`sorry`, zero-`admit`, zero-`native_decide` Lean 4.35.0 proof establishing the
complete formal bridge between mathematical torus reducibility (`M(G)`) and our HOL4/`cake_lpr`
UNSAT-certified SAT encodings (`z5x5_K11_uncond.cnf` and `z3x3x3_K10_uncond.cnf`):

1. **Hereditariness (`reducible_hereditary`):** Every subset of a reducible set is reducible.
2. **Exact-Cardinality Downward Closure (`reducible_exact_size_subset`):** Any reducible set of
   size `≥ K` contains a reducible subset of size **exact** `K`.
3. **Unconditional `R = K - 1` Parallel-Peeling Round Bound (`peel_rounds_le_card_sub_one`):**
   For ANY finite irreflexive midpoint relation (`mid u v w = true → u ≠ v ∧ w ≠ v ∧ u ≠ w`) and
   ANY reducible set `S` of size `K ≥ 2`, `peelIter mid (K - 1) S` is empty.
4. **Translation-to-0 Free-Element Soundness (`uncond_sat_encoding_sound`):**
   In any translation-invariant midpoint system on `Fin n` (including all finite abelian groups of
   odd order), the existence of ANY reducible subset of size `≥ K` (`K ≥ 2`) implies the existence
   of a subset `T'` of exact size `K` satisfying:
   - `T' 0 = true` (`0 ∈ T'`),
   - `peelStep mid T' 0 = false` (`0` is peeled at Round 0), and
   - `IsEmpty (peelIter mid (K - 1) T')` (every element is peeled within `R = K - 1` rounds).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace TorusLRAT

/-! ## Section 1. Set Operations and Cardinality on `Fin n → Bool` -/

def SubSet {n : Nat} (S T : Fin n → Bool) : Prop :=
  ∀ x : Fin n, S x = true → T x = true

def IsEmpty {n : Nat} (S : Fin n → Bool) : Prop :=
  ∀ x : Fin n, S x = false

def card {n : Nat} (S : Fin n → Bool) : Nat :=
  (List.finRange n).countP S

private theorem countP_le_of_imp {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true) : L.countP p ≤ L.countP q := by
  induction L with
  | nil => exact Nat.le_refl 0
  | cons a as ih =>
    simp only [List.countP_cons]
    cases hp : p a
    · cases q a <;> simp <;> omega
    · rw [h a hp]; simp; omega

private theorem countP_lt_of_strict {α : Type} (L : List α) (p q : α → Bool)
    (h : ∀ x, p x = true → q x = true)
    (y : α) (hy : y ∈ L) (hpy : p y = false) (hqy : q y = true) :
    L.countP p < L.countP q := by
  induction L with
  | nil => simp at hy
  | cons a as ih =>
    simp only [List.mem_cons] at hy
    simp only [List.countP_cons]
    rcases hy with rfl | hm
    · rw [hpy, hqy]; simp
      have hle := countP_le_of_imp as p q h
      omega
    · have hlt := ih hm
      cases hp : p a
      · cases q a <;> simp <;> omega
      · rw [h a hp]; simp; omega

private theorem countP_eq_zero_iff {α : Type} (L : List α) (p : α → Bool) :
    L.countP p = 0 ↔ ∀ x ∈ L, p x = false := by
  induction L with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons, List.mem_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      constructor
      · intro h x hx; rcases hx with rfl | hm; exact hp; exact h x hm
      · intro h x hm; exact h x (Or.inr hm)
    · simp only [↓reduceIte]
      constructor
      · intro h; omega
      · intro h; have := h a (Or.inl rfl); rw [hp] at this; cases this

theorem card_le_of_sub {n : Nat} {S T : Fin n → Bool} (h : SubSet S T) : card S ≤ card T :=
  countP_le_of_imp (List.finRange n) S T h

theorem card_lt_of_strict_sub {n : Nat} {S T : Fin n → Bool} (h : SubSet S T)
    (y : Fin n) (hSy : S y = false) (hTy : T y = true) : card S < card T :=
  countP_lt_of_strict (List.finRange n) S T h y (List.mem_finRange y) hSy hTy

theorem card_eq_zero_iff {n : Nat} (S : Fin n → Bool) : card S = 0 ↔ IsEmpty S := by
  rw [card, countP_eq_zero_iff]
  constructor
  · intro h x; exact h x (List.mem_finRange x)
  · intro h x _; exact h x

private theorem countP_ge_three_of_distinct {α : Type} [DecidableEq α]
    (L : List α) (hnd : L.Nodup) (p : α → Bool)
    (a b c : α) (ha : a ∈ L) (hb : b ∈ L) (hc : c ∈ L)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hpa : p a = true) (hpb : p b = true) (hpc : p c = true) :
    3 ≤ L.countP p := by
  have h1 : ∀ (M : List α) (x y : α), M.Nodup → x ∈ M → y ∈ M → x ≠ y →
      p x = true → p y = true → 2 ≤ M.countP p := by
    intro M
    induction M with
    | nil => intro _ _ _ hx; simp at hx
    | cons u us ih =>
      intro x y hM hx hy hxy hpx hpy
      have hu : u ∉ us := (List.nodup_cons.mp hM).1
      have hus : us.Nodup := (List.nodup_cons.mp hM).2
      simp only [List.mem_cons] at hx hy
      simp only [List.countP_cons]
      have h1_ex : ∀ z ∈ us, p z = true → 1 ≤ us.countP p := by
        intro z hz hpz
        by_cases h0 : us.countP p = 0
        · have := (countP_eq_zero_iff us p).mp h0 z hz
          rw [hpz] at this; cases this
        · omega
      rcases hx with rfl | hxm
      · rcases hy with rfl | hym
        · exact absurd rfl hxy
        · rw [hpx]; simp only [↓reduceIte]; have := h1_ex y hym hpy; omega
      · rcases hy with rfl | hym
        · rw [hpy]; simp only [↓reduceIte]; have := h1_ex x hxm hpx; omega
        · have := ih x y hus hxm hym hxy hpx hpy
          cases p u <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  induction L with
  | nil => simp at ha
  | cons u us ih =>
    have hu : u ∉ us := (List.nodup_cons.mp hnd).1
    have hus : us.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.mem_cons] at ha hb hc
    simp only [List.countP_cons]
    rcases ha with rfl | ham
    · rcases hb with rfl | hbm
      · exact absurd rfl hab
      · rcases hc with rfl | hcm
        · exact absurd rfl hac
        · rw [hpa]; simp only [↓reduceIte]; have := h1 us b c hus hbm hcm hbc hpb hpc; omega
    · rcases hb with rfl | hbm
      · rcases hc with rfl | hcm
        · exact absurd rfl hbc
        · rw [hpb]; simp only [↓reduceIte]; have := h1 us a c hus ham hcm hac hpa hpc; omega
      · rcases hc with rfl | hcm
        · rw [hpc]; simp only [↓reduceIte]; have := h1 us a b hus ham hbm hab hpa hpb; omega
        · have := ih hus ham hbm hcm
          cases p u <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

theorem card_ge_three_of_distinct {n : Nat} (S : Fin n → Bool) (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : S a = true) (hb : S b = true) (hc : S c = true) : 3 ≤ card S :=
  countP_ge_three_of_distinct (List.finRange n) (List.nodup_finRange n) S a b c
    (List.mem_finRange a) (List.mem_finRange b) (List.mem_finRange c)
    hab hac hbc ha hb hc

/-! ## Section 2. Parallel Peeling Operator and Reducibility -/

/-- One round of parallel peeling: element `v ∈ S` survives iff it is blocked as the midpoint
    of some pair `(u, w)` in `S`. -/
def peelStep {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) (S : Fin n → Bool) (v : Fin n) : Bool :=
  S v && (List.finRange n).any (fun u => S u && (List.finRange n).any (fun w => S w && mid u v w))

/-- Iterated parallel peeling (`r` rounds). -/
def peelIter {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) : Nat → (Fin n → Bool) → (Fin n → Bool)
  | 0, S => S
  | r + 1, S => peelStep mid (peelIter mid r S)

/-- A subset `S ⊆ Fin n` is reducible iff repeated parallel peeling empties it in finitely many rounds. -/
def Reducible {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) (S : Fin n → Bool) : Prop :=
  ∃ m : Nat, IsEmpty (peelIter mid m S)

/-- Irreflexivity hypothesis on a midpoint predicate: midpoint triples consist of 3 distinct points. -/
def IrreflMid {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) : Prop :=
  ∀ u v w : Fin n, mid u v w = true → u ≠ v ∧ w ≠ v ∧ u ≠ w

theorem peelStep_sub {n : Nat} (mid : Fin n → Fin n → Fin n → Bool) (S : Fin n → Bool) :
    SubSet (peelStep mid S) S := by
  intro v hv
  simp only [peelStep, Bool.and_eq_true] at hv
  exact hv.1

theorem peelStep_mono {n : Nat} (mid : Fin n → Fin n → Fin n → Bool)
    {S T : Fin n → Bool} (h : SubSet S T) : SubSet (peelStep mid S) (peelStep mid T) := by
  intro v hv
  simp only [peelStep, Bool.and_eq_true, List.any_eq_true] at hv ⊢
  rcases hv with ⟨hSv, u, hu, hSu, w, hw, hSw, hmid⟩
  exact ⟨h v hSv, u, hu, h u hSu, w, hw, h w hSw, hmid⟩

theorem peelIter_mono {n : Nat} (mid : Fin n → Fin n → Fin n → Bool)
    (r : Nat) {S T : Fin n → Bool} (h : SubSet S T) :
    SubSet (peelIter mid r S) (peelIter mid r T) := by
  induction r with
  | zero => exact h
  | succ k ih => exact peelStep_mono mid ih

theorem peelIter_sub_self {n : Nat} (mid : Fin n → Fin n → Fin n → Bool)
    (r : Nat) (S : Fin n → Bool) : SubSet (peelIter mid (r + 1) S) (peelIter mid r S) :=
  peelStep_sub mid (peelIter mid r S)

theorem peelIter_antitone {n : Nat} (mid : Fin n → Fin n → Fin n → Bool)
    (S : Fin n → Bool) {a b : Nat} (hab : a ≤ b) :
    SubSet (peelIter mid b S) (peelIter mid a S) := by
  induction hab with
  | refl => intro x hx; exact hx
  | step _ ih => intro x hx; exact ih x (peelIter_sub_self mid _ S x hx)

theorem peelStep_empty_of_empty {n : Nat} (mid : Fin n → Fin n → Fin n → Bool)
    {S : Fin n → Bool} (h : IsEmpty S) : IsEmpty (peelStep mid S) := by
  intro v
  have hv := h v
  simp [peelStep, hv]

theorem peelIter_empty_of_le {n : Nat} (mid : Fin n → Fin n → Fin n → Bool)
    {S : Fin n → Bool} {a b : Nat} (hab : a ≤ b) (h : IsEmpty (peelIter mid a S)) :
    IsEmpty (peelIter mid b S) := by
  intro x
  cases hbx : peelIter mid b S x
  · rfl
  · have hax := peelIter_antitone mid S hab x hbx
    rw [h x] at hax; cases hax

/-- **Theorem 1 (Hereditariness):** Every subset of a reducible set is reducible. -/
theorem reducible_hereditary {n : Nat} (mid : Fin n → Fin n → Fin n → Bool)
    {S T : Fin n → Bool} (hsub : SubSet T S) (hred : Reducible mid S) : Reducible mid T := by
  rcases hred with ⟨m, hm⟩
  refine ⟨m, fun x => ?_⟩
  cases hx : peelIter mid m T x
  · rfl
  · have hS := peelIter_mono mid m hsub x hx
    rw [hm x] at hS; cases hS

/-- If `peelStep mid S` equals `S` pointwise, then every iterate equals `S`. -/
private theorem peelIter_fixed {n : Nat} (mid : Fin n → Fin n → Fin n → Bool)
    (S : Fin n → Bool) (hfix : ∀ x, peelStep mid S x = S x) (k : Nat) :
    ∀ x, peelIter mid k S x = S x := by
  induction k with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    have heq : peelIter mid m S = S := funext ih
    simp only [peelIter, heq, hfix x]

private theorem peelIter_add {n : Nat} (mid : Fin n → Fin n → Fin n → Bool)
    (a b : Nat) (S : Fin n → Bool) :
    peelIter mid (a + b) S = peelIter mid b (peelIter mid a S) := by
  induction b with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ]
    simp only [peelIter, ih]

/-- **Strict Shrinkage Lemma:** On any nonempty reducible iterate, one peeling step strictly
    reduces cardinality. -/
theorem peelStep_strict_of_reducible {n : Nat} (mid : Fin n → Fin n → Fin n → Bool)
    {S : Fin n → Bool} (hred : Reducible mid S) (hne : ¬ IsEmpty S) :
    ∃ x : Fin n, S x = true ∧ peelStep mid S x = false := by
  cases hb : (List.finRange n).any (fun x => S x && !peelStep mid S x)
  · have hall := List.any_eq_false.mp hb
    have hfix : ∀ x : Fin n, peelStep mid S x = S x := by
      intro x
      cases hSx : S x
      · simp [peelStep, hSx]
      · cases hpx : peelStep mid S x
        · have hnot := hall x (List.mem_finRange x)
          simp [hSx, hpx] at hnot
        · rfl
    rcases hred with ⟨m, hm⟩
    exfalso
    apply hne
    intro x
    rw [← peelIter_fixed mid S hfix m x]
    exact hm x
  · rcases List.any_eq_true.mp hb with ⟨x, _, hx⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx
    exact ⟨x, hx⟩

/-- **Cardinality Decay Lemma:** For any reducible set `S` and any round `r`,
    either `peelIter mid r S` is already empty or `card (peelIter mid r S) + r ≤ card S`. -/
theorem peelIter_card_decay {n : Nat} (mid : Fin n → Fin n → Fin n → Bool)
    {S : Fin n → Bool} (hred : Reducible mid S) (r : Nat) :
    IsEmpty (peelIter mid r S) ∨ card (peelIter mid r S) + r ≤ card S := by
  induction r with
  | zero => right; exact Nat.le_refl (card S)
  | succ k ih =>
    rcases ih with hemp | hdec
    · left; exact peelStep_empty_of_empty mid hemp
    · by_cases hemp' : IsEmpty (peelIter mid (k + 1) S)
      · left; exact hemp'
      · right
        have hne_k : ¬ IsEmpty (peelIter mid k S) := fun h =>
          hemp' (peelStep_empty_of_empty mid h)
        have hred_k : Reducible mid (peelIter mid k S) := by
          rcases hred with ⟨m, hm⟩
          refine ⟨m, ?_⟩
          rw [← peelIter_add]
          exact peelIter_empty_of_le mid (Nat.le_add_left m k) hm
        rcases peelStep_strict_of_reducible mid hred_k hne_k with ⟨y, hSy, hpy⟩
        have hlt : card (peelIter mid (k + 1) S) < card (peelIter mid k S) :=
          card_lt_of_strict_sub (peelStep_sub mid (peelIter mid k S)) y hpy hSy
        omega

/-- **Small-Set Peeling Lemma:** Under an irreflexive midpoint relation, any set of size `≤ 2`
    has zero blocked elements (peels completely in 1 step). -/
theorem peelStep_empty_of_card_le_two {n : Nat} {mid : Fin n → Fin n → Fin n → Bool}
    (hirr : IrreflMid mid) {S : Fin n → Bool} (hcard : card S ≤ 2) :
    IsEmpty (peelStep mid S) := by
  intro v
  cases hv : peelStep mid S v
  · rfl
  · simp only [peelStep, Bool.and_eq_true, List.any_eq_true] at hv
    rcases hv with ⟨hSv, u, _, hSu, w, _, hSw, hmid⟩
    rcases hirr u v w hmid with ⟨huv, hwv, huw⟩
    have hge3 := card_ge_three_of_distinct S u v w huv huw (Ne.symm hwv) hSu hSv hSw
    omega

/-- **Theorem 2 (Unconditional `R = K - 1` Parallel-Peeling Round Bound):**
    Every reducible subset `S` of size `K ≥ 2` under an irreflexive midpoint relation peels
    completely within `K - 1` parallel rounds (`IsEmpty (peelIter mid (card S - 1) S)`). -/
theorem peel_rounds_le_card_sub_one {n : Nat} {mid : Fin n → Fin n → Fin n → Bool}
    (hirr : IrreflMid mid) {S : Fin n → Bool} (hred : Reducible mid S) (hge2 : 2 ≤ card S) :
    IsEmpty (peelIter mid (card S - 1) S) := by
  have hstep : card S - 1 = (card S - 2) + 1 := by omega
  rw [hstep]
  rcases peelIter_card_decay mid hred (card S - 2) with hemp | hdec
  · exact peelStep_empty_of_empty mid hemp
  · have hle2 : card (peelIter mid (card S - 2) S) ≤ 2 := by omega
    exact peelStep_empty_of_card_le_two hirr hle2

/-! ## Section 3. Exact-Size Subset Extraction & Translation-to-0 SAT Soundness -/

/-- Removing one element `x ∈ S` decreases `card S` by `1`. -/
private def eraseElem {n : Nat} (S : Fin n → Bool) (x : Fin n) (y : Fin n) : Bool :=
  if y = x then false else S y

private theorem countP_erase_eq {α : Type} [DecidableEq α] (L : List α) (hnd : L.Nodup)
    (S : α → Bool) (x : α) (hx : x ∈ L) (hSx : S x = true) :
    L.countP (fun y => if y = x then false else S y) + 1 = L.countP S := by
  induction L with
  | nil => simp at hx
  | cons a as ih =>
    have ha : a ∉ as := (List.nodup_cons.mp hnd).1
    have has : as.Nodup := (List.nodup_cons.mp hnd).2
    simp only [List.mem_cons] at hx
    simp only [List.countP_cons]
    rcases hx with rfl | hm
    · simp only [↓reduceIte, hSx]
      have hsame : as.countP (fun y => if y = x then false else S y) = as.countP S := by
        clear ih hnd hSx has
        induction as with
        | nil => rfl
        | cons b bs ihb =>
          have hne : b ≠ x := fun h => ha (h ▸ List.mem_cons_self ..)
          have hnx : x ∉ bs := fun h => ha (List.mem_cons_of_mem b h)
          simp only [List.countP_cons]
          have hif : (if b = x then false else S b) = S b := by
            split
            · next he => exact absurd he hne
            · rfl
          rw [hif, ihb hnx]
      rw [hsame]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · have hne : a ≠ x := fun h => ha (h ▸ hm)
      have hif : (if a = x then false else S a) = S a := by
        split
        · next he => exact absurd he hne
        · rfl
      rw [hif]
      have := ih has hm
      cases S a <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero] <;> omega

private theorem exists_mem_of_card_pos {n : Nat} (S : Fin n → Bool) (h : 0 < card S) :
    ∃ x : Fin n, S x = true := by
  cases hb : (List.finRange n).any S
  · have hemp : IsEmpty S := fun x => by
      have hnot := List.any_eq_false.mp hb x (List.mem_finRange x)
      cases hx : S x
      · rfl
      · exact absurd hx hnot
    have hz := (card_eq_zero_iff S).mpr hemp
    omega
  · rcases List.any_eq_true.mp hb with ⟨x, _, hx⟩
    exact ⟨x, hx⟩

/-- **Theorem 3 (Exact-Cardinality Downward Closure):** Any reducible subset of size `≥ K`
    contains a reducible subset of size **exact** `K`. -/
theorem reducible_exact_size_subset {n : Nat} (mid : Fin n → Fin n → Fin n → Bool)
    (S : Fin n → Bool) (hred : Reducible mid S) (K : Nat) (hK : K ≤ card S) :
    ∃ T : Fin n → Bool, SubSet T S ∧ card T = K ∧ Reducible mid T := by
  generalize hd : card S - K = d
  induction d generalizing S with
  | zero =>
    exact ⟨S, fun _ h => h, by omega, hred⟩
  | succ m ih =>
    have hpos : 0 < card S := by omega
    rcases exists_mem_of_card_pos S hpos with ⟨x, hSx⟩
    let S' := eraseElem S x
    have hsub : SubSet S' S := by
      intro y hy
      simp only [S', eraseElem] at hy
      split at hy
      · cases hy
      · exact hy
    have hcard : card S' + 1 = card S :=
      countP_erase_eq (List.finRange n) (List.nodup_finRange n) S x (List.mem_finRange x) hSx
    have hred' : Reducible mid S' := reducible_hereditary mid hsub hred
    rcases ih S' hred' (by omega) (by omega) with ⟨T, hTS', hTK, hTred⟩
    exact ⟨T, fun y hy => hsub y (hTS' y hy), hTK, hTred⟩

/-- Cardinality is preserved by any bijection on `Fin n`. -/
private theorem countP_perm_bij {n : Nat} (f g : Fin n → Fin n)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (S : Fin n → Bool) :
    card (fun x => S (g x)) = card S := by
  -- Both lists `(List.finRange n).map g` and `List.finRange n` are Nodup with identical elements.
  have hlen : ∀ (L M : List (Fin n)) (p : Fin n → Bool),
      L.Nodup → M.Nodup → (∀ x, x ∈ L ↔ x ∈ M) → L.countP p = M.countP p := by
    intro L
    induction L with
    | nil =>
      intro M p _ _ heq
      cases M with
      | nil => rfl
      | cons m _ => exact False.elim ((by simp : m ∉ []) ((heq m).mpr (List.mem_cons_self ..)))
    | cons a as ih =>
      intro M p hL hM heq
      have ha_not : a ∉ as := (List.nodup_cons.mp hL).1
      have has : as.Nodup := (List.nodup_cons.mp hL).2
      have ha_M : a ∈ M := (heq a).mp (List.mem_cons_self ..)
      have hsplit : ∀ (X : List (Fin n)), X.Nodup → a ∈ X →
          X.countP p = (if p a then 1 else 0) + (X.erase a).countP p := by
        intro X
        induction X with
        | nil => intro _ hm; simp at hm
        | cons u us ihu =>
          intro hX hm
          simp only [List.mem_cons] at hm
          rcases hm with rfl | hmem
          · simp only [List.erase_cons_head, List.countP_cons]; omega
          · have hne : u ≠ a := fun h => (List.nodup_cons.mp hX).1 (h ▸ hmem)
            have hbeq : (u == a) = false := by
              cases hb : (u == a); rfl; exact absurd (beq_iff_eq.mp hb) hne
            have her : (u :: us).erase a = u :: us.erase a := by simp [hbeq]
            rw [her]
            simp only [List.countP_cons]
            have := ihu (List.nodup_cons.mp hX).2 hmem
            omega
      rw [hsplit M hM ha_M]
      simp only [List.countP_cons]
      have hMer : (M.erase a).Nodup := hM.erase a
      have hnot_Mer : a ∉ M.erase a := by
        clear ih heq hL ha_M hsplit hMer
        induction M with
        | nil => simp
        | cons u us ihu =>
          by_cases h : u = a
          · subst h; simpa [List.erase_cons_head] using (List.nodup_cons.mp hM).1
          · have hbeq : (u == a) = false := by
              cases hb : (u == a); rfl; exact absurd (beq_iff_eq.mp hb) h
            have her : (u :: us).erase a = u :: us.erase a := by simp [hbeq]
            rw [her]; simp only [List.mem_cons]
            intro hm; rcases hm with rfl | h2; exact h rfl; exact ihu (List.nodup_cons.mp hM).2 h2
      have heq' : ∀ x, x ∈ as ↔ x ∈ M.erase a := by
        intro x
        constructor
        · intro hx
          have hne : x ≠ a := fun h => ha_not (h ▸ hx)
          exact (List.mem_erase_of_ne hne).mpr ((heq x).mp (List.mem_cons_of_mem a hx))
        · intro hx
          have hne : x ≠ a := fun h => hnot_Mer (h ▸ hx)
          have hm := (heq x).mpr (List.mem_of_mem_erase hx)
          simp only [List.mem_cons] at hm
          rcases hm with rfl | h2; exact absurd rfl hne; exact h2
      rw [ih (M.erase a) p has hMer heq']
      omega
  have hmap_count : ((List.finRange n).map g).countP S = (List.finRange n).countP (fun x => S (g x)) := by
    induction (List.finRange n) with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons, List.countP_cons, ih]
  have hmap_nd : ((List.finRange n).map g).Nodup := by
    have hinj : ∀ x y, g x = g y → x = y := fun x y h => by
      have := congrArg f h; rw [hfg x, hfg y] at this; exact this
    clear hmap_count hlen
    have hnd := List.nodup_finRange n
    generalize List.finRange n = L at hnd
    induction L with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (List.nodup_cons.mp hnd).2⟩
      intro hm
      rcases List.mem_map.mp hm with ⟨b, hb, hba⟩
      have hba' : b = a := hinj b a hba
      exact (List.nodup_cons.mp hnd).1 (hba' ▸ hb)
  have hmap_mem : ∀ x, x ∈ (List.finRange n).map g ↔ x ∈ List.finRange n := by
    intro x
    constructor
    · intro _; exact List.mem_finRange x
    · intro _; exact List.mem_map.mpr ⟨f x, List.mem_finRange (f x), hgf x⟩
  unfold card
  rw [← hmap_count]
  exact hlen _ _ S hmap_nd (List.nodup_finRange n) hmap_mem

/-- Midpoint-preserving bijection commutes with `peelStep`. -/
private theorem peelStep_pullback {n : Nat} (mid : Fin n → Fin n → Fin n → Bool)
    (f g : Fin n → Fin n) (_hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (hmid : ∀ u v w, mid (g u) (g v) (g w) = mid u v w)
    (S : Fin n → Bool) (v : Fin n) :
    peelStep mid (fun x => S (g x)) v = peelStep mid S (g v) := by
  unfold peelStep
  cases hSv : S (g v)
  · simp [hSv]
  · simp only [hSv, Bool.true_and]
    cases hR : (List.finRange n).any (fun u => S u && (List.finRange n).any (fun w => S w && mid u (g v) w))
    · cases hL : (List.finRange n).any (fun u => S (g u) && (List.finRange n).any (fun w => S (g w) && mid u v w))
      · rfl
      · rcases List.any_eq_true.mp hL with ⟨u, _, hu⟩
        simp only [Bool.and_eq_true, List.any_eq_true] at hu
        rcases hu with ⟨hSu, w, _, hSw, hm⟩
        have htrue : (List.finRange n).any (fun u' => S u' && (List.finRange n).any (fun w' => S w' && mid u' (g v) w')) = true := by
          refine List.any_eq_true.mpr ⟨g u, List.mem_finRange _, ?_⟩
          simp only [Bool.and_eq_true, List.any_eq_true]
          exact ⟨hSu, g w, List.mem_finRange _, hSw, by rw [hmid]; exact hm⟩
        rw [htrue] at hR; cases hR
    · rcases List.any_eq_true.mp hR with ⟨u, _, hu⟩
      simp only [Bool.and_eq_true, List.any_eq_true] at hu
      rcases hu with ⟨hSu, w, _, hSw, hm⟩
      refine List.any_eq_true.mpr ⟨f u, List.mem_finRange _, ?_⟩
      simp only [Bool.and_eq_true, List.any_eq_true, hgf u]
      refine ⟨hSu, f w, List.mem_finRange _, ?_⟩
      rw [hgf w]
      refine ⟨hSw, ?_⟩
      rw [← hmid, hgf u, hgf w]
      exact hm

private theorem peelIter_pullback {n : Nat} (mid : Fin n → Fin n → Fin n → Bool)
    (f g : Fin n → Fin n) (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x)
    (hmid : ∀ u v w, mid (g u) (g v) (g w) = mid u v w)
    (r : Nat) (S : Fin n → Bool) :
    ∀ v, peelIter mid r (fun x => S (g x)) v = peelIter mid r S (g v) := by
  induction r with
  | zero => intro v; rfl
  | succ k ih =>
    intro v
    have heq : peelIter mid k (fun x => S (g x)) = fun x => peelIter mid k S (g x) := funext ih
    simp only [peelIter, heq]
    exact peelStep_pullback mid f g hfg hgf hmid (peelIter mid k S) v

/-- **Theorem 4 (Master Unconditional SAT Encoding Soundness Theorem):**
    Given any translation-invariant, irreflexive midpoint system on `Fin n` (`n > 0`) where every
    element `x₀` can be shifted to `0 : Fin n` via a midpoint-preserving bijection `(f, g)` with
    `g 0 = x₀`, if ANY reducible subset `S` of cardinality `≥ K` (`K ≥ 2`) exists, then there
    exists a subset `T'` of **exact** cardinality `K` such that:
    1. `T' ⟨0, hn⟩ = true` (unit clause `x_{0,0}`),
    2. `peelStep mid T' ⟨0, hn⟩ = false` (unit clause `¬x_{1,0}`, `0` peeled at Round 0), and
    3. `IsEmpty (peelIter mid (K - 1) T')` (all alive variables false at Round `R = K - 1`).

    Consequently, UNSAT of the `(K, R = K - 1)` parallel-peeling CNF with `0` forced free at
    Round 0 unconditionally proves that NO reducible subset of size `≥ K` exists! -/
theorem uncond_sat_encoding_sound {n : Nat} (hn : 0 < n)
    (mid : Fin n → Fin n → Fin n → Bool) (hirr : IrreflMid mid)
    (htrans : ∀ x₀ : Fin n, ∃ f g : Fin n → Fin n,
      (∀ x, f (g x) = x) ∧ (∀ x, g (f x) = x) ∧
      (∀ u v w, mid (g u) (g v) (g w) = mid u v w) ∧
      g ⟨0, hn⟩ = x₀)
    (K : Nat) (hK2 : 2 ≤ K)
    (S : Fin n → Bool) (hred : Reducible mid S) (hcard : K ≤ card S) :
    ∃ T' : Fin n → Bool,
      card T' = K ∧
      T' ⟨0, hn⟩ = true ∧
      peelStep mid T' ⟨0, hn⟩ = false ∧
      IsEmpty (peelIter mid (K - 1) T') := by
  rcases reducible_exact_size_subset mid S hred K hcard with ⟨T, _, hTK, hTred⟩
  have hTne : ¬ IsEmpty T := by
    intro hemp
    have hz := (card_eq_zero_iff T).mpr hemp
    omega
  rcases peelStep_strict_of_reducible mid hTred hTne with ⟨x₀, hTx₀, hpx₀⟩
  rcases htrans x₀ with ⟨f, g, hfg, hgf, hmid, hg0⟩
  let T' : Fin n → Bool := fun x => T (g x)
  have hT'card : card T' = K := by rw [countP_perm_bij f g hfg hgf T, hTK]
  have hT'0 : T' ⟨0, hn⟩ = true := by simp only [T', hg0, hTx₀]
  have hT'p0 : peelStep mid T' ⟨0, hn⟩ = false := by
    rw [peelStep_pullback mid f g hfg hgf hmid T ⟨0, hn⟩, hg0, hpx₀]
  have hT'red : Reducible mid T' := by
    rcases hTred with ⟨m, hm⟩
    exact ⟨m, fun v => by rw [peelIter_pullback mid f g hfg hgf hmid m T v, hm (g v)]⟩
  have hT'empty : IsEmpty (peelIter mid (K - 1) T') := by
    rw [← hT'card]
    exact peel_rounds_le_card_sub_one hirr hT'red (by omega)
  exact ⟨T', hT'card, hT'0, hT'p0, hT'empty⟩

end TorusLRAT
