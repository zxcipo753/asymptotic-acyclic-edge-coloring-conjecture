import AECC.ProbTools.Basic
import Mathlib.Data.Fintype.Card

/-!
# Harris's Inequality on Finite Independent Boolean Products

Provides positive correlation for decreasing (and increasing) events and functions on finite
independent Boolean products `(prodDist d)` for `d : ι → FinDist Bool`:
- `IsDecreasing` / `IsIncreasing` on `ι → Bool` (with `false ≤ true`).
- `harris_expect_antitone`: `E[f] * E[g] ≤ E[f * g]` for antitone `f, g : (ι → Bool) → ℝ`.
- `harris_expect_prod_antitone`: `∏ k ∈ r, E[f k] ≤ E[∏ k ∈ r, f k]` for nonnegative antitone `f k`.
- `harris_decreasing_inter` & `harris_decreasing_biInter`:
  `∏ k ∈ r, Pr(D k) ≤ Pr(⋂ k ∈ r, D k)` for decreasing events `D k` (Lemma `lem:legal`, Eq. (19)).
- `isDecreasing_not_all_true` & `prodDist_probOf_not_all_true`: helper for forbidding all-true
  cylinder sets on `T : Finset ι`.
-/

namespace AECC.ProbTools

open scoped BigOperators

section Definitions

/-- An event `A` on `ι → Bool` is decreasing (antitone) if flipping `true` to `false`
preserves membership in `A`. -/
def IsDecreasing {ι : Type*} (A : Set (ι → Bool)) : Prop :=
  ∀ x y : ι → Bool, (∀ i, x i ≤ y i) → y ∈ A → x ∈ A

/-- An event `A` on `ι → Bool` is increasing (monotone) if flipping `false` to `true`
preserves membership in `A`. -/
def IsIncreasing {ι : Type*} (A : Set (ι → Bool)) : Prop :=
  ∀ x y : ι → Bool, (∀ i, x i ≤ y i) → x ∈ A → y ∈ A

/-- Coordinate-wise antitone real-valued function on `ι → Bool`. -/
def IsAntitoneFn {ι : Type*} (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x y : ι → Bool, (∀ i, x i ≤ y i) → f y ≤ f x

/-- Coordinate-wise monotone real-valued function on `ι → Bool`. -/
def IsMonotoneFn {ι : Type*} (f : (ι → Bool) → ℝ) : Prop :=
  ∀ x y : ι → Bool, (∀ i, x i ≤ y i) → f x ≤ f y

lemma isDecreasing_iff_isAntitoneFn_ind {ι : Type*} (A : Set (ι → Bool)) :
    IsDecreasing A ↔ IsAntitoneFn (FinDist.ind A) := by
  classical
  constructor
  · intro hA x y hxy
    by_cases hy : y ∈ A
    · have hx : x ∈ A := hA x y hxy hy
      simp [hx, hy]
    · simp only [FinDist.ind_apply_notMem hy]
      exact FinDist.ind_nonneg A x
  · intro hf x y hxy hy
    have hle := hf x y hxy
    rw [FinDist.ind_apply_mem hy] at hle
    by_contra hx
    rw [FinDist.ind_apply_notMem hx] at hle
    linarith

lemma isIncreasing_iff_isMonotoneFn_ind {ι : Type*} (A : Set (ι → Bool)) :
    IsIncreasing A ↔ IsMonotoneFn (FinDist.ind A) := by
  classical
  constructor
  · intro hA x y hxy
    by_cases hx : x ∈ A
    · have hy : y ∈ A := hA x y hxy hx
      simp [hx, hy]
    · simp only [FinDist.ind_apply_notMem hx]
      exact FinDist.ind_nonneg A y
  · intro hf x y hxy hx
    have hle := hf x y hxy
    rw [FinDist.ind_apply_mem hx] at hle
    by_contra hy
    rw [FinDist.ind_apply_notMem hy] at hle
    linarith

lemma isAntitoneFn_prod {ι κ : Type*} (r : Finset κ) (f : κ → (ι → Bool) → ℝ)
    (hf : ∀ k ∈ r, IsAntitoneFn (f k)) (hnn : ∀ k ∈ r, ∀ x, 0 ≤ f k x) :
    IsAntitoneFn (fun x => ∏ k ∈ r, f k x) := by
  intro x y hxy
  exact Finset.prod_le_prod₀ (fun k hk => hnn k hk y) (fun k hk => hf k hk x y hxy)

lemma isMonotoneFn_prod {ι κ : Type*} (r : Finset κ) (f : κ → (ι → Bool) → ℝ)
    (hf : ∀ k ∈ r, IsMonotoneFn (f k)) (hnn : ∀ k ∈ r, ∀ x, 0 ≤ f k x) :
    IsMonotoneFn (fun x => ∏ k ∈ r, f k x) := by
  intro x y hxy
  exact Finset.prod_le_prod₀ (fun k hk => hnn k hk x) (fun k hk => hf k hk x y hxy)

end Definitions

section OneBitChebyshev

private lemma finDist_bool_chebyshev (μ : FinDist Bool) (f g : Bool → ℝ)
    (h : 0 ≤ (f false - f true) * (g false - g true)) :
    μ.expect f * μ.expect g ≤ μ.expect (fun b => f b * g b) := by
  have hsum : μ.prob false + μ.prob true = 1 := by
    simpa [Fintype.sum_bool, add_comm] using μ.sum_eq_one
  have hid :
      μ.expect (fun b => f b * g b) - μ.expect f * μ.expect g =
        μ.prob false * μ.prob true * ((f false - f true) * (g false - g true)) := by
    unfold FinDist.expect
    simp only [Fintype.sum_bool]
    have hpt : μ.prob true = 1 - μ.prob false := by linarith
    rw [hpt]
    ring
  have hnonneg :
      0 ≤ μ.prob false * μ.prob true * ((f false - f true) * (g false - g true)) :=
    mul_nonneg (mul_nonneg (μ.nonneg false) (μ.nonneg true)) h
  linarith

end OneBitChebyshev

section HarrisCore

private lemma insertCoord_mono {ι : Type*} [DecidableEq ι] (i₀ : ι)
    {a₁ a₂ : Bool} (ha : a₁ ≤ a₂)
    {y₁ y₂ : (i : {i // i ≠ i₀}) → Bool} (hy : ∀ i, y₁ i ≤ y₂ i) :
    ∀ i, insertCoord (α := fun _ => Bool) i₀ a₁ y₁ i ≤
      insertCoord (α := fun _ => Bool) i₀ a₂ y₂ i := by
  intro i
  by_cases hi : i = i₀
  · subst hi
    simpa [insertCoord] using ha
  · simpa [insertCoord, hi] using hy ⟨i, hi⟩

private lemma harris_expect_antitone_aux :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι],
      Fintype.card ι = n →
      ∀ (d : ι → FinDist Bool) (f g : (ι → Bool) → ℝ),
        IsAntitoneFn f → IsAntitoneFn g →
        (prodDist d).expect f * (prodDist d).expect g ≤
          (prodDist d).expect (fun x => f x * g x)
  | 0, ι, _, _, hcard, d, f, g, _, _ => by
    have hempty : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    have hsub : ∀ x y : ι → Bool, x = y := fun x y => by
      ext i
      exact IsEmpty.elim hempty i
    let x₀ : ι → Bool := fun i => IsEmpty.elim hempty i
    have hf_const : ∀ x, f x = f x₀ := fun x => congrArg f (hsub x x₀)
    have hg_const : ∀ x, g x = g x₀ := fun x => congrArg g (hsub x x₀)
    have hfg_const : ∀ x, f x * g x = f x₀ * g x₀ := fun x => by rw [hf_const x, hg_const x]
    have hf_eq : (prodDist d).expect f = f x₀ := by
      unfold FinDist.expect
      calc
        ∑ x : ι → Bool, (prodDist d).prob x * f x =
            ∑ x : ι → Bool, (prodDist d).prob x * f x₀ := by
          refine Finset.sum_congr rfl fun x _ => by rw [hf_const x]
        _ = f x₀ := by rw [← Finset.sum_mul, (prodDist d).sum_eq_one, one_mul]
    have hg_eq : (prodDist d).expect g = g x₀ := by
      unfold FinDist.expect
      calc
        ∑ x : ι → Bool, (prodDist d).prob x * g x =
            ∑ x : ι → Bool, (prodDist d).prob x * g x₀ := by
          refine Finset.sum_congr rfl fun x _ => by rw [hg_const x]
        _ = g x₀ := by rw [← Finset.sum_mul, (prodDist d).sum_eq_one, one_mul]
    have hfg_eq : (prodDist d).expect (fun x => f x * g x) = f x₀ * g x₀ := by
      unfold FinDist.expect
      calc
        ∑ x : ι → Bool, (prodDist d).prob x * (f x * g x) =
            ∑ x : ι → Bool, (prodDist d).prob x * (f x₀ * g x₀) := by
          refine Finset.sum_congr rfl fun x _ => by rw [hfg_const x]
        _ = f x₀ * g x₀ := by rw [← Finset.sum_mul, (prodDist d).sum_eq_one, one_mul]
    rw [hf_eq, hg_eq, hfg_eq]
  | n + 1, ι, _, _, hcard, d, f, g, hf, hg => by
    have hpos : 0 < Fintype.card ι := by omega
    have hne : Nonempty ι := Fintype.card_pos_iff.1 hpos
    let i₀ : ι := Classical.choice hne
    let ι' := {i : ι // i ≠ i₀}
    let d' : ι' → FinDist Bool := fun i => d i.1
    have hcard' : Fintype.card ι' = n := by
      let e : {i : ι // i ≠ i₀} ≃ {i : ι // i ∈ Finset.univ.erase i₀} :=
        Equiv.subtypeEquivRight fun i => by simp
      have hc : Fintype.card ι' = Fintype.card ι - 1 := by
        dsimp [ι']
        rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ i₀),
          Finset.card_univ]
      omega
    let fbar : Bool → ℝ := fun a => (prodDist d').expect (fun y => f (insertCoord i₀ a y))
    let gbar : Bool → ℝ := fun a => (prodDist d').expect (fun y => g (insertCoord i₀ a y))
    have hf_eq : (prodDist d).expect f = (d i₀).expect fbar :=
      prodDist_expect_split_one d i₀ f
    have hg_eq : (prodDist d).expect g = (d i₀).expect gbar :=
      prodDist_expect_split_one d i₀ g
    have hfg_eq :
        (prodDist d).expect (fun x => f x * g x) =
          ∑ a : Bool, (d i₀).prob a *
            (prodDist d').expect (fun y => f (insertCoord i₀ a y) * g (insertCoord i₀ a y)) :=
      prodDist_expect_split_one d i₀ (fun x => f x * g x)
    have h_ih : ∀ a : Bool,
        fbar a * gbar a ≤
          (prodDist d').expect (fun y => f (insertCoord i₀ a y) * g (insertCoord i₀ a y)) := by
      intro a
      refine harris_expect_antitone_aux n hcard' d'
        (fun y => f (insertCoord i₀ a y)) (fun y => g (insertCoord i₀ a y)) ?_ ?_
      · intro y₁ y₂ hy
        exact hf _ _ (insertCoord_mono i₀ le_rfl hy)
      · intro y₁ y₂ hy
        exact hg _ _ (insertCoord_mono i₀ le_rfl hy)
    have hfbar_anti : fbar true ≤ fbar false := by
      refine FinDist.expect_mono _ fun y => ?_
      exact hf _ _ (insertCoord_mono i₀ (by decide : false ≤ true) fun _ => le_rfl)
    have hgbar_anti : gbar true ≤ gbar false := by
      refine FinDist.expect_mono _ fun y => ?_
      exact hg _ _ (insertCoord_mono i₀ (by decide : false ≤ true) fun _ => le_rfl)
    have hbit :
        (d i₀).expect fbar * (d i₀).expect gbar ≤ (d i₀).expect (fun a => fbar a * gbar a) := by
      refine finDist_bool_chebyshev (d i₀) fbar gbar ?_
      exact mul_nonneg (sub_nonneg.2 hfbar_anti) (sub_nonneg.2 hgbar_anti)
    have hsum_ih :
        (d i₀).expect (fun a => fbar a * gbar a) ≤
          (prodDist d).expect (fun x => f x * g x) := by
      rw [hfg_eq]
      unfold FinDist.expect
      refine Finset.sum_le_sum fun a _ => ?_
      exact mul_le_mul_of_nonneg_left (h_ih a) ((d i₀).nonneg a)
    rw [hf_eq, hg_eq]
    exact hbit.trans hsum_ih

/-- **Harris's Inequality (expectation form)** for two antitone functions on `(ι → Bool)`. -/
theorem harris_expect_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → FinDist Bool) {f g : (ι → Bool) → ℝ}
    (hf : IsAntitoneFn f) (hg : IsAntitoneFn g) :
    (prodDist d).expect f * (prodDist d).expect g ≤
      (prodDist d).expect (fun x => f x * g x) :=
  harris_expect_antitone_aux (Fintype.card ι) rfl d f g hf hg

/-- **Harris's Inequality (expectation form)** for two monotone functions on `(ι → Bool)`. -/
theorem harris_expect_monotone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → FinDist Bool) {f g : (ι → Bool) → ℝ}
    (hf : IsMonotoneFn f) (hg : IsMonotoneFn g) :
    (prodDist d).expect f * (prodDist d).expect g ≤
      (prodDist d).expect (fun x => f x * g x) := by
  have hanti :
      (prodDist d).expect (fun x => -f x) * (prodDist d).expect (fun x => -g x) ≤
        (prodDist d).expect (fun x => (-f x) * (-g x)) := by
    refine harris_expect_antitone d ?_ ?_
    · intro x y hxy; exact neg_le_neg (hf x y hxy)
    · intro x y hxy; exact neg_le_neg (hg x y hxy)
  have h1 : (prodDist d).expect (fun x => -f x) = - (prodDist d).expect f := by
    unfold FinDist.expect
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  have h2 : (prodDist d).expect (fun x => -g x) = - (prodDist d).expect g := by
    unfold FinDist.expect
    simp_rw [mul_neg, Finset.sum_neg_distrib]
  have h3 : (fun x => (-f x) * (-g x)) = fun x => f x * g x := by
    ext x; ring
  rw [h1, h2, h3] at hanti
  linarith

/-- **Harris's Inequality for finite products** of nonnegative antitone functions. -/
theorem harris_expect_prod_antitone {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (d : ι → FinDist Bool) (r : Finset κ) (f : κ → (ι → Bool) → ℝ)
    (hf : ∀ k ∈ r, IsAntitoneFn (f k)) (hnn : ∀ k ∈ r, ∀ x, 0 ≤ f k x) :
    ∏ k ∈ r, (prodDist d).expect (f k) ≤ (prodDist d).expect (fun x => ∏ k ∈ r, f k x) := by
  induction r using Finset.induction with
  | empty => simp
  | @insert k r hk ih =>
    have hf' : ∀ j ∈ r, IsAntitoneFn (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hnn' : ∀ j ∈ r, ∀ x, 0 ≤ f j x := fun j hj x => hnn j (Finset.mem_insert_of_mem hj) x
    have hk_anti : IsAntitoneFn (f k) := hf k (Finset.mem_insert_self k r)
    have hk_nn : 0 ≤ (prodDist d).expect (f k) :=
      (prodDist d).expect_nonneg (hnn k (Finset.mem_insert_self k r))
    have hprod_anti : IsAntitoneFn (fun x => ∏ j ∈ r, f j x) :=
      isAntitoneFn_prod r f hf' hnn'
    simp_rw [Finset.prod_insert hk]
    calc
      (prodDist d).expect (f k) * ∏ j ∈ r, (prodDist d).expect (f j) ≤
          (prodDist d).expect (f k) * (prodDist d).expect (fun x => ∏ j ∈ r, f j x) :=
        mul_le_mul_of_nonneg_left (ih hf' hnn') hk_nn
      _ ≤ (prodDist d).expect (fun x => f k x * ∏ j ∈ r, f j x) :=
        harris_expect_antitone d hk_anti hprod_anti

/-- **Harris's Inequality for finite products** of nonnegative monotone functions. -/
theorem harris_expect_prod_monotone {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (d : ι → FinDist Bool) (r : Finset κ) (f : κ → (ι → Bool) → ℝ)
    (hf : ∀ k ∈ r, IsMonotoneFn (f k)) (hnn : ∀ k ∈ r, ∀ x, 0 ≤ f k x) :
    ∏ k ∈ r, (prodDist d).expect (f k) ≤ (prodDist d).expect (fun x => ∏ k ∈ r, f k x) := by
  induction r using Finset.induction with
  | empty => simp
  | @insert k r hk ih =>
    have hf' : ∀ j ∈ r, IsMonotoneFn (f j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hnn' : ∀ j ∈ r, ∀ x, 0 ≤ f j x := fun j hj x => hnn j (Finset.mem_insert_of_mem hj) x
    have hk_mono : IsMonotoneFn (f k) := hf k (Finset.mem_insert_self k r)
    have hk_nn : 0 ≤ (prodDist d).expect (f k) :=
      (prodDist d).expect_nonneg (hnn k (Finset.mem_insert_self k r))
    have hprod_mono : IsMonotoneFn (fun x => ∏ j ∈ r, f j x) :=
      isMonotoneFn_prod r f hf' hnn'
    simp_rw [Finset.prod_insert hk]
    calc
      (prodDist d).expect (f k) * ∏ j ∈ r, (prodDist d).expect (f j) ≤
          (prodDist d).expect (f k) * (prodDist d).expect (fun x => ∏ j ∈ r, f j x) :=
        mul_le_mul_of_nonneg_left (ih hf' hnn') hk_nn
      _ ≤ (prodDist d).expect (fun x => f k x * ∏ j ∈ r, f j x) :=
        harris_expect_monotone d hk_mono hprod_mono

/-- **Harris's Inequality (two decreasing events)**: `Pr(A) * Pr(B) ≤ Pr(A ∩ B)`. -/
theorem harris_decreasing_inter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → FinDist Bool) {A B : Set (ι → Bool)}
    (hA : IsDecreasing A) (hB : IsDecreasing B) :
    (prodDist d).probOf A * (prodDist d).probOf B ≤ (prodDist d).probOf (A ∩ B) := by
  rw [← FinDist.expect_ind, ← FinDist.expect_ind, ← FinDist.expect_ind]
  have hind : FinDist.ind (A ∩ B) = fun x => FinDist.ind A x * FinDist.ind B x := by
    ext x; exact FinDist.ind_inter A B x
  rw [hind]
  exact harris_expect_antitone d
    ((isDecreasing_iff_isAntitoneFn_ind A).1 hA)
    ((isDecreasing_iff_isAntitoneFn_ind B).1 hB)

/-- **Harris's Inequality (arbitrary finite intersection of decreasing events)**:
`∏ k ∈ r, Pr(D k) ≤ Pr(⋂ k ∈ r, D k)` (Lemma `lem:legal`, Eq. (19)). -/
theorem harris_decreasing_biInter {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (d : ι → FinDist Bool) (r : Finset κ) (D : κ → Set (ι → Bool))
    (hD : ∀ k ∈ r, IsDecreasing (D k)) :
    ∏ k ∈ r, (prodDist d).probOf (D k) ≤ (prodDist d).probOf (⋂ k ∈ r, D k) := by
  rw [← FinDist.expect_ind]
  have hind : FinDist.ind (⋂ k ∈ r, D k) = fun x => ∏ k ∈ r, FinDist.ind (D k) x := by
    ext x; exact FinDist.ind_biInter r D x
  rw [hind]
  calc
    ∏ k ∈ r, (prodDist d).probOf (D k) =
        ∏ k ∈ r, (prodDist d).expect (FinDist.ind (D k)) := by
      refine Finset.prod_congr rfl fun k _ => (FinDist.expect_ind _ _).symm
    _ ≤ (prodDist d).expect (fun x => ∏ k ∈ r, FinDist.ind (D k) x) :=
      harris_expect_prod_antitone d r (fun k => FinDist.ind (D k))
        (fun k hk => (isDecreasing_iff_isAntitoneFn_ind (D k)).1 (hD k hk))
        (fun k _ x => FinDist.ind_nonneg (D k) x)

/-- **Harris's Inequality (arbitrary finite intersection of increasing events)**:
`∏ k ∈ r, Pr(U k) ≤ Pr(⋂ k ∈ r, U k)`. -/
theorem harris_increasing_biInter {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (d : ι → FinDist Bool) (r : Finset κ) (U : κ → Set (ι → Bool))
    (hU : ∀ k ∈ r, IsIncreasing (U k)) :
    ∏ k ∈ r, (prodDist d).probOf (U k) ≤ (prodDist d).probOf (⋂ k ∈ r, U k) := by
  rw [← FinDist.expect_ind]
  have hind : FinDist.ind (⋂ k ∈ r, U k) = fun x => ∏ k ∈ r, FinDist.ind (U k) x := by
    ext x; exact FinDist.ind_biInter r U x
  rw [hind]
  calc
    ∏ k ∈ r, (prodDist d).probOf (U k) =
        ∏ k ∈ r, (prodDist d).expect (FinDist.ind (U k)) := by
      refine Finset.prod_congr rfl fun k _ => (FinDist.expect_ind _ _).symm
    _ ≤ (prodDist d).expect (fun x => ∏ k ∈ r, FinDist.ind (U k) x) :=
      harris_expect_prod_monotone d r (fun k => FinDist.ind (U k))
        (fun k hk => (isIncreasing_iff_isMonotoneFn_ind (U k)).1 (hU k hk))
        (fun k _ x => FinDist.ind_nonneg (U k) x)

end HarrisCore

section CylinderHelpers

/-- Avoiding the event "every coordinate in `T` is `true`" is decreasing. -/
lemma isDecreasing_not_all_true {ι : Type*} (T : Finset ι) :
    IsDecreasing {x : ι → Bool | ¬ ∀ i ∈ T, x i = true} := by
  intro x y hxy hy hbad
  apply hy
  intro i hi
  have hx := hbad i hi
  have hle := hxy i
  rw [hx] at hle
  cases hyi : y i
  · rw [hyi] at hle
    exact absurd hle (by decide)
  · rfl

/-- Exact probability that not every coordinate in `T` is `true`. -/
lemma prodDist_probOf_not_all_true {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → FinDist Bool) (T : Finset ι) :
    (prodDist d).probOf {x : ι → Bool | ¬ ∀ i ∈ T, x i = true} =
      1 - ∏ i ∈ T, (d i).prob true := by
  let A : Set (ι → Bool) := {x | ∀ i ∈ T, x i = true}
  have hcompl : {x : ι → Bool | ¬ ∀ i ∈ T, x i = true} = Aᶜ := rfl
  rw [hcompl, (prodDist d).probOf_compl A]
  congr 1
  have hEq : A = ⋂ i ∈ T, {x : ι → Bool | x i ∈ ({true} : Set Bool)} := by
    ext x
    simp [A]
  rw [hEq, prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint d T
    (fun i => {x : ι → Bool | x i ∈ ({true} : Set Bool)}) (fun i => {i})]
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [prodDist_probOf_coord]
    classical
    simp [FinDist.probOf]
  · intro i _ z₁ z₂ hz
    have hzi := hz i (Finset.mem_singleton_self i)
    simp [hzi]
  · intro i _ j _ hij
    exact Finset.disjoint_singleton.2 hij

end CylinderHelpers

end AECC.ProbTools
