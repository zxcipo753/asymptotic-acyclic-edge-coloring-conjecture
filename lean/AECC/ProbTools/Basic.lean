import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# Finite Probability Spaces and Finite Product Distributions

Lightweight finite probability distributions on `Fintype` / `Finset.sum` (avoiding heavy
measure-theoretic overhead), providing:
- `FinDist Ω`: nonnegative weights summing to `1` on a finite type `Ω`.
- `probOf`, `expect`, `ind`, pushforward `map`, `bernoulli`, `uniform`, `dirac`.
- `prodDist d`: finite independent product distribution on `∀ i : ι, α i`.
- `prodDist_expect_fubini` and `prodDist_probOf_fubini`: exact conditioning / Fubini identities on
  any coordinate subset `S : Finset ι` (as well as single-coordinate `insertCoord` splitting).
- `DependsOn` / `EventDependsOn` and support-disjoint independence (`Pr(A ∩ B) = Pr(A) * Pr(B)`,
  `Pr(⋂ k ∈ r, A k) = ∏ k ∈ r, Pr(A k)`).
- `MutuallyIndepVars`: clean finite product-moment independence predicate for concentration tails.
-/

namespace AECC.ProbTools

open scoped BigOperators

/-- A finite discrete probability distribution on a `Fintype` `Ω`. -/
structure FinDist (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ prob ω
  sum_eq_one : ∑ ω : Ω, prob ω = 1

namespace FinDist

section Indicators

variable {Ω : Type*}

section ClassicalOps
open Classical

/-- Indicator function `1_A : Ω → ℝ` of an event `A : Set Ω`. -/
noncomputable def ind (A : Set Ω) (ω : Ω) : ℝ :=
  if ω ∈ A then 1 else 0

end ClassicalOps

@[simp]
lemma ind_apply_mem {A : Set Ω} {ω : Ω} (h : ω ∈ A) : ind A ω = 1 := by
  classical
  simp [ind, h]

@[simp]
lemma ind_apply_notMem {A : Set Ω} {ω : Ω} (h : ω ∉ A) : ind A ω = 0 := by
  classical
  simp [ind, h]

lemma ind_nonneg (A : Set Ω) (ω : Ω) : 0 ≤ ind A ω := by
  classical
  by_cases h : ω ∈ A <;> simp [ind, h]

lemma ind_le_one (A : Set Ω) (ω : Ω) : ind A ω ≤ 1 := by
  classical
  by_cases h : ω ∈ A <;> simp [ind, h]

lemma ind_inter (A B : Set Ω) (ω : Ω) : ind (A ∩ B) ω = ind A ω * ind B ω := by
  classical
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [ind, hA, hB]

lemma ind_compl (A : Set Ω) (ω : Ω) : ind Aᶜ ω = 1 - ind A ω := by
  classical
  by_cases hA : ω ∈ A <;> simp [ind, hA]

lemma ind_biInter {κ : Type*} (s : Finset κ) (A : κ → Set Ω) (ω : Ω) :
    ind (⋂ k ∈ s, A k) ω = ∏ k ∈ s, ind (A k) ω := by
  classical
  by_cases h : ∀ k ∈ s, ω ∈ A k
  · have hmem : ω ∈ ⋂ k ∈ s, A k := Set.mem_iInter₂.2 h
    rw [ind_apply_mem hmem]
    symm
    exact Finset.prod_eq_one (fun k hk => ind_apply_mem (h k hk))
  · have hnot : ω ∉ ⋂ k ∈ s, A k := by simpa using h
    rw [ind_apply_notMem hnot]
    push Not at h
    rcases h with ⟨k, hk, hnk⟩
    symm
    exact Finset.prod_eq_zero hk (ind_apply_notMem hnk)

end Indicators

section General

/-- Any type carrying a `FinDist` is nonempty (since weights sum to `1`). -/
lemma nonempty {Ω : Type*} [Fintype Ω] (μ : FinDist Ω) : Nonempty Ω := by
  by_contra h
  have h1 := μ.sum_eq_one
  have : IsEmpty Ω := not_nonempty_iff.1 h
  simp at h1

variable {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)

lemma prob_le_one (ω : Ω) : μ.prob ω ≤ 1 := by
  rw [← μ.sum_eq_one]
  exact Finset.single_le_sum (fun x _ => μ.nonneg x) (Finset.mem_univ ω)

section ClassicalProb
open Classical

/-- Probability of an event `A : Set Ω` under `μ`. -/
noncomputable def probOf (A : Set Ω) : ℝ :=
  ∑ ω : Ω, if ω ∈ A then μ.prob ω else 0

end ClassicalProb

/-- Expectation of a real-valued random variable `X : Ω → ℝ` under `μ`. -/
def expect (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, μ.prob ω * X ω

lemma expect_ind (A : Set Ω) : μ.expect (ind A) = μ.probOf A := by
  classical
  unfold expect probOf ind
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases h : ω ∈ A <;> simp [h]

lemma probOf_congr {A B : Set Ω} (h : ∀ ω, ω ∈ A ↔ ω ∈ B) : μ.probOf A = μ.probOf B := by
  have hEq : A = B := Set.ext h
  rw [hEq]

lemma probOf_nonneg (A : Set Ω) : 0 ≤ μ.probOf A := by
  classical
  unfold probOf
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs <;> [exact μ.nonneg ω; exact le_rfl]

lemma probOf_le_one (A : Set Ω) : μ.probOf A ≤ 1 := by
  classical
  rw [← μ.sum_eq_one]
  unfold probOf
  refine Finset.sum_le_sum fun ω _ => ?_
  split_ifs <;> [exact le_rfl; exact μ.nonneg ω]

@[simp]
lemma probOf_empty : μ.probOf (∅ : Set Ω) = 0 := by
  classical
  simp [probOf]

@[simp]
lemma probOf_univ : μ.probOf (Set.univ : Set Ω) = 1 := by
  classical
  simpa [probOf] using μ.sum_eq_one

lemma probOf_add_compl (A : Set Ω) : μ.probOf A + μ.probOf Aᶜ = 1 := by
  classical
  unfold probOf
  rw [← Finset.sum_add_distrib]
  trans ∑ ω : Ω, μ.prob ω
  · refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : ω ∈ A <;> simp [h]
  · exact μ.sum_eq_one

lemma probOf_compl (A : Set Ω) : μ.probOf Aᶜ = 1 - μ.probOf A := by
  linarith [μ.probOf_add_compl A]

lemma probOf_mono {A B : Set Ω} (h : A ⊆ B) : μ.probOf A ≤ μ.probOf B := by
  classical
  unfold probOf
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hA : ω ∈ A
  · simp [hA, h hA]
  · by_cases hB : ω ∈ B <;> simp [hA, hB, μ.nonneg ω]

lemma probOf_inter_add_sdiff (A B : Set Ω) :
    μ.probOf (A ∩ B) + μ.probOf (A \ B) = μ.probOf A := by
  classical
  unfold probOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB]

lemma probOf_sdiff (A B : Set Ω) :
    μ.probOf (A \ B) = μ.probOf A - μ.probOf (A ∩ B) := by
  linarith [μ.probOf_inter_add_sdiff A B]

lemma probOf_union_eq_of_disjoint {A B : Set Ω} (h : Disjoint A B) :
    μ.probOf (A ∪ B) = μ.probOf A + μ.probOf B := by
  classical
  unfold probOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hA : ω ∈ A
  · have hB : ω ∉ B := fun hB => (Set.disjoint_left.1 h hA) hB
    simp [hA, hB]
  · by_cases hB : ω ∈ B <;> simp [hA, hB]

lemma probOf_union_le (A B : Set Ω) :
    μ.probOf (A ∪ B) ≤ μ.probOf A + μ.probOf B := by
  classical
  unfold probOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hA : ω ∈ A <;> by_cases hB : ω ∈ B <;> simp [hA, hB, μ.nonneg ω]

lemma probOf_biUnion_le {κ : Type*} (s : Finset κ) (A : κ → Set Ω) :
    μ.probOf (⋃ k ∈ s, A k) ≤ ∑ k ∈ s, μ.probOf (A k) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk]
    have hEq : (⋃ j ∈ insert k s, A j) = A k ∪ ⋃ j ∈ s, A j := by
      ext ω
      simp
    rw [hEq]
    exact (μ.probOf_union_le _ _).trans (add_le_add_right ih (μ.probOf (A k)))
      |> fun h => by linarith [μ.probOf_union_le (A k) (⋃ j ∈ s, A j), ih]

lemma probOf_sdiff_biInter_compl_le {κ : Type*} (s : Finset κ) (E : Set Ω) (B : κ → Set Ω) :
    μ.probOf (E \ ⋂ k ∈ s, (B k)ᶜ) ≤ ∑ k ∈ s, μ.probOf (E ∩ B k) := by
  have hsub : E \ ⋂ k ∈ s, (B k)ᶜ ⊆ ⋃ k ∈ s, (E ∩ B k) := by
    intro ω hω
    rcases hω with ⟨hE, hnot⟩
    simp only [Set.mem_iInter, Set.mem_compl_iff, not_forall, Classical.not_not] at hnot
    rcases hnot with ⟨k, hk, hBk⟩
    exact Set.mem_biUnion hk ⟨hE, hBk⟩
  exact (μ.probOf_mono hsub).trans (μ.probOf_biUnion_le s fun k => E ∩ B k)

lemma one_sub_sum_le_probOf_biInter_compl {κ : Type*} (s : Finset κ) (B : κ → Set Ω) :
    1 - ∑ k ∈ s, μ.probOf (B k) ≤ μ.probOf (⋂ k ∈ s, (B k)ᶜ) := by
  have h := μ.probOf_sdiff_biInter_compl_le s Set.univ B
  have h1 : μ.probOf (Set.univ \ ⋂ k ∈ s, (B k)ᶜ) = 1 - μ.probOf (⋂ k ∈ s, (B k)ᶜ) := by
    have hEq : Set.univ \ (⋂ k ∈ s, (B k)ᶜ) = (⋂ k ∈ s, (B k)ᶜ)ᶜ := by ext ω; simp
    rw [hEq, μ.probOf_compl]
  have h2 : (∑ k ∈ s, μ.probOf (Set.univ ∩ B k)) = ∑ k ∈ s, μ.probOf (B k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Set.univ_inter]
  linarith

lemma exists_mem_of_probOf_pos {A : Set Ω} (h : 0 < μ.probOf A) :
    ∃ ω ∈ A, 0 < μ.prob ω := by
  classical
  by_contra hnone
  push Not at hnone
  have hzero : μ.probOf A ≤ 0 := by
    unfold probOf
    refine Finset.sum_nonpos fun ω _ => ?_
    by_cases hω : ω ∈ A
    · simpa [hω] using hnone ω hω
    · simp [hω]
  linarith

lemma exists_of_probOf_pos {A : Set Ω} (h : 0 < μ.probOf A) : ∃ ω, ω ∈ A :=
  let ⟨ω, hω, _⟩ := μ.exists_mem_of_probOf_pos h
  ⟨ω, hω⟩

lemma expect_nonneg {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) : 0 ≤ μ.expect X :=
  Finset.sum_nonneg fun ω _ => mul_nonneg (μ.nonneg ω) (hX ω)

lemma expect_mono {X Y : Ω → ℝ} (hXY : ∀ ω, X ω ≤ Y ω) : μ.expect X ≤ μ.expect Y :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hXY ω) (μ.nonneg ω)

@[simp]
lemma expect_const (c : ℝ) : μ.expect (fun _ => c) = c := by
  unfold expect
  rw [← Finset.sum_mul, μ.sum_eq_one, one_mul]

lemma expect_add (X Y : Ω → ℝ) : μ.expect (fun ω => X ω + Y ω) = μ.expect X + μ.expect Y := by
  unfold expect
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expect_sub (X Y : Ω → ℝ) : μ.expect (fun ω => X ω - Y ω) = μ.expect X - μ.expect Y := by
  unfold expect
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma expect_const_mul (c : ℝ) (X : Ω → ℝ) :
    μ.expect (fun ω => c * X ω) = c * μ.expect X := by
  unfold expect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

lemma expect_mul_const (X : Ω → ℝ) (c : ℝ) :
    μ.expect (fun ω => X ω * c) = μ.expect X * c := by
  unfold expect
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ => by ring

lemma expect_sum {κ : Type*} (s : Finset κ) (f : κ → Ω → ℝ) :
    μ.expect (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, μ.expect (f k) := by
  unfold expect
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

end General

section Constructors

/-- Dirac distribution concentrated at `ω₀`. -/
def dirac {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (ω₀ : Ω) : FinDist Ω where
  prob ω := if ω = ω₀ then 1 else 0
  nonneg ω := by split_ifs <;> norm_num
  sum_eq_one := by simp

/-- Uniform distribution on a nonempty finite type. -/
noncomputable def uniform (Ω : Type*) [Fintype Ω] [Nonempty Ω] : FinDist Ω where
  prob _ := (Fintype.card Ω : ℝ)⁻¹
  nonneg _ := by positivity
  sum_eq_one := by
    have hpos : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp [hpos]

/-- Bernoulli(`p`) distribution on `Bool` (`true ↦ p`, `false ↦ 1 - p`). -/
def bernoulli (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist Bool where
  prob b := if b then p else 1 - p
  nonneg b := by cases b <;> simp <;> linarith
  sum_eq_one := by simp

@[simp]
lemma bernoulli_prob_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulli p hp0 hp1).prob true = p := rfl

@[simp]
lemma bernoulli_prob_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulli p hp0 hp1).prob false = 1 - p := rfl

@[simp]
lemma bernoulli_probOf_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulli p hp0 hp1).probOf {true} = p := by
  classical
  simp [FinDist.probOf]

@[simp]
lemma bernoulli_probOf_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulli p hp0 hp1).probOf {false} = 1 - p := by
  classical
  simp [FinDist.probOf]

/-- Pushforward of `μ : FinDist Ω` along `f : Ω → Ω'`. -/
def map {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    (μ : FinDist Ω) (f : Ω → Ω') : FinDist Ω' where
  prob y := ∑ ω ∈ Finset.univ.filter (fun ω => f ω = y), μ.prob ω
  nonneg y := Finset.sum_nonneg fun ω _ => μ.nonneg ω
  sum_eq_one := by
    calc
      ∑ y : Ω', ∑ ω ∈ Finset.univ.filter (fun ω => f ω = y), μ.prob ω =
          ∑ ω : Ω, μ.prob ω := by
        simpa using (Finset.sum_fiberwise (Finset.univ : Finset Ω) f μ.prob)
      _ = 1 := μ.sum_eq_one

lemma map_expect {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    (μ : FinDist Ω) (f : Ω → Ω') (X : Ω' → ℝ) :
    (μ.map f).expect X = μ.expect (fun ω => X (f ω)) := by
  unfold FinDist.expect map
  simp_rw [Finset.sum_mul]
  calc
    ∑ y : Ω', ∑ ω ∈ Finset.univ.filter (fun ω => f ω = y), μ.prob ω * X y =
        ∑ y : Ω', ∑ ω ∈ Finset.univ.filter (fun ω => f ω = y), μ.prob ω * X (f ω) := by
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun ω hω => ?_
      rw [(Finset.mem_filter.1 hω).2]
    _ = ∑ ω : Ω, μ.prob ω * X (f ω) := by
      simpa using (Finset.sum_fiberwise (Finset.univ : Finset Ω) f (fun ω => μ.prob ω * X (f ω)))

lemma map_probOf {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω'] [DecidableEq Ω']
    (μ : FinDist Ω) (f : Ω → Ω') (A : Set Ω') :
    (μ.map f).probOf A = μ.probOf (f ⁻¹' A) := by
  rw [← FinDist.expect_ind, ← FinDist.expect_ind, map_expect]
  have hind : (fun ω => FinDist.ind A (f ω)) = FinDist.ind (f ⁻¹' A) := by
    ext ω
    classical
    by_cases h : f ω ∈ A <;> simp [FinDist.ind, h]
  rw [hind]

/-- Pushforward of `μ : FinDist Ω` along an equivalence `e : Ω ≃ Ω'` (requiring no `DecidableEq`). -/
def mapEquiv {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (μ : FinDist Ω) : FinDist Ω' where
  prob y := μ.prob (e.symm y)
  nonneg y := μ.nonneg (e.symm y)
  sum_eq_one := by
    rw [Fintype.sum_equiv e.symm (fun y => μ.prob (e.symm y)) μ.prob (fun _ => rfl)]
    exact μ.sum_eq_one

@[simp]
lemma mapEquiv_prob {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (μ : FinDist Ω) (y : Ω') :
    (mapEquiv e μ).prob y = μ.prob (e.symm y) := rfl

lemma mapEquiv_expect {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (μ : FinDist Ω) (X : Ω' → ℝ) :
    (mapEquiv e μ).expect X = μ.expect (fun ω => X (e ω)) := by
  unfold FinDist.expect mapEquiv
  exact Fintype.sum_equiv e.symm (fun y => μ.prob (e.symm y) * X y)
    (fun ω => μ.prob ω * X (e ω)) (fun y => by simp)

lemma mapEquiv_probOf {Ω Ω' : Type*} [Fintype Ω] [Fintype Ω']
    (e : Ω ≃ Ω') (μ : FinDist Ω) (A : Set Ω') :
    (mapEquiv e μ).probOf A = μ.probOf (e ⁻¹' A) := by
  rw [← FinDist.expect_ind, ← FinDist.expect_ind, mapEquiv_expect]
  have hind : (fun ω => FinDist.ind A (e ω)) = FinDist.ind (e ⁻¹' A) := by
    ext ω
    classical
    by_cases h : e ω ∈ A <;> simp [FinDist.ind, h]
  rw [hind]

/-- Independent binary product distribution `μ₁ × μ₂` on `α × β`. -/
def prod {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ : FinDist α) (μ₂ : FinDist β) : FinDist (α × β) where
  prob p := μ₁.prob p.1 * μ₂.prob p.2
  nonneg p := mul_nonneg (μ₁.nonneg p.1) (μ₂.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ a : α, ∑ b : β, μ₁.prob a * μ₂.prob b =
          ∑ a : α, μ₁.prob a * ∑ b : β, μ₂.prob b := by
        refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ a : α, μ₁.prob a) * ∑ b : β, μ₂.prob b := (Finset.sum_mul _ _ _).symm
      _ = 1 := by rw [μ₁.sum_eq_one, μ₂.sum_eq_one, mul_one]

@[simp]
lemma prod_prob {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ : FinDist α) (μ₂ : FinDist β) (p : α × β) :
    (μ₁.prod μ₂).prob p = μ₁.prob p.1 * μ₂.prob p.2 := rfl

lemma prod_expect_fubini {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ : FinDist α) (μ₂ : FinDist β) (X : α × β → ℝ) :
    (μ₁.prod μ₂).expect X = ∑ a : α, μ₁.prob a * μ₂.expect (fun b => X (a, b)) := by
  unfold FinDist.expect
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  dsimp [prod]
  ring

lemma prod_probOf_fubini {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ : FinDist α) (μ₂ : FinDist β) (E : Set (α × β)) :
    (μ₁.prod μ₂).probOf E = ∑ a : α, μ₁.prob a * μ₂.probOf {b | (a, b) ∈ E} := by
  rw [← FinDist.expect_ind, prod_expect_fubini]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  rw [← FinDist.expect_ind]
  refine Finset.sum_congr rfl fun b _ => ?_
  classical
  by_cases h : (a, b) ∈ E <;> simp [FinDist.ind, h]

lemma prod_probOf_prod {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ : FinDist α) (μ₂ : FinDist β) (A : Set α) (B : Set β) :
    (μ₁.prod μ₂).probOf (A ×ˢ B) = μ₁.probOf A * μ₂.probOf B := by
  rw [prod_probOf_fubini]
  classical
  calc
    ∑ a : α, μ₁.prob a * μ₂.probOf {b | (a, b) ∈ A ×ˢ B} =
        ∑ a : α, μ₁.prob a * (if a ∈ A then μ₂.probOf B else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ A
      · simp [ha]
      · simp [ha]
    _ = (∑ a : α, if a ∈ A then μ₁.prob a else 0) * μ₂.probOf B := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases ha : a ∈ A <;> simp [ha]
    _ = μ₁.probOf A * μ₂.probOf B := rfl

lemma prod_probOf_fst {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ : FinDist α) (μ₂ : FinDist β) (A : Set α) :
    (μ₁.prod μ₂).probOf {p | p.1 ∈ A} = μ₁.probOf A := by
  have hEq : {p : α × β | p.1 ∈ A} = A ×ˢ Set.univ := by ext p; simp
  rw [hEq, prod_probOf_prod, μ₂.probOf_univ, mul_one]

lemma prod_probOf_snd {α β : Type*} [Fintype α] [Fintype β]
    (μ₁ : FinDist α) (μ₂ : FinDist β) (B : Set β) :
    (μ₁.prod μ₂).probOf {p | p.2 ∈ B} = μ₂.probOf B := by
  have hEq : {p : α × β | p.2 ∈ B} = Set.univ ×ˢ B := by ext p; simp
  rw [hEq, prod_probOf_prod, μ₁.probOf_univ, one_mul]

end Constructors

end FinDist

/-! ### Finite Independent Product Distributions (`prodDist`) -/

section Product

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {α : ι → Type*} [∀ i, Fintype (α i)]

/-- Finite independent product distribution on `∀ i : ι, α i`. -/
noncomputable def prodDist (d : ∀ i, FinDist (α i)) : FinDist (∀ i, α i) where
  prob z := ∏ i : ι, (d i).prob (z i)
  nonneg z := Finset.prod_nonneg fun i _ => (d i).nonneg (z i)
  sum_eq_one := by
    rw [← Fintype.prod_sum (fun i a => (d i).prob a)]
    refine Finset.prod_eq_one fun i _ => (d i).sum_eq_one

/-- Independent heterogeneous Bernoulli product on `ι → Bool`. -/
noncomputable def bernoulliProd (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) :
    FinDist (ι → Bool) :=
  prodDist (fun i => FinDist.bernoulli (p i) (hp0 i) (hp1 i))

/-- I.i.d. Bernoulli(`p`) product on `ι → Bool`. -/
noncomputable def constBernoulliProd (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FinDist (ι → Bool) :=
  prodDist (fun _ => FinDist.bernoulli p hp0 hp1)

@[simp]
lemma prodDist_prob (d : ∀ i, FinDist (α i)) (z : ∀ i, α i) :
    (prodDist d).prob z = ∏ i : ι, (d i).prob (z i) := rfl

section Splitting

variable (S : Finset ι)

/-- Combine a partial assignment on `S` and a partial assignment on `Sᶜ` into a full assignment. -/
def combine (x : (i : {i // i ∈ S}) → α i) (y : (i : {i // i ∉ S}) → α i) : ∀ i, α i :=
  fun i => if h : i ∈ S then x ⟨i, h⟩ else y ⟨i, h⟩

/-- Equivalence between `∀ i, α i` and the split coordinates on `S` and `Sᶜ`. -/
def splitEquiv :
    (∀ i, α i) ≃ ((i : {i // i ∈ S}) → α i) × ((i : {i // i ∉ S}) → α i) where
  toFun z := (fun i => z i.1, fun i => z i.1)
  invFun p := combine S p.1 p.2
  left_inv z := by
    ext i
    dsimp [combine]
    split_ifs <;> rfl
  right_inv p := by
    ext i
    · simp [combine, i.2]
    · simp [combine, i.2]

lemma prodDist_prob_combine (d : ∀ i, FinDist (α i))
    (x : (i : {i // i ∈ S}) → α i) (y : (i : {i // i ∉ S}) → α i) :
    (prodDist d).prob (combine S x y) =
      (prodDist (fun i : {i // i ∈ S} => d i.1)).prob x *
      (prodDist (fun i : {i // i ∉ S} => d i.1)).prob y := by
  rw [prodDist_prob, prodDist_prob, prodDist_prob]
  rw [← Finset.prod_mul_prod_compl S (fun i => (d i).prob (combine S x y i))]
  congr 1
  · rw [← Finset.prod_coe_sort S (fun i => (d i).prob (combine S x y i))]
    refine Fintype.prod_congr _ _ fun i => ?_
    simp [combine, i.2]
  · rw [← Finset.prod_coe_sort Sᶜ (fun i => (d i).prob (combine S x y i))]
    let e : {i // i ∈ Sᶜ} ≃ {i // i ∉ S} := Equiv.subtypeEquivRight fun i => by simp
    refine Fintype.prod_equiv e _ _ fun i => ?_
    have hi : i.1 ∉ S := Finset.mem_compl.1 i.2
    dsimp [e, combine]
    rw [dite_eq_right (fun h => absurd h hi)]
    rfl

/-- Fubini / conditioning identity for expectations over a coordinate subset `S`. -/
theorem prodDist_expect_fubini (d : ∀ i, FinDist (α i)) (X : (∀ i, α i) → ℝ) :
    (prodDist d).expect X =
      ∑ x : (i : {i // i ∈ S}) → α i,
        (prodDist (fun i : {i // i ∈ S} => d i.1)).prob x *
        (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => X (combine S x y)) := by
  unfold FinDist.expect
  rw [Fintype.sum_equiv (splitEquiv S)
    (fun z => (prodDist d).prob z * X z)
    (fun p => (prodDist d).prob (combine S p.1 p.2) * X (combine S p.1 p.2))
    (fun z => by
      change (prodDist d).prob z * X z =
        (prodDist d).prob (combine S (fun i => z i.1) (fun i => z i.1)) *
          X (combine S (fun i => z i.1) (fun i => z i.1))
      have hz : combine S (fun i => z i.1) (fun i => z i.1) = z := (splitEquiv S).left_inv z
      rw [hz])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [prodDist_prob_combine]
  ring

/-- Fubini / conditioning identity for event probabilities over a coordinate subset `S`. -/
theorem prodDist_probOf_fubini (d : ∀ i, FinDist (α i)) (E : Set (∀ i, α i)) :
    (prodDist d).probOf E =
      ∑ x : (i : {i // i ∈ S}) → α i,
        (prodDist (fun i : {i // i ∈ S} => d i.1)).prob x *
        (prodDist (fun i : {i // i ∉ S} => d i.1)).probOf {y | combine S x y ∈ E} := by
  rw [← FinDist.expect_ind, prodDist_expect_fubini (S := S)]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [← FinDist.expect_ind]
  refine Finset.sum_congr rfl fun y _ => ?_
  classical
  by_cases h : combine S x y ∈ E <;> simp [FinDist.ind, h]

/-- Single-coordinate insertion into a partial assignment on `{i // i ≠ i₀}`. -/
def insertCoord (i₀ : ι) (a : α i₀) (y : (i : {i // i ≠ i₀}) → α i) : ∀ i, α i :=
  fun i => if h : i = i₀ then h ▸ a else y ⟨i, h⟩

/-- Equivalence between `∀ i, α i` and `α i₀ × ((i : {i // i ≠ i₀}) → α i)`. -/
def splitOneEquiv (i₀ : ι) :
    (∀ i, α i) ≃ α i₀ × ((i : {i // i ≠ i₀}) → α i) where
  toFun z := (z i₀, fun i => z i.1)
  invFun p := insertCoord i₀ p.1 p.2
  left_inv z := by
    ext i
    dsimp [insertCoord]
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv p := by
    ext
    · simp [insertCoord]
    · rename_i i
      simp [insertCoord, i.2]

lemma prodDist_prob_insertCoord (d : ∀ i, FinDist (α i))
    (i₀ : ι) (a : α i₀) (y : (i : {i // i ≠ i₀}) → α i) :
    (prodDist d).prob (insertCoord i₀ a y) =
      (d i₀).prob a * (prodDist (fun i : {i // i ≠ i₀} => d i.1)).prob y := by
  dsimp [prodDist]
  rw [← Finset.mul_prod_erase (Finset.univ : Finset ι) _ (Finset.mem_univ i₀)]
  have hhead : (d i₀).prob (insertCoord i₀ a y i₀) = (d i₀).prob a := by
    simp [insertCoord]
  have htail :
      (∏ i ∈ Finset.univ.erase i₀, (d i).prob (insertCoord i₀ a y i)) =
        ∏ i : {i // i ≠ i₀}, (d i.1).prob (y i) := by
    rw [← Finset.prod_coe_sort (Finset.univ.erase i₀)
      (fun i => (d i).prob (insertCoord i₀ a y i))]
    let e : {i // i ∈ Finset.univ.erase i₀} ≃ {i // i ≠ i₀} :=
      Equiv.subtypeEquivRight fun i => by simp
    refine Fintype.prod_equiv e _ _ fun i => ?_
    have hi : i.1 ≠ i₀ := (Finset.mem_erase.1 i.2).1
    dsimp [e, insertCoord]
    rw [dite_eq_right (fun h => absurd h hi)]
    rfl
  rw [hhead, htail]

/-- Single-coordinate Fubini identity for `prodDist`. -/
theorem prodDist_expect_split_one (d : ∀ i, FinDist (α i)) (i₀ : ι) (X : (∀ i, α i) → ℝ) :
    (prodDist d).expect X =
      ∑ a : α i₀, (d i₀).prob a *
        (prodDist (fun i : {i // i ≠ i₀} => d i.1)).expect (fun y => X (insertCoord i₀ a y)) := by
  unfold FinDist.expect
  rw [Fintype.sum_equiv (splitOneEquiv i₀)
    (fun z => (prodDist d).prob z * X z)
    (fun p => (prodDist d).prob (insertCoord i₀ p.1 p.2) * X (insertCoord i₀ p.1 p.2))
    (fun z => by
      change (prodDist d).prob z * X z =
        (prodDist d).prob (insertCoord i₀ (z i₀) (fun i => z i.1)) *
          X (insertCoord i₀ (z i₀) (fun i => z i.1))
      have hz : insertCoord i₀ (z i₀) (fun i => z i.1) = z := (splitOneEquiv i₀).left_inv z
      rw [hz])]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [prodDist_prob_insertCoord]
  ring

end Splitting

section SupportPredicates

variable {ι : Type*} {α : ι → Type*}

/-- `f` depends only on coordinates in `S`. -/
def DependsOn {β : Type*} (f : (∀ i, α i) → β) (S : Finset ι) : Prop :=
  ∀ z₁ z₂, (∀ i ∈ S, z₁ i = z₂ i) → f z₁ = f z₂

/-- Event `A` depends only on coordinates in `S`. -/
def EventDependsOn (A : Set (∀ i, α i)) (S : Finset ι) : Prop :=
  ∀ z₁ z₂, (∀ i ∈ S, z₁ i = z₂ i) → (z₁ ∈ A ↔ z₂ ∈ A)

lemma dependsOn_mono {β : Type*} {f : (∀ i, α i) → β} {S T : Finset ι}
    (hf : DependsOn f S) (hST : S ⊆ T) : DependsOn f T :=
  fun z₁ z₂ hz => hf z₁ z₂ fun i hi => hz i (hST hi)

lemma dependsOn_const {β : Type*} (c : β) (S : Finset ι) :
    DependsOn (fun _ : ∀ i, α i => c) S :=
  fun _ _ _ => rfl

lemma dependsOn_coord (i : ι) : DependsOn (fun z : ∀ j, α j => z i) {i} :=
  fun _ _ h => h i (Finset.mem_singleton_self i)

lemma dependsOn_comp {β γ : Type*} {f : (∀ i, α i) → β} {S : Finset ι}
    (g : β → γ) (hf : DependsOn f S) : DependsOn (fun z => g (f z)) S :=
  fun z₁ z₂ h => congrArg g (hf z₁ z₂ h)

lemma dependsOn_add {f g : (∀ i, α i) → ℝ} {S : Finset ι}
    (hf : DependsOn f S) (hg : DependsOn g S) : DependsOn (fun z => f z + g z) S :=
  fun z₁ z₂ h => by dsimp only; rw [hf z₁ z₂ h, hg z₁ z₂ h]

lemma dependsOn_mul {f g : (∀ i, α i) → ℝ} {S : Finset ι}
    (hf : DependsOn f S) (hg : DependsOn g S) : DependsOn (fun z => f z * g z) S :=
  fun z₁ z₂ h => by dsimp only; rw [hf z₁ z₂ h, hg z₁ z₂ h]

lemma dependsOn_sum {κ : Type*} [DecidableEq ι] (r : Finset κ) (f : κ → (∀ i, α i) → ℝ)
    (supp : κ → Finset ι) (hf : ∀ k ∈ r, DependsOn (f k) (supp k)) :
    DependsOn (fun z => ∑ k ∈ r, f k z) (r.biUnion supp) := by
  intro z₁ z₂ hz
  refine Finset.sum_congr rfl fun k hk => ?_
  exact hf k hk z₁ z₂ fun i hi => hz i (Finset.mem_biUnion.2 ⟨k, hk, hi⟩)

lemma dependsOn_prod {κ : Type*} [DecidableEq ι] (r : Finset κ) (f : κ → (∀ i, α i) → ℝ)
    (supp : κ → Finset ι) (hf : ∀ k ∈ r, DependsOn (f k) (supp k)) :
    DependsOn (fun z => ∏ k ∈ r, f k z) (r.biUnion supp) := by
  intro z₁ z₂ hz
  refine Finset.prod_congr rfl fun k hk => ?_
  exact hf k hk z₁ z₂ fun i hi => hz i (Finset.mem_biUnion.2 ⟨k, hk, hi⟩)

lemma eventDependsOn_iff_ind (A : Set (∀ i, α i)) (S : Finset ι) :
    EventDependsOn A S ↔ DependsOn (FinDist.ind A) S := by
  classical
  constructor
  · intro hA z₁ z₂ hz
    by_cases h1 : z₁ ∈ A
    · have h2 : z₂ ∈ A := (hA z₁ z₂ hz).1 h1
      simp [FinDist.ind, h1, h2]
    · have h2 : z₂ ∉ A := fun h2 => h1 ((hA z₁ z₂ hz).2 h2)
      simp [FinDist.ind, h1, h2]
  · intro hind z₁ z₂ hz
    have hEq := hind z₁ z₂ hz
    by_cases h1 : z₁ ∈ A <;> by_cases h2 : z₂ ∈ A <;> simp [FinDist.ind, h1, h2] at hEq ⊢

lemma eventDependsOn_mono {A : Set (∀ i, α i)} {S T : Finset ι}
    (hA : EventDependsOn A S) (hST : S ⊆ T) : EventDependsOn A T :=
  fun z₁ z₂ hz => hA z₁ z₂ fun i hi => hz i (hST hi)

lemma eventDependsOn_compl {A : Set (∀ i, α i)} {S : Finset ι}
    (hA : EventDependsOn A S) : EventDependsOn Aᶜ S :=
  fun z₁ z₂ hz => not_congr (hA z₁ z₂ hz)

lemma eventDependsOn_inter {A B : Set (∀ i, α i)} {S T : Finset ι} [DecidableEq ι]
    (hA : EventDependsOn A S) (hB : EventDependsOn B T) :
    EventDependsOn (A ∩ B) (S ∪ T) := by
  intro z₁ z₂ hz
  have h1 := hA z₁ z₂ fun i hi => hz i (Finset.mem_union_left T hi)
  have h2 := hB z₁ z₂ fun i hi => hz i (Finset.mem_union_right S hi)
  exact and_congr h1 h2

lemma eventDependsOn_biInter {κ : Type*} [DecidableEq ι] (r : Finset κ) (A : κ → Set (∀ i, α i))
    (supp : κ → Finset ι) (hA : ∀ k ∈ r, EventDependsOn (A k) (supp k)) :
    EventDependsOn (⋂ k ∈ r, A k) (r.biUnion supp) := by
  intro z₁ z₂ hz
  simp only [Set.mem_iInter]
  refine forall₂_congr fun k hk => ?_
  exact hA k hk z₁ z₂ fun i hi => hz i (Finset.mem_biUnion.2 ⟨k, hk, hi⟩)

end SupportPredicates

section SupportAndIndependence

/-- Expectation of a function depending only on `S` factors out of the `Sᶜ` marginal. -/
lemma prodDist_expect_eq_marginal (d : ∀ i, FinDist (α i)) {S : Finset ι}
    {f : (∀ i, α i) → ℝ} (hf : DependsOn f S) (y₀ : (i : {i // i ∉ S}) → α i) :
    (prodDist d).expect f =
      (prodDist (fun i : {i // i ∈ S} => d i.1)).expect (fun x => f (combine S x y₀)) := by
  rw [prodDist_expect_fubini (S := S)]
  unfold FinDist.expect
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  have hconst : ∀ y : (i : {i // i ∉ S}) → α i, f (combine S x y) = f (combine S x y₀) := by
    intro y
    refine hf _ _ fun i hi => ?_
    simp [combine, hi]
  calc
    (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => f (combine S x y)) =
        (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun _ => f (combine S x y₀)) := by
      unfold FinDist.expect
      refine Finset.sum_congr rfl fun y _ => by dsimp only; rw [hconst y]
    _ = f (combine S x y₀) := FinDist.expect_const _ _

/-- Expectation of a product of two functions with disjoint supports factors! -/
theorem prodDist_expect_mul_of_disjoint (d : ∀ i, FinDist (α i))
    {f g : (∀ i, α i) → ℝ} {S T : Finset ι}
    (hf : DependsOn f S) (hg : DependsOn g T) (hdisj : Disjoint S T) :
    (prodDist d).expect (fun z => f z * g z) = (prodDist d).expect f * (prodDist d).expect g := by
  let z₀ : ∀ i, α i := fun i => Classical.choice (FinDist.nonempty (d i))
  let x₀ : (i : {i // i ∈ S}) → α i := fun i => z₀ i.1
  let y₀ : (i : {i // i ∉ S}) → α i := fun i => z₀ i.1
  have hf_const : ∀ x y, f (combine S x y) = f (combine S x y₀) := fun x y =>
    hf _ _ fun i hi => by simp [combine, hi]
  have hg_const : ∀ x y, g (combine S x y) = g (combine S x₀ y) := fun x y =>
    hg _ _ fun i hi => by
      have hni : i ∉ S := Finset.disjoint_right.1 hdisj hi
      simp [combine, hni]
  rw [prodDist_expect_fubini (S := S)]
  have hfg :
      ∀ x : (i : {i // i ∈ S}) → α i,
        (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => f (combine S x y) * g (combine S x y)) =
          f (combine S x y₀) *
            (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => g (combine S x₀ y)) := by
    intro x
    calc
      (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => f (combine S x y) * g (combine S x y)) =
          (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => f (combine S x y₀) * g (combine S x₀ y)) := by
        unfold FinDist.expect
        refine Finset.sum_congr rfl fun y _ => by dsimp only; rw [hf_const x y, hg_const x y]
      _ = f (combine S x y₀) *
            (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => g (combine S x₀ y)) :=
        FinDist.expect_const_mul _ _ _
  calc
    ∑ x : (i : {i // i ∈ S}) → α i,
        (prodDist (fun i : {i // i ∈ S} => d i.1)).prob x *
        (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => f (combine S x y) * g (combine S x y)) =
        ∑ x : (i : {i // i ∈ S}) → α i,
          (prodDist (fun i : {i // i ∈ S} => d i.1)).prob x *
            (f (combine S x y₀) *
              (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => g (combine S x₀ y))) := by
      refine Finset.sum_congr rfl fun x _ => by rw [hfg x]
    _ = (∑ x : (i : {i // i ∈ S}) → α i,
            (prodDist (fun i : {i // i ∈ S} => d i.1)).prob x * f (combine S x y₀)) *
          (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => g (combine S x₀ y)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring
    _ = (prodDist d).expect f * (prodDist d).expect g := by
      have hf_eq :
          (prodDist d).expect f =
            ∑ x : (i : {i // i ∈ S}) → α i,
              (prodDist (fun i : {i // i ∈ S} => d i.1)).prob x * f (combine S x y₀) :=
        prodDist_expect_eq_marginal d hf y₀
      have hg_eq :
          (prodDist d).expect g =
            (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => g (combine S x₀ y)) := by
        rw [prodDist_expect_fubini (S := S)]
        calc
          ∑ x : (i : {i // i ∈ S}) → α i,
              (prodDist (fun i : {i // i ∈ S} => d i.1)).prob x *
              (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => g (combine S x y)) =
              ∑ x : (i : {i // i ∈ S}) → α i,
                (prodDist (fun i : {i // i ∈ S} => d i.1)).prob x *
                (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => g (combine S x₀ y)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            congr 1
            unfold FinDist.expect
            refine Finset.sum_congr rfl fun y _ => by dsimp only; rw [hg_const x y]
          _ = (∑ x : (i : {i // i ∈ S}) → α i,
                  (prodDist (fun i : {i // i ∈ S} => d i.1)).prob x) *
                (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => g (combine S x₀ y)) := by
            rw [Finset.sum_mul]
          _ = (prodDist (fun i : {i // i ∉ S} => d i.1)).expect (fun y => g (combine S x₀ y)) := by
            rw [(prodDist (fun i : {i // i ∈ S} => d i.1)).sum_eq_one, one_mul]
      rw [hf_eq, hg_eq]

/-- Support-disjoint events are independent: `Pr(A ∩ B) = Pr(A) * Pr(B)`. -/
theorem prodDist_probOf_inter_eq_mul_of_disjoint (d : ∀ i, FinDist (α i))
    {A B : Set (∀ i, α i)} {S T : Finset ι}
    (hA : EventDependsOn A S) (hB : EventDependsOn B T) (hdisj : Disjoint S T) :
    (prodDist d).probOf (A ∩ B) = (prodDist d).probOf A * (prodDist d).probOf B := by
  rw [← FinDist.expect_ind, ← FinDist.expect_ind, ← FinDist.expect_ind]
  have hind : FinDist.ind (A ∩ B) = fun z => FinDist.ind A z * FinDist.ind B z := by
    ext z; exact FinDist.ind_inter A B z
  rw [hind]
  exact prodDist_expect_mul_of_disjoint d
    ((eventDependsOn_iff_ind A S).1 hA) ((eventDependsOn_iff_ind B T).1 hB) hdisj

/-- Expectation of a finite product of functions with pairwise disjoint supports factors. -/
theorem prodDist_expect_prod_of_pairwiseDisjoint {κ : Type*} [DecidableEq κ]
    (d : ∀ i, FinDist (α i)) (r : Finset κ) (f : κ → (∀ i, α i) → ℝ)
    (supp : κ → Finset ι)
    (hf : ∀ k ∈ r, DependsOn (f k) (supp k))
    (hdisj : (r : Set κ).PairwiseDisjoint supp) :
    (prodDist d).expect (fun z => ∏ k ∈ r, f k z) = ∏ k ∈ r, (prodDist d).expect (f k) := by
  induction r using Finset.induction with
  | empty => simp
  | @insert k r hk ih =>
    have hf' : ∀ j ∈ r, DependsOn (f j) (supp j) := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hdisj' : (r : Set κ).PairwiseDisjoint supp :=
      hdisj.subset (Finset.coe_subset.2 (Finset.subset_insert k r))
    have hprod_dep : DependsOn (fun z => ∏ j ∈ r, f j z) (r.biUnion supp) :=
      dependsOn_prod r f supp hf'
    have hdisj_k : Disjoint (supp k) (r.biUnion supp) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hdisj (Finset.mem_coe.2 (Finset.mem_insert_self k r))
        (Finset.mem_coe.2 (Finset.mem_insert_of_mem hj)) (fun hEq => hk (hEq ▸ hj))
    simp_rw [Finset.prod_insert hk]
    rw [prodDist_expect_mul_of_disjoint d (hf k (Finset.mem_insert_self k r)) hprod_dep hdisj_k,
      ih hf' hdisj']

/-- Probability of an intersection of events with pairwise disjoint supports factors. -/
theorem prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint {κ : Type*} [DecidableEq κ]
    (d : ∀ i, FinDist (α i)) (r : Finset κ) (A : κ → Set (∀ i, α i))
    (supp : κ → Finset ι)
    (hA : ∀ k ∈ r, EventDependsOn (A k) (supp k))
    (hdisj : (r : Set κ).PairwiseDisjoint supp) :
    (prodDist d).probOf (⋂ k ∈ r, A k) = ∏ k ∈ r, (prodDist d).probOf (A k) := by
  rw [← FinDist.expect_ind]
  have hind : FinDist.ind (⋂ k ∈ r, A k) =
      fun z => ∏ k ∈ r, FinDist.ind (A k) z := by
    ext z; exact FinDist.ind_biInter r A z
  rw [hind, prodDist_expect_prod_of_pairwiseDisjoint d r _ supp
    (fun k hk => (eventDependsOn_iff_ind (A k) (supp k)).1 (hA k hk)) hdisj]
  refine Finset.prod_congr rfl fun k _ => FinDist.expect_ind _ _

/-- Single-coordinate expectation on `prodDist`: `E[g (z i)] = (d i).expect g`. -/
lemma prodDist_expect_coord (d : ∀ i, FinDist (α i)) (i : ι) (g : α i → ℝ) :
    (prodDist d).expect (fun z => g (z i)) = (d i).expect g := by
  rw [prodDist_expect_split_one d i]
  unfold FinDist.expect
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  have hconst : ∀ y : (j : {j // j ≠ i}) → α j, g (insertCoord i a y i) = g a := by
    intro y; simp [insertCoord]
  calc
    ∑ y : (j : {j // j ≠ i}) → α j,
        (prodDist (fun j : {j // j ≠ i} => d j.1)).prob y * g (insertCoord i a y i) =
        ∑ y : (j : {j // j ≠ i}) → α j,
          (prodDist (fun j : {j // j ≠ i} => d j.1)).prob y * g a := by
      refine Finset.sum_congr rfl fun y _ => by rw [hconst y]
    _ = (∑ y : (j : {j // j ≠ i}) → α j,
          (prodDist (fun j : {j // j ≠ i} => d j.1)).prob y) * g a := by
      rw [Finset.sum_mul]
    _ = g a := by
      rw [(prodDist (fun j : {j // j ≠ i} => d j.1)).sum_eq_one, one_mul]

/-- Single-coordinate event probability on `prodDist`. -/
lemma prodDist_probOf_coord (d : ∀ i, FinDist (α i)) (i : ι) (E : Set (α i)) :
    (prodDist d).probOf {z | z i ∈ E} = (d i).probOf E := by
  rw [← FinDist.expect_ind, ← FinDist.expect_ind]
  have hind : FinDist.ind {z : ∀ j, α j | z i ∈ E} =
      fun z => FinDist.ind E (z i) := by
    ext z
    classical
    by_cases h : z i ∈ E <;> simp [FinDist.ind, h]
  rw [hind, prodDist_expect_coord]

end SupportAndIndependence

end Product

/-! ### Abstract Mutual Independence for Concentration Inequalities -/

section MutualIndep

/-- A finite collection of real-valued random variables `X i` (`i ∈ s`) is mutually independent
under `μ` when every product of coordinate transformations factors in expectation. -/
def MutuallyIndepVars {Ω κ : Type*} [Fintype Ω] (μ : FinDist Ω)
    (s : Finset κ) (X : κ → Ω → ℝ) : Prop :=
  ∀ g : κ → ℝ → ℝ, μ.expect (fun ω => ∏ i ∈ s, g i (X i ω)) = ∏ i ∈ s, μ.expect (fun ω => g i (X i ω))

lemma MutuallyIndepVars.subset {Ω κ : Type*} [Fintype Ω] [DecidableEq κ]
    {μ : FinDist Ω} {s t : Finset κ} {X : κ → Ω → ℝ}
    (h : MutuallyIndepVars μ s X) (hts : t ⊆ s) : MutuallyIndepVars μ t X := by
  intro g
  let g' : κ → ℝ → ℝ := fun i => if i ∈ t then g i else fun _ => 1
  have h1 := h g'
  have hLHS :
      (fun ω => ∏ i ∈ s, g' i (X i ω)) = fun ω => ∏ i ∈ t, g i (X i ω) := by
    ext ω
    rw [← Finset.prod_subset hts (fun i _ hi => by simp [g', hi])]
    refine Finset.prod_congr rfl fun i hi => by simp [g', hi]
  have hRHS :
      (∏ i ∈ s, μ.expect (fun ω => g' i (X i ω))) =
        ∏ i ∈ t, μ.expect (fun ω => g i (X i ω)) := by
    rw [← Finset.prod_subset hts (fun i _ hi => by simp [g', hi])]
    refine Finset.prod_congr rfl fun i hi => by simp [g', hi]
  rw [hLHS, hRHS] at h1
  exact h1

lemma MutuallyIndepVars.of_disjoint_supports
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (d : ∀ i, FinDist (α i)) (s : Finset κ)
    (X : κ → (∀ i, α i) → ℝ) (supp : κ → Finset ι)
    (hX : ∀ k ∈ s, DependsOn (X k) (supp k))
    (hdisj : (s : Set κ).PairwiseDisjoint supp) :
    MutuallyIndepVars (prodDist d) s X := by
  intro g
  exact prodDist_expect_prod_of_pairwiseDisjoint d s (fun k z => g k (X k z)) supp
    (fun k hk => dependsOn_comp (g k) (hX k hk)) hdisj

lemma MutuallyIndepVars.of_coords
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)]
    (d : ∀ i, FinDist (α i)) (s : Finset ι) (f : ∀ i, α i → ℝ) :
    MutuallyIndepVars (prodDist d) s (fun i z => f i (z i)) := by
  refine MutuallyIndepVars.of_disjoint_supports d s (fun i z => f i (z i)) (fun i => {i})
    (fun i _ => dependsOn_comp (f i) (dependsOn_coord i)) ?_
  intro i _ j _ hij
  exact Finset.disjoint_singleton.2 hij

end MutualIndep

end AECC.ProbTools
