import AECC.SpecGate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Shared Definitions for the Asymptotic Acyclic Edge Coloring Formalization

This module provides the shared definitions and deterministic invariants used
across `IncidencePruning`, `TreeNibble`, `TrajMoments`, and `MainTheorem`:
1. `Params` (Section 2) and `BudgetParams` (Sections 5–6), with positivity and
   parameter-coupling lemmas.
2. Graph neighborhood balls (`InVertexBall`, `EdgeInBall`, `EdgeNearEdge`) and
   triangle/cardinality inequalities.
3. Assignments `Assign`, resources `Res`, alternating short cycle factors
   `AltCycleFactor`, bipartite incidence graph `incGraph`, and two-stage pruning
   (`stage1Prune`, `stage2Prune`, `prunedSet`) with deterministic girth and degree
   cap invariants.
4. Finite tape structures (`LocalSample`, `EdgeTape`, `TapeSpace`), forward
   probability recursions (`wProb`, `zProb`, `passProb`, `bProb`, `aProb`),
   synchronous nibble selection dynamics (`willing`, `selectedAt`, `selectedBy`,
   `partialColoring`), good event `GoodEvent`, intermediate cycles `ZCount`, and
   square counts `W0Count`, `WStarCount`, `W1Count`.
-/

namespace AECC

open scoped BigOperators
open AECC.SpecGate

/-! ### 1. Host Construction Parameters (`Params`) and Theorem 1 Budget (`BudgetParams`) -/

/-- Parameters for Theorem 2 (Section 2 of the paper). -/
structure Params where
  α : ℝ
  g : ℕ
  γ : ℝ
  η : ℝ
  hα_gt : 1 < α
  hα_le : α ≤ 2
  hg_ge : 6 ≤ g
  hg_even : Even g
  hγ_pos : 0 < γ
  hη_pos : 0 < η

namespace Params

noncomputable section

def ρ (p : Params) : ℝ := (1 + p.α⁻¹) / 2

def J (p : Params) : Finset ℕ := (Finset.Icc 4 (p.g - 2)).filter Even

def ξ (p : Params) : ℝ := min (1 / 16 : ℝ) (min (p.γ / 32) (p.η / 32))

def ζ (p : Params) : ℝ := p.ξ / 8

def τ (p : Params) : ℝ := 1 - p.ξ

def cStar (p : Params) : ℝ :=
  (p.ξ / 2) ^ 3 * Real.exp (-8 * ∑ j ∈ p.J, (2 : ℝ) ^ (j - 1))

def K (p : Params) : ℕ := Nat.ceil (p.cStar⁻¹)

def R (p : Params) : ℕ :=
  Nat.ceil (4 * ((1 + p.ζ) ^ 2 * (p.K : ℝ) ^ 2 / 2 + (1 + p.ζ) * (p.K : ℝ)) / p.ξ) + 4 * p.K + 1

def t (p : Params) : ℕ := 2 * p.R + 4

def T (p : Params) : ℕ := 10 * p.t + 10

def B (p : Params) : ℕ := 1 + p.g * p.T

def A (p : Params) : ℕ := 10 * (p.g + 2) * (p.T + 2)

def ν (p : Params) : ℝ := 1 / (8 * ((p.B : ℝ) + 1))

def θ (p : Params) : ℝ := min (p.ν / 4) (1 / (8 * ((p.A : ℝ) + 1)))

/-- Local graph radius within which pruning and `R`-round nibble coefficients
depend only on initial sampling bits. -/
def rLoc (p : Params) : ℕ := (p.T + 2 * p.R + 6) * p.g

def Q (p : Params) (D : ℕ) : ℕ := Nat.ceil (p.α * (D : ℝ))

def d (p : Params) (D : ℕ) : ℕ := Nat.floor ((D : ℝ) ^ p.ν)

def pEdge (p : Params) (D : ℕ) : ℝ := (p.d D : ℝ) / (p.Q D : ℝ)

def μ (p : Params) (D : ℕ) : ℝ := (p.K : ℝ) / ((p.R : ℝ) * (p.d D : ℝ))

def τAt (p : Params) (i : ℕ) : ℝ := (i : ℝ) * p.τ / (p.R : ℝ)

/-! #### Basic scalar sanity lemmas for `Params` -/

lemma α_pos (p : Params) : 0 < p.α := lt_trans zero_lt_one p.hα_gt

lemma ρ_pos (p : Params) : 0 < p.ρ := by
  unfold ρ
  have h : 0 < p.α⁻¹ := inv_pos.2 p.α_pos
  linarith

lemma inv_α_lt_ρ (p : Params) : p.α⁻¹ < p.ρ := by
  unfold ρ
  have h : p.α⁻¹ < 1 := inv_lt_one_of_one_lt₀ p.hα_gt
  linarith

lemma ρ_lt_one (p : Params) : p.ρ < 1 := by
  unfold ρ
  have h : p.α⁻¹ < 1 := inv_lt_one_of_one_lt₀ p.hα_gt
  linarith

lemma ξ_pos (p : Params) : 0 < p.ξ := by
  unfold ξ
  have h1 : 0 < p.γ / 32 := div_pos p.hγ_pos (by norm_num)
  have h2 : 0 < p.η / 32 := div_pos p.hη_pos (by norm_num)
  exact lt_min (by norm_num) (lt_min h1 h2)

lemma ξ_le_one_sixteenth (p : Params) : p.ξ ≤ 1 / 16 := min_le_left _ _

lemma ξ_lt_one_eighth (p : Params) : p.ξ < 1 / 8 :=
  lt_of_le_of_lt p.ξ_le_one_sixteenth (by norm_num)

lemma ξ_le_γ_div_32 (p : Params) : p.ξ ≤ p.γ / 32 :=
  le_trans (min_le_right _ _) (min_le_left _ _)

lemma ξ_le_η_div_32 (p : Params) : p.ξ ≤ p.η / 32 :=
  le_trans (min_le_right _ _) (min_le_right _ _)

lemma ξ_lt_γ_div_16 (p : Params) : p.ξ < p.γ / 16 :=
  lt_of_le_of_lt p.ξ_le_γ_div_32 (by linarith [p.hγ_pos])

lemma ξ_lt_η_div_16 (p : Params) : p.ξ < p.η / 16 :=
  lt_of_le_of_lt p.ξ_le_η_div_32 (by linarith [p.hη_pos])

lemma ζ_pos (p : Params) : 0 < p.ζ := div_pos p.ξ_pos (by norm_num)

lemma τ_pos (p : Params) : 0 < p.τ := by
  unfold τ
  linarith [p.ξ_lt_one_eighth]

lemma τ_lt_one (p : Params) : p.τ < 1 := by
  unfold τ
  linarith [p.ξ_pos]

lemma cStar_pos (p : Params) : 0 < p.cStar := by
  unfold cStar
  have h1 : 0 < (p.ξ / 2) ^ 3 := pow_pos (div_pos p.ξ_pos (by norm_num)) 3
  have h2 : 0 < Real.exp (-8 * ∑ j ∈ p.J, (2 : ℝ) ^ (j - 1)) := Real.exp_pos _
  exact mul_pos h1 h2

lemma cStar_le_one (p : Params) : p.cStar ≤ 1 := by
  unfold cStar
  have hsum : 0 ≤ ∑ j ∈ p.J, (2 : ℝ) ^ (j - 1) := Finset.sum_nonneg fun _ _ => by positivity
  have hexp : Real.exp (-8 * ∑ j ∈ p.J, (2 : ℝ) ^ (j - 1)) ≤ 1 :=
    Real.exp_le_one_iff.2 (by linarith)
  have hcube : (p.ξ / 2) ^ 3 ≤ 1 := by
    have h0 : 0 ≤ p.ξ / 2 := by linarith [p.ξ_pos]
    have h1 : p.ξ / 2 ≤ 1 := by linarith [p.ξ_le_one_sixteenth]
    exact pow_le_one₀ h0 h1
  nlinarith [Real.exp_pos (-8 * ∑ j ∈ p.J, (2 : ℝ) ^ (j - 1))]

lemma K_pos (p : Params) : 0 < p.K := by
  unfold K
  exact Nat.ceil_pos.2 (inv_pos.2 p.cStar_pos)

lemma inv_cStar_le_K (p : Params) : p.cStar⁻¹ ≤ (p.K : ℝ) :=
  Nat.le_ceil _

lemma one_le_K_mul_cStar (p : Params) : 1 ≤ (p.K : ℝ) * p.cStar := by
  have hc := p.cStar_pos
  calc
    1 = p.cStar⁻¹ * p.cStar := (inv_mul_cancel₀ hc.ne').symm
    _ ≤ (p.K : ℝ) * p.cStar := mul_le_mul_of_nonneg_right p.inv_cStar_le_K hc.le

lemma R_pos (p : Params) : 0 < p.R := by
  unfold R
  omega

lemma K_div_R_le (p : Params) : (p.K : ℝ) / (p.R : ℝ) ≤ 1 / 4 := by
  have hR_ge : (4 * p.K : ℝ) ≤ (p.R : ℝ) := by
    unfold R
    exact_mod_cast (by omega : 4 * p.K ≤ Nat.ceil _ + 4 * p.K + 1)
  have hR_pos : (0 : ℝ) < (p.R : ℝ) := Nat.cast_pos.2 p.R_pos
  rw [div_le_iff₀ hR_pos]
  linarith

lemma R_tie_ineq (p : Params) :
    (1 + p.ζ) * (p.K : ℝ) / (p.R : ℝ) +
      (1 + p.ζ) ^ 2 * (p.K : ℝ) ^ 2 / (2 * (p.R : ℝ)) ≤ p.ξ / 4 := by
  have hξ : 0 < p.ξ := p.ξ_pos
  have hR_pos : (0 : ℝ) < (p.R : ℝ) := Nat.cast_pos.2 p.R_pos
  let num : ℝ := (1 + p.ζ) ^ 2 * (p.K : ℝ) ^ 2 / 2 + (1 + p.ζ) * (p.K : ℝ)
  have hceil : 4 * num / p.ξ ≤ (p.R : ℝ) := by
    have h1 : 4 * num / p.ξ ≤ (Nat.ceil (4 * num / p.ξ) : ℝ) := Nat.le_ceil _
    have h2 : Nat.ceil (4 * num / p.ξ) ≤ p.R := by
      unfold R
      dsimp [num]
      exact le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    exact le_trans h1 (by exact_mod_cast h2)
  have hmul : 4 * num ≤ p.ξ * (p.R : ℝ) := by
    rw [div_le_iff₀ hξ] at hceil
    linarith
  have hcomb :
      (1 + p.ζ) * (p.K : ℝ) / (p.R : ℝ) +
        (1 + p.ζ) ^ 2 * (p.K : ℝ) ^ 2 / (2 * (p.R : ℝ)) = num / (p.R : ℝ) := by
    dsimp [num]
    ring
  rw [hcomb, div_le_iff₀ hR_pos]
  linarith

lemma resource_cap_ineq (p : Params) :
    (1 + p.ζ) * p.τ + p.ξ / 4 ≤ 1 - p.ξ / 2 := by
  have hξ : 0 ≤ p.ξ := p.ξ_pos.le
  have hζ : p.ζ = p.ξ / 8 := rfl
  have hτ : p.τ = 1 - p.ξ := rfl
  rw [hζ, hτ]
  nlinarith

lemma two_t_girth_ineq (p : Params) : 2 * p.t + 1 < p.T := by
  unfold T t
  omega

lemma three_t_girth_ineq (p : Params) : 2 * (3 * p.t + 1) + 1 < p.T := by
  unfold T t
  omega

lemma ν_pos (p : Params) : 0 < p.ν := by
  unfold ν
  positivity

lemma θ_pos (p : Params) : 0 < p.θ := by
  unfold θ
  exact lt_min (div_pos p.ν_pos (by norm_num)) (by positivity)

lemma witness_exp_ineq (p : Params) : (p.A : ℝ) * p.θ + (p.B : ℝ) * p.ν < 1 / 4 := by
  have h1 : (p.A : ℝ) * p.θ ≤ (p.A : ℝ) / (8 * ((p.A : ℝ) + 1)) := by
    have hθ : p.θ ≤ 1 / (8 * ((p.A : ℝ) + 1)) := min_le_right _ _
    have hA : (0 : ℝ) ≤ (p.A : ℝ) := Nat.cast_nonneg _
    calc
      (p.A : ℝ) * p.θ ≤ (p.A : ℝ) * (1 / (8 * ((p.A : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hθ hA
      _ = (p.A : ℝ) / (8 * ((p.A : ℝ) + 1)) := by ring
  have h2 : (p.A : ℝ) / (8 * ((p.A : ℝ) + 1)) < 1 / 8 := by
    have hden : 0 < 8 * ((p.A : ℝ) + 1) := by positivity
    rw [div_lt_iff₀ hden]
    linarith
  have h3 : (p.B : ℝ) * p.ν = (p.B : ℝ) / (8 * ((p.B : ℝ) + 1)) := by
    unfold ν
    ring
  have h4 : (p.B : ℝ) / (8 * ((p.B : ℝ) + 1)) < 1 / 8 := by
    have hden : 0 < 8 * ((p.B : ℝ) + 1) := by positivity
    rw [div_lt_iff₀ hden]
    linarith
  linarith

lemma Q_pos (p : Params) {D : ℕ} (hD : 0 < D) : 0 < p.Q D := by
  unfold Q
  exact Nat.ceil_pos.2 (mul_pos p.α_pos (Nat.cast_pos.2 hD))

lemma D_le_Q (p : Params) (D : ℕ) : (D : ℝ) ≤ (p.Q D : ℝ) := by
  unfold Q
  have h1 : (D : ℝ) ≤ p.α * (D : ℝ) := by nlinarith [p.hα_gt, Nat.cast_nonneg (α := ℝ) D]
  exact le_trans h1 (Nat.le_ceil _)

lemma Q_le_three_D (p : Params) {D : ℕ} (hD : 1 ≤ D) : (p.Q D : ℝ) ≤ 3 * (D : ℝ) := by
  unfold Q
  have h1 : ((Nat.ceil (p.α * (D : ℝ)) : ℕ) : ℝ) < p.α * (D : ℝ) + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg p.α_pos.le (Nat.cast_nonneg D))
  have h2 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  nlinarith [p.hα_le]

lemma pEdge_nonneg (p : Params) (D : ℕ) : 0 ≤ p.pEdge D := by
  unfold pEdge
  positivity

lemma d_le_D (p : Params) {D : ℕ} (hD : 1 ≤ D) : p.d D ≤ D := by
  unfold d
  have hD_pos : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hν_le : p.ν ≤ 1 := by
    unfold ν
    have hB : (0 : ℝ) ≤ (p.B : ℝ) := Nat.cast_nonneg _
    rw [div_le_one (by linarith)]
    linarith
  have hpow : (D : ℝ) ^ p.ν ≤ (D : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD_pos hν_le
  rw [Real.rpow_one] at hpow
  exact Nat.floor_le_of_le (le_trans hpow (by linarith))

lemma pEdge_le_one (p : Params) {D : ℕ} (hD : 1 ≤ D) : p.pEdge D ≤ 1 := by
  unfold pEdge
  have hQ_pos : (0 : ℝ) < (p.Q D : ℝ) := Nat.cast_pos.2 (p.Q_pos (by omega))
  rw [div_le_one hQ_pos]
  have hd : (p.d D : ℝ) ≤ (D : ℝ) := by exact_mod_cast p.d_le_D hD
  exact le_trans hd (p.D_le_Q D)

lemma μ_nonneg (p : Params) (D : ℕ) : 0 ≤ p.μ D := by
  unfold μ
  positivity

lemma R_mul_μ_le_one (p : Params) {D : ℕ} (hKd : p.K ≤ p.d D) :
    (p.R : ℝ) * p.μ D ≤ 1 := by
  unfold μ
  have hR_ne : (p.R : ℝ) ≠ 0 := Nat.cast_ne_zero.2 p.R_pos.ne'
  have hd_pos : (0 : ℝ) < (p.d D : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le p.K_pos hKd)
  calc
    (p.R : ℝ) * ((p.K : ℝ) / ((p.R : ℝ) * (p.d D : ℝ))) = (p.K : ℝ) / (p.d D : ℝ) := by
      field_simp [hR_ne]
    _ ≤ 1 := by
      rw [div_le_one hd_pos]
      exact_mod_cast hKd

end

end Params

/-- Explicit budget parameters for Theorem 1 (Sections 5–6 of the paper). -/
structure BudgetParams where
  E : ℝ
  hE_pos : 0 < E

namespace BudgetParams

noncomputable section

def E₀ (b : BudgetParams) : ℝ := min b.E (1 / 2)

def α (b : BudgetParams) : ℝ := 1 + b.E₀ / 4

def γ (b : BudgetParams) : ℝ := (b.E₀ / 512) ^ 2

def δ (b : BudgetParams) : ℝ := b.γ

def c₀ (b : BudgetParams) : ℝ := min (b.E₀ / 16) (1 / 64)

def z₀ (b : BudgetParams) : ℝ := b.δ / 8

def w (b : BudgetParams) : ℝ := b.δ / 4

def η (b : BudgetParams) : ℝ := b.w / 24

def ρ (b : BudgetParams) : ℝ := (1 + b.α⁻¹) / 2

lemma E₀_pos (b : BudgetParams) : 0 < b.E₀ := lt_min b.hE_pos (by norm_num)

lemma E₀_le_half (b : BudgetParams) : b.E₀ ≤ 1 / 2 := min_le_right _ _

lemma E₀_le_E (b : BudgetParams) : b.E₀ ≤ b.E := min_le_left _ _

lemma α_gt_one (b : BudgetParams) : 1 < b.α := by
  unfold α
  linarith [b.E₀_pos]

lemma α_le_two (b : BudgetParams) : b.α ≤ 2 := by
  unfold α
  linarith [b.E₀_le_half]

lemma γ_pos (b : BudgetParams) : 0 < b.γ := pow_pos (div_pos b.E₀_pos (by norm_num)) 2

lemma η_pos (b : BudgetParams) : 0 < b.η := by
  unfold η w δ
  exact div_pos (div_pos b.γ_pos (by norm_num)) (by norm_num)

lemma ρ_pos (b : BudgetParams) : 0 < b.ρ := by
  unfold ρ
  have h : 0 < b.α⁻¹ := inv_pos.2 (lt_trans zero_lt_one b.α_gt_one)
  linarith

lemma ρ_lt_one (b : BudgetParams) : b.ρ < 1 := by
  unfold ρ
  have h : b.α⁻¹ < 1 := inv_lt_one_of_one_lt₀ b.α_gt_one
  linarith

lemma exists_even_cutoff (b : BudgetParams) :
    ∃ h : ℕ, 3 ≤ h ∧
      9 * (b.ρ ^ (2 * h) / (1 - b.ρ ^ 2)) < b.z₀ / 4 ∧
      27 * (b.ρ ^ (2 * h) / (1 - b.ρ ^ 2)) < b.w / 8 := by
  have hρ0 : 0 ≤ b.ρ := b.ρ_pos.le
  have hρ1 : b.ρ < 1 := b.ρ_lt_one
  have hden : 0 < 1 - b.ρ ^ 2 := by nlinarith
  have htend : Filter.Tendsto (fun n : ℕ => b.ρ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
  have hsub : Filter.Tendsto (fun h : ℕ => b.ρ ^ (2 * h)) Filter.atTop (nhds 0) :=
    htend.comp (Filter.tendsto_atTop_atTop.2 fun N => ⟨N, fun k hk => by omega⟩)
  let ε : ℝ := min (b.z₀ / 36 * (1 - b.ρ ^ 2)) (b.w / 216 * (1 - b.ρ ^ 2))
  have hε : 0 < ε := by
    have hz : 0 < b.z₀ := div_pos b.γ_pos (by norm_num)
    have hw : 0 < b.w := div_pos b.γ_pos (by norm_num)
    exact lt_min (mul_pos (by linarith) hden) (mul_pos (by linarith) hden)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hsub) ε hε
  refine ⟨max N 3, le_max_right _ _, ?_, ?_⟩
  · have hlt : b.ρ ^ (2 * max N 3) < ε := by
      have hdist := hN (max N 3) (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ0 _)] at hdist
      exact hdist
    have hlt1 : b.ρ ^ (2 * max N 3) < b.z₀ / 36 * (1 - b.ρ ^ 2) :=
      lt_of_lt_of_le hlt (min_le_left _ _)
    rw [← div_lt_iff₀ hden] at hlt1
    linarith
  · have hlt : b.ρ ^ (2 * max N 3) < ε := by
      have hdist := hN (max N 3) (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg hρ0 _)] at hdist
      exact hdist
    have hlt2 : b.ρ ^ (2 * max N 3) < b.w / 216 * (1 - b.ρ ^ 2) :=
      lt_of_lt_of_le hlt (min_le_right _ _)
    rw [← div_lt_iff₀ hden] at hlt2
    linarith

def gHalf (b : BudgetParams) : ℕ := Classical.choose b.exists_even_cutoff

def g (b : BudgetParams) : ℕ := 2 * b.gHalf

lemma g_ge_six (b : BudgetParams) : 6 ≤ b.g := by
  have h := (Classical.choose_spec b.exists_even_cutoff).1
  unfold g gHalf
  omega

lemma g_even (b : BudgetParams) : Even b.g := ⟨b.gHalf, by unfold g; ring⟩

def V (b : BudgetParams) : ℝ := b.ρ ^ b.g / (1 - b.ρ ^ 2)

lemma nine_V_lt (b : BudgetParams) : 9 * b.V < b.z₀ / 4 :=
  (Classical.choose_spec b.exists_even_cutoff).2.1

lemma twenty_seven_V_lt (b : BudgetParams) : 27 * b.V < b.w / 8 :=
  (Classical.choose_spec b.exists_even_cutoff).2.2

def toParams (b : BudgetParams) : Params where
  α := b.α
  g := b.g
  γ := b.γ
  η := b.η
  hα_gt := b.α_gt_one
  hα_le := b.α_le_two
  hg_ge := b.g_ge_six
  hg_even := b.g_even
  hγ_pos := b.γ_pos
  hη_pos := b.η_pos

def L (D : ℕ) : ℕ := Nat.ceil ((Real.log (D : ℝ)) ^ 2)

def k (D : ℕ) : ℕ := Nat.ceil ((Real.log (D : ℝ)) ^ 3)

def M (D : ℕ) : ℕ := k D * (L D + 3)

def pStar (b : BudgetParams) (D : ℕ) : ℝ := b.ρ / (D : ℝ)

def cD (b : BudgetParams) (D : ℕ) : ℕ := Nat.ceil (b.c₀ * (D : ℝ))

def cRat (b : BudgetParams) (D : ℕ) : ℝ := (b.cD D : ℝ) / (D : ℝ)

end

end BudgetParams

/-! ### 2. Graph Neighborhood Balls and Triangle Inequalities -/

section GraphBalls

variable {V : Type*} (G : SimpleGraph V)

/-- `v` lies within graph walk distance `r` of `u`. -/
def InVertexBall (u : V) (r : ℕ) (v : V) : Prop :=
  ∃ w : G.Walk u v, w.length ≤ r

/-- Edge `e` has at least one endpoint in the `r`-ball around `u`. -/
def EdgeInBall (u : V) (r : ℕ) (e : G.edgeSet) : Prop :=
  ∃ v : V, v ∈ (e : Sym2 V) ∧ InVertexBall G u r v

/-- Edge `e₂` is within vertex distance `r` of some endpoint of `e₁`. -/
def EdgeNearEdge (e₁ : G.edgeSet) (r : ℕ) (e₂ : G.edgeSet) : Prop :=
  ∃ u : V, u ∈ (e₁ : Sym2 V) ∧ EdgeInBall G u r e₂

variable {G}

lemma inVertexBall_self (u : V) (r : ℕ) : InVertexBall G u r u :=
  ⟨SimpleGraph.Walk.nil, Nat.zero_le r⟩

lemma inVertexBall_mono {u v : V} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (h : InVertexBall G u r₁ v) : InVertexBall G u r₂ v :=
  let ⟨w, hw⟩ := h
  ⟨w, le_trans hw hr⟩

lemma inVertexBall_symm {u v : V} {r : ℕ} (h : InVertexBall G u r v) :
    InVertexBall G v r u :=
  let ⟨w, hw⟩ := h
  ⟨w.reverse, by simpa using hw⟩

lemma inVertexBall_trans {u v w : V} {r₁ r₂ : ℕ}
    (h₁ : InVertexBall G u r₁ v) (h₂ : InVertexBall G v r₂ w) :
    InVertexBall G u (r₁ + r₂) w :=
  let ⟨p₁, hp₁⟩ := h₁
  let ⟨p₂, hp₂⟩ := h₂
  ⟨p₁.append p₂, by simpa [SimpleGraph.Walk.length_append] using Nat.add_le_add hp₁ hp₂⟩

lemma edgeInBall_mono {u : V} {r₁ r₂ : ℕ} {e : G.edgeSet} (hr : r₁ ≤ r₂)
    (h : EdgeInBall G u r₁ e) : EdgeInBall G u r₂ e :=
  let ⟨v, hv, hball⟩ := h
  ⟨v, hv, inVertexBall_mono hr hball⟩

lemma inVertexBall_endpoints_of_edge {u₁ u₂ : V} {e : G.edgeSet}
    (h₁ : u₁ ∈ (e : Sym2 V)) (h₂ : u₂ ∈ (e : Sym2 V)) :
    InVertexBall G u₁ 1 u₂ := by
  by_cases heq : u₁ = u₂
  · subst heq
    exact inVertexBall_self u₁ 1
  · have hadj : G.Adj u₁ u₂ := by
      have he : e.1 = s(u₁, u₂) := by
        rcases e with ⟨z, hz⟩
        induction z using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at h₁ h₂
          rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
          · exact absurd rfl heq
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl heq
      have hmem : s(u₁, u₂) ∈ G.edgeSet := he ▸ e.2
      exact G.mem_edgeSet.1 hmem
    exact ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil, by simp⟩

lemma edgeInBall_trans_near {u : V} {r₁ r₂ : ℕ} {e₁ e₂ : G.edgeSet}
    (h₁ : EdgeInBall G u r₁ e₁) (h₂ : EdgeNearEdge G e₁ r₂ e₂) :
    EdgeInBall G u (r₁ + 1 + r₂) e₂ := by
  rcases h₁ with ⟨v₁, hv₁, hb₁⟩
  rcases h₂ with ⟨v₂, hv₂, v₃, hv₃, hb₂⟩
  have hstep : InVertexBall G v₁ 1 v₂ := inVertexBall_endpoints_of_edge hv₁ hv₂
  exact ⟨v₃, hv₃, inVertexBall_trans (inVertexBall_trans hb₁ hstep) hb₂⟩

lemma edgeNearEdge_symm {e₁ e₂ : G.edgeSet} {r : ℕ}
    (h : EdgeNearEdge G e₁ r e₂) : EdgeNearEdge G e₂ r e₁ := by
  rcases h with ⟨u, hu, v, hv, hw⟩
  exact ⟨v, hv, u, hu, inVertexBall_symm hw⟩

lemma edgeNearEdge_self (e : G.edgeSet) (r : ℕ) : EdgeNearEdge G e r e := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ u v => exact ⟨u, by simp, u, by simp, inVertexBall_self u r⟩

lemma edgeNearEdge_trans {e₁ e₂ e₃ : G.edgeSet} {r₁ r₂ : ℕ}
    (h₁ : EdgeNearEdge G e₁ r₁ e₂) (h₂ : EdgeNearEdge G e₂ r₂ e₃) :
    EdgeNearEdge G e₁ (r₁ + 1 + r₂) e₃ := by
  rcases h₁ with ⟨u, hu, hball⟩
  exact ⟨u, hu, edgeInBall_trans_near hball h₂⟩

section FiniteBalls

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

noncomputable def inVertexBallFinset (G : SimpleGraph V) (u : V) (r : ℕ) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => InVertexBall G u r v)

noncomputable def edgeInBallFinset (G : SimpleGraph V) (u : V) (r : ℕ) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter (fun e => EdgeInBall G u r e)

noncomputable def edgeNearEdgeFinset (G : SimpleGraph V) (e : G.edgeSet) (r : ℕ) :
    Finset G.edgeSet := by
  classical
  exact Finset.univ.filter (fun e' => EdgeNearEdge G e r e')

omit [DecidableEq V] [DecidableRel G.Adj] in
@[simp]
lemma mem_inVertexBallFinset {u v : V} {r : ℕ} :
    v ∈ inVertexBallFinset G u r ↔ InVertexBall G u r v := by
  classical
  simp [inVertexBallFinset]

omit [DecidableEq V] [DecidableRel G.Adj] in
@[simp]
lemma mem_edgeInBallFinset {u : V} {r : ℕ} {e : G.edgeSet} :
    e ∈ edgeInBallFinset G u r ↔ EdgeInBall G u r e := by
  classical
  simp [edgeInBallFinset]

omit [DecidableEq V] [DecidableRel G.Adj] in
@[simp]
lemma mem_edgeNearEdgeFinset {e e' : G.edgeSet} {r : ℕ} :
    e' ∈ edgeNearEdgeFinset G e r ↔ EdgeNearEdge G e r e' := by
  classical
  simp [edgeNearEdgeFinset]

omit [DecidableEq V] [DecidableRel G.Adj] in
lemma edgeInBall_disjoint_of_far {u₁ u₂ : V} {r₁ r₂ : ℕ}
    (hfar : ¬ InVertexBall G u₁ (r₁ + r₂ + 1) u₂) :
    Disjoint (edgeInBallFinset G u₁ r₁) (edgeInBallFinset G u₂ r₂) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  rw [mem_edgeInBallFinset] at he₁ he₂
  rcases he₁ with ⟨v₁, hv₁, hb₁⟩
  rcases he₂ with ⟨v₂, hv₂, hb₂⟩
  have hstep : InVertexBall G v₁ 1 v₂ := inVertexBall_endpoints_of_edge hv₁ hv₂
  have h12 : InVertexBall G u₁ (r₁ + r₂ + 1) u₂ := by
    have h := inVertexBall_trans (inVertexBall_trans hb₁ hstep) (inVertexBall_symm hb₂)
    exact inVertexBall_mono (by omega) h
  exact hfar h12

lemma card_inVertexBall_le (u : V) (r D : ℕ) (hdeg : G.maxDegree ≤ D) :
    (inVertexBallFinset G u r).card ≤ ∑ j ∈ Finset.range (r + 1), D ^ j := by
  classical
  induction r with
  | zero =>
      have hsub : inVertexBallFinset G u 0 ⊆ {u} := by
        intro v hv
        rw [mem_inVertexBallFinset] at hv
        rcases hv with ⟨w, hw⟩
        have hlen : w.length = 0 := Nat.eq_zero_of_le_zero hw
        have heq : u = v := SimpleGraph.Walk.eq_of_length_eq_zero hlen
        simp [heq]
      calc
        (inVertexBallFinset G u 0).card ≤ ({u} : Finset V).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton u
        _ = ∑ j ∈ Finset.range 1, D ^ j := by simp
  | succ r ih =>
      have hsub :
          inVertexBallFinset G u (r + 1) ⊆
            insert u ((inVertexBallFinset G u r).biUnion (fun v => G.neighborFinset v)) := by
        intro x hx
        rw [mem_inVertexBallFinset] at hx
        rcases hx with ⟨w, hw⟩
        by_cases hw0 : w.length = 0
        · have hux : u = x := SimpleGraph.Walk.eq_of_length_eq_zero hw0
          simp [hux]
        · have hstep : ∃ (v : V) (hadj : G.Adj v x) (q : G.Walk u v), q.length ≤ r := by
            have hrev0 : w.reverse.length ≠ 0 := by simpa using hw0
            cases hrev : w.reverse with
            | nil =>
                exfalso
                apply hrev0
                simp [hrev]
            | @cons _ v _ hadj q =>
                refine ⟨v, hadj.symm, q.reverse, ?_⟩
                have hlen := congrArg SimpleGraph.Walk.length hrev
                simp only [SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.length_cons] at hlen
                rw [SimpleGraph.Walk.length_reverse]
                omega
          rcases hstep with ⟨v, hadj, q, hqlen⟩
          refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨v, ?_, ?_⟩)
          · exact mem_inVertexBallFinset.2 ⟨q, hqlen⟩
          · exact (G.mem_neighborFinset v x).2 hadj
      have hcard_insert :
          (inVertexBallFinset G u (r + 1)).card ≤
            1 + ∑ v ∈ inVertexBallFinset G u r, (G.neighborFinset v).card := by
        calc
          (inVertexBallFinset G u (r + 1)).card
            ≤ (insert u ((inVertexBallFinset G u r).biUnion (fun v => G.neighborFinset v))).card :=
              Finset.card_le_card hsub
          _ ≤ 1 + ((inVertexBallFinset G u r).biUnion (fun v => G.neighborFinset v)).card := by
              have hle := Finset.card_insert_le u
                ((inVertexBallFinset G u r).biUnion (fun v => G.neighborFinset v))
              omega
          _ ≤ 1 + ∑ v ∈ inVertexBallFinset G u r, (G.neighborFinset v).card :=
              Nat.add_le_add_left Finset.card_biUnion_le 1
      have hsum_deg :
          ∑ v ∈ inVertexBallFinset G u r, (G.neighborFinset v).card ≤
            (inVertexBallFinset G u r).card * D := by
        calc
          ∑ v ∈ inVertexBallFinset G u r, (G.neighborFinset v).card
            = ∑ v ∈ inVertexBallFinset G u r, G.degree v := by
              refine Finset.sum_congr rfl fun v _ => G.card_neighborFinset_eq_degree (v := v)
          _ ≤ ∑ _v ∈ inVertexBallFinset G u r, D := by
              refine Finset.sum_le_sum fun v _ => le_trans (G.degree_le_maxDegree v) hdeg
          _ = (inVertexBallFinset G u r).card * D := by simp
      have hgeom :
          1 + (∑ j ∈ Finset.range (r + 1), D ^ j) * D =
            ∑ j ∈ Finset.range (r + 2), D ^ j := by
        clear ih hsub hcard_insert hsum_deg
        induction r with
        | zero => simp; ring
        | succ r ihr =>
            rw [Finset.sum_range_succ, Nat.add_mul, ← add_assoc, ihr,
              Finset.sum_range_succ (n := r + 2)]
            ring
      calc
        (inVertexBallFinset G u (r + 1)).card
          ≤ 1 + (inVertexBallFinset G u r).card * D := by omega
        _ ≤ 1 + (∑ j ∈ Finset.range (r + 1), D ^ j) * D :=
            Nat.add_le_add_left (Nat.mul_le_mul_right D ih) 1
        _ = ∑ j ∈ Finset.range (r + 2), D ^ j := hgeom

end FiniteBalls

end GraphBalls

/-! ### 3. Incidence Graph `I(S)` and Two-Stage Pruning (Section 2.1) -/

section IncidenceGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Potential edge-color assignment `(e, c)`. -/
abbrev Assign (G : SimpleGraph V) (Q : ℕ) := G.edgeSet × Fin Q

/-- Resource node: either a job `e` (`Sum.inl`) or a vertex-color pair `(v, c)` (`Sum.inr`). -/
abbrev Res (G : SimpleGraph V) (Q : ℕ) := G.edgeSet ⊕ (V × Fin Q)

/-- Assignment finset associated with a closed walk `p` colored alternatingly in `c₁, c₂`. -/
noncomputable def altCycleAssigns {Q : ℕ} {u : V} (p : G.Walk u u) (c₁ c₂ : Fin Q) :
    Finset (Assign G Q) := by
  classical
  exact (Finset.univ : Finset (Fin p.edges.length)).image fun i =>
    let e_val := p.edges.get i
    have he : e_val ∈ G.edgeSet := p.edges_subset_edgeSet (List.get_mem p.edges i)
    (⟨e_val, he⟩, if i.1 % 2 = 0 then c₁ else c₂)

/-- Predicate identifying assignment sets specifying an alternating 2-coloring
of a simple cycle of length in `J`. -/
def IsAltCycleSet (Q : ℕ) (J : Finset ℕ) (F : Finset (Assign G Q)) : Prop :=
  ∃ (u : V) (p : G.Walk u u) (c₁ c₂ : Fin Q),
    p.IsCycle ∧ p.length ∈ J ∧ c₁ ≠ c₂ ∧ F = altCycleAssigns G p c₁ c₂

/-- Potential alternating cycle factor (represented uniquely by its assignment set). -/
abbrev AltCycleFactor (Q : ℕ) (J : Finset ℕ) :=
  { F : Finset (Assign G Q) // IsAltCycleSet G Q J F }

/-- Right-hand factor node in `I(S)`: resource or alternating cycle factor. -/
abbrev Factor (Q : ℕ) (J : Finset ℕ) := Res G Q ⊕ AltCycleFactor G Q J

/-- Incidence relation between assignment `x` and factor `f` (in the ambient graph). -/
def meets {Q : ℕ} {J : Finset ℕ} (x : Assign G Q) (f : Factor G Q J) : Prop :=
  match f with
  | .inl (.inl e) => x.1 = e
  | .inl (.inr (v, c)) => x.2 = c ∧ v ∈ (x.1 : Sym2 V)
  | .inr cyc => x ∈ cyc.1

/-- Factor availability in `I(S)`: resources are always present; a cycle factor
is present iff all of its member assignments belong to `S`. -/
def factorActive {Q : ℕ} {J : Finset ℕ} (S : Finset (Assign G Q)) (f : Factor G Q J) : Prop :=
  match f with
  | .inl _ => True
  | .inr cyc => cyc.1 ⊆ S

/-- Bipartite incidence graph `I(S)` on `Assign G Q ⊕ Factor G Q J`. -/
def incGraph (Q : ℕ) (J : Finset ℕ) (S : Finset (Assign G Q)) :
    SimpleGraph (Assign G Q ⊕ Factor G Q J) where
  Adj u v := match u, v with
    | .inl x, .inr f => x ∈ S ∧ factorActive G S f ∧ meets G x f
    | .inr f, .inl x => x ∈ S ∧ factorActive G S f ∧ meets G x f
    | _, _ => False
  symm := ⟨fun u v h => by cases u <;> cases v <;> simp at h; all_goals exact h⟩
  loopless := ⟨fun u h => by cases u <;> simp at h⟩

omit [Fintype V] [DecidableRel G.Adj] in
lemma incGraph_mono {Q : ℕ} {J : Finset ℕ} {S₁ S₂ : Finset (Assign G Q)} (h : S₁ ⊆ S₂) :
    incGraph G Q J S₁ ≤ incGraph G Q J S₂ := by
  intro u v huv
  cases u with
  | inl x =>
    cases v with
    | inl _ => simp [incGraph] at huv
    | inr f =>
      rcases huv with ⟨hx, hact, hm⟩
      refine ⟨h hx, ?_, hm⟩
      cases f with
      | inl _ => trivial
      | inr cyc => exact Finset.Subset.trans hact h
  | inr f =>
    cases v with
    | inl x =>
      rcases huv with ⟨hx, hact, hm⟩
      refine ⟨h hx, ?_, hm⟩
      cases f with
      | inl _ => trivial
      | inr cyc => exact Finset.Subset.trans hact h
    | inr _ => simp [incGraph] at huv

/-- Assignment `x` lies on a simple incidence cycle of length at most `T` in `I(S)`. -/
def OnShortIncCycle (Q : ℕ) (J : Finset ℕ) (S : Finset (Assign G Q)) (T : ℕ)
    (x : Assign G Q) : Prop :=
  ∃ p : (incGraph G Q J S).Walk (.inl x) (.inl x), p.IsCycle ∧ p.length ≤ T

/-- Stage 1 pruning: remove all sampled assignments lying on incidence cycles of length `≤ T`. -/
noncomputable def stage1Prune (Q : ℕ) (J : Finset ℕ) (T : ℕ)
    (S : Finset (Assign G Q)) : Finset (Assign G Q) := by
  classical
  exact S.filter (fun x => ¬ OnShortIncCycle G Q J S T x)

/-- Degree of resource `r` in `I(S)`. -/
noncomputable def resDegree {Q : ℕ} (S : Finset (Assign G Q)) (r : Res G Q) : ℕ := by
  classical
  exact (S.filter (fun y => meets G (J := ∅) y (.inl r))).card

/-- Number of active size-`j` cycle factors in `I(S)` containing assignment `x`. -/
noncomputable def cycDegree {Q : ℕ} (J : Finset ℕ) (S : Finset (Assign G Q))
    (j : ℕ) (x : Assign G Q) : ℕ := by
  classical
  exact (Finset.univ.filter (fun cyc : AltCycleFactor G Q J =>
    cyc.1.card = j ∧ cyc.1 ⊆ S ∧ x ∈ cyc.1)).card

/-- Stage 2 marking criterion: `x` touches a resource of degree `> (1 + ζ) d`
or belongs to `> 4 d^{j-1}` active size-`j` cycle factors for some `j ∈ J`. -/
def IsMarked (Q : ℕ) (J : Finset ℕ) (d : ℕ) (ζ : ℝ)
    (S₁ : Finset (Assign G Q)) (x : Assign G Q) : Prop :=
  (∃ r : Res G Q, meets G (J := ∅) x (.inl r) ∧ (1 + ζ) * (d : ℝ) < (resDegree G S₁ r : ℝ)) ∨
    (∃ j ∈ J, 4 * (d : ℝ) ^ (j - 1) < (cycDegree G J S₁ j x : ℝ))

/-- Stage 2 pruning: simultaneously delete all marked assignments from `S₁`. -/
noncomputable def stage2Prune (Q : ℕ) (J : Finset ℕ) (d : ℕ) (ζ : ℝ)
    (S₁ : Finset (Assign G Q)) : Finset (Assign G Q) := by
  classical
  exact S₁.filter (fun x => ¬ IsMarked G Q J d ζ S₁ x)

/-- Preliminary sampling configuration: indicator of each potential assignment `(e, c)`. -/
abbrev GlobalSample (G : SimpleGraph V) (Q : ℕ) := G.edgeSet → Fin Q → Bool

/-- Set of initially sampled assignments. -/
noncomputable def sampleFinset {Q : ℕ} (s : GlobalSample G Q) : Finset (Assign G Q) := by
  classical
  exact Finset.univ.filter (fun x => s x.1 x.2 = true)

/-- Pruned assignment set `I` resulting from `s`. -/
noncomputable def prunedSet (p : Params) (D : ℕ) (s : GlobalSample G (p.Q D)) :
    Finset (Assign G (p.Q D)) :=
  stage2Prune G (p.Q D) p.J (p.d D) p.ζ
    (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s))

/-- Surviving assignments at job `e` (`S_e`). -/
noncomputable def listsAtJob {Q : ℕ} (S : Finset (Assign G Q)) (e : G.edgeSet) :
    Finset (Assign G Q) := by
  classical
  exact S.filter (fun x => x.1 = e)

/-- Event `A`: all edges in the `ℓ`-ball around `u` retain at least `(1 - ζ) d` assignments. -/
def GoodListsInBall (p : Params) (D : ℕ) (u : V) (ℓ : ℕ)
    (s : GlobalSample G (p.Q D)) : Prop :=
  ∀ e : G.edgeSet, EdgeInBall G u ℓ e →
    (1 - p.ζ) * (p.d D : ℝ) ≤ ((listsAtJob G (prunedSet G p D s) e).card : ℝ)

/-- Deterministic invariants satisfied by any pruned set `S`. -/
structure IsPrunedGraph (p : Params) (D : ℕ) (S : Finset (Assign G (p.Q D))) : Prop where
  no_short_cycle : ∀ x ∈ S, ¬ OnShortIncCycle G (p.Q D) p.J S p.T x
  res_cap : ∀ r : Res G (p.Q D), (resDegree G S r : ℝ) ≤ (1 + p.ζ) * (p.d D : ℝ)
  cyc_cap : ∀ x ∈ S, ∀ j ∈ p.J,
    (cycDegree G p.J S j x : ℝ) ≤ 4 * (p.d D : ℝ) ^ (j - 1)

omit [Fintype V] [DecidableRel G.Adj] in
lemma stage1Prune_subset {Q : ℕ} {J : Finset ℕ} {T : ℕ} {S : Finset (Assign G Q)} :
    stage1Prune G Q J T S ⊆ S := by
  classical
  exact Finset.filter_subset _ _

lemma stage2Prune_subset {Q : ℕ} {J : Finset ℕ} {d : ℕ} {ζ : ℝ} {S₁ : Finset (Assign G Q)} :
    stage2Prune G Q J d ζ S₁ ⊆ S₁ := by
  classical
  exact Finset.filter_subset _ _

lemma prunedSet_subset_sample (p : Params) (D : ℕ) (s : GlobalSample G (p.Q D)) :
    prunedSet G p D s ⊆ sampleFinset G s :=
  Finset.Subset.trans (stage2Prune_subset (G := G) (J := p.J))
    (stage1Prune_subset (G := G) (J := p.J) (T := p.T))

lemma prunedSet_isPrunedGraph (p : Params) (D : ℕ) (s : GlobalSample G (p.Q D)) :
    IsPrunedGraph G p D (prunedSet G p D s) := by
  classical
  let S₀ := sampleFinset G s
  let S₁ := stage1Prune G (p.Q D) p.J p.T S₀
  let S₂ := stage2Prune G (p.Q D) p.J (p.d D) p.ζ S₁
  have h21 : S₂ ⊆ S₁ := stage2Prune_subset (G := G) (J := p.J)
  have h10 : S₁ ⊆ S₀ := stage1Prune_subset (G := G) (J := p.J) (T := p.T)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx hcyc
    rcases hcyc with ⟨q, hq_cyc, hq_len⟩
    have hx1 : x ∈ S₁ := h21 hx
    let hmono := incGraph_mono G (J := p.J) (show prunedSet G p D s ⊆ S₀ from Finset.Subset.trans h21 h10)
    have hq0 : (q.mapLe hmono).IsCycle :=
      SimpleGraph.Walk.IsCycle.mapLe hmono hq_cyc
    have hnot : ¬ OnShortIncCycle G (p.Q D) p.J S₀ p.T x := (Finset.mem_filter.1 hx1).2
    have hlen0 : (q.mapLe hmono).length ≤ p.T := by
      rw [SimpleGraph.Walk.length_mapLe]
      exact hq_len
    exact hnot ⟨_, hq0, hlen0⟩
  · intro r
    by_cases hne : (S₂.filter (fun y => meets G (J := ∅) y (.inl r))).Nonempty
    · obtain ⟨x, hx⟩ := hne
      rw [Finset.mem_filter] at hx
      have hx1 : x ∈ S₁ := h21 hx.1
      have hnot : ¬ IsMarked G (p.Q D) p.J (p.d D) p.ζ S₁ x := (Finset.mem_filter.1 hx.1).2
      have hcap1 : (resDegree G S₁ r : ℝ) ≤ (1 + p.ζ) * (p.d D : ℝ) := by
        by_contra hlt
        push Not at hlt
        exact hnot (Or.inl ⟨r, hx.2, hlt⟩)
      have hsub : S₂.filter (fun y => meets G (J := ∅) y (.inl r)) ⊆
          S₁.filter (fun y => meets G (J := ∅) y (.inl r)) := by
        intro y hy
        rw [Finset.mem_filter] at hy ⊢
        exact ⟨h21 hy.1, hy.2⟩
      have hle : resDegree G S₂ r ≤ resDegree G S₁ r := Finset.card_le_card hsub
      exact le_trans (Nat.cast_le.2 hle) hcap1
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hzero : resDegree G S₂ r = 0 := by simp [resDegree, hne]
      change (resDegree G S₂ r : ℝ) ≤ (1 + p.ζ) * (p.d D : ℝ)
      rw [hzero, Nat.cast_zero]
      exact mul_nonneg (by linarith [p.ζ_pos]) (Nat.cast_nonneg _)
  · intro x hx j hj
    have hx1 : x ∈ S₁ := h21 hx
    have hnot : ¬ IsMarked G (p.Q D) p.J (p.d D) p.ζ S₁ x := (Finset.mem_filter.1 hx).2
    have hcap1 : (cycDegree G p.J S₁ j x : ℝ) ≤ 4 * (p.d D : ℝ) ^ (j - 1) := by
      by_contra hlt
      push Not at hlt
      exact hnot (Or.inr ⟨j, hj, hlt⟩)
    have hsub :
        (Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
          cyc.1.card = j ∧ cyc.1 ⊆ S₂ ∧ x ∈ cyc.1)) ⊆
        (Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
          cyc.1.card = j ∧ cyc.1 ⊆ S₁ ∧ x ∈ cyc.1)) := by
      intro cyc hc
      rw [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.1, Finset.Subset.trans hc.2.2.1 h21, hc.2.2.2⟩
    have hle : cycDegree G p.J S₂ j x ≤ cycDegree G p.J S₁ j x := Finset.card_le_card hsub
    exact le_trans (Nat.cast_le.2 hle) hcap1

end IncidenceGraph

/-! ### 4. Finite Tapes, Forward Probabilities, and Synchronous Nibble Dynamics -/

section NibbleAndTapes

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Active factor finset incident to assignment `x` in `I(S)`. -/
noncomputable def activeFactorsAt {Q : ℕ} {J : Finset ℕ}
    (S : Finset (Assign G Q)) (x : Assign G Q) : Finset (Factor G Q J) := by
  classical
  exact Finset.univ.filter (fun f => factorActive G S f ∧ meets G x f)

/-- One-step pass probability helper given earlier willingness table `wPrev`. -/
noncomputable def zProbOf {Q : ℕ} {J : Finset ℕ} (μ : ℝ)
    (wPrev : Assign G Q → Factor G Q J → ℕ → ℝ)
    (y : Assign G Q) (h : Factor G Q J) (i : ℕ) : ℝ :=
  μ + ∑ s ∈ Finset.range i, wPrev y h s

noncomputable def passProbOf {Q : ℕ} {J : Finset ℕ}
    (S : Finset (Assign G Q)) (μ : ℝ)
    (wPrev : Assign G Q → Factor G Q J → ℕ → ℝ)
    (h : Factor G Q J) (x : Assign G Q) (i : ℕ) : ℝ := by
  classical
  exact match h with
  | .inl r =>
      ∏ y ∈ (S.filter (fun y => y ≠ x ∧ meets G (J := J) y (.inl r))),
        (1 - zProbOf G μ wPrev y (.inl r) i)
  | .inr cyc =>
      1 - ∏ y ∈ cyc.1.erase x, zProbOf G μ wPrev y (.inr cyc) i

noncomputable def bProbOf {Q : ℕ} {J : Finset ℕ}
    (S : Finset (Assign G Q)) (μ : ℝ)
    (wPrev : Assign G Q → Factor G Q J → ℕ → ℝ)
    (i : ℕ) (x : Assign G Q) : ℝ :=
  ∏ h ∈ activeFactorsAt G S x, passProbOf G S μ wPrev h x i

noncomputable def aProbOf (τ : ℝ) (K : ℕ) {Q : ℕ} {J : Finset ℕ}
    (S : Finset (Assign G Q)) (μ : ℝ)
    (wPrev : Assign G Q → Factor G Q J → ℕ → ℝ)
    (i : ℕ) (x : Assign G Q) : ℝ :=
  let b := bProbOf G S μ wPrev i x
  max 0 (if b = 0 then 1 else min 1 (τ / ((K : ℝ) * b)))

/-- Forward willingness probability `w_{xf}(i)` (for 0-indexed round `i < R`),
computed by well-founded recursion on `i`. -/
noncomputable def wProb (p : Params) (D : ℕ) (S : Finset (Assign G (p.Q D))) :
    Assign G (p.Q D) → Factor G (p.Q D) p.J → ℕ → ℝ
  | x, f, i => by
    classical
    let wPrev : Assign G (p.Q D) → Factor G (p.Q D) p.J → ℕ → ℝ :=
      fun y h s => if s < i then wProb p D S y h s else 0
    exact if x ∈ S ∧ meets G x f then
      p.μ D * aProbOf G p.τ p.K S (p.μ D) wPrev i x *
        ∏ h ∈ (activeFactorsAt G S x).erase f,
          passProbOf G S (p.μ D) wPrev h x i
    else 0
termination_by _ _ i => i

noncomputable def zProb (p : Params) (D : ℕ) (S : Finset (Assign G (p.Q D)))
    (y : Assign G (p.Q D)) (h : Factor G (p.Q D) p.J) (i : ℕ) : ℝ :=
  zProbOf G (p.μ D) (wProb G p D S) y h i

noncomputable def passProb (p : Params) (D : ℕ) (S : Finset (Assign G (p.Q D)))
    (h : Factor G (p.Q D) p.J) (x : Assign G (p.Q D)) (i : ℕ) : ℝ :=
  passProbOf G S (p.μ D) (wProb G p D S) h x i

noncomputable def bProb (p : Params) (D : ℕ) (S : Finset (Assign G (p.Q D)))
    (i : ℕ) (x : Assign G (p.Q D)) : ℝ :=
  bProbOf G S (p.μ D) (wProb G p D S) i x

noncomputable def aProb (p : Params) (D : ℕ) (S : Finset (Assign G (p.Q D)))
    (i : ℕ) (x : Assign G (p.Q D)) : ℝ :=
  aProbOf G p.τ p.K S (p.μ D) (wProb G p D S) i x

lemma aProbOf_nonneg (τ : ℝ) (K : ℕ) {Q : ℕ} {J : Finset ℕ}
    (S : Finset (Assign G Q)) (μ : ℝ)
    (wPrev : Assign G Q → Factor G Q J → ℕ → ℝ) (i : ℕ) (x : Assign G Q) :
    0 ≤ aProbOf G τ K S μ wPrev i x := by
  unfold aProbOf
  exact le_max_left _ _

lemma aProbOf_le_one (τ : ℝ) (K : ℕ) {Q : ℕ} {J : Finset ℕ}
    (S : Finset (Assign G Q)) (μ : ℝ)
    (wPrev : Assign G Q → Factor G Q J → ℕ → ℝ) (i : ℕ) (x : Assign G Q) :
    aProbOf G τ K S μ wPrev i x ≤ 1 := by
  unfold aProbOf
  refine max_le (by norm_num) ?_
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma aProb_nonneg (p : Params) (D : ℕ) (S : Finset (Assign G (p.Q D)))
    (i : ℕ) (x : Assign G (p.Q D)) : 0 ≤ aProb G p D S i x :=
  aProbOf_nonneg G p.τ p.K S (p.μ D) (wProb G p D S) i x

lemma aProb_le_one (p : Params) (D : ℕ) (S : Finset (Assign G (p.Q D)))
    (i : ℕ) (x : Assign G (p.Q D)) : aProb G p D S i x ≤ 1 :=
  aProbOf_le_one G p.τ p.K S (p.μ D) (wProb G p D S) i x

/-- Local sampling configuration on the `rLoc`-edge-ball around `e`. -/
def LocalSample (G : SimpleGraph V) (Q rLoc : ℕ) (e : G.edgeSet) :=
  { e' : G.edgeSet // EdgeNearEdge G e rLoc e' } → Fin Q → Bool

noncomputable instance instFintypeLocalSample {Q rLoc : ℕ} (e : G.edgeSet) :
    Fintype (LocalSample G Q rLoc e) := by
  classical
  unfold LocalSample
  infer_instance

def restrictSample {Q rLoc : ℕ} (e : G.edgeSet) (s : GlobalSample G Q) :
    LocalSample G Q rLoc e :=
  fun e' c => s e'.1 c

noncomputable def extendSample {Q rLoc : ℕ} (e : G.edgeSet)
    (sl : LocalSample G Q rLoc e) : GlobalSample G Q := by
  classical
  exact fun e' c => if h : EdgeNearEdge G e rLoc e' then sl ⟨e', h⟩ c else false

/-- Local keep probability `a_i(x)` computed purely from `sl : LocalSample`. -/
noncomputable def aLocal (p : Params) (D : ℕ) (e : G.edgeSet) (c : Fin (p.Q D))
    (sl : LocalSample G (p.Q D) p.rLoc e) (i : Fin p.R) : ℝ :=
  aProb G p D (prunedSet G p D (extendSample G e sl)) i.1 (e, c)

lemma aLocal_nonneg (p : Params) (D : ℕ) (e : G.edgeSet) (c : Fin (p.Q D))
    (sl : LocalSample G (p.Q D) p.rLoc e) (i : Fin p.R) :
    0 ≤ aLocal G p D e c sl i :=
  aProb_nonneg G p D _ i.1 (e, c)

lemma aLocal_le_one (p : Params) (D : ℕ) (e : G.edgeSet) (c : Fin (p.Q D))
    (sl : LocalSample G (p.Q D) p.rLoc e) (i : Fin p.R) :
    aLocal G p D e c sl i ≤ 1 :=
  aProb_le_one G p D _ i.1 (e, c)

/-- Edge tape at edge `e` (finite discrete product over `c : Fin Q`, `sl : LocalSample`, `i : Fin R`). -/
structure EdgeTape (G : SimpleGraph V) (Q R rLoc : ℕ) (e : G.edgeSet) where
  sampled : Fin Q → Bool
  raw : Fin Q → Option (Fin R)
  keep : Fin Q → LocalSample G Q rLoc e → Fin R → Bool

noncomputable instance instFintypeEdgeTape {Q R rLoc : ℕ} (e : G.edgeSet) :
    Fintype (EdgeTape G Q R rLoc e) := by
  classical
  let equiv : EdgeTape G Q R rLoc e ≃
      (Fin Q → Bool) × (Fin Q → Option (Fin R)) ×
      (Fin Q → LocalSample G Q rLoc e → Fin R → Bool) :=
    { toFun := fun t => (t.sampled, t.raw, t.keep)
      invFun := fun ⟨s, r, k⟩ => ⟨s, r, k⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  exact Fintype.ofEquiv _ equiv.symm

/-- Full tape space `Π e : G.edgeSet, EdgeTape ... e` on independent edge tapes. -/
abbrev TapeSpace (G : SimpleGraph V) (Q R rLoc : ℕ) :=
  ∀ e : G.edgeSet, EdgeTape G Q R rLoc e

def tapeSample {Q R rLoc : ℕ} (ω : TapeSpace G Q R rLoc) : GlobalSample G Q :=
  fun e c => (ω e).sampled c

def tapeRaw {Q R rLoc : ℕ} (ω : TapeSpace G Q R rLoc) : Assign G Q → Option (Fin R) :=
  fun x => (ω x.1).raw x.2

def tapeKeep {Q R rLoc : ℕ} (ω : TapeSpace G Q R rLoc) : Assign G Q → Fin R → Bool :=
  fun x i => (ω x.1).keep x.2 (restrictSample G x.1 (tapeSample G ω)) i

noncomputable def tapePruned (p : Params) (D : ℕ)
    (ω : TapeSpace G (p.Q D) p.R p.rLoc) : Finset (Assign G (p.Q D)) :=
  prunedSet G p D (tapeSample G ω)

def tapeMark {Q R rLoc : ℕ} (ω : TapeSpace G Q R rLoc) (x : Assign G Q) : Prop :=
  (ω x.1).sampled x.2 = true ∧ ((ω x.1).raw x.2).isSome

/-! #### Synchronous Nibble Selection Protocol (Section 3) -/

def signalsOf {Q R : ℕ} {J : Finset ℕ} (S : Finset (Assign G Q))
    (raw : Assign G Q → Option (Fin R))
    (wPrev : Assign G Q → Factor G Q J → ℕ → Bool)
    (y : Assign G Q) (h : Factor G Q J) (i : Fin R) : Prop :=
  y ∈ S ∧ meets G y h ∧ ((∃ s : Fin R, s.1 < i.1 ∧ wPrev y h s.1 = true) ∨ raw y = some i)

def factorPassesOf {Q R : ℕ} {J : Finset ℕ} (S : Finset (Assign G Q))
    (raw : Assign G Q → Option (Fin R))
    (wPrev : Assign G Q → Factor G Q J → ℕ → Bool)
    (h : Factor G Q J) (x : Assign G Q) (i : Fin R) : Prop :=
  match h with
  | .inl r => ∀ y ∈ S, y ≠ x → meets G (J := J) y (.inl r) → ¬ signalsOf G S raw wPrev y (.inl r) i
  | .inr cyc => ∃ y ∈ cyc.1, y ≠ x ∧ ¬ signalsOf G S raw wPrev y (.inr cyc) i

/-- `willing S raw keep x f i = true` iff candidate `x` is willing toward factor `f`
at round `i` (0-indexed in `Fin R`). -/
noncomputable def willing {Q R : ℕ} {J : Finset ℕ}
    (S : Finset (Assign G Q))
    (raw : Assign G Q → Option (Fin R))
    (keep : Assign G Q → Fin R → Bool)
    (x : Assign G Q) (f : Factor G Q J) (i : ℕ) : Bool := by
  classical
  let wPrev : Assign G Q → Factor G Q J → ℕ → Bool :=
    fun y h s => if s < i then willing S raw keep y h s else false
  exact if hi : i < R then
    decide (x ∈ S ∧ meets G x f ∧ raw x = some ⟨i, hi⟩ ∧ keep x ⟨i, hi⟩ = true ∧
      ∀ h : Factor G Q J, factorActive G S h → meets G x h → h ≠ f →
        factorPassesOf G S raw wPrev h x ⟨i, hi⟩)
  else false
termination_by i

/-- `selectedAt S raw keep x i` holds when `x` passes its keep coin and every active
incident factor at round `i : Fin R`. -/
def selectedAt {Q R : ℕ} (J : Finset ℕ)
    (S : Finset (Assign G Q))
    (raw : Assign G Q → Option (Fin R))
    (keep : Assign G Q → Fin R → Bool)
    (x : Assign G Q) (i : Fin R) : Prop :=
  x ∈ S ∧ raw x = some i ∧ keep x i = true ∧
    ∀ h : Factor G Q J, factorActive G S h → meets G x h →
      factorPassesOf G S raw (willing G S raw keep) h x i

/-- `selectedBy S raw keep k x` holds when `x` is selected in some round `< k`. -/
def selectedBy {Q R : ℕ} (J : Finset ℕ)
    (S : Finset (Assign G Q))
    (raw : Assign G Q → Option (Fin R))
    (keep : Assign G Q → Fin R → Bool)
    (k : ℕ) (x : Assign G Q) : Prop :=
  ∃ i : Fin R, i.1 < k ∧ selectedAt G J S raw keep x i

/-- Partial edge coloring after `k` rounds (`0 ≤ k ≤ R`). -/
noncomputable def partialColoringAt {Q R : ℕ} (J : Finset ℕ)
    (S : Finset (Assign G Q))
    (raw : Assign G Q → Option (Fin R))
    (keep : Assign G Q → Fin R → Bool)
    (k : ℕ) (e : G.edgeSet) : Option (Fin Q) := by
  classical
  exact if h : ∃ c : Fin Q, selectedBy G J S raw keep k (e, c) then
    some (Classical.choose h)
  else none

/-- Final partial coloring `Φ` on tape outcome `ω`. -/
noncomputable def tapePhi (p : Params) (D : ℕ)
    (ω : TapeSpace G (p.Q D) p.R p.rLoc) : G.edgeSet → Option (Fin (p.Q D)) :=
  partialColoringAt G p.J (tapePruned G p D ω) (tapeRaw G ω) (tapeKeep G ω) p.R

/-- Final blank edges `R₀` on tape outcome `ω`. -/
noncomputable def tapeBlankEdges (p : Params) (D : ℕ)
    (ω : TapeSpace G (p.Q D) p.R p.rLoc) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter (fun e => tapePhi G p D ω e = none)

end NibbleAndTapes

/-! ### 5. Compatibility, Good Event `Good`, Cycle Counts `Z_u`, Square Counts `W_0, W_1, W_*` -/

section EventsAndCounts

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A set `F` of assignments is compatible if distinct assignments in `F` share no resource. -/
def Compatible {Q : ℕ} (F : Finset (Assign G Q)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∀ r : Res G Q,
    meets G (J := ∅) x (.inl r) → ¬ meets G (J := ∅) y (.inl r)

/-- Properness of a partial edge coloring `Φ : G.edgeSet → Option (Fin Q)`. -/
def IsProperPartialColoring {Q : ℕ} (Φ : G.edgeSet → Option (Fin Q)) : Prop :=
  ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
    ∀ c₁ c₂ : Fin Q, Φ e₁ = some c₁ → Φ e₂ = some c₂ →
    (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → c₁ ≠ c₂

/-- Absence of bichromatic simple cycles shorter than `g` in partial coloring `Φ`. -/
def NoShortBichromaticCycle {Q : ℕ} (g : ℕ) (Φ : G.edgeSet → Option (Fin Q)) : Prop :=
  ∀ {w : V} (p : G.Walk w w), p.IsCycle → p.length < g →
    ∀ c₁ c₂ : Fin Q, ∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧
      Φ e ≠ some c₁ ∧ Φ e ≠ some c₂

/-- Colors missing at both endpoints of edge `e` under partial coloring `Φ`. -/
noncomputable def commonMissingColors {Q : ℕ}
    (Φ : G.edgeSet → Option (Fin Q)) (e : G.edgeSet) : Finset (Fin Q) := by
  classical
  exact Finset.univ.filter fun c =>
    ∀ e' : G.edgeSet, (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) → Φ e' ≠ some c

/-- Color `c` is individually legal at blank edge `e` under `Φ` if it is common missing
and setting `Φ[e ↦ some c]` creates no bichromatic cycle shorter than `g`. -/
def IndividuallyLegal {Q : ℕ} (g : ℕ) (Φ : G.edgeSet → Option (Fin Q))
    (e : G.edgeSet) (c : Fin Q) : Prop :=
  c ∈ commonMissingColors G Φ e ∧
    NoShortBichromaticCycle G g (Function.update Φ e (some c))

/-- Number of edges incident to `v` that are blank under partial coloring `Φ`. -/
noncomputable def blankDegreeOf {Q : ℕ} (Φ : G.edgeSet → Option (Fin Q)) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V) ∧ Φ e = none)).card

/-- Number of edges incident to `v` colored under `Φ`. -/
noncomputable def coloredDegreeOf {Q : ℕ} (Φ : G.edgeSet → Option (Fin Q)) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun e : G.edgeSet => v ∈ (e : Sym2 V) ∧ (Φ e).isSome)).card

/-- Mark-based certificate at edge `e` (Lemma 6): there exist at least `sMin * Q` colors
carrying no incident marks at endpoints of `e` and no alternating marked `u,v`-path of
odd length `2h - 1` with `2h ∈ J`. -/
def MarkCertificate (p : Params) (D : ℕ) (sMin : ℝ)
    (ω : TapeSpace G (p.Q D) p.R p.rLoc) (e : G.edgeSet) : Prop :=
  ∃ C : Finset (Fin (p.Q D)),
    sMin * (p.Q D : ℝ) ≤ (C.card : ℝ) ∧
    ∀ c ∈ C,
      (∀ e' : G.edgeSet, (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) →
        ¬ tapeMark G ω (e', c)) ∧
      (∀ {u v : V}, e.1 = s(u, v) →
        ∀ (w : G.Walk u v), w.IsPath → w.length + 1 ∈ p.J →
        ∀ a : Fin (p.Q D),
          ¬ (∀ i : Fin w.edges.length,
              let ei : G.edgeSet := ⟨w.edges.get i, w.edges_subset_edgeSet (List.get_mem _ i)⟩
              tapeMark G ω (ei, if i.1 % 2 = 0 then a else c)))

/-- Good event `G` around root `u` of radius `ℓ` (Theorem 2 & Section 5.2). -/
def GoodEvent (p : Params) (D : ℕ) (sMin : ℝ) (u : V) (ℓ : ℕ) :
    Set (TapeSpace G (p.Q D) p.R p.rLoc) :=
  { ω |
    GoodListsInBall G p D u ℓ (tapeSample G ω) ∧
    (∀ v : V, InVertexBall G u ℓ v →
      (blankDegreeOf G (tapePhi G p D ω) v : ℝ) ≤ p.γ * (D : ℝ)) ∧
    (∀ v : V, InVertexBall G u ℓ v → ∀ i ≤ p.R,
      |((coloredDegreeOf G
          (partialColoringAt G p.J (tapePruned G p D ω) (tapeRaw G ω) (tapeKeep G ω) i) v : ℝ)) -
        (G.degree v : ℝ) * p.τAt i| ≤ (p.ζ + p.ξ) * (D : ℝ)) ∧
    (∀ e : G.edgeSet, EdgeInBall G u ℓ e → MarkCertificate G p D sMin ω e) }

/-- Edge set `E` forms a bichromatic simple cycle in `Φ` with colors `c₁ ≠ c₂`. -/
def IsBichromaticCycleEdges {Q : ℕ} (Φ : G.edgeSet → Option (Fin Q))
    (E : Finset G.edgeSet) (c₁ c₂ : Fin Q) : Prop :=
  c₁ ≠ c₂ ∧ ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧
    E = (Finset.univ.filter fun e : G.edgeSet => (e : Sym2 V) ∈ p.edges) ∧
    ∀ e ∈ E, Φ e = some c₁ ∨ Φ e = some c₂

/-- Bichromatic simple cycles of length in `[g, L]` through vertex `u` in `Φ`. -/
noncomputable def intermedCyclesAt {Q : ℕ} (g L : ℕ)
    (Φ : G.edgeSet → Option (Fin Q)) (u : V) : Finset (Finset G.edgeSet) := by
  classical
  exact Finset.univ.filter fun E =>
    g ≤ E.card ∧ E.card ≤ L ∧
    (∃ e ∈ E, u ∈ (e : Sym2 V)) ∧
    (∃ c₁ c₂ : Fin Q, IsBichromaticCycleEdges G Φ E c₁ c₂)

/-- `Z_u`: number of intermediate bichromatic cycles through `u` of lengths `∈ [g, L]`. -/
noncomputable def ZCount {Q : ℕ} (g L : ℕ)
    (Φ : G.edgeSet → Option (Fin Q)) (u : V) : ℕ :=
  (intermedCyclesAt G g L Φ u).card

/-- `IsSquareArm Φ u v a x y` asserts `(x, y)` is the opposite edge of a square
whose side arms `ux` and `vy` are both colored `a` in `Φ`. -/
def IsSquareArm {Q : ℕ} (Φ : G.edgeSet → Option (Fin Q))
    (u v : V) (a : Fin Q) (x y : V) : Prop :=
  u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y ∧ x ≠ y ∧
  (∃ hux : G.Adj u x, Φ ⟨s(u, x), hux⟩ = some a) ∧
  (∃ hvy : G.Adj v y, Φ ⟨s(v, y), hvy⟩ = some a) ∧
  G.Adj x y

/-- `W_0(u, v)`: side colors `a` whose opposite edge `xy` is blank in `Φ`. -/
noncomputable def W0Count {Q : ℕ} (Φ : G.edgeSet → Option (Fin Q)) (u v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : Fin Q =>
    ∃ x y : V, ∃ hxy : G.Adj x y,
      IsSquareArm G Φ u v a x y ∧ Φ ⟨s(x, y), hxy⟩ = none).card

/-- `W_*(u, v)`: side colors `a` whose opposite edge `xy` lies on an intermediate
bichromatic cycle of length `∈ [g, L]` avoiding color `a`. -/
noncomputable def WStarCount {Q : ℕ} (g L : ℕ)
    (Φ : G.edgeSet → Option (Fin Q)) (u v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : Fin Q =>
    ∃ x y : V, ∃ hxy : G.Adj x y,
      IsSquareArm G Φ u v a x y ∧
      ∃ E : Finset G.edgeSet, ∃ c₁ c₂ : Fin Q,
        g ≤ E.card ∧ E.card ≤ L ∧
        ⟨s(x, y), hxy⟩ ∈ E ∧
        c₁ ≠ a ∧ c₂ ≠ a ∧
        IsBichromaticCycleEdges G Φ E c₁ c₂).card

/-- `W_1(u, v)`: side colors `a` whose opposite edge `xy` lies on any intermediate
bichromatic cycle of length `∈ [g, L]` in `Φ`. -/
noncomputable def W1Count {Q : ℕ} (g L : ℕ)
    (Φ : G.edgeSet → Option (Fin Q)) (u v : V) : ℕ := by
  classical
  exact (Finset.univ.filter fun a : Fin Q =>
    ∃ x y : V, ∃ hxy : G.Adj x y,
      IsSquareArm G Φ u v a x y ∧
      ∃ E : Finset G.edgeSet, ∃ c₁ c₂ : Fin Q,
        g ≤ E.card ∧ E.card ≤ L ∧
        ⟨s(x, y), hxy⟩ ∈ E ∧
        IsBichromaticCycleEdges G Φ E c₁ c₂).card

end EventsAndCounts

end AECC
