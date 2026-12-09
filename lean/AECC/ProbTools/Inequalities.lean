import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# Elementary Real Inequalities for AECC

Standalone real-analytic and combinatorial inequalities needed throughout the AECC formalization:
- `neg_two_mul_le_log_one_sub`: `Real.log (1 - u) ≥ -2 * u` for `0 ≤ u ≤ 1 / 2`.
- `exp_neg_two_mul_le_one_sub`: `Real.exp (-2 * u) ≤ 1 - u` for `0 ≤ u ≤ 1 / 2`.
- `one_sub_le_exp_neg`: `1 - u ≤ Real.exp (-u)`.
- `factorial_ge_div_exp_pow`: `((n : ℝ) / Real.exp 1) ^ n ≤ (n ! : ℝ)`.
- `pow_div_factorial_le_exp_div_pow`: `x ^ n / (n ! : ℝ) ≤ (Real.exp 1 * x / n) ^ n`.
- `exp_neg_le_one_sub_add_half_sq`: `Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2` for `0 ≤ δ`.
- `chernoff_upper_exponent_ineq`: `δ ^ 2 / (2 + δ) ≤ (1 + δ) * Real.log (1 + δ) - δ` for `0 ≤ δ`.
- `one_sub_mul_le_pow` & `one_sub_sum_le_prod`: Bernoulli inequalities.
- `hoeffding_lemma_real`: `-u * p + Real.log (1 - p + p * Real.exp u) ≤ u ^ 2 / 8` for `0 ≤ p ≤ 1`.
-/

namespace AECC.ProbTools

open Real

/-- `1 - u ≤ exp (-u)` for all real `u`. -/
lemma one_sub_le_exp_neg (u : ℝ) : 1 - u ≤ Real.exp (-u) :=
  Real.one_sub_le_exp_neg u

/-- `u + 1 ≤ exp u` for all real `u`. -/
lemma add_one_le_exp (u : ℝ) : u + 1 ≤ Real.exp u :=
  Real.add_one_le_exp u

/-- `log (1 - u) ≥ -2 * u` for `0 ≤ u ≤ 1 / 2` (used in Lemma `lem:marginal` and Lemma `lem:legal`). -/
lemma neg_two_mul_le_log_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    -2 * u ≤ Real.log (1 - u) := by
  have h1u_pos : 0 < 1 - u := by linarith
  have h1u_ge : (1 / 2 : ℝ) ≤ 1 - u := by linarith
  have hlog : Real.log ((1 - u)⁻¹) ≤ (1 - u)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.2 h1u_pos)
  rw [Real.log_inv] at hlog
  have hdiv : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    have hrewrite : (1 - u)⁻¹ - 1 = u / (1 - u) := by
      field_simp
      ring
    rw [hrewrite, div_le_iff₀ h1u_pos]
    nlinarith
  linarith

/-- Exponentiated form: `exp (-2 * u) ≤ 1 - u` for `0 ≤ u ≤ 1 / 2`. -/
lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1u_pos : 0 < 1 - u := by linarith
  calc
    Real.exp (-2 * u) ≤ Real.exp (Real.log (1 - u)) :=
      Real.exp_le_exp.2 (neg_two_mul_le_log_one_sub hu0 hu1)
    _ = 1 - u := Real.exp_log h1u_pos

/-- Product form: if `0 ≤ a i ≤ 1 / 2` on `s`, then
`exp (-2 * ∑ i ∈ s, a i) ≤ ∏ i ∈ s, (1 - a i)`. -/
lemma exp_neg_two_mul_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1 / 2) :
    Real.exp (-2 * ∑ i ∈ s, a i) ≤ ∏ i ∈ s, (1 - a i) := by
  have hexp : Real.exp (-2 * ∑ i ∈ s, a i) = ∏ i ∈ s, Real.exp (-2 * a i) := by
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hexp]
  exact Finset.prod_le_prod₀ (fun i _ => (Real.exp_pos _).le)
    fun i hi => exp_neg_two_mul_le_one_sub (ha0 i hi) (ha1 i hi)

/-- Factorial lower bound `n! ≥ (n / e)^n`. -/
lemma factorial_ge_div_exp_pow (n : ℕ) : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  have hsum : (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp (n : ℝ) := by
    have hmem : n ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_self n)
    calc
      (n : ℝ) ^ n / (n.factorial : ℝ) ≤ ∑ i ∈ Finset.range (n + 1), (n : ℝ) ^ i / (i.factorial : ℝ) := by
        refine Finset.single_le_sum (f := fun i => (n : ℝ) ^ i / (i.factorial : ℝ))
          (fun i _ => by positivity) hmem
      _ ≤ Real.exp (n : ℝ) := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg n) (n + 1)
  have hexp_n : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
    rw [← Real.exp_nat_mul]
    simp
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos n)
  have he_pos : (0 : ℝ) < (Real.exp 1) ^ n := pow_pos (Real.exp_pos 1) n
  rw [div_pow, div_le_iff₀ he_pos]
  rw [hexp_n, div_le_iff₀ hfac_pos] at hsum
  linarith

/-- Stirling-free tail bound `x^n / n! ≤ (e * x / n)^n` for `x ≥ 0` and `n ≥ 1`. -/
lemma pow_div_factorial_le_exp_div_pow {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    x ^ n / (n.factorial : ℝ) ≤ (Real.exp 1 * x / (n : ℝ)) ^ n := by
  have hfac : ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := factorial_ge_div_exp_pow n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hbase_pos : 0 < ((n : ℝ) / Real.exp 1) ^ n :=
    pow_pos (div_pos hn_pos (Real.exp_pos 1)) n
  have hrewrite : (Real.exp 1 * x / (n : ℝ)) ^ n = x ^ n / ((n : ℝ) / Real.exp 1) ^ n := by
    rw [div_pow, mul_pow, div_pow]
    field_simp
  rw [hrewrite]
  exact div_le_div_of_nonneg_left (pow_nonneg hx n) hbase_pos hfac

/-- Quadratic upper bound `exp (-δ) ≤ 1 - δ + δ ^ 2 / 2` for `δ ≥ 0` (used in Lower Chernoff). -/
lemma exp_neg_le_one_sub_add_half_sq {δ : ℝ} (hδ : 0 ≤ δ) :
    Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
  let g : ℝ → ℝ := fun t => 1 - t + t ^ 2 / 2 - Real.exp (-t)
  let g' : ℝ → ℝ := fun t => -1 + t + Real.exp (-t)
  have hg_deriv : ∀ t, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => 1 - s + s ^ 2 / 2) (-1 + t) t := by
      have ha : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      have hb : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
        have hsq := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        convert hsq using 1
        ring
      simpa using ha.fun_add hb
    have h2 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    have h3 := h1.fun_sub h2
    convert h3 using 1
    dsimp [g']
    ring
  have hg'_nonneg : ∀ t, 0 ≤ g' t := by
    intro t
    have h := Real.one_sub_le_exp_neg t
    linarith
  have hg_mono : Monotone g := monotone_of_hasDerivAt_nonneg hg_deriv hg'_nonneg
  have hg0 : g 0 = 0 := by simp [g]
  have hle : g 0 ≤ g δ := hg_mono hδ
  rw [hg0] at hle
  dsimp [g] at hle
  linarith

/-- Lower bound for Upper Chernoff exponent:
`δ ^ 2 / (2 + δ) ≤ (1 + δ) * log (1 + δ) - δ` for all `δ ≥ 0`. -/
lemma chernoff_upper_exponent_ineq {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 / (2 + δ) ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  let h : ℝ → ℝ := fun t => (1 + t) * Real.log (1 + t) - t - t ^ 2 / (2 + t)
  let h' : ℝ → ℝ := fun t => Real.log (1 + t) - (4 * t + t ^ 2) / (2 + t) ^ 2
  let h'' : ℝ → ℝ := fun t => 1 / (1 + t) - 8 / (2 + t) ^ 3
  have hh'_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt h' (h'' t) (interior (Set.Ici (0 : ℝ))) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : (0 : ℝ) < t := ht
    have h1t : 1 + t ≠ 0 := by linarith
    have h2t : 2 + t ≠ 0 := by linarith
    have ha : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log h1t
    have hb_num : HasDerivAt (fun s : ℝ => 4 * s + s ^ 2) (4 + 2 * t) t := by
      have h4 : HasDerivAt (fun s : ℝ => 4 * s) 4 t := by
        simpa using (hasDerivAt_id t).const_mul 4
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      exact h4.add hsq
    have hb_den : HasDerivAt (fun s : ℝ => (2 + s) ^ 2) (2 * (2 + t)) t := by
      have h2s : HasDerivAt (fun s : ℝ => 2 + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add 2
      have hpow := h2s.fun_pow 2
      convert hpow using 1
      ring
    have hb : HasDerivAt (fun s : ℝ => (4 * s + s ^ 2) / (2 + s) ^ 2)
        (((4 + 2 * t) * (2 + t) ^ 2 - (4 * t + t ^ 2) * (2 * (2 + t))) / ((2 + t) ^ 2) ^ 2) t :=
      hb_num.fun_div hb_den (pow_ne_zero 2 h2t)
    have hb_simp :
        (((4 + 2 * t) * (2 + t) ^ 2 - (4 * t + t ^ 2) * (2 * (2 + t))) / ((2 + t) ^ 2) ^ 2) =
        8 / (2 + t) ^ 3 := by
      field_simp [h2t]
      ring
    rw [hb_simp] at hb
    exact (ha.fun_sub hb).hasDerivWithinAt
  have hh''_nonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ h'' t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : (0 : ℝ) < t := Set.mem_Ioi.1 ht
    have h1t_pos : 0 < 1 + t := by linarith
    have h2t_pos : 0 < 2 + t := by linarith
    dsimp [h'']
    rw [sub_nonneg, div_le_div_iff₀ (pow_pos h2t_pos 3) h1t_pos]
    have hpoly : (2 + t) ^ 3 - 8 * (1 + t) = 4 * t + 6 * t ^ 2 + t ^ 3 := by ring
    have hpow3 : 0 ≤ t ^ 3 := pow_nonneg ht0.le 3
    nlinarith [sq_nonneg t]
  have hh'_cont : ContinuousOn h' (Set.Ici (0 : ℝ)) := by
    intro t ht
    have h1t : 1 + t ≠ 0 := by linarith [Set.mem_Ici.1 ht]
    have h2t : 2 + t ≠ 0 := by linarith [Set.mem_Ici.1 ht]
    refine ContinuousAt.continuousWithinAt ?_
    exact (Real.continuousAt_log h1t).comp (continuousAt_const.add continuousAt_id) |>.sub
      (((continuousAt_const.mul continuousAt_id).add (continuousAt_id.pow 2)).div
        ((continuousAt_const.add continuousAt_id).pow 2) (pow_ne_zero 2 h2t))
  have hh'_mono : MonotoneOn h' (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hh'_cont hh'_deriv hh''_nonneg
  have hh'_nonneg : ∀ t ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ h' t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : (0 : ℝ) < t := Set.mem_Ioi.1 ht
    have h0 : h' 0 = 0 := by simp [h']
    have := hh'_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht0.le ht0.le
    linarith
  have hh_deriv : ∀ t ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt h (h' t) (interior (Set.Ici (0 : ℝ))) t := by
    intro t ht
    rw [interior_Ici] at ht
    have ht0 : (0 : ℝ) < t := Set.mem_Ioi.1 ht
    have h1t : 1 + t ≠ 0 := by linarith
    have h2t : 2 + t ≠ 0 := by linarith
    have ha1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    have ha2 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [one_div] using ha1.log h1t
    have ha : HasDerivAt (fun s : ℝ => (1 + s) * Real.log (1 + s))
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := ha1.fun_mul ha2
    have ha_simp : 1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t)) = Real.log (1 + t) + 1 := by
      field_simp [h1t]
    rw [ha_simp] at ha
    have hb := ha.fun_sub (hasDerivAt_id t)
    have hc_den : HasDerivAt (fun s : ℝ => 2 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 2
    have hc : HasDerivAt (fun s : ℝ => s ^ 2 / (2 + s))
        ((2 * t * (2 + t) - t ^ 2 * 1) / (2 + t) ^ 2) t := by
      have hc' := (hasDerivAt_pow 2 t).fun_div hc_den h2t
      convert hc' using 1
      ring
    have hc_simp : (2 * t * (2 + t) - t ^ 2 * 1) / (2 + t) ^ 2 =
        (4 * t + t ^ 2) / (2 + t) ^ 2 := by ring
    rw [hc_simp] at hc
    have htot := hb.fun_sub hc
    have htot_simp : Real.log (1 + t) + 1 - 1 - (4 * t + t ^ 2) / (2 + t) ^ 2 = h' t := by
      dsimp [h']
      ring
    rw [htot_simp] at htot
    exact htot.hasDerivWithinAt
  have hh_cont : ContinuousOn h (Set.Ici (0 : ℝ)) := by
    intro t ht
    have h1t : 1 + t ≠ 0 := by linarith [Set.mem_Ici.1 ht]
    have h2t : 2 + t ≠ 0 := by linarith [Set.mem_Ici.1 ht]
    refine ContinuousAt.continuousWithinAt ?_
    exact (((continuousAt_const.add continuousAt_id).mul
      ((Real.continuousAt_log h1t).comp (continuousAt_const.add continuousAt_id))).sub
        continuousAt_id).sub
      ((continuousAt_id.pow 2).div (continuousAt_const.add continuousAt_id) h2t)
  have hh_mono : MonotoneOn h (Set.Ici (0 : ℝ)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hh_cont hh_deriv hh'_nonneg
  have hh0 : h 0 = 0 := by simp [h]
  have hle : h 0 ≤ h δ := hh_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hδ hδ
  rw [hh0] at hle
  dsimp [h] at hle
  linarith

/-- Bernoulli's inequality for `(1 - a) ^ n`: `1 - n * a ≤ (1 - a) ^ n` when `0 ≤ a ≤ 1`. -/
lemma one_sub_mul_le_pow {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * a ≤ (1 - a) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_pow ha0 ha1 n
    have h1a : 0 ≤ 1 - a := by linarith
    calc
      1 - ((n + 1 : ℕ) : ℝ) * a = 1 - (n : ℝ) * a - a := by push_cast; ring
      _ ≤ (1 - (n : ℝ) * a) * (1 - a) := by
        nlinarith [sq_nonneg a]
      _ ≤ (1 - a) ^ n * (1 - a) := mul_le_mul_of_nonneg_right ih h1a
      _ = (1 - a) ^ (n + 1) := by rw [pow_succ]

/-- Product Bernoulli inequality: `1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i)`
whenever `0 ≤ a i ≤ 1` on `s`. -/
lemma one_sub_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {a : ι → ℝ}
    (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have ha0' : ∀ i ∈ s, 0 ≤ a i := fun i hi => ha0 i (Finset.mem_insert_of_mem hi)
    have ha1' : ∀ i ∈ s, a i ≤ 1 := fun i hi => ha1 i (Finset.mem_insert_of_mem hi)
    have hxs0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hxs1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    have h1x : 0 ≤ 1 - a x := by linarith
    have hs_sum : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg ha0'
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    calc
      1 - (a x + ∑ i ∈ s, a i) ≤ (1 - a x) * (1 - ∑ i ∈ s, a i) := by nlinarith
      _ ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) := mul_le_mul_of_nonneg_left (ih ha0' ha1') h1x

/-- Scalar Hoeffding lemma:
`-u * p + log (1 - p + p * exp u) ≤ u ^ 2 / 8` for `0 ≤ p ≤ 1` and all `u : ℝ`. -/
lemma hoeffding_lemma_real {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℝ) :
    -u * p + Real.log (1 - p + p * Real.exp u) ≤ u ^ 2 / 8 := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · simp; positivity
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt
  · simp [Real.log_exp]; positivity
  have hden_pos : ∀ t : ℝ, 0 < 1 - p + p * Real.exp t := fun t => by
    have h1 : 0 < 1 - p := by linarith
    have h2 : 0 < p * Real.exp t := mul_pos hp_pos (Real.exp_pos t)
    linarith
  let φ : ℝ → ℝ := fun t => t ^ 2 / 8 - (-t * p + Real.log (1 - p + p * Real.exp t))
  let φ' : ℝ → ℝ := fun t => t / 4 + p - (p * Real.exp t) / (1 - p + p * Real.exp t)
  let φ'' : ℝ → ℝ := fun t =>
    1 / 4 - (p * (1 - p) * Real.exp t) / (1 - p + p * Real.exp t) ^ 2
  have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := by
    intro t
    have hD_pos : 0 < 1 - p + p * Real.exp t := hden_pos t
    have hD_ne : 1 - p + p * Real.exp t ≠ 0 := hD_pos.ne'
    have h1 : HasDerivAt (fun s : ℝ => s / 4 + p) (1 / 4) t := by
      simpa using ((hasDerivAt_id t).div_const 4).add_const p
    have hnum : HasDerivAt (fun s : ℝ => p * Real.exp s) (p * Real.exp t) t :=
      (Real.hasDerivAt_exp t).const_mul p
    have hden : HasDerivAt (fun s : ℝ => 1 - p + p * Real.exp s) (p * Real.exp t) t := by
      simpa using hnum.const_add (1 - p)
    have hq : HasDerivAt (fun s : ℝ => (p * Real.exp s) / (1 - p + p * Real.exp s))
        ((p * Real.exp t * (1 - p + p * Real.exp t) - p * Real.exp t * (p * Real.exp t)) /
          (1 - p + p * Real.exp t) ^ 2) t :=
      hnum.div hden hD_ne
    have hq_simp :
        (p * Real.exp t * (1 - p + p * Real.exp t) - p * Real.exp t * (p * Real.exp t)) /
          (1 - p + p * Real.exp t) ^ 2 =
        (p * (1 - p) * Real.exp t) / (1 - p + p * Real.exp t) ^ 2 := by
      ring
    rw [hq_simp] at hq
    exact h1.sub hq
  have hφ''_nonneg : ∀ t : ℝ, 0 ≤ φ'' t := by
    intro t
    have hD_pos : 0 < 1 - p + p * Real.exp t := hden_pos t
    have hD_ne : 1 - p + p * Real.exp t ≠ 0 := hD_pos.ne'
    dsimp [φ'']
    have hsq : 0 ≤ (1 - p - p * Real.exp t) ^ 2 := sq_nonneg _
    rw [sub_nonneg, div_le_div_iff₀ (pow_pos hD_pos 2) (by norm_num : (0 : ℝ) < 4)]
    nlinarith
  have hφ'_mono : Monotone φ' := monotone_of_hasDerivAt_nonneg hφ'_deriv hφ''_nonneg
  have hφ'0 : φ' 0 = 0 := by
    dsimp [φ']
    simp
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hD_ne : 1 - p + p * Real.exp t ≠ 0 := (hden_pos t).ne'
    have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 8) (t / 4) t := by
      have := (hasDerivAt_pow 2 t).div_const 8
      convert this using 1
      ring
    have h2 : HasDerivAt (fun s : ℝ => -s * p) (-p) t := by
      have := (hasDerivAt_neg t).mul_const p
      convert this using 1
      ring
    have hden : HasDerivAt (fun s : ℝ => 1 - p + p * Real.exp s) (p * Real.exp t) t := by
      simpa using ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p)
    have h3 : HasDerivAt (fun s : ℝ => Real.log (1 - p + p * Real.exp s))
        ((p * Real.exp t) / (1 - p + p * Real.exp t)) t := by
      simpa [div_eq_mul_inv, mul_comm] using hden.log hD_ne
    have htot := h1.fun_sub (h2.fun_add h3)
    convert htot using 1
    dsimp [φ']
    ring
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ_nonneg : 0 ≤ φ u := by
    rcases le_total 0 u with hu | hu
    · have hmono : MonotoneOn φ (Set.Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hφ_deriv t).hasDerivWithinAt)
          (fun t ht => by
            rw [interior_Ici] at ht
            rw [← hφ'0]
            exact hφ'_mono (Set.mem_Ioi.1 ht).le)
      simpa [hφ0] using hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hu hu
    · have hanti : AntitoneOn φ (Set.Iic 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
          (fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt)
          (fun t _ => (hφ_deriv t).hasDerivWithinAt)
          (fun t ht => by
            rw [interior_Iic] at ht
            rw [← hφ'0]
            exact hφ'_mono (Set.mem_Iio.1 ht).le)
      simpa [hφ0] using hanti hu (by simp : (0 : ℝ) ∈ Set.Iic 0) hu
  dsimp [φ] at hφ_nonneg
  linarith

end AECC.ProbTools
