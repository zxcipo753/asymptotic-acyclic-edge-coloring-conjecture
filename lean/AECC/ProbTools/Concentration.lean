import AECC.ProbTools.Basic
import AECC.ProbTools.Inequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Concentration and Moment Tail Inequalities on Finite Probability Spaces

Provides Markov's inequality, falling-factorial concentration, upper & lower Chernoff bounds
(for arbitrary mutually independent `[0, 1]`-valued random variables, plus binomial specializations),
the `(e * μ / b) ^ b` Poisson-binomial tail, and Hoeffding's inequality for independent bounded
random variables (`0 ≤ Y ≤ M`).
-/

namespace AECC.ProbTools

open scoped BigOperators

section Markov

variable {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)

/-- **Markov's inequality** (`t ≤ X`): `t * Pr(t ≤ X) ≤ E[X]` for `X ≥ 0` and `0 ≤ t`. -/
theorem markov_le (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) {t : ℝ} (_ht : 0 ≤ t) :
    t * μ.probOf {ω | t ≤ X ω} ≤ μ.expect X := by
  classical
  have h1 : μ.expect (fun ω => t * FinDist.ind {ω' | t ≤ X ω'} ω) ≤ μ.expect X := by
    refine μ.expect_mono fun ω => ?_
    by_cases hω : t ≤ X ω
    · simpa [FinDist.ind_apply_mem (A := {ω' | t ≤ X ω'}) hω] using hω
    · rw [FinDist.ind_apply_notMem (A := {ω' | t ≤ X ω'}) hω, mul_zero]
      exact hX ω
  rw [μ.expect_const_mul, μ.expect_ind] at h1
  exact h1

/-- Division form of Markov's inequality for `0 < t`. -/
theorem probOf_ge_le_expect_div (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) {t : ℝ} (ht : 0 < t) :
    μ.probOf {ω | t ≤ X ω} ≤ μ.expect X / t :=
  (le_div_iff₀' ht).2 (markov_le μ X hX ht.le)

/-- Strict Markov's inequality (`t < X`): `t * Pr(t < X) ≤ E[X]` for `X ≥ 0` and `0 ≤ t`. -/
theorem markov_lt (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) {t : ℝ} (ht : 0 ≤ t) :
    t * μ.probOf {ω | t < X ω} ≤ μ.expect X := by
  have hsub : {ω | t < X ω} ⊆ {ω | t ≤ X ω} := fun _ (h : t < X _) => le_of_lt h
  exact (mul_le_mul_of_nonneg_left (μ.probOf_mono hsub) ht).trans (markov_le μ X hX ht)

/-- Strict division form of Markov's inequality for `0 < t`. -/
theorem probOf_gt_le_expect_div (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) {t : ℝ} (ht : 0 < t) :
    μ.probOf {ω | t < X ω} ≤ μ.expect X / t :=
  (le_div_iff₀' ht).2 (markov_lt μ X hX ht.le)

/-- Markov's inequality for `ℕ`-valued random variables (`t ≤ X`). -/
theorem markov_nat_le (X : Ω → ℕ) {t : ℝ} (ht : 0 < t) :
    μ.probOf {ω | t ≤ (X ω : ℝ)} ≤ μ.expect (fun ω => (X ω : ℝ)) / t :=
  probOf_ge_le_expect_div μ (fun ω => (X ω : ℝ)) (fun ω => Nat.cast_nonneg (X ω)) ht

/-- Markov's inequality for `ℕ`-valued random variables (`t < X`). -/
theorem markov_nat_lt (X : Ω → ℕ) {t : ℝ} (ht : 0 < t) :
    μ.probOf {ω | t < (X ω : ℝ)} ≤ μ.expect (fun ω => (X ω : ℝ)) / t :=
  probOf_gt_le_expect_div μ (fun ω => (X ω : ℝ)) (fun ω => Nat.cast_nonneg (X ω)) ht

end Markov

section FallingFactorial

private lemma descFactorial_le_pow (n l : ℕ) : (n.descFactorial l : ℝ) ≤ (n : ℝ) ^ l := by
  induction l with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.cast_mul, pow_succ']
    have hk : ((n - k : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (Nat.sub_le n k)
    exact mul_le_mul hk ih (Nat.cast_nonneg _) (Nat.cast_nonneg _)

private lemma sub_pow_le_descFactorial :
    ∀ (k l m : ℕ), k ≤ l → l ≤ m → ((m - l : ℝ)) ^ k ≤ (m.descFactorial k : ℝ)
  | 0, _, _, _, _ => by simp
  | k + 1, l, m, hkl, hlm => by
    have hk_le : k ≤ l := Nat.le_of_succ_le hkl
    have ih := sub_pow_le_descFactorial k l m hk_le hlm
    have hk_lt_m : k < m := lt_of_lt_of_le hkl hlm
    have hsub_nonneg : (0 : ℝ) ≤ (m : ℝ) - l := sub_nonneg.2 (Nat.cast_le.2 hlm)
    have hfactor : (m : ℝ) - l ≤ ((m - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk_lt_m.le]
      have hkl' : (k : ℝ) ≤ l := Nat.cast_le.2 hk_le
      linarith
    rw [pow_succ', Nat.descFactorial_succ, Nat.cast_mul]
    exact mul_le_mul hfactor ih (pow_nonneg hsub_nonneg k) (Nat.cast_nonneg _)

private lemma real_sub_pow_le_descFactorial {m l : ℕ} {t : ℝ} (hlm : t ≤ (m : ℝ))
    (hlt : (l : ℝ) ≤ t) :
    (t - (l : ℝ)) ^ l ≤ (m.descFactorial l : ℝ) := by
  have hl_le_m : l ≤ m := by
    exact_mod_cast (hlt.trans hlm)
  have h1 : t - (l : ℝ) ≤ (m : ℝ) - (l : ℝ) := by linarith
  have h0 : 0 ≤ t - (l : ℝ) := sub_nonneg.2 hlt
  calc
    (t - (l : ℝ)) ^ l ≤ ((m : ℝ) - (l : ℝ)) ^ l := pow_le_pow_left₀ h0 h1 l
    _ ≤ (m.descFactorial l : ℝ) := sub_pow_le_descFactorial l l m le_rfl hl_le_m

section ClassicalCount
open Classical

/-- Count of indices in `s` satisfying predicate `E i ω`. -/
noncomputable def countPred {ι Ω : Type*} (s : Finset ι) (E : ι → Ω → Prop) (ω : Ω) : ℕ :=
  (s.filter (fun i => E i ω)).card

end ClassicalCount

/-- Combinatorial identity: the `l`-th falling factorial of `countPred s E ω` equals
the sum of indicators over injective `l`-tuples `Fin l ↪ {i // i ∈ s}`. -/
theorem descFactorial_card_filter_eq_sum {ι Ω : Type*} (s : Finset ι)
    (E : ι → Ω → Prop) (l : ℕ) (ω : Ω) :
    ((countPred s E ω).descFactorial l : ℝ) =
      ∑ f : Fin l ↪ {i // i ∈ s}, FinDist.ind {ω' | ∀ j, E (f j).1 ω'} ω := by
  classical
  let sω := Finset.filter (fun i => E i ω) s
  let e : (Fin l ↪ {i // i ∈ sω}) ≃ {f : Fin l ↪ {i // i ∈ s} // ∀ j, E (f j).1 ω} :=
    { toFun := fun g =>
        ⟨⟨fun j => ⟨(g j).1, (Finset.mem_filter.1 (g j).2).1⟩,
          fun a b h => g.injective (Subtype.ext (by
            have hval := congrArg Subtype.val h
            simpa using hval))⟩,
          fun j => (Finset.mem_filter.1 (g j).2).2⟩
      invFun := fun g =>
        ⟨fun j => ⟨(g.1 j).1, Finset.mem_filter.2 ⟨(g.1 j).2, g.2 j⟩⟩,
          fun a b h => g.1.injective (Subtype.ext (by
            have hval := congrArg Subtype.val h
            simpa using hval))⟩
      left_inv := fun g => by ext j; rfl
      right_inv := fun g => by ext j; rfl }
  have hcard :
      sω.card.descFactorial l =
        (Finset.univ.filter (fun f : Fin l ↪ {i // i ∈ s} => ∀ j, E (f j).1 ω)).card := by
    calc
      sω.card.descFactorial l = Fintype.card (Fin l ↪ {i // i ∈ sω}) := by
        rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin]
      _ = Fintype.card {f : Fin l ↪ {i // i ∈ s} // ∀ j, E (f j).1 ω} :=
        Fintype.card_congr e
      _ = (Finset.univ.filter (fun f : Fin l ↪ {i // i ∈ s} => ∀ j, E (f j).1 ω)).card := by
        rw [Fintype.card_subtype]
  have hfilter :
      ((Finset.univ.filter (fun f : Fin l ↪ {i // i ∈ s} => ∀ j, E (f j).1 ω)).card : ℝ) =
        ∑ f : Fin l ↪ {i // i ∈ s}, FinDist.ind {ω' | ∀ j, E (f j).1 ω'} ω := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    by_cases hf : ∀ j, E (f j).1 ω
    · simp [hf]
    · simp [hf]
  have hleft : countPred s E ω = sω.card := rfl
  rw [hleft, hcard, hfilter]

/-- Expectation of the `l`-th falling factorial of `countPred s E ω` when every
ordered injective `l`-tuple has joint probability at most `b ^ l` (`b ≥ 0`). -/
theorem expect_descFactorial_card_filter_le {ι Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (s : Finset ι) (E : ι → Ω → Prop) (l : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hjoint : ∀ f : Fin l ↪ {i // i ∈ s}, μ.probOf {ω | ∀ j, E (f j).1 ω} ≤ b ^ l) :
    μ.expect (fun ω => ((countPred s E ω).descFactorial l : ℝ)) ≤
      ((s.card : ℝ) * b) ^ l := by
  classical
  have hEq :
      (fun ω => ((countPred s E ω).descFactorial l : ℝ)) =
      fun ω => ∑ f : Fin l ↪ {i // i ∈ s}, FinDist.ind {ω' | ∀ j, E (f j).1 ω'} ω := by
    ext ω
    exact descFactorial_card_filter_eq_sum s E l ω
  rw [hEq, μ.expect_sum]
  calc
    ∑ f : Fin l ↪ {i // i ∈ s}, μ.expect (FinDist.ind {ω' | ∀ j, E (f j).1 ω'}) =
        ∑ f : Fin l ↪ {i // i ∈ s}, μ.probOf {ω' | ∀ j, E (f j).1 ω'} := by
      refine Finset.sum_congr rfl fun f _ => μ.expect_ind _
    _ ≤ ∑ _f : Fin l ↪ {i // i ∈ s}, b ^ l :=
      Finset.sum_le_sum fun f _ => hjoint f
    _ = (s.card.descFactorial l : ℝ) * b ^ l := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_coe,
        Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (s.card : ℝ) ^ l * b ^ l :=
      mul_le_mul_of_nonneg_right (descFactorial_le_pow s.card l) (pow_nonneg hb l)
    _ = ((s.card : ℝ) * b) ^ l := (mul_pow _ _ _).symm

/-- Falling-factorial Markov tail for any `ℕ`-valued random variable `X`. -/
theorem probOf_ge_le_expect_descFactorial_div {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (X : Ω → ℕ) (l : ℕ) {B t : ℝ}
    (hB : μ.expect (fun ω => ((X ω).descFactorial l : ℝ)) ≤ B) (hlt : (l : ℝ) < t) :
    μ.probOf {ω | t ≤ (X ω : ℝ)} ≤ B / (t - (l : ℝ)) ^ l := by
  have hsub_pos : 0 < t - (l : ℝ) := sub_pos.2 hlt
  have hpow_pos : 0 < (t - (l : ℝ)) ^ l := pow_pos hsub_pos l
  have hsub : {ω | t ≤ (X ω : ℝ)} ⊆ {ω | (t - (l : ℝ)) ^ l ≤ ((X ω).descFactorial l : ℝ)} := by
    intro ω hω
    exact real_sub_pow_le_descFactorial hω hlt.le
  have hmarkov :=
    probOf_ge_le_expect_div μ (fun ω => ((X ω).descFactorial l : ℝ))
      (fun ω => Nat.cast_nonneg _) hpow_pos
  exact (μ.probOf_mono hsub).trans (hmarkov.trans (div_le_div_of_nonneg_right hB hpow_pos.le))

/-- Combined falling-factorial concentration tail for `countPred s E ω` (§5.1). -/
theorem falling_factorial_card_filter_tail {ι Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (s : Finset ι) (E : ι → Ω → Prop) (l : ℕ) {b t : ℝ} (hb : 0 ≤ b) (hlt : (l : ℝ) < t)
    (hjoint : ∀ f : Fin l ↪ {i // i ∈ s}, μ.probOf {ω | ∀ j, E (f j).1 ω} ≤ b ^ l) :
    μ.probOf {ω | t ≤ (countPred s E ω : ℝ)} ≤
      ((s.card : ℝ) * b / (t - (l : ℝ))) ^ l := by
  have hexp := expect_descFactorial_card_filter_le μ s E l hb hjoint
  have htail := probOf_ge_le_expect_descFactorial_div μ (countPred s E) l hexp hlt
  rw [div_pow]
  exact htail

end FallingFactorial

section MGFHelpers

private lemma exp_mul_le_linear_of_unit {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (t : ℝ) :
    Real.exp (t * y) ≤ 1 + (Real.exp t - 1) * y := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ t)
    (show 0 ≤ 1 - y by linarith) hy0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [mul_comm] at hconv
  linarith

private lemma expect_exp_mul_le_of_unit {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    {Y : Ω → ℝ} (h0 : ∀ ω, 0 ≤ Y ω) (h1 : ∀ ω, Y ω ≤ 1) (t : ℝ) :
    μ.expect (fun ω => Real.exp (t * Y ω)) ≤ Real.exp ((Real.exp t - 1) * μ.expect Y) := by
  calc
    μ.expect (fun ω => Real.exp (t * Y ω)) ≤
        μ.expect (fun ω => 1 + (Real.exp t - 1) * Y ω) :=
      μ.expect_mono fun ω => exp_mul_le_linear_of_unit (h0 ω) (h1 ω) t
    _ = (Real.exp t - 1) * μ.expect Y + 1 := by
      rw [μ.expect_add, μ.expect_const, μ.expect_const_mul]
      ring
    _ ≤ Real.exp ((Real.exp t - 1) * μ.expect Y) :=
      Real.add_one_le_exp _

private lemma prod_expect_exp_mul_le_of_unit {Ω κ : Type*} [Fintype Ω]
    (μ : FinDist Ω) (s : Finset κ) {X : κ → Ω → ℝ}
    (hind : MutuallyIndepVars μ s X)
    (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) (h1 : ∀ i ∈ s, ∀ ω, X i ω ≤ 1) (t : ℝ) :
    μ.expect (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) ≤
      Real.exp ((Real.exp t - 1) * ∑ i ∈ s, μ.expect (X i)) := by
  have hexp_prod :
      (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) =
        fun ω => ∏ i ∈ s, Real.exp (t * X i ω) := by
    ext ω
    rw [Finset.mul_sum, Real.exp_sum]
  rw [hexp_prod, hind (fun _ x => Real.exp (t * x))]
  calc
    ∏ i ∈ s, μ.expect (fun ω => Real.exp (t * X i ω)) ≤
        ∏ i ∈ s, Real.exp ((Real.exp t - 1) * μ.expect (X i)) := by
      refine Finset.prod_le_prod₀
        (fun i _ => μ.expect_nonneg fun ω => (Real.exp_pos _).le)
        (fun i hi => expect_exp_mul_le_of_unit μ (h0 i hi) (h1 i hi) t)
    _ = Real.exp ((Real.exp t - 1) * ∑ i ∈ s, μ.expect (X i)) := by
      rw [← Real.exp_sum, Finset.mul_sum]

end MGFHelpers

section Chernoff

variable {Ω κ : Type*} [Fintype Ω] (μ : FinDist Ω)

/-- **Upper Chernoff bound (general `δ ≥ 0`)** for mutually independent `[0, 1]`-valued
random variables with `∑ E[X i] ≤ M`. -/
theorem chernoff_upper_le (s : Finset κ) {X : κ → Ω → ℝ}
    (hind : MutuallyIndepVars μ s X)
    (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) (h1 : ∀ i ∈ s, ∀ ω, X i ω ≤ 1)
    {M δ : ℝ} (hM : ∑ i ∈ s, μ.expect (X i) ≤ M) (hM0 : 0 ≤ M) (hδ : 0 ≤ δ) :
    μ.probOf {ω | (1 + δ) * M ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (- (δ ^ 2 / (2 + δ)) * M) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · simp [μ.probOf_le_one]
  let t : ℝ := Real.log (1 + δ)
  have ht_pos : 0 < t := Real.log_pos (by linarith)
  have hexpt : Real.exp t - 1 = δ := by
    dsimp [t]
    rw [Real.exp_log (by linarith)]
    ring
  have hmgf := prod_expect_exp_mul_le_of_unit μ s hind h0 h1 t
  rw [hexpt] at hmgf
  have hmgf' :
      μ.expect (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) ≤ Real.exp (δ * M) :=
    hmgf.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hM hδ))
  have hsub :
      {ω | (1 + δ) * M ≤ ∑ i ∈ s, X i ω} ⊆
        {ω | Real.exp (t * ((1 + δ) * M)) ≤ Real.exp (t * ∑ i ∈ s, X i ω)} := by
    intro ω hω
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω ht_pos.le)
  have hmarkov :=
    probOf_ge_le_expect_div μ (fun ω => Real.exp (t * ∑ i ∈ s, X i ω))
      (fun ω => (Real.exp_pos _).le) (Real.exp_pos (t * ((1 + δ) * M)))
  calc
    μ.probOf {ω | (1 + δ) * M ≤ ∑ i ∈ s, X i ω} ≤
        μ.expect (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) / Real.exp (t * ((1 + δ) * M)) :=
      (μ.probOf_mono hsub).trans hmarkov
    _ ≤ Real.exp (δ * M) / Real.exp (t * ((1 + δ) * M)) :=
      div_le_div_of_nonneg_right hmgf' (Real.exp_pos _).le
    _ = Real.exp (- M * ((1 + δ) * Real.log (1 + δ) - δ)) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [t]
      ring
    _ ≤ Real.exp (- (δ ^ 2 / (2 + δ)) * M) := by
      refine Real.exp_le_exp.2 ?_
      have hexp_ineq := chernoff_upper_exponent_ineq hδ
      nlinarith

/-- **Upper Chernoff bound (`0 ≤ δ ≤ 1` form)**: `Pr(∑ X i ≥ (1 + δ) M) ≤ exp (- δ^2 M / 3)`. -/
theorem chernoff_upper_le_one (s : Finset κ) {X : κ → Ω → ℝ}
    (hind : MutuallyIndepVars μ s X)
    (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) (h1 : ∀ i ∈ s, ∀ ω, X i ω ≤ 1)
    {M δ : ℝ} (hM : ∑ i ∈ s, μ.expect (X i) ≤ M) (hM0 : 0 ≤ M)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.probOf {ω | (1 + δ) * M ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (- δ ^ 2 * M / 3) := by
  refine (chernoff_upper_le μ s hind h0 h1 hM hM0 hδ0).trans (Real.exp_le_exp.2 ?_)
  have h2δ : (0 : ℝ) < 2 + δ := by linarith
  have h3 : 2 + δ ≤ 3 := by linarith
  have hsq : 0 ≤ δ ^ 2 * M := mul_nonneg (sq_nonneg δ) hM0
  have hdiv : δ ^ 2 / 3 ≤ δ ^ 2 / (2 + δ) :=
    div_le_div_of_nonneg_left (sq_nonneg δ) h2δ h3
  have := mul_le_mul_of_nonneg_right hdiv hM0
  linarith

/-- **Poisson-binomial `(e * M / b)^b` upper tail** (Lemma `lem:legal` & `lem:lists`):
holds for all `M ≥ 0` and `b > 0` (`b : ℝ`). -/
theorem chernoff_upper_rpow_le (s : Finset κ) {X : κ → Ω → ℝ}
    (hind : MutuallyIndepVars μ s X)
    (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) (h1 : ∀ i ∈ s, ∀ ω, X i ω ≤ 1)
    {M b : ℝ} (hM : ∑ i ∈ s, μ.expect (X i) ≤ M) (hM0 : 0 ≤ M) (hb : 0 < b) :
    μ.probOf {ω | b ≤ ∑ i ∈ s, X i ω} ≤ (Real.exp 1 * M / b) ^ b := by
  rcases le_or_gt b M with hbM | hMb
  · have hbase : 1 ≤ Real.exp 1 * M / b := by
      rw [one_le_div hb]
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    exact (μ.probOf_le_one _).trans (Real.one_le_rpow hbase hb.le)
  · rcases eq_or_lt_of_le hM0 with rfl | hM_pos
    · have hexp_nonpos : μ.expect (fun ω => ∑ i ∈ s, X i ω) ≤ 0 := by
        rw [μ.expect_sum]
        exact hM
      have hmarkov := probOf_ge_le_expect_div μ (fun ω => ∑ i ∈ s, X i ω)
        (fun ω => Finset.sum_nonneg fun i hi => h0 i hi ω) hb
      have hzero : μ.probOf {ω | b ≤ ∑ i ∈ s, X i ω} ≤ 0 :=
        hmarkov.trans (div_nonpos_of_nonpos_of_nonneg hexp_nonpos hb.le)
      have hrpow_nn : 0 ≤ (Real.exp 1 * 0 / b) ^ b := by positivity
      exact hzero.trans hrpow_nn
    · let t : ℝ := Real.log (b / M)
      have hbm : 1 < b / M := (one_lt_div hM_pos).2 hMb
      have ht_pos : 0 < t := Real.log_pos hbm
      have hexpt : Real.exp t = b / M := Real.exp_log (div_pos hb hM_pos)
      have hmgf := prod_expect_exp_mul_le_of_unit μ s hind h0 h1 t
      have hexpt_nonneg : 0 ≤ Real.exp t - 1 := by rw [hexpt]; linarith
      have hmgf' :
          μ.expect (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) ≤ Real.exp (b - M) := by
        refine hmgf.trans (Real.exp_le_exp.2 ?_)
        calc
          (Real.exp t - 1) * ∑ i ∈ s, μ.expect (X i) ≤ (Real.exp t - 1) * M :=
            mul_le_mul_of_nonneg_left hM hexpt_nonneg
          _ = b - M := by rw [hexpt]; field_simp [hM_pos.ne']
      have hsub :
          {ω | b ≤ ∑ i ∈ s, X i ω} ⊆
            {ω | Real.exp (t * b) ≤ Real.exp (t * ∑ i ∈ s, X i ω)} := by
        intro ω hω
        exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω ht_pos.le)
      have hmarkov :=
        probOf_ge_le_expect_div μ (fun ω => Real.exp (t * ∑ i ∈ s, X i ω))
          (fun ω => (Real.exp_pos _).le) (Real.exp_pos (t * b))
      have h1 :
          μ.probOf {ω | b ≤ ∑ i ∈ s, X i ω} ≤ Real.exp (- (b * t) + (b - M)) := by
        calc
          μ.probOf {ω | b ≤ ∑ i ∈ s, X i ω} ≤
              μ.expect (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) / Real.exp (t * b) :=
            (μ.probOf_mono hsub).trans hmarkov
          _ ≤ Real.exp (b - M) / Real.exp (t * b) :=
            div_le_div_of_nonneg_right hmgf' (Real.exp_pos _).le
          _ = Real.exp (- (b * t) + (b - M)) := by
            rw [← Real.exp_sub]
            congr 1
            ring
      have h2 : Real.exp (- (b * t) + (b - M)) ≤ Real.exp (b * Real.log (Real.exp 1 * M / b)) := by
        refine Real.exp_le_exp.2 ?_
        have hlog1 : Real.log (Real.exp 1 * M / b) = 1 - t := by
          dsimp [t]
          rw [Real.log_div (mul_pos (Real.exp_pos 1) hM_pos).ne' hb.ne',
            Real.log_mul (Real.exp_pos 1).ne' hM_pos.ne', Real.log_exp,
            Real.log_div hb.ne' hM_pos.ne']
          ring
        rw [hlog1]
        nlinarith
      have h3 :
          Real.exp (b * Real.log (Real.exp 1 * M / b)) = (Real.exp 1 * M / b) ^ b := by
        rw [mul_comm, ← Real.rpow_def_of_pos (div_pos (mul_pos (Real.exp_pos 1) hM_pos) hb)]
      rw [← h3]
      exact h1.trans h2

/-- Natural-exponent `(e * M / k)^k` Poisson-binomial upper tail (`0 < k`). -/
theorem chernoff_upper_pow_le (s : Finset κ) {X : κ → Ω → ℝ}
    (hind : MutuallyIndepVars μ s X)
    (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) (h1 : ∀ i ∈ s, ∀ ω, X i ω ≤ 1)
    {M : ℝ} {k : ℕ} (hM : ∑ i ∈ s, μ.expect (X i) ≤ M) (hM0 : 0 ≤ M) (hk : 0 < k) :
    μ.probOf {ω | (k : ℝ) ≤ ∑ i ∈ s, X i ω} ≤ (Real.exp 1 * M / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  simpa [Real.rpow_natCast] using
    chernoff_upper_rpow_le μ s hind h0 h1 hM hM0 hk_pos

/-- **Lower Chernoff bound**: if `M ≤ ∑ E[X i]` (`0 ≤ M`) and `0 ≤ δ ≤ 1`, then
`Pr(∑ X i ≤ (1 - δ) * M) ≤ exp (- δ ^ 2 * M / 2)`. -/
theorem chernoff_lower_le (s : Finset κ) {X : κ → Ω → ℝ}
    (hind : MutuallyIndepVars μ s X)
    (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) (h1 : ∀ i ∈ s, ∀ ω, X i ω ≤ 1)
    {M δ : ℝ} (hM : M ≤ ∑ i ∈ s, μ.expect (X i)) (hM0 : 0 ≤ M)
    (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1) :
    μ.probOf {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * M} ≤ Real.exp (- δ ^ 2 * M / 2) := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · simp [μ.probOf_le_one]
  let t : ℝ := -δ
  have hexpt_nonpos : Real.exp t - 1 ≤ 0 := by
    have hlt : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (neg_lt_zero.2 hδ_pos)
    dsimp [t]
    linarith
  have hmgf := prod_expect_exp_mul_le_of_unit μ s hind h0 h1 t
  have hexp_quad : Real.exp t - 1 ≤ -δ + δ ^ 2 / 2 := by
    dsimp [t]
    linarith [exp_neg_le_one_sub_add_half_sq hδ0]
  have hmgf' :
      μ.expect (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) ≤
        Real.exp ((-δ + δ ^ 2 / 2) * M) := by
    refine hmgf.trans (Real.exp_le_exp.2 ?_)
    calc
      (Real.exp t - 1) * ∑ i ∈ s, μ.expect (X i) ≤ (Real.exp t - 1) * M :=
        mul_le_mul_of_nonpos_left hM hexpt_nonpos
      _ ≤ (-δ + δ ^ 2 / 2) * M :=
        mul_le_mul_of_nonneg_right hexp_quad hM0
  have hsub :
      {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * M} ⊆
        {ω | Real.exp (t * ((1 - δ) * M)) ≤ Real.exp (t * ∑ i ∈ s, X i ω)} := by
    intro ω hω
    refine Real.exp_le_exp.2 ?_
    dsimp [t]
    exact mul_le_mul_of_nonpos_left hω (neg_nonpos.2 hδ0)
  have hmarkov :=
    probOf_ge_le_expect_div μ (fun ω => Real.exp (t * ∑ i ∈ s, X i ω))
      (fun ω => (Real.exp_pos _).le) (Real.exp_pos (t * ((1 - δ) * M)))
  calc
    μ.probOf {ω | ∑ i ∈ s, X i ω ≤ (1 - δ) * M} ≤
        μ.expect (fun ω => Real.exp (t * ∑ i ∈ s, X i ω)) / Real.exp (t * ((1 - δ) * M)) :=
      (μ.probOf_mono hsub).trans hmarkov
    _ ≤ Real.exp ((-δ + δ ^ 2 / 2) * M) / Real.exp (t * ((1 - δ) * M)) :=
      div_le_div_of_nonneg_right hmgf' (Real.exp_pos _).le
    _ = Real.exp (- δ ^ 2 * M / 2) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [t]
      ring

end Chernoff

section BinomialSpecializations

/-- Sum of `true`-indicators on a subset `s : Finset ι` of `ι → Bool`. -/
def boolCount {ι : Type*} (s : Finset ι) (z : ι → Bool) : ℝ :=
  ∑ i ∈ s, cond (z i) (1 : ℝ) 0

lemma boolCount_eq_card {ι : Type*} (s : Finset ι) (z : ι → Bool) :
    boolCount s z = ((s.filter (fun i => z i = true)).card : ℝ) := by
  unfold boolCount
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases z i <;> simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma expect_boolIndicator_bernoulliProd
    (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (i : ι) :
    (bernoulliProd p hp0 hp1).expect (fun z => cond (z i) (1 : ℝ) 0) = p i := by
  unfold bernoulliProd
  rw [prodDist_expect_coord (d := fun j => FinDist.bernoulli (p j) (hp0 j) (hp1 j)) i
    (fun b => cond b (1 : ℝ) 0)]
  unfold FinDist.expect
  simp

/-- Binomial lower Chernoff bound on `constBernoulliProd p`:
`Pr(count(s) ≤ (1 - δ) * (s.card * p)) ≤ exp (- δ ^ 2 * (s.card * p) / 2)`. -/
theorem binomial_lower_chernoff (s : Finset ι) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (constBernoulliProd p hp0 hp1).probOf {z | boolCount s z ≤ (1 - δ) * ((s.card : ℝ) * p)} ≤
      Real.exp (- δ ^ 2 * ((s.card : ℝ) * p) / 2) := by
  let X : ι → (ι → Bool) → ℝ := fun i z => cond (z i) (1 : ℝ) 0
  have hind : MutuallyIndepVars (constBernoulliProd p hp0 hp1) s X := by
    unfold constBernoulliProd
    exact MutuallyIndepVars.of_coords (fun _ => FinDist.bernoulli p hp0 hp1) s
      (fun _ b => cond b (1 : ℝ) 0)
  have hsum : ∑ i ∈ s, (constBernoulliProd p hp0 hp1).expect (X i) = (s.card : ℝ) * p := by
    have hterm : ∀ i ∈ s, (constBernoulliProd p hp0 hp1).expect (X i) = p := fun i _ => by
      simpa [constBernoulliProd, bernoulliProd, X] using
        expect_boolIndicator_bernoulliProd (fun _ => p) (fun _ => hp0) (fun _ => hp1) i
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  exact chernoff_lower_le (constBernoulliProd p hp0 hp1) s hind
    (fun i _ z => by dsimp [X]; cases z i <;> norm_num)
    (fun i _ z => by dsimp [X]; cases z i <;> norm_num)
    hsum.ge (mul_nonneg (Nat.cast_nonneg _) hp0) hδ0 hδ1

/-- Binomial upper Chernoff bound on `constBernoulliProd p`:
`Pr(count(s) ≥ (1 + δ) * (s.card * p)) ≤ exp (- δ ^ 2 / (2 + δ) * (s.card * p))`. -/
theorem binomial_upper_chernoff (s : Finset ι) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    (constBernoulliProd p hp0 hp1).probOf {z | (1 + δ) * ((s.card : ℝ) * p) ≤ boolCount s z} ≤
      Real.exp (- (δ ^ 2 / (2 + δ)) * ((s.card : ℝ) * p)) := by
  let X : ι → (ι → Bool) → ℝ := fun i z => cond (z i) (1 : ℝ) 0
  have hind : MutuallyIndepVars (constBernoulliProd p hp0 hp1) s X := by
    unfold constBernoulliProd
    exact MutuallyIndepVars.of_coords (fun _ => FinDist.bernoulli p hp0 hp1) s
      (fun _ b => cond b (1 : ℝ) 0)
  have hsum : ∑ i ∈ s, (constBernoulliProd p hp0 hp1).expect (X i) = (s.card : ℝ) * p := by
    have hterm : ∀ i ∈ s, (constBernoulliProd p hp0 hp1).expect (X i) = p := fun i _ => by
      simpa [constBernoulliProd, bernoulliProd, X] using
        expect_boolIndicator_bernoulliProd (fun _ => p) (fun _ => hp0) (fun _ => hp1) i
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  exact chernoff_upper_le (constBernoulliProd p hp0 hp1) s hind
    (fun i _ z => by dsimp [X]; cases z i <;> norm_num)
    (fun i _ z => by dsimp [X]; cases z i <;> norm_num)
    hsum.le (mul_nonneg (Nat.cast_nonneg _) hp0) hδ0

end BinomialSpecializations

section Hoeffding

variable {Ω κ : Type*} [Fintype Ω] (μ : FinDist Ω)

/-- **Hoeffding's Lemma** for a single bounded random variable `0 ≤ Y ≤ M`:
`E[exp (t * (Y - E[Y]))] ≤ exp (t ^ 2 * M ^ 2 / 8)`. -/
theorem hoeffding_mgf_single {Y : Ω → ℝ} {M : ℝ}
    (h0 : ∀ ω, 0 ≤ Y ω) (hM : ∀ ω, Y ω ≤ M) (hM0 : 0 ≤ M) (t : ℝ) :
    μ.expect (fun ω => Real.exp (t * (Y ω - μ.expect Y))) ≤ Real.exp (t ^ 2 * M ^ 2 / 8) := by
  rcases eq_or_lt_of_le hM0 with rfl | hM_pos
  · have hY0 : ∀ ω, Y ω = 0 := fun ω => le_antisymm (hM ω) (h0 ω)
    have hEY0 : μ.expect Y = 0 := by
      calc
        μ.expect Y = μ.expect (fun _ => (0 : ℝ)) := by
          unfold FinDist.expect
          refine Finset.sum_congr rfl fun ω _ => by rw [hY0 ω]
        _ = 0 := μ.expect_const 0
    have hexp_eq : μ.expect (fun ω => Real.exp (t * (Y ω - μ.expect Y))) = 1 := by
      calc
        μ.expect (fun ω => Real.exp (t * (Y ω - μ.expect Y))) = μ.expect (fun _ => (1 : ℝ)) := by
          unfold FinDist.expect
          unfold FinDist.expect at hEY0
          refine Finset.sum_congr rfl fun ω _ => by dsimp only; rw [hY0 ω, hEY0]; simp
        _ = 1 := μ.expect_const 1
    rw [hexp_eq]
    simp
  · let W : Ω → ℝ := fun ω => Y ω / M
    have hW0 : ∀ ω, 0 ≤ W ω := fun ω => div_nonneg (h0 ω) hM_pos.le
    have hW1 : ∀ ω, W ω ≤ 1 := fun ω => (div_le_one hM_pos).2 (hM ω)
    let p : ℝ := μ.expect W
    have hp0 : 0 ≤ p := μ.expect_nonneg hW0
    have hp1 : p ≤ 1 := by
      calc
        p = μ.expect W := rfl
        _ ≤ μ.expect (fun _ => (1 : ℝ)) := μ.expect_mono hW1
        _ = 1 := μ.expect_const 1
    let u : ℝ := t * M
    have hp_eq : μ.expect Y = p * M := by
      have hY_eq : Y = fun ω => W ω * M := by
        ext ω
        dsimp [W]
        field_simp [hM_pos.ne']
      calc
        μ.expect Y = μ.expect (fun ω => W ω * M) := by rw [hY_eq]
        _ = μ.expect W * M := μ.expect_mul_const W M
    have hpoint :
        ∀ ω, Real.exp (t * (Y ω - μ.expect Y)) ≤
          Real.exp (-u * p) * (1 + (Real.exp u - 1) * W ω) := by
      intro ω
      have harg : t * (Y ω - μ.expect Y) = -u * p + u * W ω := by
        rw [hp_eq]
        dsimp [u, W]
        field_simp [hM_pos.ne']
        ring
      rw [harg, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (exp_mul_le_linear_of_unit (hW0 ω) (hW1 ω) u)
        (Real.exp_pos _).le
    have hexp_le :
        μ.expect (fun ω => Real.exp (t * (Y ω - μ.expect Y))) ≤
          Real.exp (-u * p) * (1 - p + p * Real.exp u) := by
      calc
        μ.expect (fun ω => Real.exp (t * (Y ω - μ.expect Y))) ≤
            μ.expect (fun ω => Real.exp (-u * p) * (1 + (Real.exp u - 1) * W ω)) :=
          μ.expect_mono hpoint
        _ = Real.exp (-u * p) * (1 + (Real.exp u - 1) * p) := by
          rw [μ.expect_const_mul, μ.expect_add, μ.expect_const, μ.expect_const_mul]
        _ = Real.exp (-u * p) * (1 - p + p * Real.exp u) := by ring_nf
    have hD_pos : 0 < 1 - p + p * Real.exp u := by
      rcases eq_or_lt_of_le hp0 with hp0_eq | hp_pos
      · rw [← hp0_eq]; simp
      · have h1 : 0 ≤ 1 - p := by linarith
        have h2 : 0 < p * Real.exp u := mul_pos hp_pos (Real.exp_pos u)
        linarith
    calc
      μ.expect (fun ω => Real.exp (t * (Y ω - μ.expect Y))) ≤
          Real.exp (-u * p) * (1 - p + p * Real.exp u) := hexp_le
      _ = Real.exp (-u * p + Real.log (1 - p + p * Real.exp u)) := by
        rw [Real.exp_add, Real.exp_log hD_pos]
      _ ≤ Real.exp (u ^ 2 / 8) := Real.exp_le_exp.2 (hoeffding_lemma_real hp0 hp1 u)
      _ = Real.exp (t ^ 2 * M ^ 2 / 8) := by
        congr 1
        dsimp [u]
        ring

/-- **Hoeffding's inequality (centered upper tail)** for mutually independent bounded random
variables `0 ≤ X i ≤ M` (Section 5.2, Eq. (18)). -/
theorem hoeffding_upper_le (s : Finset κ) {X : κ → Ω → ℝ}
    (hind : MutuallyIndepVars μ s X)
    {M : ℝ} (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) (hM : ∀ i ∈ s, ∀ ω, X i ω ≤ M)
    (hs : s.Nonempty) (hM_pos : 0 < M) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.probOf {ω | δ ≤ ∑ i ∈ s, (X i ω - μ.expect (X i))} ≤
      Real.exp (- 2 * δ ^ 2 / ((s.card : ℝ) * M ^ 2)) := by
  let nM2 : ℝ := (s.card : ℝ) * M ^ 2
  have hnM2_pos : 0 < nM2 := mul_pos (Nat.cast_pos.2 hs.card_pos) (pow_pos hM_pos 2)
  let t : ℝ := 4 * δ / nM2
  have ht_nonneg : 0 ≤ t := div_nonneg (mul_nonneg (by norm_num) hδ) hnM2_pos.le
  have hmgf :
      μ.expect (fun ω => Real.exp (t * ∑ i ∈ s, (X i ω - μ.expect (X i)))) ≤
        Real.exp (t ^ 2 * nM2 / 8) := by
    have hexp_prod :
        (fun ω => Real.exp (t * ∑ i ∈ s, (X i ω - μ.expect (X i)))) =
          fun ω => ∏ i ∈ s, Real.exp (t * (X i ω - μ.expect (X i))) := by
      ext ω
      rw [Finset.mul_sum, Real.exp_sum]
    rw [hexp_prod, hind (fun i x => Real.exp (t * (x - μ.expect (X i))))]
    calc
      ∏ i ∈ s, μ.expect (fun ω => Real.exp (t * (X i ω - μ.expect (X i)))) ≤
          ∏ _i ∈ s, Real.exp (t ^ 2 * M ^ 2 / 8) := by
        refine Finset.prod_le_prod₀
          (fun i _ => μ.expect_nonneg fun ω => (Real.exp_pos _).le)
          (fun i hi => hoeffding_mgf_single μ (h0 i hi) (hM i hi) hM_pos.le t)
      _ = Real.exp (t ^ 2 * nM2 / 8) := by
        rw [Finset.prod_const, ← Real.exp_nsmul, nsmul_eq_mul]
        congr 1
        dsimp [nM2]
        ring
  have hsub :
      {ω | δ ≤ ∑ i ∈ s, (X i ω - μ.expect (X i))} ⊆
        {ω | Real.exp (t * δ) ≤ Real.exp (t * ∑ i ∈ s, (X i ω - μ.expect (X i)))} := by
    intro ω hω
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hω ht_nonneg)
  have hmarkov :=
    probOf_ge_le_expect_div μ
      (fun ω => Real.exp (t * ∑ i ∈ s, (X i ω - μ.expect (X i))))
      (fun ω => (Real.exp_pos _).le) (Real.exp_pos (t * δ))
  calc
    μ.probOf {ω | δ ≤ ∑ i ∈ s, (X i ω - μ.expect (X i))} ≤
        μ.expect (fun ω => Real.exp (t * ∑ i ∈ s, (X i ω - μ.expect (X i)))) /
          Real.exp (t * δ) :=
      (μ.probOf_mono hsub).trans hmarkov
    _ ≤ Real.exp (t ^ 2 * nM2 / 8) / Real.exp (t * δ) :=
      div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = Real.exp (- 2 * δ ^ 2 / nM2) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp [t]
      field_simp [hnM2_pos.ne']
      ring

/-- **Hoeffding's inequality (uncentered upper tail)**:
if `∑ E[X i] ≤ B` and `B ≤ T`, then `Pr(∑ X i ≥ T) ≤ exp (- 2 * (T - B) ^ 2 / (s.card * M ^ 2))`. -/
theorem hoeffding_upper_sum_le (s : Finset κ) {X : κ → Ω → ℝ}
    (hind : MutuallyIndepVars μ s X)
    {M B T : ℝ} (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) (hM : ∀ i ∈ s, ∀ ω, X i ω ≤ M)
    (hs : s.Nonempty) (hM_pos : 0 < M)
    (hB : ∑ i ∈ s, μ.expect (X i) ≤ B) (hBT : B ≤ T) :
    μ.probOf {ω | T ≤ ∑ i ∈ s, X i ω} ≤
      Real.exp (- 2 * (T - B) ^ 2 / ((s.card : ℝ) * M ^ 2)) := by
  have hsub : {ω | T ≤ ∑ i ∈ s, X i ω} ⊆
      {ω | T - B ≤ ∑ i ∈ s, (X i ω - μ.expect (X i))} := by
    intro ω hω
    change T ≤ ∑ i ∈ s, X i ω at hω
    change T - B ≤ ∑ i ∈ s, (X i ω - μ.expect (X i))
    rw [Finset.sum_sub_distrib]
    linarith
  exact (μ.probOf_mono hsub).trans
    (hoeffding_upper_le μ s hind h0 hM hs hM_pos (sub_nonneg.2 hBT))

end Hoeffding

section StrictAndMomentHelpers

variable {Ω κ : Type*} [Fintype Ω] (μ : FinDist Ω)

/-- `k`-th moment Markov tail on an event `G`:
`t ^ k * Pr(G ∩ {t ≤ X}) ≤ E[X^k * 1_G]` for `X ≥ 0`, `t > 0` (Section 5.1, Eq. (17)). -/
theorem markov_pow_on_event_le (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) (G : Set Ω)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    μ.probOf (G ∩ {ω | t ≤ X ω}) ≤
      μ.expect (fun ω => X ω ^ k * FinDist.ind G ω) / t ^ k := by
  have hpow_pos : 0 < t ^ k := pow_pos ht k
  have hsub :
      G ∩ {ω | t ≤ X ω} ⊆ {ω | t ^ k ≤ X ω ^ k * FinDist.ind G ω} := by
    intro ω ⟨hG, hω⟩
    change t ≤ X ω at hω
    change t ^ k ≤ X ω ^ k * FinDist.ind G ω
    rw [FinDist.ind_apply_mem hG, mul_one]
    exact pow_le_pow_left₀ ht.le hω k
  have hnn : ∀ ω, 0 ≤ X ω ^ k * FinDist.ind G ω := fun ω =>
    mul_nonneg (pow_nonneg (hX ω) k) (FinDist.ind_nonneg G ω)
  exact (μ.probOf_mono hsub).trans (probOf_ge_le_expect_div μ _ hnn hpow_pos)

/-- Strict `k`-th moment Markov tail on an event `G` (`t < X`). -/
theorem markov_pow_on_event_lt (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) (G : Set Ω)
    {t : ℝ} (ht : 0 < t) (k : ℕ) :
    μ.probOf (G ∩ {ω | t < X ω}) ≤
      μ.expect (fun ω => X ω ^ k * FinDist.ind G ω) / t ^ k := by
  have hsub : G ∩ {ω | t < X ω} ⊆ G ∩ {ω | t ≤ X ω} :=
    fun _ ⟨h1, (h2 : t < X _)⟩ => ⟨h1, le_of_lt h2⟩
  exact (μ.probOf_mono hsub).trans (markov_pow_on_event_le μ X hX G ht k)

/-- Strict upper Chernoff tail (`(1 + δ) * M < ∑ X i`). -/
theorem chernoff_upper_lt (s : Finset κ) {X : κ → Ω → ℝ}
    (hind : MutuallyIndepVars μ s X)
    (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) (h1 : ∀ i ∈ s, ∀ ω, X i ω ≤ 1)
    {M δ : ℝ} (hM : ∑ i ∈ s, μ.expect (X i) ≤ M) (hM0 : 0 ≤ M) (hδ : 0 ≤ δ) :
    μ.probOf {ω | (1 + δ) * M < ∑ i ∈ s, X i ω} ≤
      Real.exp (- (δ ^ 2 / (2 + δ)) * M) :=
  (μ.probOf_mono fun _ (h : (1 + δ) * M < _) => le_of_lt h).trans
    (chernoff_upper_le μ s hind h0 h1 hM hM0 hδ)

/-- Strict `(e * M / b)^b` upper tail (`b < ∑ X i`). -/
theorem chernoff_upper_rpow_lt (s : Finset κ) {X : κ → Ω → ℝ}
    (hind : MutuallyIndepVars μ s X)
    (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) (h1 : ∀ i ∈ s, ∀ ω, X i ω ≤ 1)
    {M b : ℝ} (hM : ∑ i ∈ s, μ.expect (X i) ≤ M) (hM0 : 0 ≤ M) (hb : 0 < b) :
    μ.probOf {ω | b < ∑ i ∈ s, X i ω} ≤ (Real.exp 1 * M / b) ^ b :=
  (μ.probOf_mono fun _ (h : b < _) => le_of_lt h).trans
    (chernoff_upper_rpow_le μ s hind h0 h1 hM hM0 hb)

/-- Strict lower Chernoff tail (`∑ X i < (1 - δ) * M`). -/
theorem chernoff_lower_lt (s : Finset κ) {X : κ → Ω → ℝ}
    (hind : MutuallyIndepVars μ s X)
    (h0 : ∀ i ∈ s, ∀ ω, 0 ≤ X i ω) (h1 : ∀ i ∈ s, ∀ ω, X i ω ≤ 1)
    {M δ : ℝ} (hM : M ≤ ∑ i ∈ s, μ.expect (X i)) (hM0 : 0 ≤ M)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    μ.probOf {ω | ∑ i ∈ s, X i ω < (1 - δ) * M} ≤ Real.exp (- δ ^ 2 * M / 2) :=
  (μ.probOf_mono fun _ (h : _ < (1 - δ) * M) => le_of_lt h).trans
    (chernoff_lower_le μ s hind h0 h1 hM hM0 hδ0 hδ1)

end StrictAndMomentHelpers

end AECC.ProbTools
