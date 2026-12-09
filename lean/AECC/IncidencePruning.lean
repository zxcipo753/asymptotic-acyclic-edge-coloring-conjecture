import Mathlib.Analysis.Complex.ExponentialBounds
import AECC.IncidencePruning.Locality
import AECC.IncidencePruning.CycleCount
import AECC.IncidencePruning.WitnessBound

/-!
# Incidence Pruning (Section 2.1, Lemma 3 & Ball Union Bound)

Top-level assembly for `AECC.IncidencePruning`, exporting:
- `sampleDist`: canonical independent Bernoulli `p.pEdge D` product measure on
  `GlobalSample G (p.Q D)` (re-exported from `AECC.IncidencePruning.Locality`).
- `listsAtJob_dependsOn_edges`, `goodListsInBall_dependsOn_edges`: finite ball
  locality of pruned lists (re-exported from `AECC.IncidencePruning.Locality`).
- `lemma_lists_tail`: Stage 1 + Stage 2 survival lower tail (`Pr(|S_e| < (1 - ζ) d) ≤ exp (-D^κ₁)`).
- `goodListsInBall_compl_prob_le`: Ball union bound (`Pr(¬ GoodListsInBall) ≤ exp (-D^κ₁')`)
  for `ℓ ≤ Nat.ceil ((Real.log D)^2) + 4`.
-/

namespace AECC.IncidencePruning

open scoped BigOperators
open AECC AECC.ProbTools AECC.SpecGate

noncomputable section

section Helpers

private lemma zeta_div_two_le_one (p : Params) : p.ζ / 2 ≤ 1 := by
  have hξ := p.ξ_le_one_sixteenth
  unfold Params.ζ
  linarith

private lemma mem_J_bounds_top (p : Params) {j : ℕ} (hj : j ∈ p.J) : 4 ≤ j ∧ j ≤ p.g := by
  simp only [Params.J, Finset.mem_filter, Finset.mem_Icc] at hj
  omega

private lemma J_card_le_top (p : Params) : p.J.card ≤ p.g := by
  have hsub : p.J ⊆ Finset.Icc 1 p.g := by
    intro j hj
    simp only [Params.J, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    omega
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma one_le_d_top (p : Params) {D : ℕ} (hD : 1 ≤ D) : 1 ≤ p.d D := by
  unfold Params.d
  refine Nat.le_floor ?_
  have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  simpa using Real.one_le_rpow h1 p.ν_pos.le

private lemma exists_nat_rpow_ge_top (C c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ D : ℕ, N ≤ D → C ≤ (D : ℝ) ^ c := by
  let C' : ℝ := max C 1
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'pos : 0 < C' := lt_of_lt_of_le zero_lt_one hC'1
  let B : ℝ := C' ^ (1 / c)
  refine ⟨max 1 (Nat.ceil B + 1), le_max_left _ _, fun D hD => ?_⟩
  have hBD : B ≤ (D : ℝ) := by
    have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have hnat : Nat.ceil B + 1 ≤ D := le_trans (le_max_right _ _) hD
    have hreal : (Nat.ceil B : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : Nat.ceil B ≤ D)
    exact hceil.trans hreal
  have hpow : C' ≤ (D : ℝ) ^ c := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hC'pos.le _) hBD hc.le
    rw [← Real.rpow_mul hC'pos.le, one_div_mul_cancel hc.ne', Real.rpow_one] at h
    exact h
  exact (le_max_left C 1).trans hpow

private lemma log_le_rpow_div (a : ℝ) (ha : 0 < a) {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ x ^ a / a := by
  have hxa : 0 < x ^ a := Real.rpow_pos_of_pos hx a
  have hlog : Real.log (x ^ a) ≤ x ^ a - 1 := Real.log_le_sub_one_of_pos hxa
  rw [Real.log_rpow hx a] at hlog
  have hmul : a * Real.log x ≤ x ^ a := by linarith
  exact (le_div_iff₀' ha).2 hmul

private lemma exp_neg_two_lt_quarter : Real.exp (-2 : ℝ) ≤ (1 / 4 : ℝ) := by
  have h1 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have h2 : (4 : ℝ) < Real.exp 2 := by
    have hsq : (4 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
    have heq : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
      rw [← Real.exp_add]; norm_num
    linarith
  have hinv : (Real.exp 2)⁻¹ < (1 / 4 : ℝ) := by
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) h2
  rw [Real.exp_neg]
  exact hinv.le

private lemma eventually_poly_exp_le_quarter
    (K₀ c a b : ℝ) (hK₀ : 0 ≤ K₀) (hc : 0 < c) (hb : 0 < b) (hba : b < a) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ D : ℕ, N ≤ D →
      (1 + K₀ * (D : ℝ)) * Real.exp (- c * (D : ℝ) ^ a) ≤
        (1 / 4 : ℝ) * Real.exp (- (D : ℝ) ^ b) := by
  have ha : 0 < a := lt_trans hb hba
  let m : ℝ := max b (a / 2)
  have hm_pos : 0 < m := lt_of_lt_of_le hb (le_max_left _ _)
  have hma : m < a := max_lt hba (half_lt_self ha)
  have ham_pos : 0 < a - m := sub_pos.2 hma
  let C₀ : ℝ := (K₀ + 3 + 2 / a) / c
  obtain ⟨N₁, hN₁, hN₁_ge⟩ := exists_nat_rpow_ge_top C₀ (a - m) ham_pos
  refine ⟨max 1 N₁, le_max_left _ _, fun D hD => ?_⟩
  have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
  have hDN₁ : N₁ ≤ D := le_trans (le_max_right _ _) hD
  have hD1_real : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hDm1 : (1 : ℝ) ≤ (D : ℝ) ^ m := Real.one_le_rpow hD1_real hm_pos.le
  have hDm0 : 0 ≤ (D : ℝ) ^ m := le_trans zero_le_one hDm1
  have hDb_le : (D : ℝ) ^ b ≤ (D : ℝ) ^ m :=
    Real.rpow_le_rpow_of_exponent_le hD1_real (le_max_left _ _)
  have hlog_le : Real.log (D : ℝ) ≤ (2 / a) * (D : ℝ) ^ m := by
    have h1 := log_le_rpow_div (a / 2) (half_pos ha) hDpos
    have h2 : (D : ℝ) ^ (a / 2) / (a / 2) = (2 / a) * (D : ℝ) ^ (a / 2) := by ring
    have h3 : (D : ℝ) ^ (a / 2) ≤ (D : ℝ) ^ m :=
      Real.rpow_le_rpow_of_exponent_le hD1_real (le_max_right _ _)
    calc
      Real.log (D : ℝ) ≤ (2 / a) * (D : ℝ) ^ (a / 2) := h1.trans_eq h2
      _ ≤ (2 / a) * (D : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
  have hK2 : K₀ + 2 ≤ (K₀ + 2) * (D : ℝ) ^ m := by
    calc
      K₀ + 2 = (K₀ + 2) * 1 := by ring
      _ ≤ (K₀ + 2) * (D : ℝ) ^ m := mul_le_mul_of_nonneg_left hDm1 (by linarith)
  have hsum_le : K₀ + 2 + Real.log (D : ℝ) + (D : ℝ) ^ b ≤
      (K₀ + 3 + 2 / a) * (D : ℝ) ^ m := by
    linarith
  have hcD : (K₀ + 3 + 2 / a) * (D : ℝ) ^ m ≤ c * (D : ℝ) ^ a := by
    have hC0 : C₀ ≤ (D : ℝ) ^ (a - m) := hN₁_ge D hDN₁
    have hmul : (K₀ + 3 + 2 / a) ≤ c * (D : ℝ) ^ (a - m) := by
      have := mul_le_mul_of_nonneg_left hC0 hc.le
      have hcC0 : c * C₀ = K₀ + 3 + 2 / a := by
        dsimp [C₀]; rw [mul_div_cancel₀ _ hc.ne']
      linarith
    have hmul2 := mul_le_mul_of_nonneg_right hmul hDm0
    have hexp_eq : (D : ℝ) ^ (a - m) * (D : ℝ) ^ m = (D : ℝ) ^ a := by
      rw [← Real.rpow_add hDpos, sub_add_cancel]
    calc
      (K₀ + 3 + 2 / a) * (D : ℝ) ^ m ≤ c * (D : ℝ) ^ (a - m) * (D : ℝ) ^ m := hmul2
      _ = c * ((D : ℝ) ^ (a - m) * (D : ℝ) ^ m) := by ring
      _ = c * (D : ℝ) ^ a := by rw [hexp_eq]
  have hexp_arg : K₀ + Real.log (D : ℝ) - c * (D : ℝ) ^ a ≤ -2 - (D : ℝ) ^ b := by
    linarith
  have hpoly : 1 + K₀ * (D : ℝ) ≤ Real.exp (K₀ + Real.log (D : ℝ)) := by
    have hK0_exp : 1 + K₀ ≤ Real.exp K₀ := by
      have := Real.add_one_le_exp K₀
      linarith
    have h1 : 1 + K₀ * (D : ℝ) ≤ (1 + K₀) * (D : ℝ) := by nlinarith
    have h2 : (1 + K₀) * (D : ℝ) ≤ Real.exp K₀ * Real.exp (Real.log (D : ℝ)) := by
      rw [Real.exp_log hDpos]
      exact mul_le_mul_of_nonneg_right hK0_exp hDpos.le
    rw [← Real.exp_add] at h2
    exact h1.trans h2
  calc
    (1 + K₀ * (D : ℝ)) * Real.exp (- c * (D : ℝ) ^ a)
      ≤ Real.exp (K₀ + Real.log (D : ℝ)) * Real.exp (- c * (D : ℝ) ^ a) :=
        mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
    _ = Real.exp (K₀ + Real.log (D : ℝ) - c * (D : ℝ) ^ a) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (-2 - (D : ℝ) ^ b) := Real.exp_le_exp.2 hexp_arg
    _ = Real.exp (-2 : ℝ) * Real.exp (- (D : ℝ) ^ b) := by
        rw [sub_eq_add_neg, Real.exp_add]
    _ ≤ (1 / 4 : ℝ) * Real.exp (- (D : ℝ) ^ b) :=
        mul_le_mul_of_nonneg_right exp_neg_two_lt_quarter (Real.exp_pos _).le

private lemma eventually_half_rpow_le_d (p : Params) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ D : ℕ, N ≤ D → (1 / 2 : ℝ) * (D : ℝ) ^ p.ν ≤ (p.d D : ℝ) := by
  obtain ⟨N, hN, hge⟩ := exists_nat_rpow_ge_top (2 : ℝ) p.ν p.ν_pos
  refine ⟨N, hN, fun D hD => ?_⟩
  have h2 : (2 : ℝ) ≤ (D : ℝ) ^ p.ν := hge D hD
  have hfloor : (D : ℝ) ^ p.ν - 1 < (p.d D : ℝ) := by
    unfold Params.d
    exact Nat.sub_one_lt_floor ((D : ℝ) ^ p.ν)
  linarith

end Helpers

section InitialAndResourceTails

private noncomputable def edgeAssigns {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Q : ℕ) (e : G.edgeSet) : Finset (Assign G Q) := by
  classical
  exact Finset.univ.filter (fun x : Assign G Q => x.1 = e)

private lemma card_edgeAssigns {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Q : ℕ) (e : G.edgeSet) :
    (edgeAssigns G Q e).card = Q := by
  classical
  have himg : edgeAssigns G Q e = (Finset.univ : Finset (Fin Q)).image (fun c => (e, c)) := by
    ext x
    simp only [edgeAssigns, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      exact ⟨x.2, Prod.ext hx.symm rfl⟩
    · rintro ⟨c, rfl⟩
      rfl
  rw [himg, Finset.card_image_of_injective _ (fun c₁ c₂ h => by simpa using congrArg Prod.snd h),
    Finset.card_fin]

private lemma listsAtJob_sample_card_eq_boolCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : ℕ) (e : G.edgeSet)
    (z : Assign G Q → Bool) :
    ((listsAtJob G (sampleFinset G (Equiv.curry G.edgeSet (Fin Q) Bool z)) e).card : ℝ) =
      boolCount (edgeAssigns G Q e) z := by
  classical
  rw [boolCount_eq_card]
  congr 2
  ext x
  simp only [listsAtJob, sampleFinset, edgeAssigns, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.curry_apply]
  tauto

private lemma E_init_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {D : ℕ} (hD : 1 ≤ D)
    (e : G.edgeSet) :
    (sampleDist G p hD).probOf
        {s | ((listsAtJob G (sampleFinset G s) e).card : ℝ) ≤ (1 - p.ζ / 2) * (p.d D : ℝ)} ≤
      Real.exp (- (p.ζ / 2) ^ 2 * (p.d D : ℝ) / 2) := by
  let s_edge := edgeAssigns G (p.Q D) e
  have hQ_pos : (0 : ℝ) < (p.Q D : ℝ) := by exact_mod_cast p.Q_pos (by omega : 0 < D)
  have hmean : (s_edge.card : ℝ) * p.pEdge D = (p.d D : ℝ) := by
    rw [card_edgeAssigns]
    dsimp [Params.pEdge]
    rw [mul_div_cancel₀ _ hQ_pos.ne']
  rw [sampleDist_probOf_preimage]
  have hpre : (Equiv.curry G.edgeSet (Fin (p.Q D)) Bool ⁻¹'
      {s | ((listsAtJob G (sampleFinset G s) e).card : ℝ) ≤ (1 - p.ζ / 2) * (p.d D : ℝ)}) =
      {z : Assign G (p.Q D) → Bool | boolCount s_edge z ≤ (1 - p.ζ / 2) * ((s_edge.card : ℝ) * p.pEdge D)} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hmean]
    rw [listsAtJob_sample_card_eq_boolCount]
  rw [hpre, hmean]
  have hch := binomial_lower_chernoff s_edge (p.pEdge D) (p.pEdge_nonneg D) (p.pEdge_le_one hD)
    (div_nonneg p.ζ_pos.le (by norm_num)) (zeta_div_two_le_one p)
  rw [hmean] at hch
  exact hch

private noncomputable def resAtEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : Params) (D : ℕ) (e : G.edgeSet) :
    Finset (Res G (p.Q D)) := by
  classical
  exact insert (.inl e)
    (((e : Sym2 V).toFinset ×ˢ (Finset.univ : Finset (Fin (p.Q D)))).image Sum.inr)

private lemma mem_resAtEdge_of_meets {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : Params) (D : ℕ) (e : G.edgeSet)
    {x : Assign G (p.Q D)} (hx : x.1 = e) {r : Res G (p.Q D)}
    (hm : meets G (J := ∅) x (.inl r)) :
    r ∈ resAtEdge G p D e := by
  classical
  unfold resAtEdge
  cases r with
  | inl e' =>
    change x.1 = e' at hm
    rw [← hx, hm]
    exact Finset.mem_insert_self _ _
  | inr vc =>
    rcases vc with ⟨v, c⟩
    rcases hm with ⟨hxc, hxv⟩
    rw [hx] at hxv
    refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(v, c), ?_, rfl⟩)
    exact Finset.mem_product.2 ⟨(Sym2.mem_toFinset).2 hxv, Finset.mem_univ _⟩

private lemma card_resAtEdge_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : Params) {D : ℕ} (hD : 1 ≤ D) (e : G.edgeSet) :
    ((resAtEdge G p D e).card : ℝ) ≤ 1 + 6 * (D : ℝ) := by
  classical
  have hsym2 : (e : Sym2 V).toFinset.card ≤ 2 := by
    have hgen : ∀ z : Sym2 V, z.toFinset.card ≤ 2 := fun z => by
      induction z using Sym2.ind with
      | _ a b =>
        rw [Sym2.toFinset_mk_eq]
        exact (Finset.card_insert_le _ _).trans (by simp)
    exact hgen (e : Sym2 V)
  have hnat : (resAtEdge G p D e).card ≤ 1 + 2 * p.Q D := by
    unfold resAtEdge
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Nat.add_comm]
    refine Nat.add_le_add_left ?_ 1
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hsym2
  have hcast : ((resAtEdge G p D e).card : ℝ) ≤ 1 + 2 * (p.Q D : ℝ) := by
    exact_mod_cast hnat
  have hQ3 : (p.Q D : ℝ) ≤ 3 * (D : ℝ) := p.Q_le_three_D hD
  linarith

private noncomputable def resAssigns {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (Q : ℕ) (r : Res G Q) : Finset (Assign G Q) := by
  classical
  exact Finset.univ.filter (fun y : Assign G Q => meets G (J := ∅) y (.inl r))

private lemma card_resAssigns_le_Q {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) (D : ℕ)
    (hdeg : G.maxDegree ≤ D) (r : Res G (p.Q D)) :
    (resAssigns G (p.Q D) r).card ≤ p.Q D := by
  classical
  have hDQ : D ≤ p.Q D := by exact_mod_cast p.D_le_Q D
  cases r with
  | inl e' =>
    have hsub : resAssigns G (p.Q D) (.inl e') ⊆ edgeAssigns G (p.Q D) e' := by
      intro y hy
      simp only [resAssigns, edgeAssigns, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact hy
    exact (Finset.card_le_card hsub).trans (card_edgeAssigns G (p.Q D) e').le
  | inr vc =>
    rcases vc with ⟨v, c⟩
    have hsub : resAssigns G (p.Q D) (.inr (v, c)) ⊆
        (incidentEdgesFinset G v).image (fun e' => (e', c)) := by
      intro y hy
      rw [resAssigns, Finset.mem_filter] at hy
      rcases hy.2 with ⟨hyc, hyv⟩
      exact Finset.mem_image.2 ⟨y.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, hyv⟩,
        Prod.ext rfl hyc.symm⟩
    have hle : (resAssigns G (p.Q D) (.inr (v, c))).card ≤ (incidentEdgesFinset G v).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    exact hle.trans ((card_incidentEdgesFinset_le G v hdeg).trans hDQ)

private lemma resDegree_sample_eq_boolCount {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Q : ℕ) (r : Res G Q)
    (z : Assign G Q → Bool) :
    (resDegree G (sampleFinset G (Equiv.curry G.edgeSet (Fin Q) Bool z)) r : ℝ) =
      boolCount (resAssigns G Q r) z := by
  classical
  rw [boolCount_eq_card]
  unfold resDegree
  congr 2
  ext y
  simp only [resAssigns, sampleFinset, Finset.mem_filter, Finset.mem_univ, true_and,
    Equiv.curry_apply]
  tauto

private lemma resDegree_sample_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : G.maxDegree ≤ D) (r : Res G (p.Q D)) :
    (sampleDist G p hD).probOf
        {s | (1 + p.ζ) * (p.d D : ℝ) < (resDegree G (sampleFinset G s) r : ℝ)} ≤
      Real.exp (- (p.ζ ^ 2 / (2 + p.ζ)) * (p.d D : ℝ)) := by
  let s_r := resAssigns G (p.Q D) r
  let q := p.pEdge D
  have hq0 : 0 ≤ q := p.pEdge_nonneg D
  have hq1 : q ≤ 1 := p.pEdge_le_one hD
  let μ' := constBernoulliProd (ι := Assign G (p.Q D)) q hq0 hq1
  let X : Assign G (p.Q D) → (Assign G (p.Q D) → Bool) → ℝ := fun y z => cond (z y) (1 : ℝ) 0
  have hind : MutuallyIndepVars μ' s_r X := by
    unfold μ' constBernoulliProd
    exact MutuallyIndepVars.of_coords (fun _ => FinDist.bernoulli q hq0 hq1) s_r
      (fun _ b => cond b (1 : ℝ) 0)
  have hQ_pos : (0 : ℝ) < (p.Q D : ℝ) := by exact_mod_cast p.Q_pos (by omega : 0 < D)
  have hsum : ∑ y ∈ s_r, μ'.expect (X y) = (s_r.card : ℝ) * q := by
    have hterm : ∀ y ∈ s_r, μ'.expect (X y) = q := fun y _ => by
      simpa [μ', constBernoulliProd, bernoulliProd, X] using
        expect_boolIndicator_bernoulliProd (fun _ => q) (fun _ => hq0) (fun _ => hq1) y
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hM : ∑ y ∈ s_r, μ'.expect (X y) ≤ (p.d D : ℝ) := by
    rw [hsum]
    have hcard : (s_r.card : ℝ) ≤ (p.Q D : ℝ) := by
      exact_mod_cast card_resAssigns_le_Q G p D hdeg r
    calc
      (s_r.card : ℝ) * q ≤ (p.Q D : ℝ) * q := mul_le_mul_of_nonneg_right hcard hq0
      _ = (p.d D : ℝ) := by
        dsimp [q, Params.pEdge]
        rw [mul_div_cancel₀ _ hQ_pos.ne']
  rw [sampleDist_probOf_preimage]
  have hpre : (Equiv.curry G.edgeSet (Fin (p.Q D)) Bool ⁻¹'
      {s | (1 + p.ζ) * (p.d D : ℝ) < (resDegree G (sampleFinset G s) r : ℝ)}) =
      {z : Assign G (p.Q D) → Bool | (1 + p.ζ) * (p.d D : ℝ) < ∑ y ∈ s_r, X y z} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    rw [resDegree_sample_eq_boolCount]
    rfl
  rw [hpre]
  exact chernoff_upper_lt μ' s_r hind
    (fun y _ z => by dsimp [X]; cases z y <;> norm_num)
    (fun y _ z => by dsimp [X]; cases z y <;> norm_num)
    hM (Nat.cast_nonneg _) p.ζ_pos.le

private lemma E_res_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : G.maxDegree ≤ D) (e : G.edgeSet) :
    (sampleDist G p hD).probOf
        {s | ∃ r ∈ resAtEdge G p D e,
          (1 + p.ζ) * (p.d D : ℝ) < (resDegree G (sampleFinset G s) r : ℝ)} ≤
      (1 + 6 * (D : ℝ)) * Real.exp (- (p.ζ ^ 2 / (2 + p.ζ)) * (p.d D : ℝ)) := by
  let μ := sampleDist G p hD
  let E := fun r : Res G (p.Q D) =>
    {s | (1 + p.ζ) * (p.d D : ℝ) < (resDegree G (sampleFinset G s) r : ℝ)}
  have hset : {s | ∃ r ∈ resAtEdge G p D e,
      (1 + p.ζ) * (p.d D : ℝ) < (resDegree G (sampleFinset G s) r : ℝ)} =
      ⋃ r ∈ resAtEdge G p D e, E r := by
    ext s; simp [E]
  rw [hset]
  calc
    μ.probOf (⋃ r ∈ resAtEdge G p D e, E r)
      ≤ ∑ r ∈ resAtEdge G p D e, μ.probOf (E r) := μ.probOf_biUnion_le _ _
    _ ≤ ∑ _r ∈ resAtEdge G p D e, Real.exp (- (p.ζ ^ 2 / (2 + p.ζ)) * (p.d D : ℝ)) :=
        Finset.sum_le_sum fun r _ => resDegree_sample_prob_le G p hD hdeg r
    _ = ((resAtEdge G p D e).card : ℝ) * Real.exp (- (p.ζ ^ 2 / (2 + p.ζ)) * (p.d D : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 + 6 * (D : ℝ)) * Real.exp (- (p.ζ ^ 2 / (2 + p.ζ)) * (p.d D : ℝ)) :=
        mul_le_mul_of_nonneg_right (card_resAtEdge_le G p hD e) (Real.exp_pos _).le

end InitialAndResourceTails

section CycleFactorTails

private lemma four_le_T (p : Params) : 4 ≤ p.T := by
  have := p.three_t_girth_ineq
  omega

private lemma disjoint_erase_of_stage1 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (p : Params) (D : ℕ) (S₀ : Finset (Assign G (p.Q D)))
    {x : Assign G (p.Q D)} (hx : x ∈ stage1Prune G (p.Q D) p.J p.T S₀)
    {cyc₁ cyc₂ : AltCycleFactor G (p.Q D) p.J} (hne : cyc₁ ≠ cyc₂)
    (hsub₁ : cyc₁.1 ⊆ stage1Prune G (p.Q D) p.J p.T S₀)
    (hsub₂ : cyc₂.1 ⊆ stage1Prune G (p.Q D) p.J p.T S₀)
    (hx₁ : x ∈ cyc₁.1) (hx₂ : x ∈ cyc₂.1) :
    Disjoint (cyc₁.1.erase x) (cyc₂.1.erase x) := by
  classical
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [Finset.mem_erase] at hy₁ hy₂
  rcases hy₁ with ⟨hyx, hyc₁⟩
  rcases hy₂ with ⟨_, hyc₂⟩
  have h10 : stage1Prune G (p.Q D) p.J p.T S₀ ⊆ S₀ :=
    stage1Prune_subset (G := G) (J := p.J) (T := p.T)
  have hx0 : x ∈ S₀ := h10 hx
  have hy0 : y ∈ S₀ := h10 (hsub₁ hyc₁)
  have hcyc₁_sub : cyc₁.1 ⊆ S₀ := Finset.Subset.trans hsub₁ h10
  have hcyc₂_sub : cyc₂.1 ⊆ S₀ := Finset.Subset.trans hsub₂ h10
  let Ginc := incGraph G (p.Q D) p.J S₀
  let u₀ : Assign G (p.Q D) ⊕ Factor G (p.Q D) p.J := .inl x
  let v₁ : Assign G (p.Q D) ⊕ Factor G (p.Q D) p.J := .inr (.inr cyc₁)
  let u₁ : Assign G (p.Q D) ⊕ Factor G (p.Q D) p.J := .inl y
  let v₂ : Assign G (p.Q D) ⊕ Factor G (p.Q D) p.J := .inr (.inr cyc₂)
  have h01 : Ginc.Adj u₀ v₁ := ⟨hx0, hcyc₁_sub, hx₁⟩
  have h12 : Ginc.Adj v₁ u₁ := ⟨hy0, hcyc₁_sub, hyc₁⟩
  have h23 : Ginc.Adj u₁ v₂ := ⟨hy0, hcyc₂_sub, hyc₂⟩
  have h30 : Ginc.Adj v₂ u₀ := ⟨hx0, hcyc₂_sub, hx₂⟩
  let w : Ginc.Walk u₀ u₀ :=
    SimpleGraph.Walk.cons h01
      (SimpleGraph.Walk.cons h12
        (SimpleGraph.Walk.cons h23
          (SimpleGraph.Walk.cons h30 SimpleGraph.Walk.nil)))
  have hw_cyc : w.IsCycle :=
    { edges_nodup := by
        have hv12 : v₁ ≠ v₂ := by
          intro h; apply hne; injection h with h'; injection h'
        have hu01 : u₀ ≠ u₁ := by
          intro h; apply hyx; exact (Sum.inl.inj h).symm
        simp [w, u₀, v₁, u₁, v₂, hu01, hv12, hyx]
      ne_nil := by simp [w]
      support_nodup := by
        have hv12 : v₁ ≠ v₂ := by
          intro h; apply hne; injection h with h'; injection h'
        simp [w, u₀, v₁, u₁, v₂, hv12, hyx] }
  have hw_len : w.length ≤ p.T := by
    have h4 : w.length = 4 := by simp [w]
    rw [h4]
    exact four_le_T p
  have hnot : ¬ OnShortIncCycle G (p.Q D) p.J S₀ p.T x := (Finset.mem_filter.1 hx).2
  exact hnot ⟨w, hw_cyc, hw_len⟩

private lemma choose_cast_le_pow_div_factorial (m n : ℕ) :
    ((m.choose n : ℕ) : ℝ) ≤ (m : ℝ) ^ n / (n.factorial : ℝ) := by
  have hnat : m.choose n * n.factorial ≤ m ^ n := by
    have h1 : m.descFactorial n = n.factorial * m.choose n :=
      Nat.descFactorial_eq_factorial_mul_choose m n
    have h2 : m.descFactorial n ≤ m ^ n := Nat.descFactorial_le_pow m n
    rw [Nat.mul_comm]
    exact h1 ▸ h2
  have hreal : (m.choose n : ℝ) * (n.factorial : ℝ) ≤ (m : ℝ) ^ n := by
    exact_mod_cast hnat
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  exact (le_div_iff₀ hfac_pos).2 hreal

private lemma cycDegree_stage1_tail_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : G.maxDegree ≤ D) (x : Assign G (p.Q D)) {j : ℕ} (hj : j ∈ p.J) :
    (sampleDist G p hD).probOf
        {s | 4 * (p.d D : ℝ) ^ (j - 1) <
          (cycDegree G p.J (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s)) j x : ℝ)} ≤
      Real.exp (- (p.d D : ℝ) ^ 3) := by
  classical
  have hj_bounds := mem_J_bounds_top p hj
  let μ := sampleDist G p hD
  let q := p.pEdge D
  have hq0 : 0 ≤ q := p.pEdge_nonneg D
  let n : ℕ := Nat.floor (4 * (p.d D : ℝ) ^ (j - 1)) + 1
  have hn_pos : 0 < n := Nat.succ_pos _
  have hn_lt : 4 * (p.d D : ℝ) ^ (j - 1) < (n : ℝ) := by
    dsimp [n]
    push_cast
    exact Nat.lt_floor_add_one _
  let F_cand : Finset (AltCycleFactor G (p.Q D) p.J) :=
    Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
      cyc.1.card = j ∧ x ∈ cyc.1)
  let G_disj : Finset (Finset (AltCycleFactor G (p.Q D) p.J)) :=
    (F_cand.powersetCard n).filter (fun 𝒞 =>
      (𝒞 : Set (AltCycleFactor G (p.Q D) p.J)).PairwiseDisjoint (fun cyc => cyc.1.erase x))
  have hsub : {s : GlobalSample G (p.Q D) | 4 * (p.d D : ℝ) ^ (j - 1) <
        (cycDegree G p.J (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s)) j x : ℝ)} ⊆
      ⋃ 𝒞 ∈ G_disj, {s | 𝒞.biUnion (fun cyc => cyc.1.erase x) ⊆ sampleFinset G s} := by
    intro s hs
    let S₁ := stage1Prune G (p.Q D) p.J p.T (sampleFinset G s)
    let F_act : Finset (AltCycleFactor G (p.Q D) p.J) :=
      Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
        cyc.1.card = j ∧ cyc.1 ⊆ S₁ ∧ x ∈ cyc.1)
    have hact_gt : n ≤ F_act.card := by
      have hflt : 4 * (p.d D : ℝ) ^ (j - 1) < (F_act.card : ℝ) := hs
      have hnn : 0 ≤ 4 * (p.d D : ℝ) ^ (j - 1) := by positivity
      have hfloor_lt : Nat.floor (4 * (p.d D : ℝ) ^ (j - 1)) < F_act.card :=
        (Nat.floor_lt hnn).2 hflt
      omega
    obtain ⟨𝒞, h𝒞_sub, h𝒞_card⟩ := Finset.exists_subset_card_eq hact_gt
    have h𝒞_ne : 𝒞.Nonempty := Finset.card_pos.1 (by omega)
    rcases h𝒞_ne with ⟨cyc₀, hcyc₀⟩
    have hcyc₀_act := (Finset.mem_filter.1 (h𝒞_sub hcyc₀)).2
    have hx_S₁ : x ∈ S₁ := hcyc₀_act.2.1 hcyc₀_act.2.2
    have h𝒞_cand : 𝒞 ⊆ F_cand := by
      intro cyc hcyc
      have hmem := (Finset.mem_filter.1 (h𝒞_sub hcyc)).2
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hmem.1, hmem.2.2⟩
    have h𝒞_disj :
        (𝒞 : Set (AltCycleFactor G (p.Q D) p.J)).PairwiseDisjoint (fun cyc => cyc.1.erase x) := by
      intro cyc₁ h₁ cyc₂ h₂ hne
      have hm₁ := (Finset.mem_filter.1 (h𝒞_sub h₁)).2
      have hm₂ := (Finset.mem_filter.1 (h𝒞_sub h₂)).2
      exact disjoint_erase_of_stage1 G p D (sampleFinset G s) hx_S₁ hne hm₁.2.1 hm₂.2.1
        hm₁.2.2 hm₂.2.2
    have h𝒞_G : 𝒞 ∈ G_disj :=
      Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨h𝒞_cand, h𝒞_card⟩, h𝒞_disj⟩
    refine Set.mem_biUnion h𝒞_G ?_
    change 𝒞.biUnion (fun cyc => cyc.1.erase x) ⊆ sampleFinset G s
    rw [Finset.biUnion_subset]
    intro cyc hcyc
    have hm := (Finset.mem_filter.1 (h𝒞_sub hcyc)).2
    have h10 : S₁ ⊆ sampleFinset G s := stage1Prune_subset (G := G) (J := p.J) (T := p.T)
    exact Finset.Subset.trans (Finset.erase_subset _ _) (Finset.Subset.trans hm.2.1 h10)
  have hprob_disj : μ.probOf
      {s | 4 * (p.d D : ℝ) ^ (j - 1) <
        (cycDegree G p.J (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s)) j x : ℝ)} ≤
      (G_disj.card : ℝ) * q ^ (n * (j - 1)) := by
    calc
      μ.probOf {s | 4 * (p.d D : ℝ) ^ (j - 1) <
          (cycDegree G p.J (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s)) j x : ℝ)}
        ≤ ∑ 𝒞 ∈ G_disj, μ.probOf {s | 𝒞.biUnion (fun cyc => cyc.1.erase x) ⊆ sampleFinset G s} :=
            (μ.probOf_mono hsub).trans (μ.probOf_biUnion_le G_disj
              (fun 𝒞 => {s | 𝒞.biUnion (fun cyc => cyc.1.erase x) ⊆ sampleFinset G s}))
      _ = ∑ _𝒞 ∈ G_disj, q ^ (n * (j - 1)) := by
            refine Finset.sum_congr rfl fun 𝒞 h𝒞 => ?_
            have hmem := Finset.mem_filter.1 h𝒞
            have hpw := Finset.mem_powersetCard.1 hmem.1
            have hcard_bi : (𝒞.biUnion (fun cyc => cyc.1.erase x)).card = n * (j - 1) := by
              rw [Finset.card_biUnion hmem.2]
              calc
                ∑ cyc ∈ 𝒞, (cyc.1.erase x).card = ∑ _cyc ∈ 𝒞, (j - 1) := by
                  refine Finset.sum_congr rfl fun cyc hcyc => ?_
                  have hfc := (Finset.mem_filter.1 (hpw.1 hcyc)).2
                  rw [Finset.card_erase_of_mem hfc.2, hfc.1]
                _ = 𝒞.card * (j - 1) := by rw [Finset.sum_const, smul_eq_mul]
                _ = n * (j - 1) := by rw [hpw.2]
            rw [sampleDist_probOf_subset G p hD (𝒞.biUnion (fun cyc => cyc.1.erase x)), hcard_bi]
      _ = (G_disj.card : ℝ) * q ^ (n * (j - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hG_le_choose : (G_disj.card : ℝ) ≤ (F_cand.card.choose n : ℝ) := by
    have hnat : G_disj.card ≤ F_cand.card.choose n := by
      have h1 : G_disj.card ≤ (F_cand.powersetCard n).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rwa [Finset.card_powersetCard] at h1
    exact_mod_cast hnat
  have hF_card_le : (F_cand.card : ℝ) ≤ (p.Q D : ℝ) * (D : ℝ) ^ (j - 2) := by
    have hnat : F_cand.card ≤ (p.Q D - 1) * D ^ (j - 2) :=
      card_altCycleFactors_one_pin_le G p hdeg hj x
    have hnat2 : F_cand.card ≤ p.Q D * D ^ (j - 2) :=
      hnat.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    exact_mod_cast hnat2
  have hFq_le_d : (F_cand.card : ℝ) * q ^ (j - 1) ≤ (p.d D : ℝ) ^ (j - 1) := by
    have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
    have hQpos : (0 : ℝ) < (p.Q D : ℝ) := by exact_mod_cast p.Q_pos (by omega : 0 < D)
    have hq_divD : q ≤ (p.d D : ℝ) / (D : ℝ) := by
      dsimp [q, Params.pEdge]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hDpos (p.D_le_Q D)
    have hq_pow : q ^ (j - 2) ≤ ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2) :=
      pow_le_pow_left₀ hq0 hq_divD (j - 2)
    have hj1 : j - 1 = 1 + (j - 2) := by omega
    have hq_split : q ^ (j - 1) = q * q ^ (j - 2) := by rw [hj1, pow_add, pow_one]
    have hQq : (p.Q D : ℝ) * q = (p.d D : ℝ) := by
      dsimp [q, Params.pEdge]; rw [mul_div_cancel₀ _ hQpos.ne']
    have hDpow : (D : ℝ) ^ (j - 2) * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2) =
        (p.d D : ℝ) ^ (j - 2) := by
      rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hDpos.ne')]
    have hd_split : (p.d D : ℝ) * (p.d D : ℝ) ^ (j - 2) = (p.d D : ℝ) ^ (j - 1) := by
      rw [← pow_succ', show j - 2 + 1 = j - 1 from by omega]
    calc
      (F_cand.card : ℝ) * q ^ (j - 1)
        ≤ ((p.Q D : ℝ) * (D : ℝ) ^ (j - 2)) * q ^ (j - 1) :=
          mul_le_mul_of_nonneg_right hF_card_le (pow_nonneg hq0 _)
      _ = ((p.Q D : ℝ) * (D : ℝ) ^ (j - 2)) * (q * q ^ (j - 2)) := by rw [hq_split]
      _ ≤ ((p.Q D : ℝ) * (D : ℝ) ^ (j - 2)) * (q * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hDpos.le _))
          exact mul_le_mul_of_nonneg_left hq_pow hq0
      _ = ((p.Q D : ℝ) * q) * ((D : ℝ) ^ (j - 2) * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2)) := by ring
      _ = (p.d D : ℝ) ^ (j - 1) := by rw [hQq, hDpow, hd_split]
  have hd_pow0 : 0 ≤ (p.d D : ℝ) ^ (j - 1) := pow_nonneg (Nat.cast_nonneg _) _
  have hratio_le : Real.exp 1 * (p.d D : ℝ) ^ (j - 1) / (n : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
    have hn_pos_real : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
    have h1 : Real.exp 1 * (p.d D : ℝ) ^ (j - 1) / (n : ℝ) ≤ Real.exp 1 / 4 := by
      rw [div_le_div_iff₀ hn_pos_real (by norm_num : (0 : ℝ) < 4)]
      have hmul := mul_le_mul_of_nonneg_left hn_lt.le (Real.exp_pos 1).le
      linarith
    have h2 : Real.exp 1 / 4 ≤ 3 / 4 := by
      have hexp3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      linarith
    have h3 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      have := Real.one_sub_le_exp_neg (1 / 4 : ℝ)
      linarith
    exact h1.trans (h2.trans h3)
  have hexp_n : Real.exp (- ((n : ℝ) / 4)) ≤ Real.exp (- (p.d D : ℝ) ^ 3) := by
    apply Real.exp_le_exp.2
    have hd1 : (1 : ℝ) ≤ (p.d D : ℝ) := by exact_mod_cast one_le_d_top p hD
    have hd3 : (p.d D : ℝ) ^ 3 ≤ (p.d D : ℝ) ^ (j - 1) :=
      pow_le_pow_right₀ hd1 (by omega : 3 ≤ j - 1)
    linarith
  calc
    μ.probOf {s | 4 * (p.d D : ℝ) ^ (j - 1) <
        (cycDegree G p.J (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s)) j x : ℝ)}
      ≤ (G_disj.card : ℝ) * q ^ (n * (j - 1)) := hprob_disj
    _ ≤ (F_cand.card.choose n : ℝ) * (q ^ (j - 1)) ^ n := by
        rw [Nat.mul_comm n (j - 1), pow_mul]
        exact mul_le_mul_of_nonneg_right hG_le_choose (pow_nonneg (pow_nonneg hq0 _) _)
    _ ≤ ((F_cand.card : ℝ) ^ n / (n.factorial : ℝ)) * (q ^ (j - 1)) ^ n :=
        mul_le_mul_of_nonneg_right (choose_cast_le_pow_div_factorial _ _)
          (pow_nonneg (pow_nonneg hq0 _) _)
    _ = ((F_cand.card : ℝ) * q ^ (j - 1)) ^ n / (n.factorial : ℝ) := by
        rw [div_mul_eq_mul_div, ← mul_pow]
    _ ≤ ((p.d D : ℝ) ^ (j - 1)) ^ n / (n.factorial : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
        exact pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) hFq_le_d n
    _ ≤ (Real.exp 1 * (p.d D : ℝ) ^ (j - 1) / (n : ℝ)) ^ n :=
        pow_div_factorial_le_exp_div_pow hd_pow0 hn_pos
    _ ≤ (Real.exp (-(1 / 4 : ℝ))) ^ n :=
        pow_le_pow_left₀ (div_nonneg (mul_nonneg (Real.exp_pos 1).le hd_pow0)
          (Nat.cast_nonneg _)) hratio_le n
    _ = Real.exp (- ((n : ℝ) / 4)) := by
        rw [← Real.exp_nat_mul]
        congr 1; ring
    _ ≤ Real.exp (- (p.d D : ℝ) ^ 3) := hexp_n

private lemma E_cyc_prob_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : G.maxDegree ≤ D) (e : G.edgeSet) :
    (sampleDist G p hD).probOf
        {s | ∃ c : Fin (p.Q D), ∃ j ∈ p.J, 4 * (p.d D : ℝ) ^ (j - 1) <
          (cycDegree G p.J (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s)) j (e, c) : ℝ)} ≤
      (3 * (p.g : ℝ) * (D : ℝ)) * Real.exp (- (p.d D : ℝ) ^ 3) := by
  let μ := sampleDist G p hD
  let E : Fin (p.Q D) → ℕ → Set (GlobalSample G (p.Q D)) := fun c j =>
    {s | 4 * (p.d D : ℝ) ^ (j - 1) <
      (cycDegree G p.J (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s)) j (e, c) : ℝ)}
  have hset : {s | ∃ c : Fin (p.Q D), ∃ j ∈ p.J, 4 * (p.d D : ℝ) ^ (j - 1) <
      (cycDegree G p.J (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s)) j (e, c) : ℝ)} =
      ⋃ c ∈ (Finset.univ : Finset (Fin (p.Q D))), ⋃ j ∈ p.J, E c j := by
    ext s; simp [E]
  rw [hset]
  calc
    μ.probOf (⋃ c ∈ (Finset.univ : Finset (Fin (p.Q D))), ⋃ j ∈ p.J, E c j)
      ≤ ∑ c ∈ (Finset.univ : Finset (Fin (p.Q D))), μ.probOf (⋃ j ∈ p.J, E c j) :=
          μ.probOf_biUnion_le _ _
    _ ≤ ∑ c ∈ (Finset.univ : Finset (Fin (p.Q D))), ∑ j ∈ p.J, μ.probOf (E c j) :=
          Finset.sum_le_sum fun c _ => μ.probOf_biUnion_le p.J (E c)
    _ ≤ ∑ _c ∈ (Finset.univ : Finset (Fin (p.Q D))),
          ∑ _j ∈ p.J, Real.exp (- (p.d D : ℝ) ^ 3) := by
          refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun j hj => ?_
          exact cycDegree_stage1_tail_le G p hD hdeg (e, c) hj
    _ = (p.Q D : ℝ) * ((p.J.card : ℝ) * Real.exp (- (p.d D : ℝ) ^ 3)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
    _ ≤ (3 * (D : ℝ)) * ((p.g : ℝ) * Real.exp (- (p.d D : ℝ) ^ 3)) := by
          have h1 : (p.J.card : ℝ) * Real.exp (- (p.d D : ℝ) ^ 3) ≤
              (p.g : ℝ) * Real.exp (- (p.d D : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast J_card_le_top p) (Real.exp_pos _).le
          exact mul_le_mul (p.Q_le_three_D hD) h1
            (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) (by positivity)
    _ = (3 * (p.g : ℝ) * (D : ℝ)) * Real.exp (- (p.d D : ℝ) ^ 3) := by ring

end CycleFactorTails

section ListsTail

/-- Lemma 3: for large `D`, at every job edge `e`, the surviving list size after
Stage 1 and Stage 2 pruning falls below `(1 - p.ζ) * p.d D` with probability at
most `Real.exp (- (D : ℝ) ^ κ₁)`. -/
theorem lemma_lists_tail (p : Params) :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∃ D₁ : ℕ, ∀ D : ℕ, D₁ ≤ D → ∀ (hD : 1 ≤ D),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.maxDegree ≤ D →
        ∀ e : G.edgeSet,
          (sampleDist G p hD).probOf
            {s | ((listsAtJob G (prunedSet G p D s) e).card : ℝ) < (1 - p.ζ) * (p.d D : ℝ)} ≤
            Real.exp (- (D : ℝ) ^ κ₁) := by
  let κ₁ : ℝ := p.θ / 4
  have hκ₁_pos : 0 < κ₁ := div_pos p.θ_pos (by norm_num)
  have hθ_lt_ν : p.θ < p.ν := by
    have h1 : p.θ ≤ p.ν / 4 := min_le_left _ _
    linarith [p.ν_pos]
  have hκ₁_lt_half_θ : κ₁ < p.θ / 2 := by
    change p.θ / 4 < p.θ / 2
    linarith [p.θ_pos]
  have hκ₁_lt_ν : κ₁ < p.ν := lt_trans hκ₁_lt_half_θ (lt_trans (half_lt_self p.θ_pos) hθ_lt_ν)
  have hθ_lt_ν_diff : 0 < p.ν - p.θ := sub_pos.2 hθ_lt_ν
  obtain ⟨D_wit, hDwit_pos, hDwit⟩ := shortIncCycle_tail_exp_le p
  obtain ⟨D_d, _, hD_d⟩ := eventually_half_rpow_le_d p
  obtain ⟨D_short_dom, _, hD_short_dom⟩ :=
    exists_nat_rpow_ge_top (2 / (p.ζ / 2)) (p.ν - p.θ) hθ_lt_ν_diff
  obtain ⟨D_init_abs, _, hD_init_abs⟩ :=
    eventually_poly_exp_le_quarter 0 ((p.ζ / 2) ^ 2 / 4) p.ν κ₁ le_rfl
      (by have := p.ζ_pos; positivity) hκ₁_pos hκ₁_lt_ν
  obtain ⟨D_short_abs, _, hD_short_abs⟩ :=
    eventually_poly_exp_le_quarter 0 1 (p.θ / 2) κ₁ le_rfl
      one_pos hκ₁_pos hκ₁_lt_half_θ
  obtain ⟨D_res_abs, _, hD_res_abs⟩ :=
    eventually_poly_exp_le_quarter 6 (p.ζ ^ 2 / (2 * (2 + p.ζ))) p.ν κ₁
      (by norm_num) (by have := p.ζ_pos; positivity) hκ₁_pos hκ₁_lt_ν
  obtain ⟨D_cyc_abs, _, hD_cyc_abs⟩ :=
    eventually_poly_exp_le_quarter (3 * (p.g : ℝ)) (1 / 2 : ℝ) p.ν κ₁
      (by positivity) (by norm_num) hκ₁_pos hκ₁_lt_ν
  let D₁ := max (max D_wit D_d)
    (max D_short_dom (max (max D_init_abs D_short_abs) (max D_res_abs D_cyc_abs)))
  refine ⟨κ₁, hκ₁_pos, D₁, fun D hD hD1 n G _ hdeg e => ?_⟩
  have hD_wit : D_wit ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hD_d_le : D_d ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hD_sd : D_short_dom ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  have hD_ia : D_init_abs ≤ D :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (le_trans (le_max_right _ _) hD)
  have hD_sa : D_short_abs ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
      (le_trans (le_max_right _ _) hD)
  have hD_ra : D_res_abs ≤ D :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (le_max_right _ _) hD)
  have hD_ca : D_cyc_abs ≤ D :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (le_max_right _ _) hD)
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hd_half : (1 / 2 : ℝ) * (D : ℝ) ^ p.ν ≤ (p.d D : ℝ) := hD_d D hD_d_le
  have hθ_le_zd : (D : ℝ) ^ p.θ ≤ (p.ζ / 2) * (p.d D : ℝ) := by
    have h1 := hD_short_dom D hD_sd
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hDpos.le p.θ)
    have hadd : (D : ℝ) ^ (p.ν - p.θ) * (D : ℝ) ^ p.θ = (D : ℝ) ^ p.ν := by
      rw [← Real.rpow_add hDpos, sub_add_cancel]
    rw [hadd] at hmul
    have hζ2 : 0 < p.ζ / 2 := half_pos p.ζ_pos
    have h2 : (D : ℝ) ^ p.θ ≤ (p.ζ / 2) * ((1 / 2 : ℝ) * (D : ℝ) ^ p.ν) := by
      calc
        (D : ℝ) ^ p.θ = (p.ζ / 2 / 2) * ((2 / (p.ζ / 2)) * (D : ℝ) ^ p.θ) := by
          field_simp [p.ζ_pos.ne']
        _ ≤ (p.ζ / 2 / 2) * (D : ℝ) ^ p.ν :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = (p.ζ / 2) * ((1 / 2 : ℝ) * (D : ℝ) ^ p.ν) := by ring
    exact h2.trans (mul_le_mul_of_nonneg_left hd_half hζ2.le)
  let μ := sampleDist G p hD1
  let E_init : Set (GlobalSample G (p.Q D)) :=
    {s | ((listsAtJob G (sampleFinset G s) e).card : ℝ) ≤ (1 - p.ζ / 2) * (p.d D : ℝ)}
  let E_short : Set (GlobalSample G (p.Q D)) :=
    {s | Nat.floor ((D : ℝ) ^ p.θ) ≤ (badAtJob G p D s e).card}
  let E_res : Set (GlobalSample G (p.Q D)) :=
    {s | ∃ r ∈ resAtEdge G p D e,
      (1 + p.ζ) * (p.d D : ℝ) < (resDegree G (sampleFinset G s) r : ℝ)}
  let E_cyc : Set (GlobalSample G (p.Q D)) :=
    {s | ∃ c : Fin (p.Q D), ∃ j ∈ p.J, 4 * (p.d D : ℝ) ^ (j - 1) <
      (cycDegree G p.J (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s)) j (e, c) : ℝ)}
  have hsub : {s | ((listsAtJob G (prunedSet G p D s) e).card : ℝ) < (1 - p.ζ) * (p.d D : ℝ)} ⊆
      E_init ∪ E_short ∪ E_res ∪ E_cyc := by
    intro s hs
    by_contra hnone
    have hnot_init : ¬ s ∈ E_init := fun h => hnone (Or.inl (Or.inl (Or.inl h)))
    have hnot_short : ¬ s ∈ E_short := fun h => hnone (Or.inl (Or.inl (Or.inr h)))
    have hnot_res : ¬ s ∈ E_res := fun h => hnone (Or.inl (Or.inr h))
    have hnot_cyc : ¬ s ∈ E_cyc := fun h => hnone (Or.inr h)
    let S₀ := sampleFinset G s
    let S₁ := stage1Prune G (p.Q D) p.J p.T S₀
    let S₂ := prunedSet G p D s
    have h12 : listsAtJob G S₁ e ⊆ listsAtJob G S₂ e := by
      classical
      intro x hx
      rw [listsAtJob, Finset.mem_filter] at hx
      rcases hx with ⟨hx₁, hxe⟩
      refine Finset.mem_filter.2 ⟨?_, hxe⟩
      refine Finset.mem_filter.2 ⟨hx₁, ?_⟩
      rintro (⟨r, hmr, hdeg_r⟩ | ⟨j, hj, hcyc_j⟩)
      · have hr_mem : r ∈ resAtEdge G p D e := mem_resAtEdge_of_meets G p D e hxe hmr
        have h10 : S₁ ⊆ S₀ := stage1Prune_subset (G := G) (J := p.J) (T := p.T)
        have hres_mono : resDegree G S₁ r ≤ resDegree G S₀ r := by
          unfold resDegree
          exact Finset.card_le_card (Finset.filter_subset_filter _ h10)
        have hres_monoR : (resDegree G S₁ r : ℝ) ≤ (resDegree G S₀ r : ℝ) := by
          exact_mod_cast hres_mono
        exact hnot_res ⟨r, hr_mem, hdeg_r.trans_le hres_monoR⟩
      · have hx_eq : x = (e, x.2) := Prod.ext hxe rfl
        rw [hx_eq] at hcyc_j
        exact hnot_cyc ⟨x.2, j, hj, hcyc_j⟩
    have h01 : listsAtJob G S₀ e ⊆ listsAtJob G S₁ e ∪ badAtJob G p D s e := by
      classical
      intro x hx
      rw [listsAtJob, Finset.mem_filter] at hx
      rcases hx with ⟨hx₀, hxe⟩
      by_cases hcyc : OnShortIncCycle G (p.Q D) p.J S₀ p.T x
      · exact Finset.mem_union_right _ ((mem_badAtJob_iff G p D s e x).2 ⟨hx₀, hxe, hcyc⟩)
      · exact Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hx₀, hcyc⟩, hxe⟩)
    have hcard_le : (listsAtJob G S₀ e).card ≤ (listsAtJob G S₂ e).card + (badAtJob G p D s e).card := by
      have h1 := (Finset.card_le_card h01).trans (Finset.card_union_le _ _)
      exact h1.trans (Nat.add_le_add_right (Finset.card_le_card h12) _)
    have hcard_real : ((listsAtJob G S₀ e).card : ℝ) ≤
        ((listsAtJob G S₂ e).card : ℝ) + ((badAtJob G p D s e).card : ℝ) := by
      exact_mod_cast hcard_le
    have hinit_gt : (1 - p.ζ / 2) * (p.d D : ℝ) < ((listsAtJob G S₀ e).card : ℝ) :=
      not_le.1 hnot_init
    have hbad_lt : ((badAtJob G p D s e).card : ℝ) ≤ (D : ℝ) ^ p.θ := by
      have hnat : (badAtJob G p D s e).card ≤ Nat.floor ((D : ℝ) ^ p.θ) :=
        Nat.le_of_lt (not_le.1 hnot_short)
      have hcast : ((badAtJob G p D s e).card : ℝ) ≤ (Nat.floor ((D : ℝ) ^ p.θ) : ℝ) := by
        exact_mod_cast hnat
      exact hcast.trans (Nat.floor_le (Real.rpow_nonneg hDpos.le p.θ))
    have hfinal : (1 - p.ζ) * (p.d D : ℝ) < ((listsAtJob G S₂ e).card : ℝ) := by
      linarith
    have hs_lt : ((listsAtJob G S₂ e).card : ℝ) < (1 - p.ζ) * (p.d D : ℝ) := hs
    linarith
  have hp_init : μ.probOf E_init ≤ (1 / 4 : ℝ) * Real.exp (- (D : ℝ) ^ κ₁) := by
    have h1 := E_init_prob_le G p hD1 e
    have h2 : Real.exp (- (p.ζ / 2) ^ 2 * (p.d D : ℝ) / 2) ≤
        Real.exp (- ((p.ζ / 2) ^ 2 / 4) * (D : ℝ) ^ p.ν) := by
      apply Real.exp_le_exp.2
      have hsq : 0 ≤ (p.ζ / 2) ^ 2 / 2 := by positivity
      have := mul_le_mul_of_nonneg_left hd_half hsq
      linarith
    have h3 := hD_init_abs D hD_ia
    simp only [zero_mul, add_zero, one_mul] at h3
    exact h1.trans (h2.trans h3)
  have hp_short : μ.probOf E_short ≤ (1 / 4 : ℝ) * Real.exp (- (D : ℝ) ^ κ₁) := by
    have h1 := hDwit D hD_wit hD1 n G hdeg e
    have h2 := hD_short_abs D hD_sa
    simp only [zero_mul, add_zero, one_mul] at h2
    have h2' : Real.exp (- (D : ℝ) ^ (p.θ / 2)) ≤ (1 / 4 : ℝ) * Real.exp (- (D : ℝ) ^ κ₁) := by
      simpa [neg_mul] using h2
    exact h1.trans h2'
  have hp_res : μ.probOf E_res ≤ (1 / 4 : ℝ) * Real.exp (- (D : ℝ) ^ κ₁) := by
    have h1 := E_res_prob_le G p hD1 hdeg e
    have h2 : Real.exp (- (p.ζ ^ 2 / (2 + p.ζ)) * (p.d D : ℝ)) ≤
        Real.exp (- (p.ζ ^ 2 / (2 * (2 + p.ζ))) * (D : ℝ) ^ p.ν) := by
      apply Real.exp_le_exp.2
      have hc0 : 0 ≤ p.ζ ^ 2 / (2 + p.ζ) := by have := p.ζ_pos; positivity
      have hmul_half := mul_le_mul_of_nonneg_left hd_half hc0
      have heq : (p.ζ ^ 2 / (2 * (2 + p.ζ))) * (D : ℝ) ^ p.ν =
          (p.ζ ^ 2 / (2 + p.ζ)) * ((1 / 2 : ℝ) * (D : ℝ) ^ p.ν) := by
        have := p.ζ_pos
        field_simp
      linarith
    have hmul : (1 + 6 * (D : ℝ)) * Real.exp (- (p.ζ ^ 2 / (2 + p.ζ)) * (p.d D : ℝ)) ≤
        (1 + 6 * (D : ℝ)) * Real.exp (- (p.ζ ^ 2 / (2 * (2 + p.ζ))) * (D : ℝ) ^ p.ν) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    exact h1.trans (hmul.trans (hD_res_abs D hD_ra))
  have hp_cyc : μ.probOf E_cyc ≤ (1 / 4 : ℝ) * Real.exp (- (D : ℝ) ^ κ₁) := by
    have h1 := E_cyc_prob_le G p hD1 hdeg e
    have hd1 : (1 : ℝ) ≤ (p.d D : ℝ) := by exact_mod_cast one_le_d_top p hD1
    have hd3 : (p.d D : ℝ) ≤ (p.d D : ℝ) ^ 3 := by
      calc (p.d D : ℝ) = (p.d D : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (p.d D : ℝ) ^ 3 := pow_le_pow_right₀ hd1 (by norm_num)
    have hexp : Real.exp (- (p.d D : ℝ) ^ 3) ≤ Real.exp (- (1 / 2 : ℝ) * (D : ℝ) ^ p.ν) := by
      apply Real.exp_le_exp.2
      linarith
    have hcoef : 3 * (p.g : ℝ) * (D : ℝ) ≤ 1 + 3 * (p.g : ℝ) * (D : ℝ) := by linarith
    have hmul : (3 * (p.g : ℝ) * (D : ℝ)) * Real.exp (- (p.d D : ℝ) ^ 3) ≤
        (1 + 3 * (p.g : ℝ) * (D : ℝ)) * Real.exp (- (1 / 2 : ℝ) * (D : ℝ) ^ p.ν) :=
      mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity)
    exact h1.trans (hmul.trans (hD_cyc_abs D hD_ca))
  have hm := μ.probOf_mono hsub
  have hu1 := μ.probOf_union_le (E_init ∪ E_short ∪ E_res) E_cyc
  have hu2 := μ.probOf_union_le (E_init ∪ E_short) E_res
  have hu3 := μ.probOf_union_le E_init E_short
  linarith

end ListsTail

section BallUnion

private lemma card_edges_incident_le_top {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D : ℕ} (hdeg : G.maxDegree ≤ D) (v : Fin n) :
    (incidentEdgesFinset G v).card ≤ D :=
  card_incidentEdgesFinset_le G v hdeg

private lemma card_edgeInBall_le_top {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D : ℕ} (hD : 1 ≤ D) (hdeg : G.maxDegree ≤ D) (u : Fin n) (r : ℕ) :
    (edgeInBallFinset G u r).card ≤ (r + 1) * D ^ (r + 1) := by
  classical
  have hvertex : (inVertexBallFinset G u r).card ≤ (r + 1) * D ^ r := by
    calc
      (inVertexBallFinset G u r).card ≤ ∑ j ∈ Finset.range (r + 1), D ^ j :=
        card_inVertexBall_le u r D hdeg
      _ ≤ ∑ _j ∈ Finset.range (r + 1), D ^ r :=
        Finset.sum_le_sum fun j hj =>
          Nat.pow_le_pow_right hD (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
      _ = (r + 1) * D ^ r := by rw [Finset.sum_const, smul_eq_mul, Finset.card_range]
  have hsub : edgeInBallFinset G u r ⊆
      (inVertexBallFinset G u r).biUnion (fun v => incidentEdgesFinset G v) := by
    intro e he
    obtain ⟨v, hv, hvb⟩ := mem_edgeInBallFinset.1 he
    exact Finset.mem_biUnion.2 ⟨v, mem_inVertexBallFinset.2 hvb,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩
  calc
    (edgeInBallFinset G u r).card
      ≤ ((inVertexBallFinset G u r).biUnion (fun v => incidentEdgesFinset G v)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ v ∈ inVertexBallFinset G u r, (incidentEdgesFinset G v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ inVertexBallFinset G u r, D :=
        Finset.sum_le_sum fun v _ => card_edges_incident_le_top G hdeg v
    _ = (inVertexBallFinset G u r).card * D := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ((r + 1) * D ^ r) * D := Nat.mul_le_mul_right D hvertex
    _ = (r + 1) * D ^ (r + 1) := by rw [pow_succ, mul_assoc]

/-- Union bound for `GoodListsInBall` over all edges in the `ℓ`-ball around `u`,
for `ℓ ≤ Nat.ceil ((Real.log (D : ℝ)) ^ 2) + 4`. -/
theorem goodListsInBall_compl_prob_le (p : Params) :
    ∃ κ₁' : ℝ, 0 < κ₁' ∧ ∃ D₁' : ℕ, ∀ D : ℕ, D₁' ≤ D → ∀ (hD : 1 ≤ D),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.maxDegree ≤ D →
        ∀ (u : Fin n) (ℓ : ℕ), ℓ ≤ Nat.ceil ((Real.log (D : ℝ)) ^ 2) + 4 →
          (sampleDist G p hD).probOf {s | ¬ GoodListsInBall G p D u ℓ s} ≤
            Real.exp (- (D : ℝ) ^ κ₁') := by
  obtain ⟨κ₁, hκ₁, D₁, hlists⟩ := lemma_lists_tail p
  let κ₁' : ℝ := κ₁ / 2
  have hκ₁'_pos : 0 < κ₁' := half_pos hκ₁
  let C_log : ℝ := 14 * (6 / κ₁) ^ 3 + 1
  obtain ⟨D_log, _, hD_log⟩ := exists_nat_rpow_ge_top C_log κ₁' hκ₁'_pos
  refine ⟨κ₁', hκ₁'_pos, max 3 (max D₁ D_log), fun D hD hD1 n G _ hdeg u ℓ hℓ => ?_⟩
  have hD3 : 3 ≤ D := le_trans (le_max_left _ _) hD
  have hD_lists : D₁ ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  have hD_l : D_log ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  have hD1_real : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  let μ := sampleDist G p hD1
  have hsub : {s : GlobalSample G (p.Q D) | ¬ GoodListsInBall G p D u ℓ s} ⊆
      ⋃ e ∈ edgeInBallFinset G u ℓ,
        {s | ((listsAtJob G (prunedSet G p D s) e).card : ℝ) < (1 - p.ζ) * (p.d D : ℝ)} := by
    intro s hs
    simp only [Set.mem_ofPred_eq, GoodListsInBall, not_forall, not_le] at hs
    rcases hs with ⟨e, he_ball, hcard⟩
    exact Set.mem_biUnion (mem_edgeInBallFinset.2 he_ball) hcard
  have hub : μ.probOf {s | ¬ GoodListsInBall G p D u ℓ s} ≤
      ((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1) * Real.exp (- (D : ℝ) ^ κ₁) := by
    calc
      μ.probOf {s | ¬ GoodListsInBall G p D u ℓ s}
        ≤ ∑ e ∈ edgeInBallFinset G u ℓ,
            μ.probOf {s | ((listsAtJob G (prunedSet G p D s) e).card : ℝ) <
              (1 - p.ζ) * (p.d D : ℝ)} :=
          (μ.probOf_mono hsub).trans (μ.probOf_biUnion_le (edgeInBallFinset G u ℓ) _)
      _ ≤ ∑ _e ∈ edgeInBallFinset G u ℓ, Real.exp (- (D : ℝ) ^ κ₁) :=
          Finset.sum_le_sum fun e _ => hlists D hD_lists hD1 n G hdeg e
      _ = ((edgeInBallFinset G u ℓ).card : ℝ) * Real.exp (- (D : ℝ) ^ κ₁) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1)) * Real.exp (- (D : ℝ) ^ κ₁) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact_mod_cast card_edgeInBall_le_top G hD1 hdeg u ℓ
      _ = ((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1) * Real.exp (- (D : ℝ) ^ κ₁) := by ring
  let x : ℝ := Real.log (D : ℝ)
  have hx1 : 1 ≤ x := by
    have hexp_le : Real.exp 1 ≤ (D : ℝ) := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h3D : (3 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD3
      linarith
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (D : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp_le
  have hℓ1_le : ((ℓ + 1 : ℕ) : ℝ) ≤ 7 * x ^ 2 := by
    have hceil : (Nat.ceil (x ^ 2) : ℝ) < x ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg x)
    have hℓ_le : (ℓ : ℝ) ≤ Nat.ceil (x ^ 2) + 4 := by exact_mod_cast hℓ
    have hx2_ge1 : 1 ≤ x ^ 2 := by nlinarith
    push_cast
    linarith
  have hx2_le_x3 : x ^ 2 ≤ x ^ 3 := by nlinarith [sq_nonneg x]
  have hℓ1_exp : ((ℓ + 1 : ℕ) : ℝ) ≤ Real.exp (7 * x ^ 3) := by
    have h1 : ((ℓ + 1 : ℕ) : ℝ) ≤ 7 * x ^ 3 := hℓ1_le.trans (mul_le_mul_of_nonneg_left hx2_le_x3 (by norm_num))
    have h2 : 7 * x ^ 3 ≤ Real.exp (7 * x ^ 3) := by
      have := Real.add_one_le_exp (7 * x ^ 3)
      linarith
    exact h1.trans h2
  have hDpow_exp : (D : ℝ) ^ (ℓ + 1) ≤ Real.exp (7 * x ^ 3) := by
    have hDeq : (D : ℝ) ^ (ℓ + 1) = Real.exp (((ℓ + 1 : ℕ) : ℝ) * x) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hDpos, mul_comm]
    rw [hDeq]
    apply Real.exp_le_exp.2
    have hmul := mul_le_mul_of_nonneg_right hℓ1_le (by linarith : 0 ≤ x)
    exact hmul.trans_eq (by ring)
  have hprod_exp : ((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1) ≤ Real.exp (14 * x ^ 3) := by
    have hmul := mul_le_mul hℓ1_exp hDpow_exp (pow_nonneg hDpos.le _) (Real.exp_pos _).le
    rw [← Real.exp_add, show 7 * x ^ 3 + 7 * x ^ 3 = 14 * x ^ 3 by ring] at hmul
    exact hmul
  have hx_bound : x ≤ (6 / κ₁) * (D : ℝ) ^ (κ₁ / 6) := by
    have h1 := log_le_rpow_div (κ₁ / 6) (div_pos hκ₁ (by norm_num)) hDpos
    have h2 : (D : ℝ) ^ (κ₁ / 6) / (κ₁ / 6) = (6 / κ₁) * (D : ℝ) ^ (κ₁ / 6) := by ring
    exact h1.trans_eq h2
  have hx3_bound : 14 * x ^ 3 ≤ (C_log - 1) * (D : ℝ) ^ κ₁' := by
    have hp := pow_le_pow_left₀ (by linarith : 0 ≤ x) hx_bound 3
    have hD_cubed : ((D : ℝ) ^ (κ₁ / 6)) ^ 3 = (D : ℝ) ^ κ₁' := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hDpos.le]
      congr 1; dsimp [κ₁']; ring
    rw [mul_pow, hD_cubed] at hp
    have hmul := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 14)
    have hCeq : 14 * ((6 / κ₁) ^ 3 * (D : ℝ) ^ κ₁') = (C_log - 1) * (D : ℝ) ^ κ₁' := by
      dsimp [C_log]; ring
    exact hmul.trans_eq hCeq
  have hlog_absorb : 14 * x ^ 3 - (D : ℝ) ^ κ₁ ≤ - (D : ℝ) ^ κ₁' := by
    have hC := hD_log D hD_l
    have hDκ'_nonneg : 0 ≤ (D : ℝ) ^ κ₁' := Real.rpow_nonneg hDpos.le κ₁'
    have hmul := mul_le_mul_of_nonneg_right hC hDκ'_nonneg
    have hsq : (D : ℝ) ^ κ₁' * (D : ℝ) ^ κ₁' = (D : ℝ) ^ κ₁ := by
      rw [← Real.rpow_add hDpos]
      congr 1; dsimp [κ₁']; ring
    rw [hsq] at hmul
    linarith
  calc
    μ.probOf {s | ¬ GoodListsInBall G p D u ℓ s}
      ≤ ((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1) * Real.exp (- (D : ℝ) ^ κ₁) := hub
    _ ≤ Real.exp (14 * x ^ 3) * Real.exp (- (D : ℝ) ^ κ₁) :=
        mul_le_mul_of_nonneg_right hprod_exp (Real.exp_pos _).le
    _ = Real.exp (14 * x ^ 3 - (D : ℝ) ^ κ₁) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (- (D : ℝ) ^ κ₁') := Real.exp_le_exp.2 hlog_absorb

end BallUnion

end

end AECC.IncidencePruning
