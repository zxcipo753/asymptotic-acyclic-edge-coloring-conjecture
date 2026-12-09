import AECC.TrajMoments.LegalColors
import AECC.TrajMoments.Moments
import AECC.TrajMoments.Completion

/-!
# Pipeline Assembly Helper

Discharges `AECC.SpecGate.AsymptoticAcyclicEdgeColoringFinStmt` given any
constructor of `HostData b.toParams`, bridging `exists_good_partial_coloring_via_lll`
(Section 5) directly to `complete_acyclic_coloring_from_partial` (Section 6),
plus ball-size/exponential-absorption and `GoodEvent` locality lemmas used to
instantiate `HostData`.
-/

namespace AECC.TrajMoments

open AECC.SpecGate AECC.ProbTools

noncomputable section

lemma card_inVertexBall_le_mul {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D : ℕ} (hD : 1 ≤ D) (hdeg : G.maxDegree ≤ D) (u : Fin n) (r : ℕ) :
    (inVertexBallFinset G u r).card ≤ (r + 1) * D ^ r := by
  calc
    (inVertexBallFinset G u r).card
        ≤ ∑ j ∈ Finset.range (r + 1), D ^ j := card_inVertexBall_le u r D hdeg
    _ ≤ ∑ _j ∈ Finset.range (r + 1), D ^ r := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_le : j ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          exact Nat.pow_le_pow_right hD hj_le
    _ = (r + 1) * D ^ r := by simp

private lemma card_edges_incident_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D : ℕ} (hdeg : G.maxDegree ≤ D) (v : Fin n) :
    (Finset.univ.filter fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n))).card ≤ D := by
  classical
  let f : G.edgeSet → Fin n := fun e =>
    if hv : v ∈ (e : Sym2 (Fin n)) then Sym2.Mem.other hv else v
  have hmaps : Set.MapsTo f
      ↑(Finset.univ.filter fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)))
      ↑(G.neighborFinset v) := by
    intro e he
    rw [Finset.mem_coe, Finset.mem_filter] at he
    have hv : v ∈ (e : Sym2 (Fin n)) := he.2
    have hfeq : f e = Sym2.Mem.other hv := dif_pos hv
    rw [Finset.mem_coe, G.mem_neighborFinset, hfeq]
    have hsym : s(v, Sym2.Mem.other hv) = (e : Sym2 (Fin n)) := Sym2.other_spec hv
    exact G.mem_edgeSet.mp (hsym.symm ▸ e.property)
  have hinj : Set.InjOn f
      ↑(Finset.univ.filter fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n))) := by
    intro e₁ he₁ e₂ he₂ hfeq
    rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    have hv₁ : v ∈ (e₁ : Sym2 (Fin n)) := he₁.2
    have hv₂ : v ∈ (e₂ : Sym2 (Fin n)) := he₂.2
    have h1 : f e₁ = Sym2.Mem.other hv₁ := dif_pos hv₁
    have h2 : f e₂ = Sym2.Mem.other hv₂ := dif_pos hv₂
    have hother : Sym2.Mem.other hv₁ = Sym2.Mem.other hv₂ := h1.symm.trans (hfeq.trans h2)
    apply Subtype.ext
    calc
      (e₁ : Sym2 (Fin n)) = s(v, Sym2.Mem.other hv₁) := (Sym2.other_spec hv₁).symm
      _ = s(v, Sym2.Mem.other hv₂) := by rw [hother]
      _ = (e₂ : Sym2 (Fin n)) := Sym2.other_spec hv₂
  calc
    (Finset.univ.filter fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n))).card
        ≤ (G.neighborFinset v).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = G.degree v := G.card_neighborFinset_eq_degree v
    _ ≤ D := le_trans (G.degree_le_maxDegree v) hdeg

lemma card_edgeInBall_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D : ℕ} (hD : 1 ≤ D) (hdeg : G.maxDegree ≤ D) (u : Fin n) (r : ℕ) :
    (edgeInBallFinset G u r).card ≤ (r + 1) * D ^ (r + 1) := by
  classical
  have hsub : edgeInBallFinset G u r ⊆
      (inVertexBallFinset G u r).biUnion
        (fun v => Finset.univ.filter fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n))) := by
    intro e he
    obtain ⟨v, hv, hvb⟩ := mem_edgeInBallFinset.mp he
    exact Finset.mem_biUnion.mpr
      ⟨v, mem_inVertexBallFinset.mpr hvb, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  calc
    (edgeInBallFinset G u r).card
        ≤ ((inVertexBallFinset G u r).biUnion
            (fun v => Finset.univ.filter fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n)))).card :=
          Finset.card_le_card hsub
    _ ≤ ∑ v ∈ inVertexBallFinset G u r,
          (Finset.univ.filter fun e : G.edgeSet => v ∈ (e : Sym2 (Fin n))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ inVertexBallFinset G u r, D :=
        Finset.sum_le_sum fun v _ => card_edges_incident_le G hdeg v
    _ = (inVertexBallFinset G u r).card * D := by simp
    _ ≤ ((r + 1) * D ^ r) * D := Nat.mul_le_mul_right D (card_inVertexBall_le_mul G hD hdeg u r)
    _ = (r + 1) * D ^ (r + 1) := by rw [pow_succ, mul_assoc]

private lemma eventually_log_cube_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ D : ℕ in Filter.atTop, (Real.log (D : ℝ)) ^ 3 ≤ c * (D : ℝ) ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) ha).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,
    Filter.eventually_ge_atTop 1] with D hD h1
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
  change ‖Real.log (D : ℝ) ^ (3 : ℝ)‖ ≤ c * ‖(D : ℝ) ^ a‖ at hD
  have h3 : (3 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
  rw [h3, Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog 3),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hD
  exact hD

/-- Absorbs union-bound polynomial/quasipolynomial factors over `L + 4` balls into
a smaller stretched exponential `exp (- D ^ κ)`. -/
lemma ball_union_exp_absorb {κ₁ κ₂ κ₃ : ℝ} (h₁ : 0 < κ₁) (h₂ : 0 < κ₂) (h₃ : 0 < κ₃) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ D : ℕ in Filter.atTop,
      ∀ ℓ : ℕ, ℓ ≤ Nat.ceil ((Real.log (D : ℝ)) ^ 2) + 4 →
        Real.exp (- (D : ℝ) ^ κ₁) +
          (((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ ℓ) * Real.exp (- (D : ℝ) ^ κ₂) +
          (((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1)) * Real.exp (- (D : ℝ) ^ κ₃) ≤
          Real.exp (- (D : ℝ) ^ κ) := by
  let κ₀ := min κ₁ (min κ₂ κ₃)
  let κ := κ₀ / 2
  have hκ₀ : 0 < κ₀ := lt_min h₁ (lt_min h₂ h₃)
  have hκ : 0 < κ := half_pos hκ₀
  refine ⟨κ, hκ, ?_⟩
  have hpow : Filter.Tendsto (fun D : ℕ => (D : ℝ) ^ κ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hκ).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_log_cube_le hκ₀ (show (0 : ℝ) < 1 / 56 by norm_num),
    hpow.eventually_ge_atTop 2] with D hD3 hcube hDκ
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 1 ≤ D)
  have hDpos : 0 < (D : ℝ) := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (D : ℝ) := by
    have hexp_le : Real.exp 1 ≤ (D : ℝ) := by
      have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have h3D : (3 : ℝ) ≤ D := by exact_mod_cast hD3
      linarith
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (D : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp_le
  have hlog_nonneg : 0 ≤ Real.log (D : ℝ) := by linarith
  have hexp_mono (a : ℝ) (ha : κ₀ ≤ a) :
      Real.exp (- (D : ℝ) ^ a) ≤ Real.exp (- (D : ℝ) ^ κ₀) :=
    Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le hD1 ha))
  have he₁ := hexp_mono κ₁ (min_le_left _ _)
  have he₂ := hexp_mono κ₂ (le_trans (min_le_right _ _) (min_le_left _ _))
  have he₃ := hexp_mono κ₃ (le_trans (min_le_right _ _) (min_le_right _ _))
  intro ℓ hℓ
  let x := Real.log (D : ℝ)
  have hx1 : 1 ≤ x := hlog_ge1
  have hx2 : x ≤ x ^ 2 := by nlinarith
  have hx3 : x ^ 2 ≤ x ^ 3 := by nlinarith [sq_nonneg x]
  have hℓ1 : ((ℓ + 1 : ℕ) : ℝ) ≤ 7 * x ^ 3 := by
    have hceil : (Nat.ceil (x ^ 2) : ℝ) < x ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg x)
    have hℓ_le : (ℓ : ℝ) ≤ Nat.ceil (x ^ 2) + 4 := by exact_mod_cast hℓ
    have h1_le_x3 : (1 : ℝ) ≤ x ^ 3 := by nlinarith [sq_nonneg x]
    push_cast
    linarith
  have hDl1 : (D : ℝ) ^ (ℓ + 1) ≤ Real.exp (7 * x ^ 3) := by
    have hDl_eq : (D : ℝ) ^ (ℓ + 1) = Real.exp (((ℓ + 1 : ℕ) : ℝ) * x) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hDpos, mul_comm]
    rw [hDl_eq]
    apply Real.exp_le_exp.mpr
    have hceil : (Nat.ceil (x ^ 2) : ℝ) < x ^ 2 + 1 := Nat.ceil_lt_add_one (sq_nonneg x)
    have hℓ_le : (ℓ : ℝ) ≤ Nat.ceil (x ^ 2) + 4 := by exact_mod_cast hℓ
    have hℓ_x2 : ((ℓ + 1 : ℕ) : ℝ) ≤ 7 * x ^ 2 := by
      have h1_le_x2 : (1 : ℝ) ≤ x ^ 2 := by nlinarith
      push_cast
      linarith
    calc
      ((ℓ + 1 : ℕ) : ℝ) * x ≤ (7 * x ^ 2) * x := mul_le_mul_of_nonneg_right hℓ_x2 hlog_nonneg
      _ = 7 * x ^ 3 := by ring
  have hDl : (D : ℝ) ^ ℓ ≤ Real.exp (7 * x ^ 3) :=
    (pow_le_pow_right₀ hD1 (Nat.le_succ ℓ)).trans hDl1
  have hcoeff : 1 + ((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ ℓ +
      ((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1) ≤ Real.exp (28 * x ^ 3) := by
    have h21 : 1 + 2 * (7 * x ^ 3) ≤ Real.exp (21 * x ^ 3) := by
      have hlin := Real.add_one_le_exp (21 * x ^ 3)
      have hx3_nonneg : 0 ≤ x ^ 3 := pow_nonneg hlog_nonneg 3
      linarith
    have hmul : (1 + 2 * (7 * x ^ 3)) * Real.exp (7 * x ^ 3) ≤
        Real.exp (21 * x ^ 3) * Real.exp (7 * x ^ 3) :=
      mul_le_mul_of_nonneg_right h21 (Real.exp_pos _).le
    rw [← Real.exp_add, show 21 * x ^ 3 + 7 * x ^ 3 = 28 * x ^ 3 by ring] at hmul
    have hexp_ge1 : 1 ≤ Real.exp (7 * x ^ 3) :=
      Real.one_le_exp (mul_nonneg (by norm_num) (pow_nonneg hlog_nonneg 3))
    have h0 : 1 + ((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ ℓ +
        ((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1) ≤
        (1 + 2 * (7 * x ^ 3)) * Real.exp (7 * x ^ 3) := by
      have hprod₁ : ((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ ℓ ≤ (7 * x ^ 3) * Real.exp (7 * x ^ 3) :=
        mul_le_mul hℓ1 hDl (pow_nonneg hDpos.le _) (by positivity)
      have hprod₂ : ((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1) ≤ (7 * x ^ 3) * Real.exp (7 * x ^ 3) :=
        mul_le_mul hℓ1 hDl1 (pow_nonneg hDpos.le _) (by positivity)
      linarith
    exact h0.trans hmul
  have h28 : 28 * x ^ 3 ≤ (D : ℝ) ^ κ₀ / 2 := by
    dsimp [x] at hcube ⊢
    linarith
  have hhalf : (D : ℝ) ^ κ ≤ (D : ℝ) ^ κ₀ / 2 := by
    have hsplit : (D : ℝ) ^ κ₀ = (D : ℝ) ^ κ * (D : ℝ) ^ κ := by
      rw [← Real.rpow_add hDpos]
      congr 1
      dsimp [κ]
      ring
    have h2 : (D : ℝ) ^ κ * 2 ≤ (D : ℝ) ^ κ₀ := by
      rw [hsplit]
      exact mul_le_mul_of_nonneg_left hDκ (Real.rpow_nonneg hDpos.le _)
    linarith
  have hsum_exp : Real.exp (- (D : ℝ) ^ κ₁) +
      (((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ ℓ) * Real.exp (- (D : ℝ) ^ κ₂) +
      (((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1)) * Real.exp (- (D : ℝ) ^ κ₃) ≤
      (1 + ((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ ℓ +
        ((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1)) * Real.exp (- (D : ℝ) ^ κ₀) := by
    have ht₂ := mul_le_mul_of_nonneg_left he₂ (by positivity : 0 ≤ ((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ ℓ)
    have ht₃ := mul_le_mul_of_nonneg_left he₃ (by positivity : 0 ≤ ((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1))
    linarith
  calc
    Real.exp (- (D : ℝ) ^ κ₁) +
        (((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ ℓ) * Real.exp (- (D : ℝ) ^ κ₂) +
        (((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1)) * Real.exp (- (D : ℝ) ^ κ₃)
        ≤ Real.exp (28 * x ^ 3) * Real.exp (- (D : ℝ) ^ κ₀) :=
          hsum_exp.trans (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)
    _ = Real.exp (28 * x ^ 3 - (D : ℝ) ^ κ₀) := by rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ Real.exp (- (D : ℝ) ^ κ) := Real.exp_le_exp.mpr (by linarith)

lemma goodEvent_dependsOn_of_parts {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Params) (D : ℕ) (sMin : ℝ) (u : Fin n) (ℓ : ℕ)
    (hlists : EventDependsOn
      (fun ω : TapeSpace G (p.Q D) p.R p.rLoc => GoodListsInBall G p D u ℓ (tapeSample G ω))
      (edgeInBallFinset G u (ℓ + 1 + p.rLoc)))
    (hpartial : ∀ k (e : G.edgeSet), ProbTools.DependsOn
      (fun ω : TapeSpace G (p.Q D) p.R p.rLoc =>
        partialColoringAt G p.J (tapePruned G p D ω) (tapeRaw G ω) (tapeKeep G ω) k e)
      (edgeNearEdgeFinset G e (2 * p.rLoc))) :
    EventDependsOn (GoodEvent G p D sMin u ℓ)
      (edgeInBallFinset G u (ℓ + (2 * p.rLoc + 1))) := by
  have hg_le : p.g ≤ p.rLoc := by
    unfold Params.rLoc
    have : 1 ≤ p.T + 2 * p.R + 6 := by omega
    nlinarith [p.hg_ge]
  have hrad_lists : ℓ + 1 + p.rLoc ≤ ℓ + (2 * p.rLoc + 1) := by omega
  have hrad_near : ℓ + 1 + 2 * p.rLoc ≤ ℓ + (2 * p.rLoc + 1) := by omega
  have hrad_mark : ℓ + 1 + p.g ≤ ℓ + (2 * p.rLoc + 1) := by omega
  have imp : ∀ ω₁ ω₂ : TapeSpace G (p.Q D) p.R p.rLoc,
      (∀ e ∈ edgeInBallFinset G u (ℓ + (2 * p.rLoc + 1)), ω₁ e = ω₂ e) →
      ω₁ ∈ GoodEvent G p D sMin u ℓ → ω₂ ∈ GoodEvent G p D sMin u ℓ := by
    intro ω₁ ω₂ hω hgood
    have hlists_eq :
        GoodListsInBall G p D u ℓ (tapeSample G ω₁) ↔
          GoodListsInBall G p D u ℓ (tapeSample G ω₂) := by
      apply hlists ω₁ ω₂
      intro e he
      exact hω e (mem_edgeInBallFinset.mpr (edgeInBall_mono hrad_lists (mem_edgeInBallFinset.mp he)))
    have hcol_eq : ∀ k (e : G.edgeSet), EdgeInBall G u ℓ e →
        partialColoringAt G p.J (tapePruned G p D ω₁) (tapeRaw G ω₁) (tapeKeep G ω₁) k e =
        partialColoringAt G p.J (tapePruned G p D ω₂) (tapeRaw G ω₂) (tapeKeep G ω₂) k e := by
      intro k e he
      apply hpartial k e ω₁ ω₂
      intro f hf
      exact hω f (mem_edgeInBallFinset.mpr
        (edgeInBall_mono hrad_near (edgeInBall_trans_near he (mem_edgeNearEdgeFinset.mp hf))))
    refine ⟨hlists_eq.mp hgood.1, ?_, ?_, ?_⟩
    · intro v hv
      have heq_blank : blankDegreeOf G (tapePhi G p D ω₂) v =
          blankDegreeOf G (tapePhi G p D ω₁) v := by
        unfold blankDegreeOf
        refine congrArg Finset.card (Finset.ext fun e => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun hve => by
          have he_eq : tapePhi G p D ω₁ e = tapePhi G p D ω₂ e :=
            hcol_eq p.R e ⟨v, hve, hv⟩
          rw [he_eq]
      rw [heq_blank]
      exact hgood.2.1 v hv
    · intro v hv i hi
      have heq_col : coloredDegreeOf G
            (partialColoringAt G p.J (tapePruned G p D ω₂) (tapeRaw G ω₂) (tapeKeep G ω₂) i) v =
          coloredDegreeOf G
            (partialColoringAt G p.J (tapePruned G p D ω₁) (tapeRaw G ω₁) (tapeKeep G ω₁) i) v := by
        unfold coloredDegreeOf
        refine congrArg Finset.card (Finset.ext fun e => ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_congr_right fun hve => by
          have he_eq := hcol_eq i e ⟨v, hve, hv⟩
          rw [he_eq]
      rw [heq_col]
      exact hgood.2.2.1 v hv i hi
    · intro e he
      have hm_eq := markCertificate_dependsOn_ball G p D sMin he ω₁ ω₂ (fun f hf =>
        hω f (mem_edgeInBallFinset.mpr (edgeInBall_mono hrad_mark (mem_edgeInBallFinset.mp hf))))
      exact hm_eq.mp (hgood.2.2.2 e he)
  intro ω₁ ω₂ hω
  exact ⟨imp ω₁ ω₂ hω, imp ω₂ ω₁ (fun e he => (hω e he).symm)⟩

/-- Discharges Theorem 1 (finitary `Fin n` version) given any `HostData` constructor
for `b.toParams`. -/
theorem fin_asymptotic_acyclic_edge_coloring_of_hostData
    (mkHost : ∀ b : BudgetParams, HostData b.toParams) :
    AsymptoticAcyclicEdgeColoringFinStmt := by
  intro E hE_pos
  let b : BudgetParams := ⟨E, hE_pos⟩
  let hd := mkHost b
  obtain ⟨D_lll, hlll⟩ :=
    Filter.eventually_atTop.mp (exists_good_partial_coloring_via_lll b hd)
  obtain ⟨D_comp, hcomp⟩ := complete_acyclic_coloring_from_partial b
  refine ⟨max D_lll D_comp, ?_⟩
  intro D hD n G _ hdeg
  obtain ⟨Φ₁, hprop, hnoshort, hblank, hsq⟩ :=
    hlll D (le_trans (le_max_left _ _) hD) G hdeg
  let r : ℕ := Nat.floor ((b.γ + b.z₀) * (D : ℝ))
  let s : ℕ := Nat.floor (3 * b.δ * (D : ℝ) / 4)
  have hr_nonneg : 0 ≤ (b.γ + b.z₀) * (D : ℝ) := by
    have hγ := b.γ_pos
    have hz₀ : 0 < b.z₀ := div_pos hγ (by norm_num)
    positivity
  have hs_nonneg : 0 ≤ 3 * b.δ * (D : ℝ) / 4 := by
    have hδ : 0 < b.δ := b.γ_pos
    positivity
  have hr_le : (r : ℝ) ≤ (b.γ + b.δ) * (D : ℝ) := by
    calc
      (r : ℝ) ≤ (b.γ + b.z₀) * (D : ℝ) := Nat.floor_le hr_nonneg
      _ ≤ (b.γ + b.δ) * (D : ℝ) := by
            have hz₀_le : b.z₀ ≤ b.δ := by
              unfold BudgetParams.z₀ BudgetParams.δ
              linarith [b.γ_pos]
            exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg D)
  have hs_le : (s : ℝ) ≤ b.δ * (D : ℝ) := by
    calc
      (s : ℝ) ≤ 3 * b.δ * (D : ℝ) / 4 := Nat.floor_le hs_nonneg
      _ ≤ b.δ * (D : ℝ) := by
            have hδ : 0 < b.δ := b.γ_pos
            nlinarith [Nat.cast_nonneg (α := ℝ) D]
  have hblank_nat : ∀ v : Fin n, blankDegreeOf G Φ₁ v ≤ r :=
    fun v => Nat.le_floor (hblank v)
  have hsq_nat : ∀ e : G.edgeSet, Φ₁ e = none →
      ∀ u v : Fin n, (e : Sym2 (Fin n)) = s(u, v) → W0Count G Φ₁ u v ≤ s := by
    intro e _ u v he
    have hadj : G.Adj u v := by
      have hm : s(u, v) ∈ G.edgeSet := he ▸ e.property
      simpa using hm
    exact Nat.le_floor (hsq u v hadj)
  exact hcomp D (le_trans (le_max_right _ _) hD) G hdeg r s hr_le hs_le Φ₁
    hprop hnoshort hblank_nat hsq_nat

end

end AECC.TrajMoments
