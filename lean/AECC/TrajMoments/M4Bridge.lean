import AECC.TreeNibble
import AECC.TrajMoments.LegalColors
import AECC.TrajMoments.Moments
import AECC.TrajMoments.Pipeline

/-!
# M4-to-HostData Bridge

Bridges `AECC.TreeNibble` (`tapeDist`, `edgeTapeDist`, `tapeDist_fubini_sample`,
`tapeDist_joint_goodLists_with_extra`, `eq_trajectory`, `partialColoringAt_*`)
with `AECC.TrajMoments.LegalColors` and `AECC.TrajMoments.Pipeline` so that
`AECC/TrajMoments.lean` only needs to plug in M3's `GoodListsInBall` tail bound
to instantiate `HostData p`.
-/

namespace AECC.TrajMoments

open AECC.ProbTools AECC.TreeNibble
open scoped BigOperators

noncomputable section

/-- Pushing `tapeDist` forward along `tapeSample` recovers `sampleDist` on any
sample predicate `T`. -/
lemma tapeDist_sample_probOf {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Params) {D : ℕ} (hD : 1 ≤ D) (hKd : p.K ≤ p.d D)
    (T : GlobalSample G (p.Q D) → Prop) :
    (tapeDist G p hD hKd).probOf {ω | T (tapeSample G ω)} =
      (sampleDist G p hD).probOf {s | T s} := by
  classical
  have hfub := tapeDist_fubini_sample G p hD hKd (fun s _ => T s)
  change (tapeDist G p hD hKd).probOf {ω | T (tapeSample G ω)} =
    ∑ s : GlobalSample G (p.Q D), (sampleDist G p hD).prob s *
      (nibbleCondDist G p hKd (prunedSet G p D s)).probOf {rk | T s} at hfub
  rw [hfub]
  rw [FinDist.probOf]
  trans ∑ s : GlobalSample G (p.Q D),
      if T s then (sampleDist G p hD).prob s else 0
  · refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : T s
    · have huniv : {rk : Assign G (p.Q D) → Option (Fin p.R) × (Fin p.R → Bool) | T s} =
          Set.univ := by ext; simp [hs]
      rw [huniv, FinDist.probOf_univ, mul_one, if_pos hs]
    · have hempty : {rk : Assign G (p.Q D) → Option (Fin p.R) × (Fin p.R → Bool) | T s} =
          ∅ := by ext; simp [hs]
      rw [hempty, FinDist.probOf_empty, mul_zero, if_neg hs]
  · rfl

private lemma edgeTapeDist_mark_coord {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Params) {D : ℕ} (hD : 1 ≤ D) (hKd : p.K ≤ p.d D)
    (hq0 : 0 ≤ (p.K : ℝ) / (p.Q D : ℝ)) (hq1 : (p.K : ℝ) / (p.Q D : ℝ) ≤ 1)
    (e : G.edgeSet) (f : Fin (p.Q D) → Bool) :
    (edgeTapeDist G p hD hKd e).probOf
        {t | ∀ c : Fin (p.Q D), decide (t.sampled c = true ∧ (t.raw c).isSome) = f c} =
      ∏ c : Fin (p.Q D),
        (FinDist.bernoulli ((p.K : ℝ) / (p.Q D : ℝ)) hq0 hq1).prob (f c) := by
  classical
  let q := (p.K : ℝ) / (p.Q D : ℝ)
  let berS := FinDist.bernoulli (p.pEdge D) (p.pEdge_nonneg D) (p.pEdge_le_one hD)
  let berQ := FinDist.bernoulli q hq0 hq1
  let μ₁ := constBernoulliProd (ι := Fin (p.Q D)) (p.pEdge D) (p.pEdge_nonneg D) (p.pEdge_le_one hD)
  let μ₂ := prodDist (fun _ : Fin (p.Q D) => rawTimeDist p hKd)
  let μ₃ := prodDist (fun c : Fin (p.Q D) =>
    prodDist (fun sl : LocalSample G (p.Q D) p.rLoc e =>
      prodDist (fun i : Fin p.R =>
        FinDist.bernoulli (aLocal G p D e c sl i)
          (aLocal_nonneg G p D e c sl i) (aLocal_le_one G p D e c sl i))))
  unfold edgeTapeDist
  rw [FinDist.mapEquiv_probOf]
  change (μ₁.prod (μ₂.prod μ₃)).probOf
    {srk | ∀ c : Fin (p.Q D), decide (srk.1 c = true ∧ (srk.2.1 c).isSome) = f c} = _
  rw [FinDist.prod_probOf_fubini]
  have hdrop : ∀ s : Fin (p.Q D) → Bool,
      (μ₂.prod μ₃).probOf
          {rk | ∀ c : Fin (p.Q D), decide (s c = true ∧ (rk.1 c).isSome) = f c} =
        μ₂.probOf {r | ∀ c : Fin (p.Q D), decide (s c = true ∧ (r c).isSome) = f c} := by
    intro s
    rw [FinDist.prod_probOf_fubini]
    rw [FinDist.probOf]
    trans ∑ r : Fin (p.Q D) → Option (Fin p.R),
        if ∀ c : Fin (p.Q D), decide (s c = true ∧ (r c).isSome) = f c then μ₂.prob r else 0
    · refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : ∀ c : Fin (p.Q D), decide (s c = true ∧ (r c).isSome) = f c
      · have huniv : {b | (r, b) ∈ {rk : (Fin (p.Q D) → Option (Fin p.R)) ×
            (Fin (p.Q D) → LocalSample G (p.Q D) p.rLoc e → Fin p.R → Bool) |
            ∀ c, decide (s c = true ∧ (rk.1 c).isSome) = f c}} = Set.univ := by
          ext _; exact iff_true_intro hr
        rw [huniv, FinDist.probOf_univ, mul_one, if_pos hr]
      · have hempty : {b | (r, b) ∈ {rk : (Fin (p.Q D) → Option (Fin p.R)) ×
            (Fin (p.Q D) → LocalSample G (p.Q D) p.rLoc e → Fin p.R → Bool) |
            ∀ c, decide (s c = true ∧ (rk.1 c).isSome) = f c}} = ∅ := by
          ext _; exact iff_false_intro hr
        rw [hempty, FinDist.probOf_empty, mul_zero, if_neg hr]
    · refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : ∀ c : Fin (p.Q D), decide (s c = true ∧ (r c).isSome) = f c
      · simp only [Set.mem_setOf_eq, hr, ↓reduceIte]
      · simp only [Set.mem_setOf_eq, hr, ↓reduceIte]
  simp only [Set.mem_setOf_eq]
  simp_rw [hdrop]
  let fac (c : Fin (p.Q D)) (b : Bool) : ℝ :=
    (rawTimeDist p hKd).probOf {x | decide (b = true ∧ x.isSome) = f c}
  have hμ₂ : ∀ s : Fin (p.Q D) → Bool,
      μ₂.probOf {r | ∀ c : Fin (p.Q D), decide (s c = true ∧ (r c).isSome) = f c} =
        ∏ c : Fin (p.Q D), fac c (s c) := by
    intro s
    have hEq : {r : Fin (p.Q D) → Option (Fin p.R) |
          ∀ c : Fin (p.Q D), decide (s c = true ∧ (r c).isSome) = f c} =
        ⋂ c ∈ (Finset.univ : Finset (Fin (p.Q D))),
          {r : Fin (p.Q D) → Option (Fin p.R) | decide (s c = true ∧ (r c).isSome) = f c} := by
      ext r; simp
    rw [hEq]
    refine (prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint
      (fun _ : Fin (p.Q D) => rawTimeDist p hKd) Finset.univ
      (fun c => {r | decide (s c = true ∧ (r c).isSome) = f c})
      (fun c => {c}) ?_ ?_).trans (Finset.prod_congr rfl fun c _ => ?_)
    · intro c _ r₁ r₂ hr
      have hrc := hr c (Finset.mem_singleton_self c)
      change decide (s c = true ∧ (r₁ c).isSome) = f c ↔
        decide (s c = true ∧ (r₂ c).isSome) = f c
      rw [hrc]
    · intro c₁ _ c₂ _ hne
      exact Finset.disjoint_singleton.mpr hne
    · exact prodDist_probOf_coord (fun _ : Fin (p.Q D) => rawTimeDist p hKd) c
        {x : Option (Fin p.R) | decide (s c = true ∧ x.isSome) = f c}
  simp_rw [hμ₂]
  have hμ₁ : ∀ s : Fin (p.Q D) → Bool, μ₁.prob s = ∏ c : Fin (p.Q D), berS.prob (s c) :=
    fun _ => rfl
  simp_rw [hμ₁, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun c b => berS.prob b * fac c b)]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [Fintype.sum_bool]
  have hraw : (rawTimeDist p hKd).probOf {x : Option (Fin p.R) | x.isSome} =
      (p.K : ℝ) / (p.d D : ℝ) := rawTimeDist_probOf_isSome_eq_div p hKd
  have hraw_compl : (rawTimeDist p hKd).probOf {x : Option (Fin p.R) | ¬ x.isSome} =
      1 - (p.K : ℝ) / (p.d D : ℝ) := by
    have heq : {x : Option (Fin p.R) | ¬ x.isSome} = {x : Option (Fin p.R) | x.isSome}ᶜ := rfl
    rw [heq, FinDist.probOf_compl, hraw]
  have hprod_q : p.pEdge D * ((p.K : ℝ) / (p.d D : ℝ)) = q := by
    have hd_pos : 0 < (p.d D : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le p.K_pos hKd)
    have hQ_pos : 0 < (p.Q D : ℝ) := Nat.cast_pos.mpr (p.Q_pos (by omega))
    unfold Params.pEdge
    dsimp [q]
    field_simp [hd_pos.ne', hQ_pos.ne']
  cases hfc : f c
  · have hfalse : fac c false = 1 := by
      dsimp only [fac]
      rw [hfc]
      have huniv : {x : Option (Fin p.R) | decide (false = true ∧ x.isSome) = false} =
          Set.univ := by ext; simp
      rw [huniv, FinDist.probOf_univ]
    have htrue : fac c true = 1 - (p.K : ℝ) / (p.d D : ℝ) := by
      dsimp only [fac]
      rw [hfc]
      have heq : {x : Option (Fin p.R) | decide (true = true ∧ x.isSome) = false} =
          {x : Option (Fin p.R) | ¬ x.isSome} := by ext; simp
      rw [heq, hraw_compl]
    rw [htrue, hfalse]
    dsimp only [berS, berQ]
    simp only [FinDist.bernoulli_prob_true, FinDist.bernoulli_prob_false]
    linarith [hprod_q]
  · have hfalse : fac c false = 0 := by
      dsimp only [fac]
      rw [hfc]
      have hempty : {x : Option (Fin p.R) | decide (false = true ∧ x.isSome) = true} = ∅ := by
        ext; simp
      rw [hempty, FinDist.probOf_empty]
    have htrue : fac c true = (p.K : ℝ) / (p.d D : ℝ) := by
      dsimp only [fac]
      rw [hfc]
      have heq : {x : Option (Fin p.R) | decide (true = true ∧ x.isSome) = true} =
          {x : Option (Fin p.R) | x.isSome} := by ext; simp
      rw [heq, hraw]
    rw [htrue, hfalse]
    dsimp only [berS, berQ]
    simp only [FinDist.bernoulli_prob_true, FinDist.bernoulli_prob_false]
    linarith [hprod_q]

/-- Pushing `tapeDist` forward along `tapeMarkSpace` gives `constBernoulliProd (K / Q)`. -/
lemma tapeDist_markPushforward {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Params) {D : ℕ} (hD : 1 ≤ D) (hKd : p.K ≤ p.d D)
    (hq0 : 0 ≤ (p.K : ℝ) / (p.Q D : ℝ)) (hq1 : (p.K : ℝ) / (p.Q D : ℝ) ≤ 1) :
    (tapeDist G p hD hKd).map (tapeMarkSpace G) = constBernoulliProd _ hq0 hq1 := by
  classical
  apply finDist_ext
  intro m
  have hmap : ((tapeDist G p hD hKd).map (tapeMarkSpace G)).prob m =
      (tapeDist G p hD hKd).probOf {ω | tapeMarkSpace G ω = m} := by
    simp only [FinDist.map, FinDist.probOf, Finset.sum_filter, Set.mem_setOf_eq]
  rw [hmap]
  have hEq : {ω : TapeSpace G (p.Q D) p.R p.rLoc | tapeMarkSpace G ω = m} =
      ⋂ e ∈ (Finset.univ : Finset G.edgeSet),
        {ω : TapeSpace G (p.Q D) p.R p.rLoc |
          ∀ c : Fin (p.Q D), decide ((ω e).sampled c = true ∧ ((ω e).raw c).isSome) = m (e, c)} := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Finset.mem_univ, true_implies]
    exact ⟨fun h e c => by
        have hc := congrFun h (e, c)
        simp only [tapeMarkSpace, tapeMark] at hc
        exact (decide_eq_decide.mpr Iff.rfl).trans hc,
      fun h => funext fun ⟨e, c⟩ => by
        have hc := h e c
        simp only [tapeMarkSpace, tapeMark]
        exact (decide_eq_decide.mpr Iff.rfl).trans hc⟩
  rw [hEq]
  have hprod := prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint
    (edgeTapeDist G p hD hKd) (Finset.univ : Finset G.edgeSet)
    (fun e => {ω | ∀ c : Fin (p.Q D),
      decide ((ω e).sampled c = true ∧ ((ω e).raw c).isSome) = m (e, c)})
    (fun e => {e})
    (fun e _ ω₁ ω₂ h => by
      have he := h e (Finset.mem_singleton_self e)
      change (∀ c, decide ((ω₁ e).sampled c = true ∧ ((ω₁ e).raw c).isSome) = m (e, c)) ↔
        (∀ c, decide ((ω₂ e).sampled c = true ∧ ((ω₂ e).raw c).isSome) = m (e, c))
      rw [he])
    (fun e₁ _ e₂ _ hne => Finset.disjoint_singleton.mpr hne)
  change (prodDist (edgeTapeDist G p hD hKd)).probOf _ = _
  rw [hprod]
  have hcoord : ∀ e : G.edgeSet,
      (prodDist (edgeTapeDist G p hD hKd)).probOf
          {ω | ∀ c : Fin (p.Q D),
            decide ((ω e).sampled c = true ∧ ((ω e).raw c).isSome) = m (e, c)} =
        ∏ c : Fin (p.Q D),
          (FinDist.bernoulli ((p.K : ℝ) / (p.Q D : ℝ)) hq0 hq1).prob (m (e, c)) := by
    intro e
    change (prodDist (edgeTapeDist G p hD hKd)).probOf
      {z | z e ∈ {t | ∀ c : Fin (p.Q D),
        decide (t.sampled c = true ∧ (t.raw c).isSome) = m (e, c)}} = _
    rw [prodDist_probOf_coord (edgeTapeDist G p hD hKd) e
      {t | ∀ c : Fin (p.Q D), decide (t.sampled c = true ∧ (t.raw c).isSome) = m (e, c)}]
    exact edgeTapeDist_mark_coord G p hD hKd hq0 hq1 e (fun c => m (e, c))
  rw [Finset.prod_congr rfl fun e _ => hcoord e]
  exact (Fintype.prod_prod_type (fun x : G.edgeSet × Fin (p.Q D) =>
    (FinDist.bernoulli ((p.K : ℝ) / (p.Q D : ℝ)) hq0 hq1).prob (m x))).symm

/-- Builds a `HostData p` instance from M3's `GoodListsInBall` tail bound together with M4
and `LegalColors`. -/
theorem mkHost_of_goodLists_bound (p : Params)
    (κ₁ : ℝ) (hκ₁ : 0 < κ₁) (D₁ : ℕ)
    (hlists : ∀ D : ℕ, D₁ ≤ D → ∀ (hD : 1 ≤ D),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.maxDegree ≤ D → ∀ (u : Fin n) (ℓ : ℕ),
          ℓ ≤ Nat.ceil ((Real.log (D : ℝ)) ^ 2) + 4 →
          (sampleDist G p hD).probOf {s | ¬ GoodListsInBall G p D u ℓ s} ≤
            Real.exp (- (D : ℝ) ^ κ₁)) :
    Nonempty (HostData p) := by
  classical
  obtain ⟨sMin, κ₂, hsMin_pos, hκ₂, D₅, hlegal⟩ := lemma_legal_of_markPushforward p
  obtain ⟨κ_traj, hκ_traj, D₄, htraj⟩ := eq_trajectory p
  obtain ⟨D_joint, hjoint⟩ := tapeDist_joint_goodLists_with_extra p
  obtain ⟨D_kd, hkd_all⟩ := exists_D_Kd p
  obtain ⟨κ, hκ, h_absorb⟩ := ball_union_exp_absorb hκ₁ hκ_traj hκ₂
  obtain ⟨D_abs, hD_abs⟩ := Filter.eventually_atTop.mp h_absorb
  let D₀ : ℕ := max 1 (max (max D₁ D_kd) (max (max D₄ D₅) (max D_joint (max D_abs (2 * p.K)))))
  have hD₀_pos : 1 ≤ D₀ := le_max_left _ _
  refine ⟨{
    sMin := sMin
    hsMin_pos := hsMin_pos
    κ := κ
    hκ_pos := hκ
    D₀ := D₀
    hD₀_pos := hD₀_pos
    hKd := fun {D} hD => (hkd_all D (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hD)).2
    C_loc := 2 * p.rLoc + 1
    rPhi := 2 * p.rLoc
    edgeDist := fun {n} G _ {D} hD =>
      edgeTapeDist G p (le_trans hD₀_pos hD)
        (hkd_all D (le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hD)).2
    goodEvent_dependsOn := fun {n} G _ D u ℓ =>
      goodEvent_dependsOn_of_parts G p D sMin u ℓ
        (goodListsInBall_tape_dependsOn G p D u ℓ)
        (fun k e => partialColoringAt_dependsOn G p D k e)
    goodEvent_compl_prob_le := ?_
    tapePhi_dependsOn := fun {n} G _ D e => tapePhi_dependsOn G p D e
    tapePhi_proper := fun {n} G _ D ω => partialColoringAt_proper G p.J _ _ _ p.R
    tapePhi_no_short_cycle := fun {n} G _ D ω => partialColoringAt_no_short_cycle G p _ _ _ p.R
    joint_prob_le := ?_
  }⟩
  · intro n G _ D hD hdeg u ℓ hℓ
    have hD1 : 1 ≤ D := le_trans hD₀_pos hD
    have hD_lists : D₁ ≤ D := by
      dsimp [D₀] at hD; omega
    have hD_kd : p.K ≤ p.d D := (hkd_all D (by dsimp [D₀] at hD; omega)).2
    have hD_traj : D₄ ≤ D := by dsimp [D₀] at hD; omega
    have hD_legal : D₅ ≤ D := by dsimp [D₀] at hD; omega
    have hD_abs' : D_abs ≤ D := by dsimp [D₀] at hD; omega
    have hD_K : 2 * p.K ≤ D := by dsimp [D₀] at hD; omega
    let μ := tapeDist G p hD1 hD_kd
    change μ.probOf (GoodEvent G p D sMin u ℓ)ᶜ ≤ Real.exp (- (D : ℝ) ^ κ)
    let B₁ : Set (TapeSpace G (p.Q D) p.R p.rLoc) :=
      {ω | ¬ GoodListsInBall G p D u ℓ (tapeSample G ω)}
    let B₂ : Fin n → Set (TapeSpace G (p.Q D) p.R p.rLoc) := fun v =>
      {ω | GoodListsInBall G p D u ℓ (tapeSample G ω) ∧
        ((∃ i ≤ p.R, (p.ζ + p.ξ) * (D : ℝ) <
          |(coloredDegreeOf G (partialColoringAt G p.J (tapePruned G p D ω)
            (tapeRaw G ω) (tapeKeep G ω) i) v : ℝ) - (G.degree v : ℝ) * p.τAt i|) ∨
          p.γ * (D : ℝ) < (blankDegreeOf G (tapePhi G p D ω) v : ℝ))}
    let B₃ : G.edgeSet → Set (TapeSpace G (p.Q D) p.R p.rLoc) := fun e =>
      {ω | ¬ MarkCertificate G p D sMin ω e}
    have hsub : (GoodEvent G p D sMin u ℓ)ᶜ ⊆
        B₁ ∪ (⋃ v ∈ inVertexBallFinset G u ℓ, B₂ v) ∪ (⋃ e ∈ edgeInBallFinset G u ℓ, B₃ e) := by
      intro ω hω
      by_cases hl : GoodListsInBall G p D u ℓ (tapeSample G ω)
      · by_cases hdeg_traj : (∀ v : Fin n, InVertexBall G u ℓ v →
            (blankDegreeOf G (tapePhi G p D ω) v : ℝ) ≤ p.γ * (D : ℝ)) ∧
            (∀ v : Fin n, InVertexBall G u ℓ v → ∀ i ≤ p.R,
              |((coloredDegreeOf G
                  (partialColoringAt G p.J (tapePruned G p D ω) (tapeRaw G ω) (tapeKeep G ω) i) v : ℝ)) -
                (G.degree v : ℝ) * p.τAt i| ≤ (p.ζ + p.ξ) * (D : ℝ))
        · right
          by_contra hmark
          apply hω
          refine ⟨hl, hdeg_traj.1, hdeg_traj.2, ?_⟩
          intro e he
          by_contra hbad
          exact hmark (Set.mem_biUnion (mem_edgeInBallFinset.mpr he) hbad)
        · left
          right
          by_cases hb : ∀ v : Fin n, InVertexBall G u ℓ v →
              (blankDegreeOf G (tapePhi G p D ω) v : ℝ) ≤ p.γ * (D : ℝ)
          · push_neg at hdeg_traj
            obtain ⟨v, hv, i, hi, hbad⟩ := hdeg_traj hb
            exact Set.mem_biUnion (mem_inVertexBallFinset.mpr hv)
              ⟨hl, Or.inl ⟨i, hi, hbad⟩⟩
          · push_neg at hb
            obtain ⟨v, hv, hbad⟩ := hb
            exact Set.mem_biUnion (mem_inVertexBallFinset.mpr hv)
              ⟨hl, Or.inr hbad⟩
      · left; left; exact hl
    have hb₁ : μ.probOf B₁ ≤ Real.exp (- (D : ℝ) ^ κ₁) := by
      dsimp only [μ, B₁]
      rw [tapeDist_sample_probOf G p hD1 hD_kd (fun s => ¬ GoodListsInBall G p D u ℓ s)]
      exact hlists D hD_lists hD1 n G hdeg u ℓ hℓ
    have hb₂ : μ.probOf (⋃ v ∈ inVertexBallFinset G u ℓ, B₂ v) ≤
        (((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ ℓ) * Real.exp (- (D : ℝ) ^ κ_traj) := by
      calc
        μ.probOf (⋃ v ∈ inVertexBallFinset G u ℓ, B₂ v)
            ≤ ∑ v ∈ inVertexBallFinset G u ℓ, μ.probOf (B₂ v) := μ.probOf_biUnion_le _ _
        _ ≤ ∑ _v ∈ inVertexBallFinset G u ℓ, Real.exp (- (D : ℝ) ^ κ_traj) :=
              Finset.sum_le_sum fun v hv =>
                htraj D hD_traj hD1 hD_kd n G hdeg u ℓ v (mem_inVertexBallFinset.mp hv)
        _ = ((inVertexBallFinset G u ℓ).card : ℝ) * Real.exp (- (D : ℝ) ^ κ_traj) := by simp
        _ ≤ (((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ ℓ) * Real.exp (- (D : ℝ) ^ κ_traj) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact_mod_cast card_inVertexBall_le_mul G hD1 hdeg u ℓ
    have hq0 : 0 ≤ (p.K : ℝ) / (p.Q D : ℝ) := by positivity
    have hq1 : (p.K : ℝ) / (p.Q D : ℝ) ≤ 1 := by
      have hQ : (0 : ℝ) < p.Q D := Nat.cast_pos.mpr (p.Q_pos hD1)
      rw [div_le_one hQ]
      have hKD : (p.K : ℝ) ≤ D := by exact_mod_cast (by omega : p.K ≤ D)
      exact hKD.trans (p.D_le_Q D)
    have hpush := tapeDist_markPushforward G p hD1 hD_kd hq0 hq1
    have hb₃ : μ.probOf (⋃ e ∈ edgeInBallFinset G u ℓ, B₃ e) ≤
        (((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1)) * Real.exp (- (D : ℝ) ^ κ₂) := by
      calc
        μ.probOf (⋃ e ∈ edgeInBallFinset G u ℓ, B₃ e)
            ≤ ∑ e ∈ edgeInBallFinset G u ℓ, μ.probOf (B₃ e) := μ.probOf_biUnion_le _ _
        _ ≤ ∑ _e ∈ edgeInBallFinset G u ℓ, Real.exp (- (D : ℝ) ^ κ₂) :=
              Finset.sum_le_sum fun e _ => hlegal D hD_legal n G hdeg e μ hq0 hq1 hpush
        _ = ((edgeInBallFinset G u ℓ).card : ℝ) * Real.exp (- (D : ℝ) ^ κ₂) := by simp
        _ ≤ (((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1)) * Real.exp (- (D : ℝ) ^ κ₂) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact_mod_cast card_edgeInBall_le G hD1 hdeg u ℓ
    have hsum : μ.probOf (GoodEvent G p D sMin u ℓ)ᶜ ≤
        Real.exp (- (D : ℝ) ^ κ₁) +
          (((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ ℓ) * Real.exp (- (D : ℝ) ^ κ_traj) +
          (((ℓ + 1 : ℕ) : ℝ) * (D : ℝ) ^ (ℓ + 1)) * Real.exp (- (D : ℝ) ^ κ₂) := by
      have h1 := μ.probOf_mono hsub
      have h2 := μ.probOf_union_le (B₁ ∪ ⋃ v ∈ inVertexBallFinset G u ℓ, B₂ v)
        (⋃ e ∈ edgeInBallFinset G u ℓ, B₃ e)
      have h3 := μ.probOf_union_le B₁ (⋃ v ∈ inVertexBallFinset G u ℓ, B₂ v)
      linarith
    exact hsum.trans (hD_abs D hD_abs' ℓ hℓ)
  · intro n G _ D hD _ u ℓ _ F H hcomp hsep hball hcard extra hextra
    have hD1 : 1 ≤ D := le_trans hD₀_pos hD
    have hD_kd : p.K ≤ p.d D := (hkd_all D (by dsimp [D₀] at hD; omega)).2
    have hD_joint : D_joint ≤ D := by dsimp [D₀] at hD; omega
    exact hjoint D hD_joint hD1 hD_kd n G u ℓ F H hcard hcomp hsep hball
      (fun ω => ω ∈ extra) (fun ω hω => (hextra hω).1)

end

end AECC.TrajMoments
