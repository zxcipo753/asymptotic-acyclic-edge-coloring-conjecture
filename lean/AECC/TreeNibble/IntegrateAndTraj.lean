import AECC.TreeNibble.Split
import AECC.ProbTools.Concentration
import AECC.ProbTools.Inequalities

/-! # Integration over the sampled host and concentration of the degree trajectory -/

namespace AECC.TreeNibble

open AECC.ProbTools
open scoped BigOperators

noncomputable section

universe u

section Coordinates

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem tapeDist_dependsOn (p : Params) {D : ℕ} (hD : 1 ≤ D) (hKd : p.K ≤ p.d D) :
    tapeDist G p hD hKd = prodDist (edgeTapeDist G p hD hKd) := rfl

theorem tapeDist_probOf_biInter_eq_prod (p : Params) {D : ℕ} (hD : 1 ≤ D)
    (hKd : p.K ≤ p.d D) {ι : Type*} [DecidableEq ι] (t : Finset ι)
    (A : ι → Set (TapeSpace G (p.Q D) p.R p.rLoc)) (support : ι → Finset G.edgeSet)
    (hA : ∀ j ∈ t, EventDependsOn (A j) (support j))
    (hd : (t : Set ι).PairwiseDisjoint support) :
    (tapeDist G p hD hKd).probOf (⋂ j ∈ t, A j) =
      ∏ j ∈ t, (tapeDist G p hD hKd).probOf (A j) :=
  prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ t A support hA hd

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem tapeSample_dependsOn {Q R r : ℕ} (e : G.edgeSet) (c : Fin Q) :
    AECC.ProbTools.DependsOn (fun ω : TapeSpace G Q R r => tapeSample G ω e c) {e} :=
  fun _ _ h => congrArg (fun t => t.sampled c) (h e (Finset.mem_singleton_self _))

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem tapeRaw_dependsOn {Q R r : ℕ} (x : Assign G Q) :
    AECC.ProbTools.DependsOn (fun ω : TapeSpace G Q R r => tapeRaw G ω x) {x.1} :=
  fun _ _ h => congrArg (fun t => t.raw x.2) (h x.1 (Finset.mem_singleton_self _))

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem tapeKeep_dependsOn {Q R r : ℕ} (x : Assign G Q) (i : Fin R) :
    AECC.ProbTools.DependsOn (fun ω : TapeSpace G Q R r => tapeKeep G ω x i) (edgeNearEdgeFinset G x.1 r) := by
  intro a b h
  have hs : restrictSample G (rLoc := r) x.1 (tapeSample G a) =
      restrictSample G x.1 (tapeSample G b) := by
    funext e c
    exact congrArg (fun t => t.sampled c) (h e.1 (mem_edgeNearEdgeFinset.2 e.2))
  simp only [tapeKeep, hs, h x.1 (mem_edgeNearEdgeFinset.2 (edgeNearEdge_self _ _))]

theorem isPrunedGraph_prunedSet (p : Params) (D : ℕ) (s : GlobalSample G (p.Q D)) :
    IsPrunedGraph G p D (prunedSet G p D s) :=
  prunedSet_isPrunedGraph G p D s

omit [Fintype V] [DecidableRel G.Adj] in
theorem selectedBy_mem_S {Q R : ℕ} {J : Finset ℕ} {S : Finset (Assign G Q)}
    {raw : Assign G Q → Option (Fin R)} {keep : Assign G Q → Fin R → Bool}
    {k : ℕ} {x : Assign G Q} (hx : selectedBy G J S raw keep k x) : x ∈ S := by
  obtain ⟨_, _, hs⟩ := hx
  exact hs.1

/-- Independence applies to distinct assignments, including colors of the same edge. -/
theorem sampleDist_probOf_all_true (p : Params) {D : ℕ} (hD : 1 ≤ D)
    (F : Finset (Assign G (p.Q D))) :
    (sampleDist G p hD).probOf {s | ∀ x ∈ F, s x.1 x.2 = true} = p.pEdge D ^ F.card := by
  classical
  let d := fun _ : Assign G (p.Q D) =>
    FinDist.bernoulli (p.pEdge D) (p.pEdge_nonneg D) (p.pEdge_le_one hD)
  let A (x : Assign G (p.Q D)) : Set (Assign G (p.Q D) → Bool) := {z | z x = true}
  rw [sampleDist, FinDist.mapEquiv_probOf]
  change (prodDist d).probOf {z | ∀ x ∈ F, z (x.1, x.2) = true} = _
  have he : {z | ∀ x ∈ F, z (x.1, x.2) = true} = ⋂ x ∈ F, A x := by
    ext z
    simp [A]
  rw [he]
  refine (prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint d F A (fun x => {x}) ?_ ?_).trans
    (Finset.prod_eq_pow_card ?_)
  · intro x _ a b h
    change a x = true ↔ b x = true
    rw [h x (Finset.mem_singleton_self _)]
  · intro x _ y _ hxy
    simpa using hxy
  · intro x _
    exact (prodDist_probOf_coord d x {true}).trans (FinDist.bernoulli_probOf_true _ _ _)

end Coordinates

private theorem tauAt_bounds (p : Params) {i : ℕ} (hi : i ≤ p.R) :
    0 ≤ p.τAt i ∧ p.τAt i ≤ p.τ := by
  have hR : (0 : ℝ) < p.R := Nat.cast_pos.mpr p.R_pos
  unfold Params.τAt
  exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) p.τ_pos.le) hR.le,
    (div_le_iff₀ hR).mpr (by
      rw [mul_comm p.τ]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) p.τ_pos.le)⟩

private theorem tauAt_last (p : Params) : p.τAt p.R = p.τ := by
  have hR : (p.R : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.R_pos.ne'
  unfold Params.τAt
  field_simp [hR]

section Integration

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private abbrev roundPhi (p : Params) (D : ℕ) (i : ℕ) (ω : TapeSpace G (p.Q D) p.R p.rLoc) :=
  partialColoringAt G p.J (tapePruned G p D ω) (tapeRaw G ω) (tapeKeep G ω) i

/-- A sample test only has to certify the lower list bounds for the prescribed blank jobs. -/
private def RoundBound (p : Params) {D : ℕ} (hD : 1 ≤ D) (hKd : p.K ≤ p.d D) : Prop :=
  ∀ (i : ℕ), i ≤ p.R → ∀ (F : Finset (Assign G (p.Q D))) (H : Finset G.edgeSet),
    (∀ x ∈ F, x.1 ∉ H) → ∀ (T : GlobalSample G (p.Q D) → Prop),
    (∀ s, T s → ∀ e ∈ H, (1 - p.ζ) * (p.d D : ℝ) ≤ (listsAtJob G (prunedSet G p D s) e).card) →
    let m : ℝ := ((F.card + H.card : ℕ) : ℝ)
    (tapeDist G p hD hKd).probOf {ω |
      (∀ x ∈ F, roundPhi G p D i ω x.1 = some x.2) ∧
      (∀ e ∈ H, roundPhi G p D i ω e = none) ∧ T (tapeSample G ω)} ≤
      ((p.τAt i + m * (p.K : ℝ)^2 / p.d D) / p.Q D)^F.card *
        (1 - (1 - p.ζ) * p.τAt i + m * p.K / p.d D)^H.card

end Integration

set_option maxHeartbeats 800000 in
private theorem exists_roundBound (p : Params) :
    ∃ N : ℕ, ∀ D, N ≤ D → ∀ (hD : 1 ≤ D) (hKd : p.K ≤ p.d D),
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        RoundBound G p hD hKd := by
  classical
  obtain ⟨N, splitBound⟩ := lemma_split_gen.{u} p
  refine ⟨N, ?_⟩
  intro D hN hD hKd V _ _ G _ i hi F H separate T hT m
  let S := prunedSet G p D
  let μ := sampleDist G p hD
  let ν := fun s => nibbleCondDist G p hKd (S s)
  let Ω := Assign G (p.Q D) → Option (Fin p.R) × (Fin p.R → Bool)
  let sel (s) (rk : Ω) (x) := selectedBy G p.J (S s) (fun y => (rk y).1) (fun y => (rk y).2) i x
  let φ (s) (rk : Ω) := partialColoringAt G p.J (S s) (fun y => (rk y).1) (fun y => (rk y).2) i
  let E (s) (rk : Ω) := (∀ x ∈ F, φ s rk x.1 = some x.2) ∧ (∀ e ∈ H, φ s rk e = none) ∧ T s
  let A (s : GlobalSample G (p.Q D)) := ∀ x ∈ F, s x.1 x.2 = true
  let a := p.τAt i / (p.d D : ℝ) + m * (p.K : ℝ)^2 / (p.d D : ℝ)^2
  let b := 1 - (1 - p.ζ) * p.τAt i + m * p.K / (p.d D : ℝ)
  let B := a ^ F.card * b ^ H.card
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hd : (0 : ℝ) < p.d D := Nat.cast_pos.mpr (p.K_pos.trans_le hKd)
  have ⟨ht, htτ⟩ := tauAt_bounds p hi
  have ht1 := htτ.trans p.τ_lt_one.le
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hcorr : 0 ≤ m * p.K / (p.d D : ℝ) := by positivity
  have hb : 0 ≤ b := by dsimp [b]; nlinarith [mul_nonneg p.ζ_pos.le ht]
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg ha _) (pow_nonneg hb _)
  have iffSel (s) (rk : Ω) (x : Assign G (p.Q D)) : φ s rk x.1 = some x.2 ↔ sel s rk x :=
    partialColoringAt_eq_some_iff G p.J (S s) _ _ i x.1 x.2
  have bound (s) : (ν s).probOf {rk | E s rk} ≤ if A s then B else 0 := by
    by_cases hex : ∃ rk, E s rk
    · obtain ⟨w, hwF, _, hwT⟩ := hex
      have hs (x) (hx : x ∈ F) := (iffSel s w x).mp (hwF x hx)
      have hFS : F ⊆ S s := fun x hx => selectedBy_mem_S G (hs x hx)
      have hA : A s := fun x hx =>
        (Finset.mem_filter.mp (prunedSet_subset_sample G p D s (hFS hx))).2
      simp only [hA, ↓reduceIte]
      have hc : Compatible G F := fun x hx y hy hxy r hxr hyr =>
        selectedBy_unique_at_resource G (hs x hx) (hs y hy) hxy r hxr hyr
      have hS := isPrunedGraph_prunedSet G p D s
      let factor (e : G.edgeSet) :=
        1 - ((listsAtJob G (S s) e).card : ℝ) * p.τAt i / (p.d D : ℝ) + m * p.K / p.d D
      have hprod : (∏ e ∈ H, factor e) ≤ b ^ H.card := by
        rw [← Finset.prod_const (s := H) b]
        apply Finset.prod_le_prod₀
        · intro e _
          have hcap := listsAtJob_card_le_of_isPruned G hS e
          have hL : ((listsAtJob G (S s) e).card : ℝ) * p.τAt i ≤ (p.d D : ℝ) := calc
            _ ≤ ((1 + p.ζ) * (p.d D : ℝ)) * p.τ :=
              mul_le_mul hcap htτ ht (mul_nonneg (by linarith [p.ζ_pos]) hd.le)
            _ = ((1 + p.ζ) * p.τ) * p.d D := by ring
            _ ≤ 1 * (p.d D : ℝ) := mul_le_mul_of_nonneg_right
              (by linarith [p.resource_cap_ineq, p.ξ_pos]) hd.le
            _ = _ := one_mul _
          dsimp [factor]
          linarith [(div_le_one hd).mpr hL]
        · intro e he
          have hL := mul_le_mul_of_nonneg_right (hT s hwT e he) ht
          have hdiv : (1 - p.ζ) * p.τAt i ≤
              ((listsAtJob G (S s) e).card : ℝ) * p.τAt i / (p.d D : ℝ) :=
            (le_div_iff₀ hd).mpr (by dsimp [S]; linarith only [hL])
          dsimp [factor, b]
          linarith
      calc
        _ ≤ (ν s).probOf {rk | (∀ x ∈ F, sel s rk x) ∧ ∀ e ∈ H, φ s rk e = none} := by
          apply FinDist.probOf_mono
          intro rk hr
          exact ⟨fun x hx => (iffSel s rk x).mp (hr.1 x hx), hr.2.1⟩
        _ ≤ a ^ F.card * ∏ e ∈ H, factor e :=
          splitBound D hN hKd G (S s) hS F H hFS hc separate i hi
        _ ≤ B := mul_le_mul_of_nonneg_left hprod (pow_nonneg ha _)
    · have he : {rk | E s rk} = ∅ := Set.eq_empty_iff_forall_notMem.mpr (fun rk hr => hex ⟨rk, hr⟩)
      rw [he, FinDist.probOf_empty]
      split <;> first | exact hB | exact le_rfl
  calc
    _ = ∑ s, μ.prob s * (ν s).probOf {rk | E s rk} := tapeDist_fubini_sample G p hD hKd E
    _ ≤ ∑ s, μ.prob s * (if A s then B else 0) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (bound s) (μ.nonneg s)
    _ = μ.probOf {s | A s} * B := by
      rw [FinDist.probOf, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      by_cases hs : A s <;> simp [hs]
    _ = (p.pEdge D * a) ^ F.card * b ^ H.card := by
      change (sampleDist G p hD).probOf {s | ∀ x ∈ F, s x.1 x.2 = true} * B = _
      rw [sampleDist_probOf_all_true, mul_pow]
      dsimp [B]
      ring
    _ = _ := by
      have eq : p.pEdge D * a = (p.τAt i + m * (p.K : ℝ)^2 / p.d D) / p.Q D := by
        have hQ : (p.Q D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p.Q_pos hD).ne'
        dsimp [Params.pEdge, a]
        field_simp [hd.ne', hQ]
      rw [eq]

/-- A uniform lower threshold for a positive real power of the degree parameter. -/
private theorem power_threshold {a M : ℝ} (ha : 0 < a) (hM : 0 ≤ M) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → M ≤ (D : ℝ)^a := by
  refine ⟨⌈M ^ a⁻¹⌉₊, fun D hD => ?_⟩
  have h := (Nat.le_ceil (M ^ a⁻¹)).trans (Nat.cast_le.mpr hD)
  simpa [Real.rpow_inv_rpow hM ha.ne'] using
    Real.rpow_le_rpow (Real.rpow_nonneg hM _) h ha.le

/-- The inequality `2 * θ ≤ ν` absorbs the floor loss in the host size. -/
private theorem error_threshold (p : Params) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → 1 ≤ D → ∀ m : ℕ, m ≤ ⌊(D : ℝ)^p.θ⌋₊ →
      (m : ℝ) * (p.K : ℝ)^2 / p.d D ≤ p.ξ / 4 ∧
      (m : ℝ) * p.K / p.d D ≤ p.ξ / 4 ∧ (m : ℝ) ≤ p.ξ / 4 * D := by
  obtain ⟨N, hN⟩ := power_threshold p.θ_pos
    (M := 2 + 8 * (p.K : ℝ)^2 / p.ξ) (by have := p.ξ_pos; positivity)
  refine ⟨N, ?_⟩
  intro D hND hD m hm
  let x := (D : ℝ)^p.θ
  have hx := hN D hND
  change 2 + 8 * (p.K : ℝ)^2 / p.ξ ≤ x at hx
  have hK : (1 : ℝ) ≤ p.K := by exact_mod_cast (show 1 ≤ p.K from p.K_pos)
  have hξ := p.ξ_pos
  have htwo : 2 ≤ x := by linarith [div_nonneg (by positivity : 0 ≤ 8 * (p.K : ℝ)^2) hξ.le]
  have hm' : (m : ℝ) ≤ x := (Nat.cast_le.mpr hm).trans (Nat.floor_le (by positivity))
  have hpow : x ^ 2 ≤ (D : ℝ)^p.ν := by
    have ht : p.θ ≤ p.ν / 4 := min_le_left _ _
    rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg D)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hD) (by linarith [p.ν_pos])
  have hfloor : (D : ℝ)^p.ν < (p.d D : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdsq : x^2 ≤ 2 * (p.d D : ℝ) := by nlinarith [sq_nonneg (x - 2)]
  have hd : (0 : ℝ) < p.d D := by nlinarith [sq_nonneg (x - 2)]
  have hKx : 8 * (p.K : ℝ)^2 ≤ x * p.ξ := (div_le_iff₀ hξ).mp (by linarith)
  have hmx : (m : ℝ) * (p.K : ℝ)^2 ≤ p.ξ / 4 * p.d D := by
    nlinarith only [mul_le_mul_of_nonneg_right hm' (sq_nonneg (p.K : ℝ)),
      mul_le_mul_of_nonneg_right hKx (show 0 ≤ x by linarith),
      mul_le_mul_of_nonneg_right hdsq hξ.le]
  have hmK : (m : ℝ) ≤ (m : ℝ) * p.K := by
    simpa using mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg (α := ℝ) m)
  have hKK : (p.K : ℝ) ≤ (p.K : ℝ)^2 := by nlinarith [sq_nonneg ((p.K : ℝ) - 1)]
  have hmKK := mul_le_mul_of_nonneg_left hKK (Nat.cast_nonneg (α := ℝ) m)
  exact ⟨(div_le_iff₀ hd).mpr hmx, (div_le_iff₀ hd).mpr (hmKK.trans hmx),
    hmK.trans (hmKK.trans (hmx.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (p.d_le_D hD)) (by positivity))))⟩

private theorem joint_bases (p : Params) {D m : ℕ} (hD : 1 ≤ D)
    (h₂ : (m : ℝ) * (p.K : ℝ)^2 / p.d D ≤ p.ξ / 4)
    (h₁ : (m : ℝ) * p.K / p.d D ≤ p.ξ / 4) :
    (p.τ + (m : ℝ) * (p.K : ℝ)^2 / p.d D) / p.Q D ≤ p.ρ / D ∧
      1 - (1 - p.ζ) * p.τ + (m : ℝ) * p.K / p.d D ≤ p.η := by
  have hQ : (0 : ℝ) < p.Q D := Nat.cast_pos.mpr (p.Q_pos hD)
  have hD' : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hα : 1 ≤ p.ρ * p.α := (div_le_iff₀ p.α_pos).mp (by simpa using p.inv_α_lt_ρ.le)
  constructor
  · apply (div_le_div_iff₀ hQ hD').mpr
    calc
      _ ≤ 1 * (D : ℝ) := mul_le_mul_of_nonneg_right
        (by unfold Params.τ; linarith [p.ξ_pos]) hD'.le
      _ ≤ (p.ρ * p.α) * D := mul_le_mul_of_nonneg_right hα hD'.le
      _ = p.ρ * (p.α * D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) p.ρ_pos.le
  · have ht : p.τ = 1 - p.ξ := rfl
    have hz : p.ζ = p.ξ / 8 := rfl
    have hh : p.ζ * p.τ ≤ p.ξ / 8 := by
      rw [hz]
      exact mul_le_of_le_one_right (by linarith [p.ξ_pos]) p.τ_lt_one.le
    have hη := p.ξ_le_η_div_32
    have h1 : 1 - (1 - p.ζ) * p.τ = p.ξ + p.ζ * p.τ := by rw [ht]; ring
    rw [h1]
    linarith [p.ξ_pos]

section FinalRound

variable {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {p : Params} {D : ℕ} {hD : 1 ≤ D} {hKd : p.K ≤ p.d D}

private theorem good_explicit_at (hr : RoundBound G p hD hKd) (u : V) (ℓ : ℕ)
    (F : Finset (Assign G (p.Q D))) (H : Finset G.edgeSet)
    (sep : ∀ x ∈ F, x.1 ∉ H) (ball : ∀ e ∈ H, EdgeInBall G u ℓ e) :
    let m : ℝ := ((F.card + H.card : ℕ) : ℝ)
    (tapeDist G p hD hKd).probOf {ω | (∀ x ∈ F, tapePhi G p D ω x.1 = some x.2) ∧
      (∀ e ∈ H, tapePhi G p D ω e = none) ∧ GoodListsInBall G p D u ℓ (tapeSample G ω)} ≤
      ((p.τ + m * (p.K : ℝ)^2 / p.d D) / p.Q D)^F.card *
        (1 - (1 - p.ζ) * p.τ + m * p.K / p.d D)^H.card := by
  simpa only [tauAt_last, tapePhi, roundPhi] using
    hr p.R le_rfl F H sep (GoodListsInBall G p D u ℓ) (fun _ hs e he => hs e (ball e he))

private theorem colors_at (hr : RoundBound G p hD hKd) (i : ℕ) (hi : i ≤ p.R)
    (F : Finset (Assign G (p.Q D))) :
    (tapeDist G p hD hKd).probOf {ω | ∀ x ∈ F, roundPhi G p D i ω x.1 = some x.2} ≤
      ((p.τAt i + (F.card : ℝ) * (p.K : ℝ)^2 / p.d D) / p.Q D)^F.card := by
  simpa using hr i hi F ∅ (by simp) (fun _ => True) (by simp)

end FinalRound

theorem tapeDist_joint_goodLists_explicit (p : Params) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ (hD : 1 ≤ D) (hKd : p.K ≤ p.d D),
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (u : V) (ℓ : ℕ) (F : Finset (Assign G (p.Q D))) (H : Finset G.edgeSet),
        Compatible G F → (∀ x ∈ F, x.1 ∉ H) → (∀ e ∈ H, EdgeInBall G u ℓ e) →
        let m : ℝ := ((F.card + H.card : ℕ) : ℝ)
        (tapeDist G p hD hKd).probOf {ω | (∀ x ∈ F, tapePhi G p D ω x.1 = some x.2) ∧
          (∀ e ∈ H, tapePhi G p D ω e = none) ∧ GoodListsInBall G p D u ℓ (tapeSample G ω)} ≤
          ((p.τ + m * (p.K : ℝ)^2 / p.d D) / p.Q D)^F.card *
            (1 - (1 - p.ζ) * p.τ + m * p.K / p.d D)^H.card := by
  obtain ⟨N, bound⟩ := exists_roundBound.{u} p
  refine ⟨N, ?_⟩
  intro D hN hD hKd V _ _ G _ u ℓ F H _ sep ball
  exact good_explicit_at (bound D hN hD hKd G) u ℓ F H sep ball

theorem tapeDist_joint_goodLists_gen (p : Params) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ (hD : 1 ≤ D) (hKd : p.K ≤ p.d D),
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (u : V) (ℓ : ℕ) (F : Finset (Assign G (p.Q D))) (H : Finset G.edgeSet),
        F.card + H.card ≤ ⌊(D : ℝ)^p.θ⌋₊ → Compatible G F →
        (∀ x ∈ F, x.1 ∉ H) → (∀ e ∈ H, EdgeInBall G u ℓ e) →
        (tapeDist G p hD hKd).probOf {ω | (∀ x ∈ F, tapePhi G p D ω x.1 = some x.2) ∧
          (∀ e ∈ H, tapePhi G p D ω e = none) ∧ GoodListsInBall G p D u ℓ (tapeSample G ω)} ≤
          (p.ρ / (D : ℝ))^F.card * p.η^H.card := by
  obtain ⟨M, splitBound⟩ := exists_roundBound.{u} p
  obtain ⟨N, err⟩ := error_threshold p
  refine ⟨max M N, ?_⟩
  intro D hN hD hKd V _ _ G _ u ℓ F H size _ sep ball
  obtain ⟨h₂, h₁, _⟩ := err D ((le_max_right ..).trans hN) hD _ size
  obtain ⟨hcol, hblank⟩ := joint_bases p hD h₂ h₁
  have hτ := p.τ_pos
  have hζ := p.ζ_pos
  have h0 : 0 ≤ 1 - (1 - p.ζ) * p.τ := by nlinarith [p.τ_lt_one, mul_nonneg hζ.le hτ.le]
  have hb0 : 0 ≤ 1 - (1 - p.ζ) * p.τ + ((F.card + H.card : ℕ) : ℝ) * p.K / p.d D :=
    add_nonneg h0 (by positivity)
  apply (good_explicit_at (splitBound D ((le_max_left ..).trans hN) hD hKd G)
    u ℓ F H sep ball).trans
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) hcol _)
    (pow_le_pow_left₀ hb0 hblank _) (pow_nonneg hb0 _)
    (pow_nonneg (div_nonneg p.ρ_pos.le (Nat.cast_nonneg _)) _)

theorem tapeDist_joint_goodLists (p : Params) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ (hD : 1 ≤ D) (hKd : p.K ≤ p.d D),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (u : Fin n) (ℓ : ℕ) (F : Finset (Assign G (p.Q D))) (H : Finset G.edgeSet),
        F.card + H.card ≤ ⌊(D : ℝ)^p.θ⌋₊ → Compatible G F →
        (∀ x ∈ F, x.1 ∉ H) → (∀ e ∈ H, EdgeInBall G u ℓ e) →
        (tapeDist G p hD hKd).probOf {ω | (∀ x ∈ F, tapePhi G p D ω x.1 = some x.2) ∧
          (∀ e ∈ H, tapePhi G p D ω e = none) ∧ GoodListsInBall G p D u ℓ (tapeSample G ω)} ≤
          (p.ρ / (D : ℝ))^F.card * p.η^H.card := by
  obtain ⟨N, bound⟩ := tapeDist_joint_goodLists_gen.{0} p
  exact ⟨N, fun D hN hD hKd _ G _ => bound D hN hD hKd G⟩

theorem tapeDist_joint_goodLists_with_extra_gen (p : Params) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ (hD : 1 ≤ D) (hKd : p.K ≤ p.d D),
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (u : V) (ℓ : ℕ) (F : Finset (Assign G (p.Q D))) (H : Finset G.edgeSet),
        F.card + H.card ≤ ⌊(D : ℝ)^p.θ⌋₊ → Compatible G F →
        (∀ x ∈ F, x.1 ∉ H) → (∀ e ∈ H, EdgeInBall G u ℓ e) →
        ∀ extra : TapeSpace G (p.Q D) p.R p.rLoc → Prop,
        (∀ ω, extra ω → GoodListsInBall G p D u ℓ (tapeSample G ω)) →
        (tapeDist G p hD hKd).probOf {ω | (∀ x ∈ F, tapePhi G p D ω x.1 = some x.2) ∧
          (∀ e ∈ H, tapePhi G p D ω e = none) ∧ extra ω} ≤ (p.ρ / (D : ℝ))^F.card * p.η^H.card := by
  obtain ⟨N, bound⟩ := tapeDist_joint_goodLists_gen.{u} p
  refine ⟨N, ?_⟩
  intro D hN hD hKd V _ _ G _ u ℓ F H size comp sep ball extra hExtra
  apply le_trans _ (bound D hN hD hKd G u ℓ F H size comp sep ball)
  exact FinDist.probOf_mono _ (fun ω h => ⟨h.1, h.2.1, hExtra ω h.2.2⟩)

theorem tapeDist_joint_goodLists_with_extra (p : Params) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ (hD : 1 ≤ D) (hKd : p.K ≤ p.d D),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (u : Fin n) (ℓ : ℕ) (F : Finset (Assign G (p.Q D))) (H : Finset G.edgeSet),
        F.card + H.card ≤ ⌊(D : ℝ)^p.θ⌋₊ → Compatible G F →
        (∀ x ∈ F, x.1 ∉ H) → (∀ e ∈ H, EdgeInBall G u ℓ e) →
        ∀ extra : TapeSpace G (p.Q D) p.R p.rLoc → Prop,
        (∀ ω, extra ω → GoodListsInBall G p D u ℓ (tapeSample G ω)) →
        (tapeDist G p hD hKd).probOf {ω | (∀ x ∈ F, tapePhi G p D ω x.1 = some x.2) ∧
          (∀ e ∈ H, tapePhi G p D ω e = none) ∧ extra ω} ≤ (p.ρ / (D : ℝ))^F.card * p.η^H.card := by
  obtain ⟨N, bound⟩ := tapeDist_joint_goodLists_with_extra_gen.{0} p
  exact ⟨N, fun D hN hD hKd _ G _ => bound D hN hD hKd G⟩

theorem tapeDist_joint_empty_H_explicit (p : Params) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ (hD : 1 ≤ D) (hKd : p.K ≤ p.d D),
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (F : Finset (Assign G (p.Q D))),
        Compatible G F → F.card ≤ ⌊(D : ℝ)^p.θ⌋₊ →
        (tapeDist G p hD hKd).probOf {ω | ∀ x ∈ F, tapePhi G p D ω x.1 = some x.2} ≤
          ((1 + (F.card : ℝ) * (p.K : ℝ)^2 / (p.τ * p.d D)) / p.Q D)^F.card ∧
        (tapeDist G p hD hKd).probOf {ω | ∀ x ∈ F, tapePhi G p D ω x.1 = some x.2} ≤
          ((p.τ + (F.card : ℝ) * (p.K : ℝ)^2 / p.d D) / p.Q D)^F.card := by
  obtain ⟨N, bound⟩ := exists_roundBound.{u} p
  refine ⟨N, ?_⟩
  intro D hN hD hKd V _ _ G _ F _ _
  have ht : (tapeDist G p hD hKd).probOf {ω | ∀ x ∈ F, tapePhi G p D ω x.1 = some x.2} ≤
      ((p.τ + (F.card : ℝ) * (p.K : ℝ)^2 / p.d D) / p.Q D)^F.card := by
    simpa only [roundPhi, tapePhi, tauAt_last] using colors_at (bound D hN hD hKd G) p.R le_rfl F
  refine ⟨ht.trans ?_, ht⟩
  have hd : (0 : ℝ) < p.d D := Nat.cast_pos.mpr (p.K_pos.trans_le hKd)
  have hτ := p.τ_pos
  apply pow_le_pow_left₀ (by positivity)
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hden : p.τ * (p.d D : ℝ) ≤ p.d D := by
    simpa using mul_le_mul_of_nonneg_right p.τ_lt_one.le hd.le
  exact add_le_add p.τ_lt_one.le (div_le_div_of_nonneg_left (by positivity) (mul_pos hτ hd) hden)

theorem tapeDist_joint_empty_H (p : Params) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∀ (hD : 1 ≤ D) (hKd : p.K ≤ p.d D),
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (F : Finset (Assign G (p.Q D))),
        Compatible G F → F.card ≤ ⌊(D : ℝ)^p.θ⌋₊ →
        (tapeDist G p hD hKd).probOf {ω | ∀ x ∈ F, tapePhi G p D ω x.1 = some x.2} ≤
          (p.ρ / (D : ℝ))^F.card := by
  obtain ⟨M, bound⟩ := tapeDist_joint_empty_H_explicit.{u} p
  obtain ⟨N, err⟩ := error_threshold p
  refine ⟨max M N, ?_⟩
  intro D hN hD hKd V _ _ G _ F comp size
  obtain ⟨h₂, h₁, _⟩ := err D ((le_max_right ..).trans hN) hD F.card size
  have hτ := p.τ_pos
  exact (bound D ((le_max_left ..).trans hN) hD hKd G F comp size).2.trans
    (pow_le_pow_left₀ (by positivity) (joint_bases p hD h₂ h₁).1 _)

section Degree

variable {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def incidentJobs (v : V) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e => v ∈ (e : Sym2 V)

private theorem incidentJobs_card (v : V) : (incidentJobs G v).card = G.degree v := by
  classical
  rw [← G.card_incidenceFinset_eq_degree v]
  apply Finset.card_bij (fun (e : G.edgeSet) _ => e.val)
  · intro e he
    exact SimpleGraph.mem_incidenceFinset.mpr ⟨e.property, (Finset.mem_filter.mp he).2⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro b hb
    have h := SimpleGraph.mem_incidenceFinset.mp hb
    exact ⟨⟨b, h.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, rfl⟩

theorem coloredDegreeOf_add_blankDegreeOf {Q : ℕ} (φ : G.edgeSet → Option (Fin Q)) (v : V) :
    coloredDegreeOf G φ v + blankDegreeOf G φ v = G.degree v := by
  classical
  let s := incidentJobs G v
  have hc : coloredDegreeOf G φ v = (s.filter fun e => (φ e).isSome = true).card := by
    unfold coloredDegreeOf
    apply congrArg Finset.card
    ext e
    simp only [s, incidentJobs, Finset.mem_filter, Finset.mem_univ, true_and]
  have hb : blankDegreeOf G φ v = (s.filter fun e => ¬ (φ e).isSome = true).card := by
    unfold blankDegreeOf
    apply congrArg Finset.card
    ext e
    simp only [s, incidentJobs, Finset.mem_filter, Finset.mem_univ, true_and,
      Option.not_isSome_iff_eq_none]
  rw [hc, hb, Finset.card_filter_add_card_filter_not]
  exact incidentJobs_card G v

variable {p : Params} {D : ℕ} {hD : 1 ≤ D} {hKd : p.K ≤ p.d D}

/-- Sum the integrated assignment estimate over all possible colors of the tuple.
The palette cardinality cancels the denominator contributed by sampling. -/
private theorem colored_tuple (hr : RoundBound G p hD hKd) {i k : ℕ} (hi : i ≤ p.R)
    (e : Fin k → G.edgeSet) (hinj : Function.Injective e) :
    (tapeDist G p hD hKd).probOf {ω | ∀ j, (roundPhi G p D i ω (e j)).isSome} ≤
      (p.τAt i + (k : ℝ) * (p.K : ℝ)^2 / p.d D)^k := by
  classical
  let μ := tapeDist G p hD hKd
  let C := Fin k → Fin (p.Q D)
  let a := p.τAt i + (k : ℝ) * (p.K : ℝ)^2 / p.d D
  let A (c : C) : Set (TapeSpace G (p.Q D) p.R p.rLoc) :=
    {ω | ∀ j, roundPhi G p D i ω (e j) = some (c j)}
  have hA (c : C) : μ.probOf (A c) ≤ (a / p.Q D)^k := by
    let x (j : Fin k) : Assign G (p.Q D) := (e j, c j)
    let F := Finset.univ.image x
    have hx : Function.Injective x := fun _ _ h => hinj (congrArg Prod.fst h)
    have hc : F.card = k := by simp [F, Finset.card_image_of_injective _ hx]
    have h := colors_at hr i hi F
    rw [hc] at h
    apply le_trans _ h
    apply μ.probOf_mono
    intro ω hω y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    exact hω j
  calc
    _ ≤ μ.probOf (⋃ c ∈ (Finset.univ : Finset C), A c) := by
      apply μ.probOf_mono
      intro ω hω
      let c : C := fun j => (roundPhi G p D i ω (e j)).get (hω j)
      exact Set.mem_iUnion₂.mpr ⟨c, Finset.mem_univ _, fun j => Option.eq_some_of_isSome (hω j)⟩
    _ ≤ ∑ c : C, μ.probOf (A c) := μ.probOf_biUnion_le _ _
    _ ≤ ∑ _c : C, (a / p.Q D)^k := Finset.sum_le_sum fun c _ => hA c
    _ = a^k := by
      have hQ : (p.Q D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p.Q_pos hD).ne'
      simp only [C, Finset.sum_const, Finset.card_univ, Fintype.card_pi_const,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
      rw [← mul_pow]
      exact congrArg (fun z : ℝ => z ^ k) (by field_simp [hQ])

private theorem blank_tuple (hr : RoundBound G p hD hKd) (u : V) (ℓ : ℕ)
    {i k : ℕ} (hi : i ≤ p.R) (hk : 0 < k)
    (e : Fin k → G.edgeSet) (hinj : Function.Injective e)
    (ball : ∀ j, EdgeInBall G u ℓ (e j)) :
    (tapeDist G p hD hKd).probOf {ω | ∀ j, GoodListsInBall G p D u ℓ (tapeSample G ω) ∧
      roundPhi G p D i ω (e j) = none} ≤
      (1 - (1 - p.ζ) * p.τAt i + (k : ℝ) * p.K / p.d D)^k := by
  classical
  let H := Finset.univ.image e
  have hc : H.card = k := by simp [H, Finset.card_image_of_injective _ hinj]
  have hball (z) (hz : z ∈ H) : EdgeInBall G u ℓ z := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
    exact ball j
  have h := hr i hi ∅ H (by simp) (GoodListsInBall G p D u ℓ)
    (fun _ hs z hz => hs z (hball z hz))
  simp only [Finset.card_empty, Nat.zero_add, hc, pow_zero, one_mul, Finset.notMem_empty,
    false_implies, implies_true, true_and] at h
  apply le_trans _ h
  apply FinDist.probOf_mono
  intro ω hω
  refine ⟨?_, (hω ⟨0, hk⟩).1⟩
  intro z hz
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
  exact (hω j).2

end Degree

/-- Both tails use the same additive slack, including when the degree is below the moment order. -/
private theorem count_tail {Ω ι : Type*} [Fintype Ω] (μ : FinDist Ω)
    (p : Params) {D k : ℕ} (hD : 1 ≤ D) (s : Finset ι) (hs : s.card ≤ D)
    (E : ι → Ω → Prop) {a b : ℝ} (_ha : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hba : b ≤ a + p.ζ + p.ξ / 4) (hk : (k : ℝ) ≤ p.ξ / 4 * D)
    (hj : ∀ f : Fin k ↪ {j // j ∈ s}, μ.probOf {ω | ∀ j, E (f j).1 ω} ≤ b^k) :
    μ.probOf {ω | (s.card : ℝ) * a + (p.ζ + p.ξ) * D ≤ (countPred s E ω : ℝ)} ≤
      (1 - p.ξ / 4)^k := by
  let t := (s.card : ℝ) * a + (p.ζ + p.ξ) * D
  have hn : (s.card : ℝ) ≤ D := Nat.cast_le.mpr hs
  have hd : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hξ := p.ξ_pos
  have hζ := p.ζ_pos
  have hslack : 0 ≤ p.ζ + p.ξ / 4 := by linarith
  have hgap : (s.card : ℝ) * b + p.ξ / 2 * D ≤ t - k := by
    dsimp [t]
    nlinarith only [hk, mul_le_mul_of_nonneg_left hba (Nat.cast_nonneg (α := ℝ) s.card),
      mul_le_mul_of_nonneg_right hn hslack]
  have hlt : (k : ℝ) < t := by
    linarith [mul_pos (by linarith : 0 < p.ξ / 2) hd,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hb]
  have hupper : t - k ≤ 2 * (D : ℝ) := by
    have hsmall : p.ζ + p.ξ ≤ 1 := by
      unfold Params.ζ
      linarith [p.ξ_le_one_sixteenth]
    dsimp [t]
    linarith [mul_le_mul_of_nonneg_left ha1 (Nat.cast_nonneg (α := ℝ) s.card),
      mul_le_mul_of_nonneg_right hsmall hd.le, Nat.cast_nonneg (α := ℝ) k]
  apply (falling_factorial_card_filter_tail μ s E k hb hlt hj).trans
  apply pow_le_pow_left₀ (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hb) (sub_nonneg.mpr hlt.le))
  apply (div_le_iff₀ (sub_pos.mpr hlt)).mpr
  nlinarith only [hgap, mul_le_mul_of_nonneg_left hupper hξ.le]

/-- Absorb the fixed number of events and the floor in the moment order. -/
private theorem exp_threshold (p : Params) (C : ℝ) (hC : 1 ≤ C) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D →
      C * (1 - p.ξ / 4)^⌊(D : ℝ)^p.θ⌋₊ ≤ Real.exp (-((D : ℝ)^(p.θ / 2))) := by
  have hξ := p.ξ_pos
  have hlog := Real.log_nonneg hC
  obtain ⟨N, bound⟩ := power_threshold (a := p.θ / 2) (M := 2 + 16 / p.ξ + Real.log C)
    (by linarith [p.θ_pos]) (by positivity)
  refine ⟨N, ?_⟩
  intro D hD
  let y := (D : ℝ)^(p.θ / 2)
  let k := ⌊(D : ℝ)^p.θ⌋₊
  have hy := bound D hD
  change 2 + 16 / p.ξ + Real.log C ≤ y at hy
  have hpos : 0 ≤ 16 / p.ξ := by positivity
  have hy2 : 2 ≤ y := by linarith
  have hylog : Real.log C ≤ y := by linarith
  have hyξ : 16 ≤ y * p.ξ := (div_le_iff₀ hξ).mp (by linarith)
  have he : (D : ℝ)^p.θ = y^2 := by
    dsimp [y]
    rw [← Real.rpow_two, ← Real.rpow_mul (Nat.cast_nonneg D)]
    congr 1
    ring
  have hfloor : y^2 < (k : ℝ) + 1 := by
    rw [← he]
    exact Nat.lt_floor_add_one _
  have htwo : y^2 ≤ 2 * (k : ℝ) := by nlinarith [sq_nonneg (y - 2)]
  have hfinal : Real.log C + (k : ℝ) * (-(p.ξ / 4)) ≤ -y := by
    nlinarith only [mul_le_mul_of_nonneg_left hyξ (show 0 ≤ y by linarith),
      mul_le_mul_of_nonneg_right htwo hξ.le, hylog]
  calc
    _ ≤ C * (Real.exp (-(p.ξ / 4)))^k := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by linarith [p.ξ_le_one_sixteenth]) (one_sub_le_exp_neg _) k) (by linarith)
    _ = Real.exp (Real.log C + (k : ℝ) * (-(p.ξ / 4))) := by
      rw [Real.exp_add, Real.exp_log (by linarith : 0 < C), Real.exp_nat_mul]
    _ ≤ _ := Real.exp_le_exp.mpr hfinal

set_option maxHeartbeats 800000 in
/-- Equation (13), uniformly over finite graphs in a fixed universe. -/
theorem eq_trajectory_gen (p : Params) :
    ∃ κ_traj : ℝ, 0 < κ_traj ∧ ∃ D₄ : ℕ, ∀ D : ℕ, D₄ ≤ D →
      ∀ (hD : 1 ≤ D) (hKd : p.K ≤ p.d D),
        ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
          G.maxDegree ≤ D → ∀ (u : V) (ℓ : ℕ) (v : V), InVertexBall G u ℓ v →
            (tapeDist G p hD hKd).probOf {ω | GoodListsInBall G p D u ℓ (tapeSample G ω) ∧
              ((∃ i ≤ p.R, (p.ζ + p.ξ) * (D : ℝ) <
                |(coloredDegreeOf G (partialColoringAt G p.J (tapePruned G p D ω)
                  (tapeRaw G ω) (tapeKeep G ω) i) v : ℝ) - (G.degree v : ℝ) * p.τAt i|) ∨
                p.γ * (D : ℝ) < (blankDegreeOf G (tapePhi G p D ω) v : ℝ))} ≤
              Real.exp (-((D : ℝ)^κ_traj)) := by
  classical
  let C : ℝ := 2 * ((p.R : ℝ) + 1)
  obtain ⟨N₁, round⟩ := exists_roundBound.{u} p
  obtain ⟨N₂, err⟩ := error_threshold p
  obtain ⟨N₃, absorb⟩ := exp_threshold p C (by dsimp [C]; linarith [Nat.cast_nonneg (α := ℝ) p.R])
  refine ⟨p.θ / 2, by linarith [p.θ_pos], max (max N₁ N₂) N₃, ?_⟩
  intro D hN hD hKd V _ _ G _ hdeg u ℓ v hv
  let k := ⌊(D : ℝ)^p.θ⌋₊
  have hk : 0 < k := Nat.le_floor <| by
    have h1D : (1 : ℝ) ≤ D := by exact_mod_cast hD
    simpa using Real.one_le_rpow h1D p.θ_pos.le
  have hr := round D (by omega) hD hKd G
  obtain ⟨err₂, err₁, hkD⟩ := err D (by omega) hD k le_rfl
  let s := incidentJobs G v
  have hs : s.card = G.degree v := incidentJobs_card G v
  have hsD : s.card ≤ D := hs.le.trans ((G.degree_le_maxDegree v).trans hdeg)
  let Ω := TapeSpace G (p.Q D) p.R p.rLoc
  let μ := tapeDist G p hD hKd
  let φ := roundPhi G p D
  let good (ω : Ω) := GoodListsInBall G p D u ℓ (tapeSample G ω)
  let tol : ℝ := (p.ζ + p.ξ) * D
  let q := (1 - p.ξ / 4)^k
  let upper (i : Fin (p.R + 1)) : Set Ω :=
    {ω | (G.degree v : ℝ) * p.τAt i.val + tol ≤ (coloredDegreeOf G (φ i.val ω) v : ℝ)}
  let lower (i : Fin (p.R + 1)) : Set Ω :=
    {ω | good ω ∧ (G.degree v : ℝ) * (1 - p.τAt i.val) + tol ≤ (blankDegreeOf G (φ i.val ω) v : ℝ)}
  have color_tail (i : Fin (p.R + 1)) : μ.probOf (upper i) ≤ q := by
    let E (e : G.edgeSet) (ω : Ω) : Prop := (φ i.val ω e).isSome
    have hi : i.val ≤ p.R := by omega
    obtain ⟨ht, htτ⟩ := tauAt_bounds p hi
    let b := p.τAt i.val + (k : ℝ) * (p.K : ℝ)^2 / p.d D
    have htail := count_tail μ p hD s hsD E (a := p.τAt i.val) (b := b) ht
      (htτ.trans p.τ_lt_one.le) (by dsimp [b]; positivity)
      (by dsimp [b]; linarith [p.ζ_pos]) hkD (fun f =>
        colored_tuple G hr hi (fun j => (f j).val) (Subtype.val_injective.comp f.injective))
    apply le_trans _ htail
    apply μ.probOf_mono
    intro ω hω
    change (s.card : ℝ) * p.τAt i.val + tol ≤ (countPred s E ω : ℝ)
    have hc : countPred s E ω = coloredDegreeOf G (φ i.val ω) v := by
      unfold countPred coloredDegreeOf
      apply congrArg Finset.card
      ext e
      simp only [s, incidentJobs, E, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hs, hc]
    exact hω
  have blank_tail (i : Fin (p.R + 1)) : μ.probOf (lower i) ≤ q := by
    let E (e : G.edgeSet) (ω : Ω) : Prop := good ω ∧ φ i.val ω e = none
    have hi : i.val ≤ p.R := by omega
    obtain ⟨ht, htτ⟩ := tauAt_bounds p hi
    have ht1 := htτ.trans p.τ_lt_one.le
    let b := 1 - (1 - p.ζ) * p.τAt i.val + (k : ℝ) * p.K / p.d D
    have hcorr : 0 ≤ (k : ℝ) * p.K / (p.d D : ℝ) := by positivity
    have hb : 0 ≤ b := by dsimp [b]; nlinarith [mul_nonneg p.ζ_pos.le ht]
    have hb' : b ≤ (1 - p.τAt i.val) + p.ζ + p.ξ / 4 := by
      dsimp [b]
      nlinarith [mul_le_mul_of_nonneg_left ht1 p.ζ_pos.le]
    have htail := count_tail μ p hD s hsD E (a := 1 - p.τAt i.val) (b := b)
      (sub_nonneg.mpr ht1) (by linarith) hb hb' hkD (fun f =>
        blank_tuple G hr u ℓ hi hk (fun j => (f j).val) (Subtype.val_injective.comp f.injective)
          (fun j => ⟨v, (Finset.mem_filter.mp (f j).property).2, hv⟩))
    apply le_trans _ htail
    apply μ.probOf_mono
    intro ω hω
    obtain ⟨hg, htω⟩ := hω
    change (s.card : ℝ) * (1 - p.τAt i.val) + tol ≤ (countPred s E ω : ℝ)
    have hc : countPred s E ω = blankDegreeOf G (φ i.val ω) v := by
      unfold countPred blankDegreeOf
      apply congrArg Finset.card
      ext e
      simp only [s, incidentJobs, E, hg, true_and, Finset.mem_filter, Finset.mem_univ]
    rw [hs, hc]
    exact htω
  have covers : {ω : Ω | good ω ∧
      ((∃ i ≤ p.R, tol < |(coloredDegreeOf G (φ i ω) v : ℝ) - (G.degree v : ℝ) * p.τAt i|) ∨
        p.γ * (D : ℝ) < (blankDegreeOf G (φ p.R ω) v : ℝ))} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin (p.R + 1))), upper i ∪ lower i := by
    rintro ω ⟨hg, hdev | hblank⟩
    · obtain ⟨i, hi, hdev⟩ := hdev
      let j : Fin (p.R + 1) := ⟨i, by omega⟩
      apply Set.mem_iUnion₂.mpr
      refine ⟨j, Finset.mem_univ _, ?_⟩
      by_cases hu : (G.degree v : ℝ) * p.τAt i + tol ≤ (coloredDegreeOf G (φ i ω) v : ℝ)
      · exact Or.inl hu
      · apply Or.inr
        refine ⟨hg, ?_⟩
        change (G.degree v : ℝ) * (1 - p.τAt i) + tol ≤ (blankDegreeOf G (φ i ω) v : ℝ)
        have hsum : (coloredDegreeOf G (φ i ω) v : ℝ) + (blankDegreeOf G (φ i ω) v : ℝ) =
            (G.degree v : ℝ) := by exact_mod_cast coloredDegreeOf_add_blankDegreeOf G (φ i ω) v
        by_contra! h
        exact (not_le_of_gt hdev) (abs_le.mpr ⟨by linarith, by linarith⟩)
    · let j : Fin (p.R + 1) := ⟨p.R, by omega⟩
      apply Set.mem_iUnion₂.mpr
      refine ⟨j, Finset.mem_univ _, Or.inr ⟨hg, ?_⟩⟩
      change (G.degree v : ℝ) * (1 - p.τAt p.R) + tol ≤ (blankDegreeOf G (φ p.R ω) v : ℝ)
      have hn : (G.degree v : ℝ) ≤ D := Nat.cast_le.mpr ((G.degree_le_maxDegree v).trans hdeg)
      have hbudget : p.ξ + (p.ζ + p.ξ) ≤ p.γ := by
        unfold Params.ζ
        linarith [p.ξ_le_γ_div_32, p.ξ_pos]
      rw [tauAt_last, Params.τ, sub_sub_cancel]
      dsimp [tol]
      linarith [mul_le_mul_of_nonneg_right hn p.ξ_pos.le,
        mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg (α := ℝ) D)]
  calc
    _ ≤ μ.probOf (⋃ i ∈ (Finset.univ : Finset (Fin (p.R + 1))), upper i ∪ lower i) :=
      μ.probOf_mono covers
    _ ≤ ∑ i : Fin (p.R + 1), μ.probOf (upper i ∪ lower i) := μ.probOf_biUnion_le _ _
    _ ≤ ∑ _i : Fin (p.R + 1), (q + q) := Finset.sum_le_sum fun i _ =>
      (μ.probOf_union_le _ _).trans (add_le_add (color_tail i) (blank_tail i))
    _ = C * q := by simp [C, nsmul_eq_mul]; ring
    _ ≤ _ := absorb D (by omega)

/-- Equation (13) for graphs with vertex set `Fin n`. -/
theorem eq_trajectory (p : Params) :
    ∃ κ_traj : ℝ, 0 < κ_traj ∧ ∃ D₄ : ℕ, ∀ D : ℕ, D₄ ≤ D →
      ∀ (hD : 1 ≤ D) (hKd : p.K ≤ p.d D),
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
          G.maxDegree ≤ D → ∀ (u : Fin n) (ℓ : ℕ) (v : Fin n),
            InVertexBall G u ℓ v →
            (tapeDist G p hD hKd).probOf {ω | GoodListsInBall G p D u ℓ (tapeSample G ω) ∧
              ((∃ i ≤ p.R, (p.ζ + p.ξ) * (D : ℝ) <
                |(coloredDegreeOf G (partialColoringAt G p.J (tapePruned G p D ω)
                  (tapeRaw G ω) (tapeKeep G ω) i) v : ℝ) - (G.degree v : ℝ) * p.τAt i|) ∨
                p.γ * (D : ℝ) < (blankDegreeOf G (tapePhi G p D ω) v : ℝ))} ≤
              Real.exp (-((D : ℝ)^κ_traj)) := by
  obtain ⟨κ, hκ, N, bound⟩ := eq_trajectory_gen.{0} p
  exact ⟨κ, hκ, N, fun D hN hD hKd _ G _ => bound D hN hD hKd G⟩

end

end AECC.TreeNibble
