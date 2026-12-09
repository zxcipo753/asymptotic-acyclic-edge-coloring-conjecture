import AECC.Defs
import AECC.ProbTools.Basic

/-! # Edge tapes and locality of the synchronous nibble -/

namespace AECC.TreeNibble

open scoped BigOperators
open AECC AECC.ProbTools AECC.SpecGate

noncomputable section

theorem finDist_ext {α : Type*} [Fintype α] {μ ν : FinDist α}
    (h : ∀ a, μ.prob a = ν.prob a) : μ = ν := by
  cases μ
  cases ν
  congr
  exact funext h

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def sampleDist (p : Params) {D : ℕ} (hD : 1 ≤ D) : FinDist (GlobalSample G (p.Q D)) :=
  FinDist.mapEquiv (Equiv.curry G.edgeSet (Fin (p.Q D)) Bool)
    (constBernoulliProd (p.pEdge D) (p.pEdge_nonneg D) (p.pEdge_le_one hD))

theorem sampleDist_eq_prodDist (p : Params) {D : ℕ} (hD : 1 ≤ D) :
    sampleDist G p hD = prodDist (fun _ : G.edgeSet =>
      constBernoulliProd (ι := Fin (p.Q D)) (p.pEdge D) (p.pEdge_nonneg D) (p.pEdge_le_one hD)) := by
  apply finDist_ext
  intro s
  exact Fintype.prod_prod_type _

theorem sampleDist_prob (p : Params) {D : ℕ} (hD : 1 ≤ D) (s : GlobalSample G (p.Q D)) :
    (sampleDist G p hD).prob s = ∏ e, ∏ c, if s e c then p.pEdge D else 1 - p.pEdge D := by
  rw [sampleDist_eq_prodDist]
  rfl

def rawTimeDist (p : Params) {D : ℕ} (hKd : p.K ≤ p.d D) : FinDist (Option (Fin p.R)) where
  prob
    | some _ => p.μ D
    | none => 1 - (p.R : ℝ) * p.μ D
  nonneg x := by
    cases x with
    | some _ => exact p.μ_nonneg D
    | none => exact sub_nonneg.mpr (p.R_mul_μ_le_one hKd)
  sum_eq_one := by
    rw [Fintype.sum_option]
    simp

@[simp] theorem rawTimeDist_prob_some (p : Params) {D : ℕ} (hKd : p.K ≤ p.d D) (i : Fin p.R) :
    (rawTimeDist p hKd).prob (some i) = p.μ D := rfl

@[simp] theorem rawTimeDist_prob_none (p : Params) {D : ℕ} (hKd : p.K ≤ p.d D) :
    (rawTimeDist p hKd).prob none = 1 - (p.R : ℝ) * p.μ D := rfl

theorem rawTimeDist_probOf_isSome (p : Params) {D : ℕ} (hKd : p.K ≤ p.d D) :
    (rawTimeDist p hKd).probOf {t | t.isSome} = (p.R : ℝ) * p.μ D := by
  classical
  simp [FinDist.probOf, Fintype.sum_option]

theorem rawTimeDist_probOf_isSome_eq_div (p : Params) {D : ℕ} (hKd : p.K ≤ p.d D) :
    (rawTimeDist p hKd).probOf {t | t.isSome} = (p.K : ℝ) / (p.d D : ℝ) := by
  rw [rawTimeDist_probOf_isSome, Params.μ, div_mul_eq_div_div, ← mul_div_assoc, mul_div_cancel₀ _]
  exact_mod_cast p.R_pos.ne'

def edgeTapeEquiv {Q R r : ℕ} (e : G.edgeSet) :
    EdgeTape G Q R r e ≃ (Fin Q → Bool) × (Fin Q → Option (Fin R)) ×
      (Fin Q → LocalSample G Q r e → Fin R → Bool) where
  toFun t := (t.sampled, t.raw, t.keep)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def keepDist (p : Params) (D : ℕ) (e : G.edgeSet) (c : Fin (p.Q D))
    (sl : LocalSample G (p.Q D) p.rLoc e) : FinDist (Fin p.R → Bool) :=
  prodDist fun i : Fin p.R => FinDist.bernoulli (aLocal G p D e c sl i)
    (aLocal_nonneg G p D e c sl i) (aLocal_le_one G p D e c sl i)

def edgeTapeDist (p : Params) {D : ℕ} (hD : 1 ≤ D) (hKd : p.K ≤ p.d D) (e : G.edgeSet) :
    FinDist (EdgeTape G (p.Q D) p.R p.rLoc e) := by
  classical
  exact FinDist.mapEquiv (edgeTapeEquiv G e).symm <|
    (constBernoulliProd (p.pEdge D) (p.pEdge_nonneg D) (p.pEdge_le_one hD)).prod
      ((prodDist (fun _ : Fin (p.Q D) => rawTimeDist p hKd)).prod
        (prodDist fun c => prodDist (keepDist G p D e c)))

def tapeDist (p : Params) {D : ℕ} (hD : 1 ≤ D) (hKd : p.K ≤ p.d D) :
    FinDist (TapeSpace G (p.Q D) p.R p.rLoc) := prodDist (edgeTapeDist G p hD hKd)

def nibbleCondDist (p : Params) {D : ℕ} (hKd : p.K ≤ p.d D) (S : Finset (Assign G (p.Q D))) :
    FinDist (Assign G (p.Q D) → Option (Fin p.R) × (Fin p.R → Bool)) :=
  prodDist fun x => (rawTimeDist p hKd).prod (prodDist fun i : Fin p.R =>
    FinDist.bernoulli (aProb G p D S i.val x) (aProb_nonneg G p D S i.val x)
      (aProb_le_one G p D S i.val x))

theorem tapeDist_probOf_inter_eq_mul_of_disjoint (p : Params) {D : ℕ}
    (hD : 1 ≤ D) (hKd : p.K ≤ p.d D) {A B : Set (TapeSpace G (p.Q D) p.R p.rLoc)}
    {U W : Finset G.edgeSet} (hA : EventDependsOn A U) (hB : EventDependsOn B W)
    (hd : Disjoint U W) :
    (tapeDist G p hD hKd).probOf (A ∩ B) =
      (tapeDist G p hD hKd).probOf A * (tapeDist G p hD hKd).probOf B :=
  prodDist_probOf_inter_eq_mul_of_disjoint _ hA hB hd


/-! ## From incidence walks to balls of host edges -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem near_mono {e e' : G.edgeSet} {r t : ℕ} (hrt : r ≤ t)
    (h : EdgeNearEdge G e r e') : EdgeNearEdge G e t e' := by
  obtain ⟨u, hu, hv⟩ := h
  exact ⟨u, hu, edgeInBall_mono hrt hv⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem endpoint_on_walk {Q : ℕ} {w : V} (q : G.Walk w w) (a b : Fin Q)
    {x : Assign G Q} (hx : x ∈ altCycleAssigns G q a b) :
    ∃ u ∈ (x.1 : Sym2 V), u ∈ q.support := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨q.getVert i, ?_, SimpleGraph.Walk.getVert_mem_support ..⟩
  change q.getVert i ∈ q.edges[i.val]
  rw [SimpleGraph.Walk.getElem_edges i.isLt]
  simp

omit [Fintype V] [DecidableRel G.Adj] in
theorem meets_edgeNearEdge (p : Params) {Q : ℕ} {x y : Assign G Q} {f : Factor G Q p.J}
    (hx : meets G x f) (hy : meets G y f) : EdgeNearEdge G x.1 p.g y.1 := by
  cases f with
  | inl r =>
    cases r with
    | inl e => rw [show x.1 = e from hx, show y.1 = e from hy]; exact edgeNearEdge_self e _
    | inr vc => exact ⟨vc.1, hx.2, vc.1, hy.2, inVertexBall_self _ _⟩
  | inr cyc =>
    obtain ⟨w, q, a, b, _, hlen, _, hset⟩ := cyc.property
    obtain ⟨u, hu, hqu⟩ := endpoint_on_walk G q a b (hset ▸ (show x ∈ cyc.val from hx))
    obtain ⟨v, hv, hqv⟩ := endpoint_on_walk G q a b (hset ▸ (show y ∈ cyc.val from hy))
    let q' := q.rotate u hqu
    have hv' : v ∈ q'.support := (q.mem_support_rotate_iff u hqu).2 hqv
    refine ⟨u, hu, v, hv, q'.takeUntil v hv', (q'.length_takeUntil_le_length hv').trans ?_⟩
    simp only [q', SimpleGraph.Walk.length_rotate]
    simp only [Params.J, Finset.mem_filter, Finset.mem_Icc] at hlen
    omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- Each pair of incidence steps crosses one factor. Joining the host walks
can require traversing the intermediate edge to its opposite endpoint. -/
theorem incGraph_walk_edgeNearEdge (p : Params) {Q : ℕ} {S : Finset (Assign G Q)} :
    ∀ {x z : Assign G Q} (q : (incGraph G Q p.J S).Walk (.inl x) (.inl z)),
      EdgeNearEdge G x.1 ((q.length / 2) * (p.g + 1)) z.1
  | _, _, .nil => edgeNearEdge_self _ _
  | _, _, .cons (v := .inl _) h _ => False.elim h
  | _, _, .cons (v := .inr _) h (.cons (v := .inr _) h' _) => False.elim h'
  | _, _, .cons (v := .inr _) h (.cons (v := .inl _) h' t) => by
      have h₁ := meets_edgeNearEdge G p h.2.2 h'.2.2
      have h₂ := incGraph_walk_edgeNearEdge p t
      apply near_mono G _ (edgeNearEdge_trans h₁ h₂)
      simp only [SimpleGraph.Walk.length_cons]
      rw [show (t.length + 1 + 1) / 2 = t.length / 2 + 1 by omega, Nat.succ_mul]
      omega

private def SetAgrees {Q : ℕ} (e : G.edgeSet) (r : ℕ) (A B : Finset (Assign G Q)) : Prop :=
  ∀ y : Assign G Q, EdgeNearEdge G e r y.1 → (y ∈ A ↔ y ∈ B)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem active_congr (p : Params) {Q : ℕ} {A B : Finset (Assign G Q)}
    {x : Assign G Q} {f : Factor G Q p.J} (hx : meets G x f)
    (h : SetAgrees G x.1 p.g A B) : factorActive G A f ↔ factorActive G B f := by
  cases f with
  | inl _ => rfl
  | inr cyc =>
    exact forall₂_congr fun y hy => h y (meets_edgeNearEdge G p (f := .inr cyc) hx hy)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem onCycle_monoLocal (p : Params) {Q : ℕ} {A B : Finset (Assign G Q)}
    {x : Assign G Q} (h : SetAgrees G x.1 ((p.T / 2 + 2) * (p.g + 1)) A B)
    (hc : OnShortIncCycle G Q p.J A p.T x) : OnShortIncCycle G Q p.J B p.T x := by
  classical
  obtain ⟨q, hq, hl⟩ := hc
  have step {y : Assign G Q} {f : Factor G Q p.J} (hy : Sum.inl y ∈ q.support)
      (ha : (incGraph G Q p.J A).Adj (.inl y) (.inr f)) :
      (incGraph G Q p.J B).Adj (.inl y) (.inr f) := by
    let t := q.takeUntil (.inl y) hy
    have ht : t.length ≤ p.T := (q.length_takeUntil_le_length hy).trans hl
    have hxy := incGraph_walk_edgeNearEdge G p t
    have hnear : SetAgrees G y.1 p.g A B := by
      intro z hz
      apply h z
      apply near_mono G _ (edgeNearEdge_trans hxy hz)
      have := Nat.mul_le_mul_right (p.g + 1) ((show t.length / 2 ≤ p.T / 2 by omega))
      rw [Nat.add_mul]
      omega
    exact ⟨(hnear y (edgeNearEdge_self _ _)).1 ha.1,
      (active_congr G p ha.2.2 hnear).1 ha.2.1, ha.2.2⟩
  have edges : ∀ a ∈ q.edges, a ∈ (incGraph G Q p.J B).edgeSet := by
    intro a
    induction a using Sym2.ind with
    | _ v w =>
      intro he
      have hvw := q.adj_of_mem_edges he
      have hs (z) (hz : z ∈ s(v,w)) : z ∈ q.support :=
        SimpleGraph.Walk.mem_support_iff_exists_mem_edges.mpr (.inr ⟨_, he, hz⟩)
      apply (incGraph G Q p.J B).mem_edgeSet.mpr
      cases v <;> cases w
      · exact False.elim hvw
      · exact step (hs _ (by simp)) hvw
      · exact ((incGraph G Q p.J B).adj_symm (step (hs _ (by simp)) ((incGraph G Q p.J A).adj_symm hvw)))
      · exact False.elim hvw
  exact ⟨q.transfer _ edges, hq.transfer edges, by simpa using hl⟩

theorem onShortIncCycle_dependsOn (p : Params) {Q : ℕ} (x : Assign G Q)
    {s₁ s₂ : GlobalSample G Q}
    (h : ∀ e, EdgeNearEdge G x.1 ((p.T / 2 + 2) * (p.g + 1)) e → ∀ c, s₁ e c = s₂ e c) :
    OnShortIncCycle G Q p.J (sampleFinset G s₁) p.T x ↔
      OnShortIncCycle G Q p.J (sampleFinset G s₂) p.T x := by
  have hs : SetAgrees G x.1 ((p.T / 2 + 2) * (p.g + 1)) (sampleFinset G s₁) (sampleFinset G s₂) :=
    fun y hy => by simp [sampleFinset, h _ hy y.2]
  exact ⟨onCycle_monoLocal G p hs, onCycle_monoLocal G p (fun y hy => (hs y hy).symm)⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem resource_meets {Q : ℕ} {J : Finset ℕ} {x : Assign G Q} {r : Res G Q} :
    meets G (J := ∅) x (.inl r) ↔ meets G (J := J) x (.inl r) := by
  cases r <;> rfl

omit [Fintype V] [DecidableRel G.Adj] in
private theorem resFilter_congr (p : Params) {Q : ℕ} {A B : Finset (Assign G Q)}
    {x : Assign G Q} {r : Res G Q} (hx : meets G (J := p.J) x (.inl r))
    (h : SetAgrees G x.1 p.g A B) (P : Assign G Q → Prop) [DecidablePred P]
    (hm : ∀ y, P y → meets G (J := p.J) y (.inl r)) : A.filter P = B.filter P := by
  ext y
  by_cases hy : P y
  · simp [hy, h y (meets_edgeNearEdge G p hx (hm y hy))]
  · simp [hy]

theorem prunedSet_mem_dependsOn (p : Params) (D : ℕ) (x : Assign G (p.Q D))
    {s₁ s₂ : GlobalSample G (p.Q D)}
    (h : ∀ e, EdgeNearEdge G x.1 (p.T * p.g) e → ∀ c, s₁ e c = s₂ e c) :
    x ∈ prunedSet G p D s₁ ↔ x ∈ prunedSet G p D s₂ := by
  classical
  let A := stage1Prune G (p.Q D) p.J p.T (sampleFinset G s₁)
  let B := stage1Prune G (p.Q D) p.J p.T (sampleFinset G s₂)
  have hr : p.g + 1 + (p.T / 2 + 2) * (p.g + 1) ≤ p.T * p.g := by
    have ht : p.T = 2 * (10 * p.R + 25) := by unfold Params.T Params.t; ring
    rw [ht, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    nlinarith [p.hg_ge, Nat.mul_le_mul_left p.R p.hg_ge]
  have hab : SetAgrees G x.1 p.g A B := by
    intro y hy
    have hs := fun e he => h e (near_mono G hr (edgeNearEdge_trans hy he))
    have hcy := onShortIncCycle_dependsOn G p y hs
    simp only [A, B, stage1Prune, Finset.mem_filter]
    exact and_congr (by simp [sampleFinset, hs y.1 (edgeNearEdge_self _ _) y.2]) (not_congr hcy)
  have res (r : Res G (p.Q D)) (hx : meets G (J := ∅) x (.inl r)) :
      resDegree G A r = resDegree G B r := by
    unfold resDegree
    congr 1
    exact resFilter_congr G p ((resource_meets G).mp hx) hab _ (fun _ hy => (resource_meets G).mp hy)
  have cyc (j : ℕ) : cycDegree G p.J A j x = cycDegree G p.J B j x := by
    unfold cycDegree
    congr 1
    ext z
    by_cases hz : x ∈ z.val
    · have hz' : z.val ⊆ A ↔ z.val ⊆ B := active_congr G p (f := .inr z) hz hab
      simp [hz, hz']
    · simp [hz]
  have marked : IsMarked G _ p.J (p.d D) p.ζ A x ↔ IsMarked G _ p.J (p.d D) p.ζ B x := by
    unfold IsMarked
    refine or_congr (exists_congr fun r => ?_) (exists_congr fun j => ?_)
    · by_cases hm : meets G (J := ∅) x (.inl r)
      · simp [hm, res r hm]
      · simp [hm]
    · rw [cyc j]
  simp only [prunedSet, stage2Prune, Finset.mem_filter]
  exact and_congr (hab x (edgeNearEdge_self _ _)) (not_congr marked)


theorem listsAtJob_prunedSet_dependsOn (p : Params) (D : ℕ) (e : G.edgeSet)
    (s₁ s₂ : GlobalSample G (p.Q D))
    (h : ∀ e', EdgeNearEdge G e p.rLoc e' → ∀ c, s₁ e' c = s₂ e' c) :
    listsAtJob G (prunedSet G p D s₁) e = listsAtJob G (prunedSet G p D s₂) e := by
  classical
  ext x
  by_cases hx : x.1 = e
  · have hr : p.T * p.g ≤ p.rLoc := by
      unfold Params.rLoc
      exact Nat.mul_le_mul_right _ (by omega)
    have hm := prunedSet_mem_dependsOn G p D x (fun e' he => h e' (hx ▸ near_mono G hr he))
    simp [listsAtJob, hm]
  · simp [listsAtJob, hx]

theorem goodListsInBall_dependsOn_edges (p : Params) (D : ℕ) (u : V) (ℓ : ℕ)
    (s₁ s₂ : GlobalSample G (p.Q D))
    (h : ∀ e, EdgeInBall G u (ℓ + 1 + p.rLoc) e → ∀ c, s₁ e c = s₂ e c) :
    GoodListsInBall G p D u ℓ s₁ ↔ GoodListsInBall G p D u ℓ s₂ := by
  apply forall₂_congr
  intro e he
  rw [listsAtJob_prunedSet_dependsOn G p D e s₁ s₂ (fun e' he' => h e' (edgeInBall_trans_near he he'))]

/-! ## Locality of the forward probabilities -/

omit [Fintype V] [DecidableRel G.Adj] in
private theorem pass_congr (p : Params) {Q : ℕ} {A B : Finset (Assign G Q)}
    {x : Assign G Q} {i : ℕ} {μ : ℝ} {w w' : Assign G Q → Factor G Q p.J → ℕ → ℝ}
    (hs : SetAgrees G x.1 p.g A B)
    (hw : ∀ y, EdgeNearEdge G x.1 p.g y.1 → ∀ f s, s < i → w y f s = w' y f s)
    {f : Factor G Q p.J} (hx : meets G x f) :
    passProbOf G A μ w f x i = passProbOf G B μ w' f x i := by
  classical
  have hz (y) (hy : meets G y f) : zProbOf G μ w y f i = zProbOf G μ w' y f i := by
    unfold zProbOf
    congr 1
    exact Finset.sum_congr rfl fun s h => hw y (meets_edgeNearEdge G p hx hy) f s (Finset.mem_range.mp h)
  cases f with
  | inl r =>
    dsimp only [passProbOf]
    rw [resFilter_congr G p hx hs _ (fun _ hy => hy.2)]
    exact Finset.prod_congr rfl fun y hy => congrArg (1 - ·) (hz y (Finset.mem_filter.mp hy).2.2)
  | inr cyc =>
    dsimp only [passProbOf]
    congr 1
    exact Finset.prod_congr rfl fun y hy => hz y (Finset.mem_of_mem_erase hy)

private theorem factors_congr (p : Params) {Q : ℕ} {A B : Finset (Assign G Q)}
    {x : Assign G Q} (hs : SetAgrees G x.1 p.g A B) :
    activeFactorsAt (J := p.J) G A x = activeFactorsAt G B x := by
  classical
  ext f
  by_cases hm : meets G x f
  · simp [activeFactorsAt, hm, active_congr G p hm hs]
  · simp [activeFactorsAt, hm]

private theorem coeff_congr (p : Params) {Q : ℕ} {A B : Finset (Assign G Q)}
    {x : Assign G Q} {i : ℕ} {μ : ℝ} {w w' : Assign G Q → Factor G Q p.J → ℕ → ℝ}
    (hs : SetAgrees G x.1 p.g A B)
    (hw : ∀ y, EdgeNearEdge G x.1 p.g y.1 → ∀ f s, s < i → w y f s = w' y f s) :
    aProbOf G p.τ p.K A μ w i x = aProbOf G p.τ p.K B μ w' i x := by
  classical
  have hb : bProbOf G A μ w i x = bProbOf G B μ w' i x := by
    unfold bProbOf
    rw [factors_congr G p hs]
    exact Finset.prod_congr rfl fun f hf => pass_congr G p hs hw (Finset.mem_filter.mp hf).2.2
  simp only [aProbOf, hb]

private theorem round_le (p : Params) {s i : ℕ} (hs : s < i) :
    p.g + 1 + (s + 1) * (p.g + 1) ≤ (i + 1) * (p.g + 1) := by
  have h1 : (s + 1) * (p.g + 1) ≤ i * (p.g + 1) := Nat.mul_le_mul_right (p.g + 1) hs
  rw [Nat.succ_mul i]
  omega

theorem wProb_dependsOn (p : Params) (D : ℕ) {A B : Finset (Assign G (p.Q D))}
    (i : ℕ) (x : Assign G (p.Q D)) (f : Factor G (p.Q D) p.J)
    (h : ∀ y : Assign G (p.Q D), EdgeNearEdge G x.1 ((i + 1) * (p.g + 1)) y.1 →
      (y ∈ A ↔ y ∈ B)) : wProb G p D A x f i = wProb G p D B x f i := by
  classical
  induction i using Nat.strong_induction_on generalizing x f with
  | h i ih =>
    have hs : SetAgrees G x.1 p.g A B := fun y hy => h y (near_mono G (by rw [Nat.succ_mul]; omega) hy)
    have hw (y : Assign G (p.Q D)) (hy : EdgeNearEdge G x.1 p.g y.1)
        (f' : Factor G (p.Q D) p.J) (s : ℕ) (hlt : s < i) :
        (if s < i then wProb G p D A y f' s else 0) =
          (if s < i then wProb G p D B y f' s else 0) := by
      simp only [hlt, ↓reduceIte]
      exact ih s hlt y f' (fun z hz => h z (near_mono G (round_le p hlt) (edgeNearEdge_trans hy hz)))
    rw [wProb.eq_1, wProb.eq_1 (S := B)]
    simp only [hs x (edgeNearEdge_self _ _), coeff_congr G p hs hw, factors_congr G p hs]
    congr 2
    apply Finset.prod_congr rfl
    intro f' hf'
    exact pass_congr G p hs hw (Finset.mem_filter.mp (Finset.mem_of_mem_erase hf')).2.2

theorem aProb_dependsOn (p : Params) (D : ℕ) {A B : Finset (Assign G (p.Q D))}
    (i : ℕ) (x : Assign G (p.Q D))
    (h : ∀ y : Assign G (p.Q D), EdgeNearEdge G x.1 ((i + 1) * (p.g + 1)) y.1 →
      (y ∈ A ↔ y ∈ B)) : aProb G p D A i x = aProb G p D B i x := by
  apply coeff_congr G p (fun y hy => h y (near_mono G (by rw [Nat.succ_mul]; omega) hy))
  intro y hy f s hs
  exact wProb_dependsOn G p D s y f (fun z hz => h z (near_mono G (round_le p hs) (edgeNearEdge_trans hy hz)))

theorem aLocal_eq_aProb (p : Params) (D : ℕ) (s : GlobalSample G (p.Q D)) (e : G.edgeSet)
    (c : Fin (p.Q D)) (i : Fin p.R) :
    aLocal G p D e c (restrictSample G e s) i = aProb G p D (prunedSet G p D s) i.val (e,c) := by
  apply aProb_dependsOn
  intro y hy
  apply prunedSet_mem_dependsOn
  intro e' he' c'
  have hr : (i.val + 1) * (p.g + 1) + 1 + p.T * p.g ≤ p.rLoc := by
    unfold Params.rLoc
    have hi := Nat.mul_le_mul_right (p.g + 1) i.isLt
    nlinarith [p.hg_ge, Nat.mul_le_mul_left p.R p.hg_ge]
  have hh := near_mono G hr (edgeNearEdge_trans hy he')
  simp [extendSample, hh, restrictSample]

theorem aLocal_eq_aProb_fin {n : ℕ} (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
    (p : Params) (D : ℕ) (s : GlobalSample H (p.Q D)) (e : H.edgeSet)
    (c : Fin (p.Q D)) (i : Fin p.R) :
    aLocal H p D e c (restrictSample H e s) i = aProb H p D (prunedSet H p D s) i.val (e,c) :=
  aLocal_eq_aProb H p D s e c i


/-! ## Deterministic selection and resource exclusion -/

section Selection

variable {Q R : ℕ} {J : Finset ℕ} {S : Finset (Assign G Q)}
  {raw : Assign G Q → Option (Fin R)} {keep : Assign G Q → Fin R → Bool}

omit [Fintype V] [DecidableRel G.Adj] in
private theorem passes_congr {A B : Finset (Assign G Q)} {r r' : Assign G Q → Option (Fin R)}
    {w w' : Assign G Q → Factor G Q J → ℕ → Bool} {f : Factor G Q J}
    {x : Assign G Q} {i : Fin R}
    (hs : ∀ y, meets G y f → (y ∈ A ↔ y ∈ B))
    (hr : ∀ y, meets G y f → r y = r' y)
    (hw : ∀ y, meets G y f → ∀ s : Fin R, s.val < i.val → w y f s.val = w' y f s.val) :
    factorPassesOf G A r w f x i ↔ factorPassesOf G B r' w' f x i := by
  have sig (y : Assign G Q) (hy : meets G y f) :
      signalsOf G A r w y f i ↔ signalsOf G B r' w' y f i := by
    unfold signalsOf
    simp only [hs y hy, hr y hy]
    have hprev : (∃ s : Fin R, s.val < i.val ∧ w y f s.val = true) ↔
        ∃ s : Fin R, s.val < i.val ∧ w' y f s.val = true :=
      exists_congr fun s => and_congr_right fun hlt => by rw [hw y hy s hlt]
    rw [hprev]
  cases f with
  | inl f =>
    constructor <;> intro h y hy hne hm
    · exact fun hsig => h y ((hs y hm).2 hy) hne hm ((sig y hm).2 hsig)
    · exact fun hsig => h y ((hs y hm).1 hy) hne hm ((sig y hm).1 hsig)
  | inr f =>
    exact exists_congr fun y => and_congr_right fun hy =>
      and_congr_right fun _ => not_congr (sig y hy)

omit [Fintype V] [DecidableRel G.Adj] in
/-- The recursive guard is redundant at every earlier round queried by a factor. -/
theorem willing_eq_unfold (x : Assign G Q) (f : Factor G Q J) (i : ℕ) :
    willing G S raw keep x f i = true ↔
      ∃ hi : i < R, x ∈ S ∧ meets G x f ∧ raw x = some ⟨i,hi⟩ ∧ keep x ⟨i,hi⟩ = true ∧
        ∀ h, factorActive G S h → meets G x h → h ≠ f →
          factorPassesOf G S raw (willing G S raw keep) h x ⟨i,hi⟩ := by
  classical
  rw [willing.eq_1]
  by_cases hi : i < R
  · simp only [hi, ↓reduceDIte, decide_eq_true_eq, exists_prop_of_true]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    exact forall_congr' fun h => forall_congr' fun _ => forall_congr' fun _ =>
      forall_congr' fun _ => passes_congr G (fun _ _ => Iff.rfl) (fun _ _ => rfl)
        (fun _ _ s hs => by simp [hs])
  · simp [hi]

omit [Fintype V] [DecidableRel G.Adj] in
theorem willing_implies_raw {x : Assign G Q} {f : Factor G Q J} {i : ℕ}
    (hw : willing G S raw keep x f i = true) :
    ∃ hi : i < R, x ∈ S ∧ meets G x f ∧ raw x = some ⟨i,hi⟩ ∧ keep x ⟨i,hi⟩ = true ∧
      ∀ h, factorActive G S h → meets G x h → h ≠ f →
        factorPassesOf G S raw (willing G S raw keep) h x ⟨i,hi⟩ :=
  (willing_eq_unfold G x f i).mp hw

omit [Fintype V] [DecidableRel G.Adj] in
theorem selectedAt_implies_willing {x : Assign G Q} {i : Fin R} {f : Factor G Q J}
    (h : selectedAt G J S raw keep x i) (hm : meets G x f) : willing G S raw keep x f i.val = true :=
  (willing_eq_unfold G x f i.val).2 ⟨i.isLt, h.1, hm, h.2.1, h.2.2.1, fun f' ha hm' _ => h.2.2.2 f' ha hm'⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem selected_signals {x : Assign G Q} {i j : Fin R} {f : Factor G Q J}
    (h : selectedAt G J S raw keep x i) (hm : meets G x f) (hij : i ≤ j) :
    signalsOf G S raw (willing G S raw keep) x f j := by
  refine ⟨h.1, hm, ?_⟩
  rcases lt_or_eq_of_le hij with hlt | rfl
  · exact Or.inl ⟨i, hlt, selectedAt_implies_willing G h hm⟩
  · exact Or.inr h.2.1

omit [Fintype V] [DecidableRel G.Adj] in
theorem selectedBy_unique_at_resource {x y : Assign G Q} {k : ℕ}
    (hx : selectedBy G J S raw keep k x) (hy : selectedBy G J S raw keep k y) (hne : x ≠ y)
    (r : Res G Q) (hmx : meets G (J := ∅) x (.inl r)) (hmy : meets G (J := ∅) y (.inl r)) : False := by
  obtain ⟨i, _, hi⟩ := hx
  obtain ⟨j, _, hj⟩ := hy
  have mx := (resource_meets G (J := J)).mp hmx
  have my := (resource_meets G (J := J)).mp hmy
  rcases le_total i j with hij | hji
  · exact hj.2.2.2 (.inl r) trivial my x hi.1 hne mx (selected_signals G hi mx hij)
  · exact hi.2.2.2 (.inl r) trivial mx y hj.1 hne.symm my (selected_signals G hj my hji)

omit [Fintype V] [DecidableRel G.Adj] in
theorem partialColoringAt_eq_some_iff (J : Finset ℕ) (S : Finset (Assign G Q))
    (raw : Assign G Q → Option (Fin R)) (keep : Assign G Q → Fin R → Bool)
    (k : ℕ) (e : G.edgeSet) (c : Fin Q) :
    partialColoringAt G J S raw keep k e = some c ↔ selectedBy G J S raw keep k (e,c) := by
  classical
  unfold partialColoringAt
  split
  next h =>
    have hc := Classical.choose_spec h
    constructor
    · intro he
      exact Option.some.inj he ▸ hc
    · intro hd
      congr 1
      by_contra hn
      exact selectedBy_unique_at_resource G hc hd (fun eq => hn (congrArg Prod.snd eq)) (.inl e) rfl rfl
  next h => simp only [reduceCtorEq, false_iff]; exact fun hc => h ⟨c,hc⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem partialColoringAt_proper (J : Finset ℕ) (S : Finset (Assign G Q))
    (raw : Assign G Q → Option (Fin R)) (keep : Assign G Q → Fin R → Bool) (k : ℕ) :
    IsProperPartialColoring G (partialColoringAt G J S raw keep k) := by
  rintro e e' hne c c' hc hc' ⟨v, hv, hv'⟩ rfl
  exact selectedBy_unique_at_resource G ((partialColoringAt_eq_some_iff G J S raw keep k e c).1 hc)
    ((partialColoringAt_eq_some_iff G J S raw keep k e' c).1 hc')
    (fun eq => hne (congrArg Prod.fst eq)) (.inr (v,c)) ⟨rfl,hv⟩ ⟨rfl,hv'⟩

theorem selectedBy_implies_mark (p : Params) (D : ℕ) (ω : TapeSpace G (p.Q D) p.R p.rLoc)
    {k : ℕ} {x : Assign G (p.Q D)}
    (h : selectedBy G p.J (tapePruned G p D ω) (tapeRaw G ω) (tapeKeep G ω) k x) :
    tapeMark G ω x := by
  obtain ⟨i, _, hi⟩ := h
  have hm := prunedSet_subset_sample G p D (tapeSample G ω) hi.1
  refine ⟨(Finset.mem_filter.mp hm).2, ?_⟩
  change (tapeRaw G ω x).isSome = true
  rw [hi.2.1]
  rfl

/-- `partialColoringAt` produces no bichromatic simple cycle of length `< p.g`. -/
theorem partialColoringAt_no_short_cycle (p : Params) {Q R : ℕ} (S : Finset (Assign G Q))
    (raw : Assign G Q → Option (Fin R)) (keep : Assign G Q → Fin R → Bool) (k : ℕ) :
    NoShortBichromaticCycle G p.g (partialColoringAt G p.J S raw keep k) := by
  classical
  intro w q hq hlen c₁ c₂
  by_contra hnone
  push Not at hnone
  let Φ := partialColoringAt G p.J S raw keep k
  have hcov : ∀ e : G.edgeSet, (e : Sym2 V) ∈ q.edges → Φ e = some c₁ ∨ Φ e = some c₂ := by
    intro e he
    have h1 := hnone e he
    by_cases h1c : Φ e = some c₁
    · exact Or.inl h1c
    · exact Or.inr (h1 h1c)
  have hq3 : 3 ≤ q.length := hq.three_le_length
  have hlen_edges : q.edges.length = q.length := SimpleGraph.Walk.length_edges q
  let edgeAt : ∀ i : ℕ, i < q.length → G.edgeSet := fun i hi =>
    ⟨q.edges[i]'(hlen_edges ▸ hi), q.edges_subset_edgeSet (List.getElem_mem _)⟩
  have hget_mem_left : ∀ (i : ℕ) (hi : i < q.length), q.getVert i ∈ (edgeAt i hi : Sym2 V) := by
    intro i hi
    change q.getVert i ∈ q.edges[i]'(hlen_edges ▸ hi)
    rw [SimpleGraph.Walk.getElem_edges (hlen_edges ▸ hi)]
    simp
  have hget_mem_right : ∀ (i : ℕ) (hi : i < q.length), q.getVert (i + 1) ∈ (edgeAt i hi : Sym2 V) := by
    intro i hi
    change q.getVert (i + 1) ∈ q.edges[i]'(hlen_edges ▸ hi)
    rw [SimpleGraph.Walk.getElem_edges (hlen_edges ▸ hi)]
    simp
  have hne_adj : ∀ (i : ℕ) (hi : i + 1 < q.length),
      edgeAt i (Nat.lt_of_succ_lt hi) ≠ edgeAt (i + 1) hi := by
    intro i hi heq
    have hval : q.edges[i]'(hlen_edges ▸ Nat.lt_of_succ_lt hi) =
        q.edges[i + 1]'(hlen_edges ▸ hi) := congrArg Subtype.val heq
    have hnd := hq.edges_nodup
    rw [List.nodup_iff_injective_getElem] at hnd
    have := @hnd ⟨i, hlen_edges ▸ Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hlen_edges ▸ hi⟩ hval
    simp at this
  have hprop := partialColoringAt_proper G p.J S raw keep k
  have hadj_ne : ∀ (i : ℕ) (hi : i + 1 < q.length),
      Φ (edgeAt i (Nat.lt_of_succ_lt hi)) ≠ Φ (edgeAt (i + 1) hi) := by
    intro i hi heq
    have hmem1 := hcov (edgeAt i (Nat.lt_of_succ_lt hi)) (List.getElem_mem _)
    rcases hmem1 with hc | hc
    · exact hprop _ _ (hne_adj i hi) c₁ c₁ hc (heq.symm.trans hc)
        ⟨q.getVert (i + 1), hget_mem_right i (Nat.lt_of_succ_lt hi), hget_mem_left (i + 1) hi⟩ rfl
    · exact hprop _ _ (hne_adj i hi) c₂ c₂ hc (heq.symm.trans hc)
        ⟨q.getVert (i + 1), hget_mem_right i (Nat.lt_of_succ_lt hi), hget_mem_left (i + 1) hi⟩ rfl
  have hc_ne : c₁ ≠ c₂ := by
    intro heq
    have h01 := hadj_ne 0 (by omega)
    rcases hcov (edgeAt 0 (by omega)) (List.getElem_mem _) with h0 | h0 <;>
      rcases hcov (edgeAt 1 (by omega)) (List.getElem_mem _) with h1 | h1 <;>
      subst heq <;> exact h01 (h0.trans h1.symm)
  let a₀ : Fin Q := if Φ (edgeAt 0 (by omega)) = some c₁ then c₁ else c₂
  let a₁ : Fin Q := if Φ (edgeAt 0 (by omega)) = some c₁ then c₂ else c₁
  have ha_ne : a₀ ≠ a₁ := by
    dsimp [a₀, a₁]
    split_ifs <;> [exact hc_ne; exact hc_ne.symm]
  have h0_eq : Φ (edgeAt 0 (by omega)) = some a₀ := by
    dsimp [a₀]
    rcases hcov (edgeAt 0 (by omega)) (List.getElem_mem _) with h0 | h0
    · simp [h0]
    · have hne : Φ (edgeAt 0 (by omega)) ≠ some c₁ := by rw [h0]; simpa using hc_ne.symm
      simp [h0]
  have hcol_at : ∀ i : ℕ, ∀ hi : i < q.length,
      Φ (edgeAt i hi) = some (if i % 2 = 0 then a₀ else a₁) := by
    intro i
    induction i with
    | zero =>
      intro hi
      simpa using h0_eq
    | succ i ih =>
      intro hi
      have hi0 : i < q.length := Nat.lt_of_succ_lt hi
      have hprev := ih hi0
      have hne := hadj_ne i hi
      have hcov_succ := hcov (edgeAt (i + 1) hi) (List.getElem_mem _)
      have ha_cov : Φ (edgeAt (i + 1) hi) = some a₀ ∨ Φ (edgeAt (i + 1) hi) = some a₁ := by
        dsimp [a₀, a₁]
        split_ifs
        · exact hcov_succ
        · exact hcov_succ.symm
      by_cases hev : i % 2 = 0
      · have hodd : (i + 1) % 2 ≠ 0 := by omega
        simp only [hev, ↓reduceIte] at hprev
        simp only [hodd, ↓reduceIte]
        rcases ha_cov with h | h
        · exfalso; exact hne (hprev.trans h.symm)
        · exact h
      · have hev' : (i + 1) % 2 = 0 := by omega
        simp only [hev, ↓reduceIte] at hprev
        simp only [hev', ↓reduceIte]
        rcases ha_cov with h | h
        · exact h
        · exfalso; exact hne (hprev.trans h.symm)
  have hlast_ne : Φ (edgeAt 0 (by omega)) ≠ Φ (edgeAt (q.length - 1) (by omega)) := by
    intro heq
    have hne_0_last : edgeAt 0 (by omega) ≠ edgeAt (q.length - 1) (by omega) := by
      intro heq'
      have hval : q.edges[0]'(hlen_edges ▸ by omega) =
          q.edges[q.length - 1]'(hlen_edges ▸ by omega) := congrArg Subtype.val heq'
      have hnd := hq.edges_nodup
      rw [List.nodup_iff_injective_getElem] at hnd
      have := @hnd ⟨0, hlen_edges ▸ by omega⟩ ⟨q.length - 1, hlen_edges ▸ by omega⟩ hval
      simp only [Fin.mk.injEq] at this
      omega
    have hw_left : w ∈ (edgeAt 0 (by omega) : Sym2 V) := by
      simpa using hget_mem_left 0 (by omega)
    have hw_right : w ∈ (edgeAt (q.length - 1) (by omega) : Sym2 V) := by
      have h1 : q.getVert ((q.length - 1) + 1) ∈ (edgeAt (q.length - 1) (by omega) : Sym2 V) :=
        hget_mem_right (q.length - 1) (by omega)
      have hlen_sub : (q.length - 1) + 1 = q.length := by omega
      rw [hlen_sub, q.getVert_length] at h1
      exact h1
    rcases hcov (edgeAt 0 (by omega)) (List.getElem_mem _) with hc | hc
    · exact hprop _ _ hne_0_last c₁ c₁ hc (heq.symm.trans hc) ⟨w, hw_left, hw_right⟩ rfl
    · exact hprop _ _ hne_0_last c₂ c₂ hc (heq.symm.trans hc) ⟨w, hw_left, hw_right⟩ rfl
  have hq_even : Even q.length := by
    rw [Nat.even_iff]
    by_contra hmod
    have h0' := hcol_at 0 (by omega)
    have hlast' := hcol_at (q.length - 1) (by omega)
    have hlast_mod : (q.length - 1) % 2 = 0 := by omega
    simp only [Nat.zero_mod, ↓reduceIte] at h0'
    simp only [hlast_mod, ↓reduceIte] at hlast'
    exact hlast_ne (h0'.trans hlast'.symm)
  have hmem_J : q.length ∈ p.J := by
    simp only [Params.J, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨?_, ?_⟩, hq_even⟩
    · rcases hq_even with ⟨m, hm⟩
      omega
    · rcases hq_even with ⟨m, hm⟩
      rcases p.hg_even with ⟨g2, hg2⟩
      have := p.hg_ge
      omega
  let cyc : AltCycleFactor G Q p.J :=
    ⟨altCycleAssigns G q a₀ a₁, ⟨w, q, a₀, a₁, hq, hmem_J, ha_ne, rfl⟩⟩
  have hcyc_sel : ∀ x ∈ cyc.1, selectedBy G p.J S raw keep k x := by
    intro x hx
    rw [show cyc.1 = altCycleAssigns G q a₀ a₁ from rfl] at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    have hi : i.1 < q.length := hlen_edges ▸ i.2
    have hφ := hcol_at i.1 hi
    exact (partialColoringAt_eq_some_iff G p.J S raw keep k _ _).mp hφ
  have hcyc_active : factorActive G S (.inr cyc) := by
    intro x hx
    obtain ⟨s, _, hs⟩ := hcyc_sel x hx
    exact hs.1
  have hcyc_ne : cyc.1.Nonempty := by
    refine ⟨_, Finset.mem_image.2 ⟨⟨0, hlen_edges ▸ by omega⟩, Finset.mem_univ _, rfl⟩⟩
  let roundOf : Assign G Q → ℕ := fun x =>
    if h : ∃ s : Fin R, selectedAt G p.J S raw keep x s then (Classical.choose h).1 else 0
  have hround_eq : ∀ {x : Assign G Q} {s : Fin R},
      selectedAt G p.J S raw keep x s → roundOf x = s.1 := by
    intro x s hs
    dsimp [roundOf]
    have hex : ∃ s' : Fin R, selectedAt G p.J S raw keep x s' := ⟨s, hs⟩
    simp only [hex, ↓reduceDIte]
    have hs' := Classical.choose_spec hex
    have hraw : some (Classical.choose hex) = some s := hs'.2.1.symm.trans hs.2.1
    exact congrArg Fin.val (Option.some.inj hraw)
  obtain ⟨x₀, hx₀_mem, hx₀_max⟩ := Finset.exists_max_image cyc.1 roundOf hcyc_ne
  obtain ⟨s₀, _, hs₀⟩ := hcyc_sel x₀ hx₀_mem
  have hpass := hs₀.2.2.2 (.inr cyc) hcyc_active hx₀_mem
  rcases hpass with ⟨y, hy_mem, _, hnsig⟩
  obtain ⟨sy, _, hsy⟩ := hcyc_sel y hy_mem
  have hle : sy ≤ s₀ := by
    change sy.1 ≤ s₀.1
    rw [← hround_eq hsy, ← hround_eq hs₀]
    exact hx₀_max y hy_mem
  exact hnsig (selected_signals G hsy hy_mem hle)

end Selection

section TapeMarginalAndFubini

private noncomputable local instance {Q rLoc : ℕ} (e : G.edgeSet) :
    DecidableEq (LocalSample G Q rLoc e) := Classical.decEq _

private noncomputable local instance {Q rLoc : ℕ} (e : G.edgeSet) (s : GlobalSample G Q) :
    DecidableEq {sl : LocalSample G Q rLoc e // sl ≠ restrictSample G e s} := Classical.decEq _

private def rawKeepEdgeDist (p : Params) {D : ℕ} (hKd : p.K ≤ p.d D) (e : G.edgeSet) :
    FinDist ((Fin (p.Q D) → Option (Fin p.R)) ×
      (Fin (p.Q D) → LocalSample G (p.Q D) p.rLoc e → Fin p.R → Bool)) :=
  (prodDist (fun _ : Fin (p.Q D) => rawTimeDist p hKd)).prod
    (prodDist fun c => prodDist (keepDist G p D e c))

private def tapeSplitEquiv (Q R rLoc : ℕ) :
    TapeSpace G Q R rLoc ≃
      GlobalSample G Q ×
        (∀ e : G.edgeSet, (Fin Q → Option (Fin R)) ×
          (Fin Q → LocalSample G Q rLoc e → Fin R → Bool)) where
  toFun ω := (tapeSample G ω, fun e => ((ω e).raw, (ω e).keep))
  invFun p e := ⟨p.1 e, (p.2 e).1, (p.2 e).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def condAllDist (p : Params) {D : ℕ} (hKd : p.K ≤ p.d D) :
    FinDist (∀ e : G.edgeSet, (Fin (p.Q D) → Option (Fin p.R)) ×
      (Fin (p.Q D) → LocalSample G (p.Q D) p.rLoc e → Fin p.R → Bool)) :=
  prodDist (rawKeepEdgeDist G p hKd)

private lemma tapeDist_eq_mapEquiv (p : Params) {D : ℕ} (hD : 1 ≤ D) (hKd : p.K ≤ p.d D) :
    tapeDist G p hD hKd =
      FinDist.mapEquiv (tapeSplitEquiv G (p.Q D) p.R p.rLoc).symm
        ((sampleDist G p hD).prod (condAllDist G p hKd)) := by
  classical
  apply finDist_ext
  intro ω
  rw [FinDist.mapEquiv_prob, Equiv.symm_symm, FinDist.prod_prob, tapeDist,
    prodDist_prob, condAllDist, sampleDist_eq_prodDist]
  change (∏ e : G.edgeSet, (edgeTapeDist G p hD hKd e).prob (ω e)) =
    (∏ e : G.edgeSet, (constBernoulliProd (p.pEdge D) (p.pEdge_nonneg D) (p.pEdge_le_one hD)).prob
      (tapeSample G ω e)) *
      ∏ e : G.edgeSet, (rawKeepEdgeDist G p hKd e).prob ((ω e).raw, (ω e).keep)
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [edgeTapeDist, rawKeepEdgeDist, FinDist.mapEquiv_prob, Equiv.symm_symm,
    FinDist.prod_prob, edgeTapeEquiv]
  rfl

/-- Pushing forward `tapeDist` along `tapeSample` yields `sampleDist`. -/
theorem tapeDist_sample_marginal (p : Params) {D : ℕ} (hD : 1 ≤ D) (hKd : p.K ≤ p.d D) :
    (tapeDist G p hD hKd).map (tapeSample G) = sampleDist G p hD := by
  classical
  apply finDist_ext
  intro s
  have hmap : ((tapeDist G p hD hKd).map (tapeSample G)).prob s =
      (tapeDist G p hD hKd).probOf {ω | tapeSample G ω = s} := by
    simp only [FinDist.map, FinDist.probOf, Finset.sum_filter, Set.mem_ofPred_eq]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : tapeSample G ω = s <;> simp [h]
  rw [hmap, tapeDist_eq_mapEquiv G p hD hKd, FinDist.mapEquiv_probOf]
  have hpre : (tapeSplitEquiv G (p.Q D) p.R p.rLoc).symm ⁻¹' {ω | tapeSample G ω = s} =
      {q | q.1 ∈ ({s} : Set (GlobalSample G (p.Q D)))} := by
    ext q
    rfl
  rw [hpre, FinDist.prod_probOf_fst]
  simp [FinDist.probOf]

private def rkSplitEquiv {Q R rLoc : ℕ} (s : GlobalSample G Q) :
    (∀ e : G.edgeSet, (Fin Q → Option (Fin R)) ×
      (Fin Q → LocalSample G Q rLoc e → Fin R → Bool)) ≃
      (Assign G Q → Option (Fin R) × (Fin R → Bool)) ×
        (∀ e : G.edgeSet, Fin Q → {sl : LocalSample G Q rLoc e // sl ≠ restrictSample G e s} →
          Fin R → Bool) where
  toFun rk :=
    (fun x => ((rk x.1).1 x.2, (rk x.1).2 x.2 (restrictSample G x.1 s)),
     fun e c sl i => (rk e).2 c sl.1 i)
  invFun p e :=
    (fun c => (p.1 (e, c)).1,
     fun c sl i =>
       if h : sl = restrictSample G e s then (p.1 (e, c)).2 i else p.2 e c ⟨sl, h⟩ i)
  left_inv rk := by
    ext e c sl i
    · rfl
    · dsimp only
      split_ifs with h
      · subst h; rfl
      · rfl
  right_inv p := by
    ext x i
    · rfl
    · simp
    · dsimp only
      rename_i sl i'
      split_ifs with h
      · exact absurd h sl.2
      · rfl

private def unusedKeepDist (p : Params) (D : ℕ) (s : GlobalSample G (p.Q D)) :
    FinDist (∀ e : G.edgeSet, Fin (p.Q D) →
      {sl : LocalSample G (p.Q D) p.rLoc e // sl ≠ restrictSample G e s} → Fin p.R → Bool) :=
  prodDist fun e => prodDist fun c => prodDist fun sl =>
    keepDist G p D e c sl.1

private lemma condAllDist_eq_mapEquiv (p : Params) {D : ℕ} (hKd : p.K ≤ p.d D)
    (s : GlobalSample G (p.Q D)) :
    condAllDist G p hKd =
      FinDist.mapEquiv (rkSplitEquiv (R := p.R) (rLoc := p.rLoc) G s).symm
        ((nibbleCondDist G p hKd (prunedSet G p D s)).prod (unusedKeepDist G p D s)) := by
  classical
  apply finDist_ext
  intro rk
  rw [FinDist.mapEquiv_prob, Equiv.symm_symm, FinDist.prod_prob, condAllDist, prodDist_prob]
  have hc (e : G.edgeSet) (c : Fin (p.Q D)) :
      (prodDist fun i : Fin p.R =>
        FinDist.bernoulli (aProb G p D (prunedSet G p D s) i.1 (e, c))
          (aProb_nonneg G p D (prunedSet G p D s) i.1 (e, c))
          (aProb_le_one G p D (prunedSet G p D s) i.1 (e, c))).prob
        ((rk e).2 c (restrictSample G e s)) =
      (keepDist G p D e c (restrictSample G e s)).prob ((rk e).2 c (restrictSample G e s)) := by
    rw [keepDist, prodDist_prob, prodDist_prob]
    refine Finset.prod_congr rfl fun i _ => ?_
    have ha := aLocal_eq_aProb G p D s e c i
    cases ((rk e).2 c (restrictSample G e s) i) <;> simp [FinDist.bernoulli, ha]
  have h_nibble :
      (nibbleCondDist G p hKd (prunedSet G p D s)).prob
          ((rkSplitEquiv (R := p.R) (rLoc := p.rLoc) G s rk).1) =
        ∏ e : G.edgeSet,
          (∏ c : Fin (p.Q D), (rawTimeDist p hKd).prob ((rk e).1 c)) *
            (∏ c : Fin (p.Q D), (keepDist G p D e c (restrictSample G e s)).prob
              ((rk e).2 c (restrictSample G e s))) := by
    rw [nibbleCondDist, prodDist_prob, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [FinDist.prod_prob, rkSplitEquiv, Equiv.coe_fn_mk, hc e, Finset.prod_mul_distrib]
  have h_unused :
      (unusedKeepDist G p D s).prob
          ((rkSplitEquiv (R := p.R) (rLoc := p.rLoc) G s rk).2) =
        ∏ e : G.edgeSet, ∏ c : Fin (p.Q D),
          ∏ sl : {sl : LocalSample G (p.Q D) p.rLoc e // sl ≠ restrictSample G e s},
            (keepDist G p D e c sl.1).prob ((rk e).2 c sl.1) := by
    simp only [unusedKeepDist, prodDist_prob, rkSplitEquiv, Equiv.coe_fn_mk]
  rw [h_nibble, h_unused, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  dsimp only [rawKeepEdgeDist, FinDist.prod_prob]
  rw [prodDist_prob]
  have hkeep :
      (prodDist fun c => prodDist (keepDist G p D e c)).prob (rk e).2 =
        (∏ c : Fin (p.Q D),
            (keepDist G p D e c (restrictSample G e s)).prob ((rk e).2 c (restrictSample G e s))) *
          (∏ c : Fin (p.Q D),
            ∏ sl : {sl : LocalSample G (p.Q D) p.rLoc e // sl ≠ restrictSample G e s},
              (keepDist G p D e c sl.1).prob ((rk e).2 c sl.1)) := by
    rw [prodDist_prob, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [prodDist_prob, ← Finset.mul_prod_erase (Finset.univ : Finset (LocalSample G (p.Q D) p.rLoc e)) _
      (Finset.mem_univ (restrictSample G e s))]
    congr 1
    rw [← Finset.prod_coe_sort]
    let eqv : {sl : LocalSample G (p.Q D) p.rLoc e //
        sl ∈ Finset.univ.erase (restrictSample G e s)} ≃
        {sl : LocalSample G (p.Q D) p.rLoc e // sl ≠ restrictSample G e s} :=
      Equiv.subtypeEquivRight fun sl => by simp
    exact Fintype.prod_equiv eqv _ _ fun sl => rfl
  rw [hkeep]
  ring

/-- Fubini disintegration of `tapeDist` along `tapeSample`, conditioning on `s : GlobalSample`
to obtain `nibbleCondDist G p hKd (prunedSet G p D s)`. -/
theorem tapeDist_fubini_sample (p : Params) {D : ℕ} (hD : 1 ≤ D) (hKd : p.K ≤ p.d D)
    (P : GlobalSample G (p.Q D) →
      (Assign G (p.Q D) → Option (Fin p.R) × (Fin p.R → Bool)) → Prop) :
    (tapeDist G p hD hKd).probOf
        {ω | P (tapeSample G ω) (fun x => (tapeRaw G ω x, tapeKeep G ω x))} =
      ∑ s : GlobalSample G (p.Q D),
        (sampleDist G p hD).prob s *
          (nibbleCondDist G p hKd (prunedSet G p D s)).probOf {rk | P s rk} := by
  rw [tapeDist_eq_mapEquiv G p hD hKd, FinDist.mapEquiv_probOf, FinDist.prod_probOf_fubini]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  have hset :
      {rk | (s, rk) ∈ (tapeSplitEquiv G (p.Q D) p.R p.rLoc).symm ⁻¹'
          {ω | P (tapeSample G ω) (fun x => (tapeRaw G ω x, tapeKeep G ω x))}} =
        {rk | P s (fun x => ((rk x.1).1 x.2, (rk x.1).2 x.2 (restrictSample G x.1 s)))} := by
    ext rk
    rfl
  rw [hset, condAllDist_eq_mapEquiv G p hKd s, FinDist.mapEquiv_probOf]
  have hpre :
      (rkSplitEquiv (R := p.R) (rLoc := p.rLoc) G s).symm ⁻¹'
          {rk | P s (fun x => ((rk x.1).1 x.2, (rk x.1).2 x.2 (restrictSample G x.1 s)))} =
        {q | q.1 ∈ {rk₁ | P s rk₁}} := by
    ext q
    simp [rkSplitEquiv]
  rw [hpre, FinDist.prod_probOf_fst]

end TapeMarginalAndFubini

section TapeDependsOn

omit [Fintype V] [DecidableRel G.Adj] in
private theorem willing_dependsOn {Q R : ℕ} {J : Finset ℕ}
    (p : Params) (hJ : J = p.J) :
    ∀ (i : ℕ) (S₁ S₂ : Finset (Assign G Q))
      (raw₁ raw₂ : Assign G Q → Option (Fin R))
      (keep₁ keep₂ : Assign G Q → Fin R → Bool)
      (x : Assign G Q) (f : Factor G Q J),
      (∀ y : Assign G Q, EdgeNearEdge G x.1 ((i + 1) * (p.g + 1)) y.1 →
        (y ∈ S₁ ↔ y ∈ S₂) ∧ raw₁ y = raw₂ y ∧ ∀ s : Fin R, keep₁ y s = keep₂ y s) →
      willing G S₁ raw₁ keep₁ x f i = willing G S₂ raw₂ keep₂ x f i := by
  subst hJ
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro S₁ S₂ raw₁ raw₂ keep₁ keep₂ x f h
    have hself := h x (edgeNearEdge_self _ _)
    have hs : SetAgrees G x.1 p.g S₁ S₂ := fun y hy =>
      (h y (near_mono G (by rw [Nat.succ_mul]; omega) hy)).1
    have hEq : willing G S₁ raw₁ keep₁ x f i = true ↔
        willing G S₂ raw₂ keep₂ x f i = true := by
      rw [willing_eq_unfold, willing_eq_unfold]
      refine exists_congr fun hi => ?_
      refine and_congr hself.1 ?_
      refine and_congr Iff.rfl ?_
      refine and_congr (by rw [hself.2.1]) ?_
      refine and_congr (by rw [hself.2.2 ⟨i, hi⟩]) ?_
      refine forall_congr' fun h' => ?_
      by_cases hm' : meets G x h'
      · refine imp_congr (active_congr G p hm' hs)
          (imp_congr Iff.rfl (imp_congr Iff.rfl ?_))
        refine passes_congr G ?_ ?_ ?_
        · intro y hy
          exact (h y (near_mono G (by rw [Nat.succ_mul]; omega) (meets_edgeNearEdge G p hm' hy))).1
        · intro y hy
          exact (h y (near_mono G (by rw [Nat.succ_mul]; omega) (meets_edgeNearEdge G p hm' hy))).2.1
        · intro y hy s hs_lt
          have hxy : EdgeNearEdge G x.1 p.g y.1 := meets_edgeNearEdge G p hm' hy
          exact ih s.1 hs_lt S₁ S₂ raw₁ raw₂ keep₁ keep₂ y h' fun z hz =>
            h z (near_mono G (round_le p hs_lt) (edgeNearEdge_trans hxy hz))
      · simp only [hm', false_implies, imp_true_iff]
    by_cases h1 : willing G S₁ raw₁ keep₁ x f i = true <;>
      by_cases h2 : willing G S₂ raw₂ keep₂ x f i = true
    · rw [h1, h2]
    · exact absurd (hEq.mp h1) h2
    · exact absurd (hEq.mpr h2) h1
    · rw [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem selectedAt_dependsOn {Q R : ℕ}
    (p : Params) (S₁ S₂ : Finset (Assign G Q))
    (raw₁ raw₂ : Assign G Q → Option (Fin R))
    (keep₁ keep₂ : Assign G Q → Fin R → Bool)
    (x : Assign G Q) (i : Fin R)
    (h : ∀ y : Assign G Q, EdgeNearEdge G x.1 ((i.1 + 1) * (p.g + 1)) y.1 →
      (y ∈ S₁ ↔ y ∈ S₂) ∧ raw₁ y = raw₂ y ∧ ∀ s : Fin R, keep₁ y s = keep₂ y s) :
    selectedAt G p.J S₁ raw₁ keep₁ x i ↔ selectedAt G p.J S₂ raw₂ keep₂ x i := by
  have hself := h x (edgeNearEdge_self _ _)
  have hs : SetAgrees G x.1 p.g S₁ S₂ := fun y hy =>
    (h y (near_mono G (by rw [Nat.succ_mul]; omega) hy)).1
  unfold selectedAt
  refine and_congr hself.1 ?_
  refine and_congr (by rw [hself.2.1]) ?_
  refine and_congr (by rw [hself.2.2 i]) ?_
  refine forall_congr' fun f => ?_
  by_cases hm : meets G x f
  · refine imp_congr (active_congr G p hm hs) (imp_congr Iff.rfl ?_)
    refine passes_congr G ?_ ?_ ?_
    · intro y hy
      exact (h y (near_mono G (by rw [Nat.succ_mul]; omega) (meets_edgeNearEdge G p hm hy))).1
    · intro y hy
      exact (h y (near_mono G (by rw [Nat.succ_mul]; omega) (meets_edgeNearEdge G p hm hy))).2.1
    · intro y hy s hs_lt
      have hxy : EdgeNearEdge G x.1 p.g y.1 := meets_edgeNearEdge G p hm hy
      exact willing_dependsOn G p rfl s.1 S₁ S₂ raw₁ raw₂ keep₁ keep₂ y f fun z hz =>
        h z (near_mono G (round_le p hs_lt) (edgeNearEdge_trans hxy hz))
  · simp only [hm, false_implies, imp_true_iff]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem selectedBy_dependsOn {Q R : ℕ}
    (p : Params) (S₁ S₂ : Finset (Assign G Q))
    (raw₁ raw₂ : Assign G Q → Option (Fin R))
    (keep₁ keep₂ : Assign G Q → Fin R → Bool)
    (k : ℕ) (x : Assign G Q)
    (h : ∀ y : Assign G Q, EdgeNearEdge G x.1 (R * (p.g + 1)) y.1 →
      (y ∈ S₁ ↔ y ∈ S₂) ∧ raw₁ y = raw₂ y ∧ ∀ s : Fin R, keep₁ y s = keep₂ y s) :
    selectedBy G p.J S₁ raw₁ keep₁ k x ↔ selectedBy G p.J S₂ raw₂ keep₂ k x := by
  unfold selectedBy
  refine exists_congr fun i => and_congr_right fun _ => ?_
  exact selectedAt_dependsOn G p S₁ S₂ raw₁ raw₂ keep₁ keep₂ x i fun y hy =>
    h y (near_mono G (Nat.mul_le_mul_right _ i.isLt) hy)

omit [Fintype V] [DecidableRel G.Adj] in
theorem partialColoringAt_dependsOn_inputs {Q R : ℕ}
    (p : Params) (S₁ S₂ : Finset (Assign G Q))
    (raw₁ raw₂ : Assign G Q → Option (Fin R))
    (keep₁ keep₂ : Assign G Q → Fin R → Bool)
    (k : ℕ) (e : G.edgeSet)
    (h : ∀ y : Assign G Q, EdgeNearEdge G e (R * (p.g + 1)) y.1 →
      (y ∈ S₁ ↔ y ∈ S₂) ∧ raw₁ y = raw₂ y ∧ ∀ s : Fin R, keep₁ y s = keep₂ y s) :
    partialColoringAt G p.J S₁ raw₁ keep₁ k e =
      partialColoringAt G p.J S₂ raw₂ keep₂ k e := by
  classical
  cases h1 : partialColoringAt G p.J S₁ raw₁ keep₁ k e with
  | some c =>
    have hs1 := (partialColoringAt_eq_some_iff G p.J S₁ raw₁ keep₁ k e c).mp h1
    have hs2 := (selectedBy_dependsOn G p S₁ S₂ raw₁ raw₂ keep₁ keep₂ k (e, c) h).mp hs1
    exact ((partialColoringAt_eq_some_iff G p.J S₂ raw₂ keep₂ k e c).mpr hs2).symm
  | none =>
    cases h2 : partialColoringAt G p.J S₂ raw₂ keep₂ k e with
    | none => rfl
    | some c =>
      have hs2 := (partialColoringAt_eq_some_iff G p.J S₂ raw₂ keep₂ k e c).mp h2
      have hs1 := (selectedBy_dependsOn G p S₁ S₂ raw₁ raw₂ keep₁ keep₂ k (e, c) h).mpr hs2
      have := (partialColoringAt_eq_some_iff G p.J S₁ raw₁ keep₁ k e c).mpr hs1
      rw [h1] at this
      exact this

theorem partialColoringAt_dependsOn (p : Params) (D k : ℕ) (e : G.edgeSet) :
    AECC.ProbTools.DependsOn
      (fun ω : TapeSpace G (p.Q D) p.R p.rLoc =>
        partialColoringAt G p.J (tapePruned G p D ω) (tapeRaw G ω) (tapeKeep G ω) k e)
      (edgeNearEdgeFinset G e (2 * p.rLoc)) := by
  intro ω₁ ω₂ hω
  have hagree : ∀ e' : G.edgeSet, EdgeNearEdge G e (2 * p.rLoc) e' → ω₁ e' = ω₂ e' :=
    fun e' he' => hω e' (mem_edgeNearEdgeFinset.2 he')
  apply partialColoringAt_dependsOn_inputs G p
  intro y hy
  have hbig : ∀ e' : G.edgeSet, EdgeNearEdge G y.1 p.rLoc e' →
      EdgeNearEdge G e (2 * p.rLoc) e' := by
    intro e' he'
    have hle : p.R * (p.g + 1) + 1 + p.rLoc ≤ 2 * p.rLoc := by
      unfold Params.rLoc
      nlinarith [p.hg_ge]
    exact near_mono G hle (edgeNearEdge_trans hy he')
  have hpr : y ∈ tapePruned G p D ω₁ ↔ y ∈ tapePruned G p D ω₂ := by
    apply prunedSet_mem_dependsOn
    intro e' he' c
    have he'_big : EdgeNearEdge G e (2 * p.rLoc) e' :=
      hbig e' (near_mono G (by unfold Params.rLoc; exact Nat.mul_le_mul_right _ (by omega)) he')
    exact congrArg (fun t => t.sampled c) (hagree e' he'_big)
  have hy_big : EdgeNearEdge G e (2 * p.rLoc) y.1 :=
    hbig y.1 (edgeNearEdge_self _ _)
  have hraw : tapeRaw G ω₁ y = tapeRaw G ω₂ y :=
    congrArg (fun t => t.raw y.2) (hagree y.1 hy_big)
  have hkeep : ∀ s : Fin p.R, tapeKeep G ω₁ y s = tapeKeep G ω₂ y s := by
    intro s
    have hrest : restrictSample G (rLoc := p.rLoc) y.1 (tapeSample G ω₁) =
        restrictSample G (rLoc := p.rLoc) y.1 (tapeSample G ω₂) := by
      funext e' c
      exact congrArg (fun t => t.sampled c) (hagree e'.1 (hbig e'.1 e'.2))
    simp only [tapeKeep, hrest]
    exact congrArg (fun t => t.keep y.2 (restrictSample G (rLoc := p.rLoc) y.1 (tapeSample G ω₂)) s)
      (hagree y.1 hy_big)
  exact ⟨hpr, hraw, hkeep⟩

theorem tapePhi_dependsOn (p : Params) (D : ℕ) (e : G.edgeSet) :
    AECC.ProbTools.DependsOn (fun ω : TapeSpace G (p.Q D) p.R p.rLoc => tapePhi G p D ω e)
      (edgeNearEdgeFinset G e (2 * p.rLoc)) :=
  partialColoringAt_dependsOn G p D p.R e

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem tapeMark_dependsOn {Q R rLoc : ℕ} (x : Assign G Q) :
    AECC.ProbTools.EventDependsOn (fun ω : TapeSpace G Q R rLoc => tapeMark G ω x) {x.1} := by
  intro ω₁ ω₂ h
  have hx := h x.1 (Finset.mem_singleton_self x.1)
  change tapeMark G ω₁ x ↔ tapeMark G ω₂ x
  simp only [tapeMark, hx]

theorem goodListsInBall_tape_dependsOn (p : Params) (D : ℕ) (u : V) (ℓ : ℕ) :
    AECC.ProbTools.EventDependsOn
      (fun ω : TapeSpace G (p.Q D) p.R p.rLoc => GoodListsInBall G p D u ℓ (tapeSample G ω))
      (edgeInBallFinset G u (ℓ + 1 + p.rLoc)) := by
  intro ω₁ ω₂ h
  refine goodListsInBall_dependsOn_edges G p D u ℓ (tapeSample G ω₁) (tapeSample G ω₂) ?_
  intro e he c
  exact congrArg (fun t => t.sampled c) (h e (mem_edgeInBallFinset.2 he))

end TapeDependsOn

