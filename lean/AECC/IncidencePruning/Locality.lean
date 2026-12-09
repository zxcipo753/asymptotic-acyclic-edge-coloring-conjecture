import AECC.Defs
import AECC.ProbTools

/-!
# Sampling Distribution and Locality of Two-Stage Pruning

Defines the canonical independent Bernoulli `p.pEdge D` sampling distribution `sampleDist`
on `GlobalSample G (p.Q D)` and proves that two-stage pruning (`stage1Prune`, `stage2Prune`,
`prunedSet`, `listsAtJob`, `GoodListsInBall`) depends only on edge coordinates within the
local radius `p.rLoc` (and `ℓ + 1 + p.rLoc` for balls).
-/

namespace AECC.IncidencePruning

open scoped BigOperators

section SampleDist

/-- Canonical independent Bernoulli(`p.pEdge D`) distribution on `GlobalSample G (p.Q D)`,
obtained by pushing forward `constBernoulliProd (p.pEdge D)` along `Equiv.curry`. -/
noncomputable def sampleDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {D : ℕ} (hD : 1 ≤ D) :
    AECC.ProbTools.FinDist (GlobalSample G (p.Q D)) :=
  letI : DecidableEq G.edgeSet := inferInstance
  AECC.ProbTools.FinDist.mapEquiv (Equiv.curry G.edgeSet (Fin (p.Q D)) Bool)
    (AECC.ProbTools.constBernoulliProd (p.pEdge D) (p.pEdge_nonneg D) (p.pEdge_le_one hD))

lemma sampleDist_probOf_preimage {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {D : ℕ} (hD : 1 ≤ D)
    (A : Set (GlobalSample G (p.Q D))) :
    (sampleDist G p hD).probOf A =
      (AECC.ProbTools.constBernoulliProd (p.pEdge D) (p.pEdge_nonneg D) (p.pEdge_le_one hD)).probOf
        (Equiv.curry G.edgeSet (Fin (p.Q D)) Bool ⁻¹' A) := by
  unfold sampleDist
  exact AECC.ProbTools.FinDist.mapEquiv_probOf _ _ A

lemma sampleDist_probOf_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {D : ℕ} (hD : 1 ≤ D)
    (U : Finset (Assign G (p.Q D))) :
    (sampleDist G p hD).probOf {s | U ⊆ sampleFinset G s} = (p.pEdge D) ^ U.card := by
  classical
  rw [sampleDist_probOf_preimage]
  have hEq :
      (Equiv.curry G.edgeSet (Fin (p.Q D)) Bool ⁻¹' {s | U ⊆ sampleFinset G s}) =
        ⋂ x ∈ U, {z : Assign G (p.Q D) → Bool | z x = true} := by
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iInter, Finset.subset_iff,
      sampleFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hEq]
  have hprod :=
    AECC.ProbTools.prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint
      (κ := Assign G (p.Q D))
      (d := fun _ : Assign G (p.Q D) =>
        AECC.ProbTools.FinDist.bernoulli (p.pEdge D) (p.pEdge_nonneg D) (p.pEdge_le_one hD))
      U
      (fun x => {z : Assign G (p.Q D) → Bool | z x = true})
      (fun x => {x})
      (fun x _ z₁ z₂ hz => by
        have hzx : z₁ x = z₂ x := hz x (Finset.mem_singleton_self x)
        simp [hzx])
      (fun x _ y _ hxy => Finset.disjoint_singleton.2 hxy)
  change (AECC.ProbTools.prodDist _).probOf _ = (p.pEdge D) ^ U.card
  rw [hprod]
  have hterm :
      ∀ x ∈ U,
        (AECC.ProbTools.prodDist (fun _ : Assign G (p.Q D) =>
          AECC.ProbTools.FinDist.bernoulli (p.pEdge D) (p.pEdge_nonneg D) (p.pEdge_le_one hD))).probOf
          {z : Assign G (p.Q D) → Bool | z x = true} = p.pEdge D := by
    intro x _
    have hcoord :=
      AECC.ProbTools.prodDist_probOf_coord
        (d := fun _ : Assign G (p.Q D) =>
          AECC.ProbTools.FinDist.bernoulli (p.pEdge D) (p.pEdge_nonneg D) (p.pEdge_le_one hD))
        x ({true} : Set Bool)
    simpa using hcoord
  rw [Finset.prod_congr rfl hterm, Finset.prod_const]

end SampleDist

section WalkDistance

private lemma mem_support_of_mem_edges {V : Type*} {G : SimpleGraph V} {u w : V}
    (q : G.Walk u w) {e₀ : Sym2 V} (he₀ : e₀ ∈ q.edges) {v : V} (hv : v ∈ e₀) :
    v ∈ q.support := by
  induction q with
  | nil => simp at he₀
  | @cons a b c hadj q' ih =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he₀
    rcases he₀ with rfl | he₀'
    · rw [Sym2.mem_iff] at hv
      rcases hv with rfl | rfl
      · simp
      · exact List.mem_cons_of_mem _ q'.start_mem_support
    · exact List.mem_cons_of_mem _ (ih he₀')

private lemma inVertexBall_of_mem_support {V : Type*} {G : SimpleGraph V} {u w : V}
    (q : G.Walk u w) : ∀ {v₁ v₂ : V}, v₁ ∈ q.support → v₂ ∈ q.support →
      InVertexBall G v₁ q.length v₂ := by
  induction q with
  | nil =>
    intro v₁ v₂ h₁ h₂
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at h₁ h₂
    subst h₁; subst h₂
    exact inVertexBall_self _ _
  | @cons a b c hadj q' ih =>
    intro v₁ v₂ h₁ h₂
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at h₁ h₂
    rcases h₁ with rfl | h₁' <;> rcases h₂ with rfl | h₂'
    · exact inVertexBall_self _ _
    · have hb : InVertexBall G b q'.length v₂ := ih q'.start_mem_support h₂'
      rcases hb with ⟨w', hw'⟩
      exact ⟨SimpleGraph.Walk.cons hadj w', by simp; omega⟩
    · have hb : InVertexBall G b q'.length v₁ := ih q'.start_mem_support h₁'
      rcases inVertexBall_symm hb with ⟨w', hw'⟩
      exact ⟨w'.append (SimpleGraph.Walk.cons hadj.symm .nil), by
        simpa [SimpleGraph.Walk.length_append] using Nat.add_le_add_right hw' 1⟩
    · exact inVertexBall_mono (Nat.le_succ _) (ih h₁' h₂')

private lemma exists_mem_sym2 {V : Type*} (s : Sym2 V) : ∃ v : V, v ∈ s := by
  induction s using Sym2.ind with
  | _ a b => exact ⟨a, by simp⟩

private lemma altCycleAssigns_edgeNearEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Q : ℕ} {J : Finset ℕ} {bound : ℕ}
    (hJ : ∀ j ∈ J, j ≤ bound) (cyc : AltCycleFactor G Q J)
    {y z : Assign G Q} (hy : y ∈ cyc.1) (hz : z ∈ cyc.1) :
    EdgeNearEdge G y.1 bound z.1 := by
  rcases cyc.2 with ⟨u, q, c₁, c₂, _, hlen, _, hEq⟩
  rw [hEq] at hy hz
  simp only [altCycleAssigns, Finset.mem_image, Finset.mem_univ, true_and] at hy hz
  rcases hy with ⟨iy, hiy⟩
  rcases hz with ⟨iz, hiz⟩
  have hy_mem : (y.1 : Sym2 V) ∈ q.edges := by
    have h1 := congrArg Prod.fst hiy
    dsimp only at h1
    rw [← h1]
    exact List.get_mem q.edges iy
  have hz_mem : (z.1 : Sym2 V) ∈ q.edges := by
    have h1 := congrArg Prod.fst hiz
    dsimp only at h1
    rw [← h1]
    exact List.get_mem q.edges iz
  obtain ⟨y₁, hy₁_mem⟩ := exists_mem_sym2 (y.1 : Sym2 V)
  obtain ⟨z₁, hz₁_mem⟩ := exists_mem_sym2 (z.1 : Sym2 V)
  have hy₁ : y₁ ∈ q.support := mem_support_of_mem_edges q hy_mem hy₁_mem
  have hz₁ : z₁ ∈ q.support := mem_support_of_mem_edges q hz_mem hz₁_mem
  have hball := inVertexBall_of_mem_support q hy₁ hz₁
  exact ⟨y₁, hy₁_mem, z₁, hz₁_mem, inVertexBall_mono (hJ q.length hlen) hball⟩

private lemma meets_edgeNearEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Q : ℕ} {J : Finset ℕ} {bound : ℕ}
    (hJ : ∀ j ∈ J, j ≤ bound)
    {x y : Assign G Q} {f : Factor G Q J}
    (hx : meets G x f) (hy : meets G y f) :
    EdgeNearEdge G x.1 bound y.1 := by
  cases f with
  | inl r =>
    cases r with
    | inl e₀ =>
      simp only [meets] at hx hy
      rw [hx, hy]
      exact edgeNearEdge_self e₀ bound
    | inr vc =>
      rcases vc with ⟨v, c⟩
      simp only [meets] at hx hy
      exact ⟨v, hx.2, v, hy.2, inVertexBall_self v bound⟩
  | inr cyc =>
    simp only [meets] at hx hy
    exact altCycleAssigns_edgeNearEdge G hJ cyc hx hy

private lemma incGraph_walk_edgeNearEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {Q : ℕ}
    {S : Finset (Assign G Q)} {x : Assign G Q} :
    ∀ {u : Assign G Q ⊕ Factor G Q p.J} (w : (incGraph G Q p.J S).Walk u (.inl x)),
      (∀ y, u = .inl y → EdgeNearEdge G y.1 (w.length * p.g) x.1) ∧
      (∀ f, u = .inr f → ∃ y, meets G y f ∧ EdgeNearEdge G y.1 (w.length * p.g) x.1)
  | _, .nil => by
    refine ⟨fun y hy => ?_, fun f hf => ?_⟩
    · cases hy
      simpa using edgeNearEdge_self x.1 0
    · cases hf
  | _, .cons (v := v) hadj w' => by
    have ih := incGraph_walk_edgeNearEdge G p w'
    have hJ : ∀ j ∈ p.J, j ≤ p.g - 2 := by
      intro j hj
      simp only [Params.J, Finset.mem_filter, Finset.mem_Icc] at hj
      omega
    refine ⟨fun y hy => ?_, fun f hf => ?_⟩
    · subst hy
      cases v with
      | inl _ => simp [incGraph] at hadj
      | inr f =>
        rcases hadj with ⟨_, _, hmy⟩
        obtain ⟨z, hmz, hdist⟩ := ih.2 f rfl
        have hstep : EdgeNearEdge G y.1 (p.g - 2) z.1 := meets_edgeNearEdge G hJ hmy hmz
        have htrans := edgeNearEdge_trans hstep hdist
        have hbound : (p.g - 2) + 1 + w'.length * p.g ≤ (w'.length + 1) * p.g := by
          have hg := p.hg_ge
          have hg1 : (p.g - 2) + 1 ≤ p.g := by omega
          nlinarith
        rcases htrans with ⟨u₁, hu₁, u₂, hu₂, hb⟩
        exact ⟨u₁, hu₁, u₂, hu₂, inVertexBall_mono hbound hb⟩
    · subst hf
      cases v with
      | inr _ => simp [incGraph] at hadj
      | inl z =>
        rcases hadj with ⟨_, _, hmz⟩
        have hdist := ih.1 z rfl
        have hbound : w'.length * p.g ≤ (w'.length + 1) * p.g := by nlinarith
        rcases hdist with ⟨u₁, hu₁, u₂, hu₂, hb⟩
        exact ⟨z, hmz, u₁, hu₁, u₂, hu₂, inVertexBall_mono hbound hb⟩

end WalkDistance

section Locality

private lemma sampleFinset_mem_congr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Q : ℕ}
    {s₁ s₂ : GlobalSample G Q} {y : Assign G Q}
    (hs : ∀ c, s₁ y.1 c = s₂ y.1 c) :
    y ∈ sampleFinset G s₁ ↔ y ∈ sampleFinset G s₂ := by
  simp [sampleFinset, hs y.2]

private lemma incGraph_walk_edges_agree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {Q : ℕ}
    {s₁ s₂ : GlobalSample G Q} {x : Assign G Q}
    (hs : ∀ e' : G.edgeSet, EdgeNearEdge G x.1 ((p.T + 1) * p.g) e' → ∀ c, s₁ e' c = s₂ e' c) :
    ∀ {u : Assign G Q ⊕ Factor G Q p.J}
      (w : (incGraph G Q p.J (sampleFinset G s₁)).Walk u (.inl x)),
      w.length ≤ p.T →
      ∀ e₀ ∈ w.edges, e₀ ∈ (incGraph G Q p.J (sampleFinset G s₂)).edgeSet
  | _, .nil, _, _, he₀ => by simp at he₀
  | _, .cons (u := a) (v := b) hadj w', hwlen, e₀, he₀ => by
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he₀
    rcases he₀ with rfl | he₀'
    · have hw'_len : w'.length ≤ p.T := by
        simp only [SimpleGraph.Walk.length_cons] at hwlen
        omega
      have hadj₂ : (incGraph G Q p.J (sampleFinset G s₂)).Adj a b := by
        have hwalk_bounds := incGraph_walk_edgeNearEdge G p (.cons hadj w')
        have hw'_bounds := incGraph_walk_edgeNearEdge G p w'
        have hJ : ∀ j ∈ p.J, j ≤ p.g - 2 := by
          intro j hj
          simp only [Params.J, Finset.mem_filter, Finset.mem_Icc] at hj
          omega
        have helper :
            ∀ {y : Assign G Q} {f : Factor G Q p.J}
              (hy_dist : EdgeNearEdge G y.1 (p.T * p.g) x.1),
              y ∈ sampleFinset G s₁ → factorActive G (sampleFinset G s₁) f → meets G y f →
              y ∈ sampleFinset G s₂ ∧ factorActive G (sampleFinset G s₂) f ∧ meets G y f := by
          intro y f hy_dist hy₁ hact₁ hm
          have hxy : EdgeNearEdge G x.1 (p.T * p.g) y.1 := edgeNearEdge_symm hy_dist
          have hxy_big : EdgeNearEdge G x.1 ((p.T + 1) * p.g) y.1 := by
            rcases hxy with ⟨u₁, hu₁, u₂, hu₂, hb⟩
            exact ⟨u₁, hu₁, u₂, hu₂, inVertexBall_mono (by nlinarith) hb⟩
          have hy₂ : y ∈ sampleFinset G s₂ :=
            (sampleFinset_mem_congr G (hs y.1 hxy_big)).1 hy₁
          refine ⟨hy₂, ?_, hm⟩
          cases f with
          | inl r => trivial
          | inr cyc =>
            intro z hz
            have hyz : EdgeNearEdge G y.1 (p.g - 2) z.1 :=
              altCycleAssigns_edgeNearEdge G hJ cyc hm hz
            have hxz : EdgeNearEdge G x.1 (p.T * p.g + 1 + (p.g - 2)) z.1 :=
              edgeNearEdge_trans hxy hyz
            have hxz_big : EdgeNearEdge G x.1 ((p.T + 1) * p.g) z.1 := by
              rcases hxz with ⟨u₁, hu₁, u₂, hu₂, hb⟩
              have hg := p.hg_ge
              have hle : p.T * p.g + 1 + (p.g - 2) ≤ (p.T + 1) * p.g := by
                have : 1 + (p.g - 2) ≤ p.g := by omega
                nlinarith
              exact ⟨u₁, hu₁, u₂, hu₂, inVertexBall_mono hle hb⟩
            exact (sampleFinset_mem_congr G (hs z.1 hxz_big)).1 (hact₁ hz)
        cases a with
        | inl y =>
          cases b with
          | inl _ => simp [incGraph] at hadj
          | inr f =>
            rcases hadj with ⟨hy₁, hact₁, hm⟩
            have hy_dist : EdgeNearEdge G y.1 (p.T * p.g) x.1 := by
              have hd := hwalk_bounds.1 y rfl
              rcases hd with ⟨u₁, hu₁, u₂, hu₂, hb⟩
              exact ⟨u₁, hu₁, u₂, hu₂, inVertexBall_mono (Nat.mul_le_mul_right _ hwlen) hb⟩
            exact helper hy_dist hy₁ hact₁ hm
        | inr f =>
          cases b with
          | inr _ => simp [incGraph] at hadj
          | inl y =>
            rcases hadj with ⟨hy₁, hact₁, hm⟩
            have hy_dist : EdgeNearEdge G y.1 (p.T * p.g) x.1 := by
              have hd := hw'_bounds.1 y rfl
              rcases hd with ⟨u₁, hu₁, u₂, hu₂, hb⟩
              exact ⟨u₁, hu₁, u₂, hu₂, inVertexBall_mono (Nat.mul_le_mul_right _ hw'_len) hb⟩
            exact helper hy_dist hy₁ hact₁ hm
      exact (incGraph G Q p.J (sampleFinset G s₂)).mem_edgeSet.2 hadj₂
    · exact incGraph_walk_edges_agree G p hs w'
        (by simp only [SimpleGraph.Walk.length_cons] at hwlen; omega) e₀ he₀'

private lemma onShortIncCycle_dependsOn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) (D : ℕ) (x : Assign G (p.Q D))
    {s₁ s₂ : GlobalSample G (p.Q D)}
    (hs : ∀ e' : G.edgeSet, EdgeNearEdge G x.1 ((p.T + 1) * p.g) e' → ∀ c, s₁ e' c = s₂ e' c) :
    OnShortIncCycle G (p.Q D) p.J (sampleFinset G s₁) p.T x ↔
      OnShortIncCycle G (p.Q D) p.J (sampleFinset G s₂) p.T x := by
  constructor
  · rintro ⟨q, hq_cyc, hq_len⟩
    have hedges := incGraph_walk_edges_agree G p hs q hq_len
    refine ⟨q.transfer _ hedges, hq_cyc.transfer hedges, ?_⟩
    simpa [SimpleGraph.Walk.length_transfer] using hq_len
  · rintro ⟨q, hq_cyc, hq_len⟩
    have hs' : ∀ e' : G.edgeSet, EdgeNearEdge G x.1 ((p.T + 1) * p.g) e' → ∀ c, s₂ e' c = s₁ e' c :=
      fun e' he' c => (hs e' he' c).symm
    have hedges := incGraph_walk_edges_agree G p hs' q hq_len
    refine ⟨q.transfer _ hedges, hq_cyc.transfer hedges, ?_⟩
    simpa [SimpleGraph.Walk.length_transfer] using hq_len

private lemma stage1Prune_mem_dependsOn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) (D : ℕ) (x : Assign G (p.Q D))
    {s₁ s₂ : GlobalSample G (p.Q D)}
    (hs : ∀ e' : G.edgeSet, EdgeNearEdge G x.1 ((p.T + 1) * p.g) e' → ∀ c, s₁ e' c = s₂ e' c) :
    x ∈ stage1Prune G (p.Q D) p.J p.T (sampleFinset G s₁) ↔
      x ∈ stage1Prune G (p.Q D) p.J p.T (sampleFinset G s₂) := by
  classical
  simp only [stage1Prune, Finset.mem_filter]
  have hx_self : EdgeNearEdge G x.1 ((p.T + 1) * p.g) x.1 := edgeNearEdge_self x.1 _
  have hsx := sampleFinset_mem_congr G (hs x.1 hx_self)
  have hcyc := onShortIncCycle_dependsOn G p D x hs
  exact and_congr hsx (not_congr hcyc)

lemma prunedSet_mem_dependsOn {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) (D : ℕ) (x : Assign G (p.Q D))
    {s₁ s₂ : GlobalSample G (p.Q D)}
    (hs : ∀ e' : G.edgeSet, EdgeNearEdge G x.1 p.rLoc e' → ∀ c, s₁ e' c = s₂ e' c) :
    x ∈ prunedSet G p D s₁ ↔ x ∈ prunedSet G p D s₂ := by
  classical
  have hJ : ∀ j ∈ p.J, j ≤ p.g - 2 := by
    intro j hj
    simp only [Params.J, Finset.mem_filter, Finset.mem_Icc] at hj
    omega
  have hradius : (p.g - 2) + 1 + (p.T + 1) * p.g ≤ p.rLoc := by
    unfold Params.rLoc
    have hg := p.hg_ge
    have hg1 : (p.g - 2) + 1 ≤ p.g := by omega
    nlinarith
  have hs_small : ∀ e' : G.edgeSet, EdgeNearEdge G x.1 ((p.T + 1) * p.g) e' → ∀ c, s₁ e' c = s₂ e' c :=
    fun e' he' => hs e' (by
      rcases he' with ⟨u₁, hu₁, u₂, hu₂, hb⟩
      have hle : (p.T + 1) * p.g ≤ p.rLoc := by
        unfold Params.rLoc
        nlinarith [p.hg_ge]
      exact ⟨u₁, hu₁, u₂, hu₂, inVertexBall_mono hle hb⟩)
  have hs_near :
      ∀ {y : Assign G (p.Q D)}, EdgeNearEdge G x.1 (p.g - 2) y.1 →
        ∀ e' : G.edgeSet, EdgeNearEdge G y.1 ((p.T + 1) * p.g) e' → ∀ c, s₁ e' c = s₂ e' c := by
    intro y hy e' he'
    have hxe' := edgeNearEdge_trans hy he'
    refine hs e' ?_
    rcases hxe' with ⟨u₁, hu₁, u₂, hu₂, hb⟩
    exact ⟨u₁, hu₁, u₂, hu₂, inVertexBall_mono hradius hb⟩
  have hstage1_x := stage1Prune_mem_dependsOn G p D x hs_small
  have hres_eq :
      ∀ r : Res G (p.Q D), meets G (J := ∅) x (.inl r) →
        resDegree G (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s₁)) r =
          resDegree G (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s₂)) r := by
    intro r hxr
    unfold resDegree
    congr 1
    ext y
    simp only [Finset.mem_filter]
    by_cases hym : meets G (J := ∅) y (.inl r)
    · have hxy : EdgeNearEdge G x.1 (p.g - 2) y.1 :=
        meets_edgeNearEdge G (J := ∅) (fun _ h => by simp at h) hxr hym
      have hs1 := stage1Prune_mem_dependsOn G p D y (hs_near hxy)
      simp [hym, hs1]
    · simp [hym]
  have hcyc_eq :
      ∀ j : ℕ, cycDegree G p.J (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s₁)) j x =
        cycDegree G p.J (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s₂)) j x := by
    intro j
    unfold cycDegree
    congr 1
    ext cyc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hcard : cyc.1.card = j
    · by_cases hxmem : x ∈ cyc.1
      · have hsub_iff :
            cyc.1 ⊆ stage1Prune G (p.Q D) p.J p.T (sampleFinset G s₁) ↔
              cyc.1 ⊆ stage1Prune G (p.Q D) p.J p.T (sampleFinset G s₂) := by
          refine forall₂_congr fun y hy => ?_
          have hxy : EdgeNearEdge G x.1 (p.g - 2) y.1 :=
            meets_edgeNearEdge G hJ (f := .inr cyc) hxmem hy
          exact stage1Prune_mem_dependsOn G p D y (hs_near hxy)
        simp [hcard, hxmem, hsub_iff]
      · simp [hcard, hxmem]
    · simp [hcard]
  have hmarked :
      IsMarked G (p.Q D) p.J (p.d D) p.ζ (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s₁)) x ↔
        IsMarked G (p.Q D) p.J (p.d D) p.ζ (stage1Prune G (p.Q D) p.J p.T (sampleFinset G s₂)) x := by
    unfold IsMarked
    refine or_congr ?_ ?_
    · refine exists_congr fun r => ?_
      by_cases hxr : meets G (J := ∅) x (.inl r)
      · simp [hxr, hres_eq r hxr]
      · simp [hxr]
    · refine exists_congr fun j => and_congr_right fun _ => ?_
      simp [hcyc_eq j]
  simp only [prunedSet, stage2Prune, Finset.mem_filter]
  exact and_congr hstage1_x (not_congr hmarked)

/-- **Locality of `listsAtJob` (`lem:lists`)**: `listsAtJob G (prunedSet G p D s) e`
depends only on the initial sampling bits on edges within radius `p.rLoc` of `e`. -/
theorem listsAtJob_dependsOn_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Params) (D : ℕ) (e : G.edgeSet) :
    ∀ s₁ s₂ : GlobalSample G (p.Q D),
      (∀ e' : G.edgeSet, EdgeNearEdge G e p.rLoc e' → ∀ c, s₁ e' c = s₂ e' c) →
      listsAtJob G (prunedSet G p D s₁) e = listsAtJob G (prunedSet G p D s₂) e := by
  classical
  intro s₁ s₂ hs
  ext x
  simp only [listsAtJob, Finset.mem_filter]
  by_cases hxe : x.1 = e
  · have hmem : x ∈ prunedSet G p D s₁ ↔ x ∈ prunedSet G p D s₂ :=
      prunedSet_mem_dependsOn G p D x (fun e' he' => hs e' (hxe ▸ he'))
    simp [hxe, hmem]
  · simp [hxe]

/-- **Locality of `GoodListsInBall`**: `GoodListsInBall G p D u ℓ s` depends only on
the initial sampling bits on edges in `EdgeInBall G u (ℓ + 1 + p.rLoc)`. -/
theorem goodListsInBall_dependsOn_edges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Params) (D : ℕ) (u : Fin n) (ℓ : ℕ) :
    ∀ s₁ s₂ : GlobalSample G (p.Q D),
      (∀ e' : G.edgeSet, EdgeInBall G u (ℓ + 1 + p.rLoc) e' → ∀ c, s₁ e' c = s₂ e' c) →
      (GoodListsInBall G p D u ℓ s₁ ↔ GoodListsInBall G p D u ℓ s₂) := by
  intro s₁ s₂ hs
  have he_eq :
      ∀ e : G.edgeSet, EdgeInBall G u ℓ e →
        listsAtJob G (prunedSet G p D s₁) e = listsAtJob G (prunedSet G p D s₂) e := by
    intro e he
    refine listsAtJob_dependsOn_edges G p D e s₁ s₂ ?_
    intro e' he'
    exact hs e' (edgeInBall_trans_near he he')
  unfold GoodListsInBall
  refine forall₂_congr fun e he => ?_
  rw [he_eq e he]

end Locality

end AECC.IncidencePruning
