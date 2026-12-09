import AECC.TreeNibble.DistAndLocality

/-! # Branch supports in the pruned incidence graph -/

namespace AECC.TreeNibble

open scoped BigOperators
open AECC AECC.ProbTools AECC.SpecGate

section Girth

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every incidence cycle can be based at one of its surviving assignments. -/
theorem incGraph_no_short_cycle {p : Params} {D : ℕ} {S : Finset (Assign G (p.Q D))}
    (hS : IsPrunedGraph G p D S) {u : Assign G (p.Q D) ⊕ Factor G (p.Q D) p.J}
    (q : (incGraph G (p.Q D) p.J S).Walk u u) (hq : q.IsCycle) : p.T < q.length := by
  classical
  apply lt_of_not_ge
  intro hl
  have ha := q.adj_snd hq.not_nil
  have atAssignment (x : Assign G (p.Q D)) (hx : x ∈ S) (hm : Sum.inl x ∈ q.support) :
      False :=
    hS.no_short_cycle x hx ⟨q.rotate _ hm, hq.rotate hm, by simpa using hl⟩
  cases u with
  | inl x =>
    cases e : q.snd with
    | inl y => rw [e] at ha; exact ha.elim
    | inr f => rw [e] at ha; exact atAssignment x ha.1 q.start_mem_support
  | inr f =>
    cases e : q.snd with
    | inl x =>
      rw [e] at ha
      exact atAssignment x ha.1 (e ▸ q.getVert_mem_support 1)
    | inr g => rw [e] at ha; exact ha.elim

end Girth

section Walks

variable {W : Type*} {H : SimpleGraph W}
open SimpleGraph.Walk

/-- Vertices reached in at most `r` steps without visiting `bad`, including at either end. -/
def ReachAvoid (H : SimpleGraph W) (u bad : W) (r : ℕ) (z : W) : Prop :=
  ∃ p : H.Walk u z, p.length ≤ r ∧ bad ∉ p.support

theorem reachAvoid_self {u bad : W} {r : ℕ} (hu : u ≠ bad) : ReachAvoid H u bad r u :=
  ⟨.nil, Nat.zero_le _, by simpa using Ne.symm hu⟩

theorem reachAvoid_mono {u bad z : W} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (hz : ReachAvoid H u bad r₁ z) : ReachAvoid H u bad r₂ z := by
  obtain ⟨p, hp, hb⟩ := hz
  exact ⟨p, hp.trans hr, hb⟩

theorem reachAvoid_step {u v bad z : W} {r : ℕ} (ha : H.Adj u v) (hu : u ≠ bad)
    (hz : ReachAvoid H v bad r z) : ReachAvoid H u bad (r + 1) z := by
  obtain ⟨p, hp, hb⟩ := hz
  exact ⟨.cons ha p, Nat.succ_le_succ hp, by simp [hu.symm, hb]⟩

theorem reachAvoid_avoid {u bad z : W} {r : ℕ} (hz : ReachAvoid H u bad r z) : z ≠ bad := by
  obtain ⟨p, _, hb⟩ := hz
  rintro rfl
  exact hb p.end_mem_support

/-- Stop at the first vertex of the first path that belongs to the second.
The two prefixes, joined there, still form a path. -/
private theorem intersect_prefixes [DecidableEq W] {a b z : W}
    (p₁ : H.Walk a z) (p₂ : H.Walk b z) (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath) :
    ∃ (w : W) (h₁ : w ∈ p₁.support) (h₂ : w ∈ p₂.support),
      ((p₁.takeUntil w h₁).append (p₂.takeUntil w h₂).reverse).IsPath := by
  induction p₁ with
  | nil =>
    exact ⟨_, by simp, p₂.end_mem_support, by simpa using (hp₂.takeUntil p₂.end_mem_support).reverse⟩
  | @cons a v z ha t ih =>
    by_cases hab : a ∈ p₂.support
    · exact ⟨a, (t.cons ha).start_mem_support, hab, by simpa using (hp₂.takeUntil hab).reverse⟩
    · obtain ⟨w, hw, hw', hj⟩ := ih p₂ hp₁.of_cons hp₂
      have haw : a ≠ w := fun e => hab (e ▸ hw')
      refine ⟨w, t.support_subset_support_cons ha hw, hw', ?_⟩
      rw [takeUntil_cons hw haw, cons_append]
      apply hj.cons
      rw [mem_support_append_iff]
      rintro (h | h)
      · exact (cons_isPath_iff _ _ |>.mp hp₁).2 (t.support_takeUntil_subset_support hw h)
      · exact hab (p₂.support_takeUntil_subset_support hw' (by simpa using h))

theorem walk_disjoint_intersection_path {a b z : W} (p₁ : H.Walk a z) (p₂ : H.Walk b z) :
    ∃ w, w ∈ p₁.support ∧ w ∈ p₂.support ∧
      ∃ (q₁ : H.Walk a w) (q₂ : H.Walk b w),
        q₁.IsPath ∧ q₂.IsPath ∧ q₁.length ≤ p₁.length ∧ q₂.length ≤ p₂.length ∧
        q₁.support ⊆ p₁.support ∧ q₂.support ⊆ p₂.support ∧
        (∀ y, y ∈ q₁.support → y ∈ q₂.support → y = w) ∧ (q₁.append q₂.reverse).IsPath := by
  classical
  obtain ⟨w, h₁, h₂, hj⟩ := intersect_prefixes p₁.bypass p₂.bypass p₁.bypass_isPath p₂.bypass_isPath
  refine ⟨w, p₁.support_bypass_subset_support h₁, p₂.support_bypass_subset_support h₂,
    _, _, p₁.bypass_isPath.takeUntil h₁, p₂.bypass_isPath.takeUntil h₂,
    (p₁.bypass.length_takeUntil_le_length h₁).trans p₁.length_bypass_le_length,
    (p₂.bypass.length_takeUntil_le_length h₂).trans p₂.length_bypass_le_length,
    fun _ h => p₁.support_bypass_subset_support (p₁.bypass.support_takeUntil_subset_support h₁ h),
    fun _ h => p₂.support_bypass_subset_support (p₂.bypass.support_takeUntil_subset_support h₂ h),
    ?_, hj⟩
  intro y hy₁ hy₂
  by_contra hne
  exact hj.ne_of_mem_support_of_append hne hy₁ (by simpa using hy₂) rfl

private theorem path_unique_of_length_add {L : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {u v : W} {p₁ p₂ : H.Walk u v} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hl : p₁.length + p₂.length ≤ L) : p₁ = p₂ := by
  by_contra hne
  obtain ⟨_, _, _, c, hc, hlen⟩ := hp₁.exists_isCycle_length_le_add_of_ne hp₂ hne
  exact (hgirth c hc).not_ge (hlen.trans hl)

theorem path_unique_of_girth {L r : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {u v : W} (p₁ p₂ : H.Walk u v) (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hl₁ : p₁.length ≤ r) (hl₂ : p₂.length ≤ r) (hr : 2 * r ≤ L) : p₁ = p₂ :=
  path_unique_of_length_add hgirth hp₁ hp₂ (by omega)

/-- Prepending the edges out of the root gives two paths with distinct second vertices. -/
private theorem reachAvoid_disjoint_of_add {L r₁ r₂ : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {u v₁ v₂ z : W} (h₁ : H.Adj u v₁) (h₂ : H.Adj u v₂) (hne : v₁ ≠ v₂)
    (hr : r₁ + r₂ + 2 ≤ L) : ¬ (ReachAvoid H v₁ u r₁ z ∧ ReachAvoid H v₂ u r₂ z) := by
  classical
  rintro ⟨⟨p₁, hl₁, ha₁⟩, ⟨p₂, hl₂, ha₂⟩⟩
  have hp₁ : (p₁.bypass.cons h₁).IsPath :=
    p₁.bypass_isPath.cons fun h => ha₁ (p₁.support_bypass_subset_support h)
  have hp₂ : (p₂.bypass.cons h₂).IsPath :=
    p₂.bypass_isPath.cons fun h => ha₂ (p₂.support_bypass_subset_support h)
  have eq := path_unique_of_length_add hgirth hp₁ hp₂ (by
    simp only [length_cons]
    have := p₁.length_bypass_le_length
    have := p₂.length_bypass_le_length
    omega)
  exact hne (by simpa only [snd_cons] using congrArg SimpleGraph.Walk.snd eq)

theorem reachAvoid_disjoint_of_girth {L r : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {u v₁ v₂ : W} (h₁ : H.Adj u v₁) (h₂ : H.Adj u v₂) (hne : v₁ ≠ v₂)
    (hr : 2 * r + 2 ≤ L) (z : W) : ¬ (ReachAvoid H v₁ u r z ∧ ReachAvoid H v₂ u r z) :=
  reachAvoid_disjoint_of_add hgirth h₁ h₂ hne (by omega)

/-- The avoiding walk cannot hit a different neighbor of its parent. An isolated
forbidden vertex is also allowed, for a factor that is incident but inactive. -/
private theorem reachAvoid_lift {L r : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {u v bad z : W} (ha : H.Adj u v) (hub : u ≠ bad) (hvb : v ≠ bad)
    (hb : H.Adj u bad ∨ H.IsIsolated bad) (hr : r + 2 ≤ L)
    (hz : ReachAvoid H v u r z) : ReachAvoid H u bad (r + 1) z := by
  classical
  obtain ⟨t, hl, hu⟩ := hz
  apply reachAvoid_step ha hub
  refine ⟨t, hl, fun hm => ?_⟩
  rcases hb with hadj | hiso
  · apply reachAvoid_disjoint_of_add (r₂ := 0) hgirth ha hadj hvb (by simpa using hr)
    exact ⟨⟨t.takeUntil bad hm, (t.length_takeUntil_le_length hm).trans hl,
      fun h => hu (t.support_takeUntil_subset_support hm h)⟩, reachAvoid_self hub.symm⟩
  · have he := nil_iff_support_eq.mp (nil_of_isIsolated_of_mem_support hiso hm)
    exact hvb.symm (by simpa [he] using hm)

/-- The meeting vertex splits the connecting path into genuine prefixes of the
two given paths, so its order of vertices on either side is determined. -/
theorem tree_branch_decomposition_takeUntil [DecidableEq W] {L r₁ r₂ : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {u₁ u₂ z : W} (P : H.Walk u₁ u₂) (p₁ : H.Walk u₁ z) (p₂ : H.Walk u₂ z)
    (hP : P.IsPath) (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hl : P.length ≤ r₁) (hl₁ : p₁.length ≤ r₂) (hl₂ : p₂.length ≤ r₂)
    (hr : 2 * max r₁ (2 * r₂) ≤ L) :
    ∃ (w : W) (h₁ : w ∈ p₁.support) (h₂ : w ∈ p₂.support),
      P = (p₁.takeUntil w h₁).append (p₂.takeUntil w h₂).reverse := by
  obtain ⟨w, h₁, h₂, hj⟩ := intersect_prefixes p₁ p₂ hp₁ hp₂
  refine ⟨w, h₁, h₂, path_unique_of_girth hgirth _ _ hP hj (hl.trans (le_max_left ..)) ?_ hr⟩
  rw [length_append, length_reverse]
  have := p₁.length_takeUntil_le_length h₁
  have := p₂.length_takeUntil_le_length h₂
  omega

theorem tree_branch_decomposition {L r₁ r₂ : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {u₁ u₂ z : W} (P : H.Walk u₁ u₂) (p₁ : H.Walk u₁ z) (p₂ : H.Walk u₂ z)
    (hP : P.IsPath) (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hl : P.length ≤ r₁) (hl₁ : p₁.length ≤ r₂) (hl₂ : p₂.length ≤ r₂)
    (hr : 2 * max r₁ (2 * r₂) ≤ L) :
    ∃ (w : W) (q₁ : H.Walk u₁ w) (q₂ : H.Walk u₂ w), P = q₁.append q₂.reverse ∧
      q₁.IsPath ∧ q₂.IsPath ∧ q₁.support ⊆ p₁.support ∧ q₂.support ⊆ p₂.support ∧
      q₁.length ≤ p₁.length ∧ q₂.length ≤ p₂.length := by
  classical
  obtain ⟨w, h₁, h₂, he⟩ := tree_branch_decomposition_takeUntil hgirth P p₁ p₂ hP hp₁ hp₂
    hl hl₁ hl₂ hr
  exact ⟨w, _, _, he, hp₁.takeUntil h₁, hp₂.takeUntil h₂, p₁.support_takeUntil_subset_support h₁,
    p₂.support_takeUntil_subset_support h₂, p₁.length_takeUntil_le_length h₁,
    p₂.length_takeUntil_le_length h₂⟩

/-- Under the girth bound, any path to a vertex of `p` agrees with the prefix of `p`. -/
theorem path_eq_takeUntil_of_girth [DecidableEq W] {L : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {a w z : W} (q : H.Walk a w) (p : H.Walk a z) (hq : q.IsPath) (hp : p.IsPath)
    (hw : w ∈ p.support) (hl : q.length + p.length ≤ L) : q = p.takeUntil w hw :=
  path_unique_of_length_add hgirth hq (hp.takeUntil hw)
    ((Nat.add_le_add_left (p.length_takeUntil_le_length hw) _).trans hl)

theorem path_prefix_step {L : ℕ}
    (hgirth : ∀ {a : W} (c : H.Walk a a), c.IsCycle → L < c.length)
    {a v w z : W} (ha : H.Adj a v) (q' : H.Walk v w) (p : H.Walk a z)
    (hq : (q'.cons ha).IsPath) (hp : p.IsPath) (hs : (q'.cons ha).support ⊆ p.support)
    (hl : (q'.cons ha).length + p.length ≤ L) : ∃ p' : H.Walk v z, p = .cons ha p' := by
  classical
  have hw := hs (q'.cons ha).end_mem_support
  have he := path_eq_takeUntil_of_girth hgirth _ p hq hp hw hl
  refine ⟨q'.append (p.dropUntil w hw), ?_⟩
  rw [← cons_append, he, take_spec]

end Walks

section Branches

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Assignment coordinates in the radius-`r` branch rooted at `u` avoiding `bad`. -/
noncomputable def branchSupp {Q : ℕ} {J : Finset ℕ} (S : Finset (Assign G Q))
    (u bad : Assign G Q ⊕ Factor G Q J) (r : ℕ) : Finset (Assign G Q) := by
  classical
  exact Finset.univ.filter fun z => ReachAvoid (incGraph G Q J S) u bad r (.inl z)

@[simp] theorem mem_branchSupp {Q : ℕ} {J : Finset ℕ} {S : Finset (Assign G Q)}
    {u bad : Assign G Q ⊕ Factor G Q J} {r : ℕ} {z : Assign G Q} :
    z ∈ branchSupp G S u bad r ↔ ReachAvoid (incGraph G Q J S) u bad r (.inl z) := by
  classical
  simp [branchSupp]

theorem branchSupp_mono {Q : ℕ} {J : Finset ℕ} {S : Finset (Assign G Q)}
    {u bad : Assign G Q ⊕ Factor G Q J} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    branchSupp G S u bad r₁ ⊆ branchSupp G S u bad r₂ :=
  fun _ hz => (mem_branchSupp G).2 (reachAvoid_mono hr ((mem_branchSupp G).1 hz))

theorem notMem_branchSupp_self {Q : ℕ} {J : Finset ℕ} {S : Finset (Assign G Q)}
    {v : Assign G Q ⊕ Factor G Q J} {x : Assign G Q} {r : ℕ} :
    x ∉ branchSupp G S v (.inl x) r :=
  fun hx => reachAvoid_avoid ((mem_branchSupp G).1 hx) rfl

private theorem root_mem_branchSupp {Q : ℕ} {J : Finset ℕ} {S : Finset (Assign G Q)}
    (y : Assign G Q) (f : Factor G Q J) (r : ℕ) :
    y ∈ branchSupp G S (.inl y) (.inr f) r :=
  (mem_branchSupp G).2 (reachAvoid_self (by simp))

variable {p : Params} {D : ℕ} {S : Finset (Assign G (p.Q D))}

theorem branchSupp_disjoint_of_adj (hS : IsPrunedGraph G p D S)
    {u v₁ v₂ : Assign G (p.Q D) ⊕ Factor G (p.Q D) p.J} {r : ℕ}
    (h₁ : (incGraph G (p.Q D) p.J S).Adj u v₁) (h₂ : (incGraph G (p.Q D) p.J S).Adj u v₂)
    (hne : v₁ ≠ v₂) (hr : 2 * r + 2 ≤ p.T) :
    Disjoint (branchSupp G S v₁ u r) (branchSupp G S v₂ u r) := by
  refine Finset.disjoint_left.mpr fun z hz₁ hz₂ => ?_
  exact reachAvoid_disjoint_of_girth (incGraph_no_short_cycle G hS) h₁ h₂ hne hr (.inl z)
    ⟨(mem_branchSupp G).1 hz₁, (mem_branchSupp G).1 hz₂⟩

theorem branchSupp_child_subset_factor (hS : IsPrunedGraph G p D S)
    {x y : Assign G (p.Q D)} {h : Factor G (p.Q D) p.J} {r : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hne : y ≠ x) (ha : factorActive G S h)
    (hmx : meets G x h) (hmy : meets G y h) (hr : r + 2 ≤ p.T) :
    branchSupp G S (.inl y) (.inr h) r ⊆ branchSupp G S (.inr h) (.inl x) (r + 1) := by
  intro z hz
  apply (mem_branchSupp G).2
  exact reachAvoid_lift (incGraph_no_short_cycle G hS) (v := .inl y) ⟨hy, ha, hmy⟩
    (by simp) (by simpa using hne) (.inl ⟨hx, ha, hmx⟩) hr ((mem_branchSupp G).1 hz)

theorem branchSupp_grandchild_subset (hS : IsPrunedGraph G p D S)
    {y z : Assign G (p.Q D)} {f h : Factor G (p.Q D) p.J} {r : ℕ}
    (hy : y ∈ S) (hfy : meets G y f) (ha : factorActive G S h) (hhy : meets G y h)
    (hhf : h ≠ f) (hz : z ∈ S) (hzy : z ≠ y) (hhz : meets G z h) (hr : r + 3 ≤ p.T) :
    branchSupp G S (.inl z) (.inr h) r ⊆ branchSupp G S (.inl y) (.inr f) (r + 2) := by
  have hsub := branchSupp_child_subset_factor G hS hy hz hzy ha hhy hhz (r := r) (by omega)
  have hf : (incGraph G (p.Q D) p.J S).Adj (.inl y) (.inr f) ∨
      (incGraph G (p.Q D) p.J S).IsIsolated (.inr f) := by
    by_cases hf : factorActive G S f
    · exact Or.inl ⟨hy, hf, hfy⟩
    · exact Or.inr fun v hv => by
        cases v with
        | inl x => exact hf hv.2.1
        | inr g => exact hv
  intro x hx
  exact (mem_branchSupp G).2 (reachAvoid_lift (incGraph_no_short_cycle G hS)
    (v := .inr h) ⟨hy, ha, hhy⟩ (by simp) (by simpa using hhf) hf hr
    ((mem_branchSupp G).1 (hsub hx)))

theorem two_mul_R_add_four_le_T (p : Params) : 2 * p.R + 4 ≤ p.T := by
  unfold Params.T Params.t
  omega

/-! ## Dependence on the assignment tapes in each branch -/

omit [Fintype V] [DecidableRel G.Adj] in
private theorem signals_congr_of_earlier {Q R : ℕ} {J : Finset ℕ} {A : Finset (Assign G Q)}
    {r₁ r₂ : Assign G Q → Option (Fin R)} {w₁ w₂ : Assign G Q → Factor G Q J → ℕ → Bool}
    {y : Assign G Q} {h : Factor G Q J} {i : Fin R} (hy : r₁ y = r₂ y)
    (hw : ∀ s : Fin R, s.val < i.val → w₁ y h s.val = w₂ y h s.val) :
    signalsOf G A r₁ w₁ y h i ↔ signalsOf G A r₂ w₂ y h i := by
  unfold signalsOf
  rw [hy]
  refine and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ Iff.rfl
  exact exists_congr fun s => and_congr_right fun hs => by rw [hw s hs]

omit [Fintype V] [DecidableRel G.Adj] in
/-- A factor queries only signals of its other incident assignments. Activity
puts every member of a cycle factor in the pruned set. -/
private theorem passes_congr_of_signals {Q R : ℕ} {J : Finset ℕ} {A : Finset (Assign G Q)}
    {r₁ r₂ : Assign G Q → Option (Fin R)} {w₁ w₂ : Assign G Q → Factor G Q J → ℕ → Bool}
    {x : Assign G Q} {h : Factor G Q J} {i : Fin R} (ha : factorActive G A h)
    (hs : ∀ y ∈ A, y ≠ x → meets G y h →
      (signalsOf G A r₁ w₁ y h i ↔ signalsOf G A r₂ w₂ y h i)) :
    factorPassesOf G A r₁ w₁ h x i ↔ factorPassesOf G A r₂ w₂ h x i := by
  cases h with
  | inl res =>
    exact forall_congr' fun y => forall_congr' fun hy => forall_congr' fun hne =>
      forall_congr' fun hm => not_congr (hs y hy hne hm)
  | inr cyc =>
    exact exists_congr fun y => and_congr_right fun hm =>
      and_congr_right fun hne => not_congr (hs y (ha hm) hne hm)

theorem willing_dependsOn_branchSupp (hS : IsPrunedGraph G p D S)
    {y : Assign G (p.Q D)} {f : Factor G (p.Q D) p.J} {i : ℕ}
    (hy : y ∈ S) (hm : meets G y f) (hi : i < p.R) :
    AECC.ProbTools.DependsOn (fun rk : Assign G (p.Q D) → Option (Fin p.R) × (Fin p.R → Bool) =>
      willing G S (fun z => (rk z).1) (fun z => (rk z).2) y f i)
      (branchSupp G S (.inl y) (.inr f) (2 * i + 2)) := by
  induction i using Nat.strong_induction_on generalizing y f with
  | h i ih =>
    intro rk₁ rk₂ agree
    have hey := agree y (root_mem_branchSupp G y f _)
    dsimp only
    rw [Bool.eq_iff_iff, willing_eq_unfold, willing_eq_unfold]
    apply exists_congr
    intro hi'
    simp only [hy, hm, true_and, hey]
    refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun h =>
      forall_congr' fun ha => forall_congr' fun hmy => forall_congr' fun hhf => ?_
    apply passes_congr_of_signals G ha
    intro z hz hzy hmz
    have hrad : 2 * i + 3 ≤ p.T := by
      have := two_mul_R_add_four_le_T p
      omega
    have sub := branchSupp_grandchild_subset G hS hy hm ha hmy hhf hz hzy hmz
      (r := 2 * i) hrad
    apply signals_congr_of_earlier G (congrArg Prod.fst (agree z (sub (root_mem_branchSupp G z h _))))
    intro s hs
    change s.val < i at hs
    exact ih s.val hs hz hmz s.isLt rk₁ rk₂ fun a hmem =>
      agree a (sub (branchSupp_mono G (by omega : 2 * s.val + 2 ≤ 2 * i) hmem))

theorem signalsOf_dependsOn_branchSupp (hS : IsPrunedGraph G p D S)
    {y : Assign G (p.Q D)} {h : Factor G (p.Q D) p.J}
    (hy : y ∈ S) (hm : meets G y h) (i : Fin p.R) :
    EventDependsOn {rk : Assign G (p.Q D) → Option (Fin p.R) × (Fin p.R → Bool) |
      signalsOf G S (fun z => (rk z).1)
        (willing G S (fun z => (rk z).1) (fun z => (rk z).2)) y h i}
      (branchSupp G S (.inl y) (.inr h) (2 * i.val)) := by
  intro rk₁ rk₂ agree
  apply signals_congr_of_earlier G (congrArg Prod.fst (agree y (root_mem_branchSupp G y h _)))
  intro s hs
  exact willing_dependsOn_branchSupp G hS hy hm s.isLt rk₁ rk₂ fun z hz =>
    agree z (branchSupp_mono G (by omega : 2 * s.val + 2 ≤ 2 * i.val) hz)

theorem factorPassesOf_dependsOn_branchSupp (hS : IsPrunedGraph G p D S)
    {x : Assign G (p.Q D)} {h : Factor G (p.Q D) p.J}
    (hx : x ∈ S) (hh : h ∈ activeFactorsAt G S x) (i : Fin p.R) :
    EventDependsOn {rk : Assign G (p.Q D) → Option (Fin p.R) × (Fin p.R → Bool) |
      factorPassesOf G S (fun z => (rk z).1)
        (willing G S (fun z => (rk z).1) (fun z => (rk z).2)) h x i}
      (branchSupp G S (.inr h) (.inl x) (2 * i.val + 1)) := by
  classical
  obtain ⟨ha, hmx⟩ : factorActive G S h ∧ meets G x h := (Finset.mem_filter.mp hh).2
  intro rk₁ rk₂ agree
  apply passes_congr_of_signals G ha
  intro y hy hne hmy
  apply signalsOf_dependsOn_branchSupp G hS hy hmy i rk₁ rk₂
  intro z hz
  have hrad : 2 * i.val + 2 ≤ p.T := by
    have := two_mul_R_add_four_le_T p
    have := i.isLt
    omega
  exact agree z (branchSupp_child_subset_factor G hS hx hy hne ha hmx hmy hrad hz)

theorem selectedAt_dependsOn_branchSupp (hS : IsPrunedGraph G p D S)
    {x : Assign G (p.Q D)} (hx : x ∈ S) (i : Fin p.R) :
    EventDependsOn {rk : Assign G (p.Q D) → Option (Fin p.R) × (Fin p.R → Bool) |
      selectedAt G p.J S (fun z => (rk z).1) (fun z => (rk z).2) x i}
      (insert x ((activeFactorsAt (J := p.J) G S x).biUnion fun h =>
        branchSupp G S (.inr h) (.inl x) (2 * i.val + 1))) := by
  classical
  intro rk₁ rk₂ agree
  have hex := agree x (Finset.mem_insert_self ..)
  simp only [Set.mem_ofPred_eq, selectedAt, hex, hx, true_and]
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun h =>
    forall_congr' fun ha => forall_congr' fun hm => ?_
  have hh : h ∈ activeFactorsAt G S x := by simp [activeFactorsAt, ha, hm]
  exact factorPassesOf_dependsOn_branchSupp G hS hx hh i rk₁ rk₂ fun z hz =>
    agree z (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨h, hh, hz⟩))

end Branches

end AECC.TreeNibble
