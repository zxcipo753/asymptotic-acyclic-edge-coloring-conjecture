import AECC.Defs
import AECC.ProbTools
import AECC.IncidencePruning.Locality
import AECC.IncidencePruning.CycleCount
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# Witness Tree-Attachment Bound and Lemma 3 Short-Cycle Tail

Implements Paper Section 2.1 (Eq. (5) and lines 250–316):
* Fresh-step cycle exclusion (`singleton_fresh_*_preserves`, `cyc_fresh_preserves`).
* Transcript extraction (`shortIncCycle_exists_validTranscript`).
* Backward counting induction / Eq. (5) (`witness_sum_le`, `witness_step_le_inv_sqrt_D`).
* Greedy `k`-witness chain tail bound (`shortIncCycle_tail_exp_le`).
-/

namespace AECC.IncidencePruning

open scoped BigOperators

section FreshExclusion

variable {V : Type*} (G : SimpleGraph V)

/-- Colors appearing in an assignment finset `S`. -/
noncomputable def usedColors [DecidableEq V] {Q : ℕ}
    (S : Finset (Assign G Q)) : Finset (Fin Q) :=
  S.image Prod.snd

lemma card_usedColors_le [DecidableEq V] {Q : ℕ} (S : Finset (Assign G Q)) :
    (usedColors G S).card ≤ S.card :=
  Finset.card_image_le

lemma mem_usedColors_of_mem [DecidableEq V] {Q : ℕ} {S : Finset (Assign G Q)}
    {x : Assign G Q} (hx : x ∈ S) : x.2 ∈ usedColors G S :=
  Finset.mem_image_of_mem _ hx

/-- Vertices appearing in edges of an assignment finset `S`. -/
noncomputable def usedVerts [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {Q : ℕ}
    (S : Finset (Assign G Q)) : Finset V :=
  S.biUnion fun x => (x.1 : Sym2 V).toFinset

lemma mem_usedVerts_of_mem [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {Q : ℕ}
    {S : Finset (Assign G Q)} {x : Assign G Q} (hx : x ∈ S) {v : V} (hv : v ∈ (x.1 : Sym2 V)) :
    v ∈ usedVerts G S := by
  refine Finset.mem_biUnion.2 ⟨x, hx, ?_⟩
  simpa [Sym2.mem_toFinset] using hv

lemma card_usedVerts_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {Q : ℕ}
    (S : Finset (Assign G Q)) : (usedVerts G S).card ≤ 2 * S.card := by
  calc
    (usedVerts G S).card ≤ ∑ x ∈ S, ((x.1 : Sym2 V).toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, 2 := Finset.sum_le_sum fun x _ => by
      refine Sym2.ind (fun a b => ?_) (x.1 : Sym2 V)
      have hsub : s(a, b).toFinset ⊆ ({a, b} : Finset V) := by
        intro v hv
        simp only [Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
        exact hv
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    _ = 2 * S.card := by simp [mul_comm]

/-- Vertex `u` lies on some simple cycle in graph `G'`. -/
def HasCycleAt {α : Type*} (G' : SimpleGraph α) (u : α) : Prop :=
  ∃ p : G'.Walk u u, p.IsCycle

lemma hasCycleAt_of_onShortIncCycle [DecidableEq V] {Q : ℕ} {J : Finset ℕ}
    {S : Finset (Assign G Q)}
    {T : ℕ} {x : Assign G Q} (h : OnShortIncCycle G Q J S T x) :
    HasCycleAt (incGraph G Q J S) (.inl x) :=
  let ⟨p, hp, _⟩ := h
  ⟨p, hp⟩

private lemma walk_getVert_one {α : Type*} {G' : SimpleGraph α} {u w : α} :
    ∀ {p : G'.Walk u w}, ¬ p.Nil → p.getVert 1 = p.snd
  | .nil, h => absurd .nil h
  | .cons _ _, _ => rfl

private lemma mem_support_of_mem_edges_sym2 {α : Type*} {G' : SimpleGraph α} :
    ∀ {u v : α} (w : G'.Walk u v) {e : Sym2 α}, e ∈ w.edges → ∀ {x : α}, x ∈ e → x ∈ w.support
  | _, _, .nil, _, he, _, _ => by simp at he
  | _, _, .cons _ q, e, he, x, hx => by
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with rfl | he'
    · rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · exact SimpleGraph.Walk.start_mem_support _
      · exact List.mem_cons_of_mem _ q.start_mem_support
    · exact List.mem_cons_of_mem _ (mem_support_of_mem_edges_sym2 q he' hx)

/-- Every vertex on a cycle has two distinct cycle neighbors, each having another neighbor. -/
private lemma exists_two_cycle_neighbors_with_deg {α : Type*} {G' : SimpleGraph α}
    {v₀ : α} {σ : G'.Walk v₀ v₀} (hσ : σ.IsCycle) {u : α} (hu : u ∈ σ.support) :
    ∃ y₁ y₂ : α, y₁ ≠ y₂ ∧ G'.Adj u y₁ ∧ G'.Adj u y₂ ∧
      y₁ ∈ σ.support ∧ y₂ ∈ σ.support ∧
      (∃ z₁ ≠ u, G'.Adj y₁ z₁) ∧ (∃ z₂ ≠ u, G'.Adj y₂ z₂) := by
  classical
  let q := σ.rotate u hu
  have hq : q.IsCycle := hσ.rotate hu
  have hlen : 3 ≤ q.length := hq.three_le_length
  have hne := hq.snd_ne_penultimate
  have hnot_nil : ¬ q.Nil := by
    intro h
    have h0 := h.length_eq_zero
    omega
  have hadj1 : G'.Adj u q.snd := q.adj_snd hnot_nil
  have hadj2 : G'.Adj u q.penultimate := (q.adj_penultimate hnot_nil).symm
  have hsup1 : q.snd ∈ σ.support := by
    have h0len : 0 < q.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
    have hed0 : s(u, q.snd) ∈ q.edges := by
      have hg := q.getElem_edges h0len
      rw [SimpleGraph.Walk.getVert_zero, walk_getVert_one hnot_nil] at hg
      rw [← hg]
      exact List.getElem_mem h0len
    exact mem_support_of_mem_edges_sym2 σ ((σ.rotate_edges u hu).mem_iff.1 hed0)
      (Sym2.mem_mk_right _ _)
  have hsup2 : q.penultimate ∈ σ.support := by
    have hklen : q.length - 1 < q.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
    have hed_last : s(q.penultimate, u) ∈ q.edges := by
      have hg := q.getElem_edges hklen
      have hpen : q.getVert (q.length - 1) = q.penultimate := rfl
      have hend : q.getVert (q.length - 1 + 1) = u := by
        have : q.length - 1 + 1 = q.length := by omega
        rw [this]
        exact q.getVert_length
      rw [hpen, hend] at hg
      rw [← hg]
      exact List.getElem_mem hklen
    exact mem_support_of_mem_edges_sym2 σ ((σ.rotate_edges u hu).mem_iff.1 hed_last)
      (Sym2.mem_mk_left _ _)
  have hget2_ne : q.getVert 2 ≠ u := by
    intro heq
    have h := (hq.getVert_endpoint_iff (i := 2) (by omega)).1 heq
    omega
  have hget2_adj : G'.Adj q.snd (q.getVert 2) := by
    rw [← walk_getVert_one hnot_nil]
    exact q.adj_getVert_succ (by omega)
  have hget_prev_ne : q.getVert (q.length - 2) ≠ u := by
    intro heq
    have h := (hq.getVert_endpoint_iff (i := q.length - 2) (by omega)).1 heq
    omega
  have hget_prev_adj : G'.Adj q.penultimate (q.getVert (q.length - 2)) := by
    have hp : q.penultimate = q.getVert (q.length - 1) := rfl
    rw [hp]
    have hsub : q.length - 1 = (q.length - 2) + 1 := by omega
    rw [hsub]
    exact (q.adj_getVert_succ (i := q.length - 2) (by omega)).symm
  exact ⟨q.snd, q.penultimate, hne, hadj1, hadj2, hsup1, hsup2,
    ⟨q.getVert 2, hget2_ne, hget2_adj⟩, ⟨q.getVert (q.length - 2), hget_prev_ne, hget_prev_adj⟩⟩

private lemma not_hasCycleAt_of_unique_link {α : Type*} {G' : SimpleGraph α} (u : α)
    (huniq : ∀ y₁ y₂ : α, G'.Adj u y₁ → G'.Adj u y₂ →
      (∃ z₁ ≠ u, G'.Adj y₁ z₁) → (∃ z₂ ≠ u, G'.Adj y₂ z₂) → y₁ = y₂) :
    ¬ HasCycleAt G' u := by
  rintro ⟨σ, hσ⟩
  obtain ⟨y₁, y₂, hne, hadj1, hadj2, _, _, hz1, hz2⟩ :=
    exists_two_cycle_neighbors_with_deg hσ (σ.start_mem_support)
  exact hne (huniq y₁ y₂ hadj1 hadj2 hz1 hz2)

private lemma not_mem_support_of_unique_link {α : Type*} {G' : SimpleGraph α}
    {u : α} {σ : G'.Walk u u} (hσ : σ.IsCycle) (y : α)
    (huniq : ∀ y₁ y₂ : α, G'.Adj y y₁ → G'.Adj y y₂ →
      (∃ z₁ ≠ y, G'.Adj y₁ z₁) → (∃ z₂ ≠ y, G'.Adj y₂ z₂) → y₁ = y₂) :
    y ∉ σ.support := by
  intro hy
  obtain ⟨y₁, y₂, hne, hadj1, hadj2, _, _, hz1, hz2⟩ :=
    exists_two_cycle_neighbors_with_deg hσ hy
  exact hne (huniq y₁ y₂ hadj1 hadj2 hz1 hz2)

/-- Lifts a walk in `incGraph ... S'` into `incGraph ... S` whenever all assignments and
cycle factors along its support belong to `S`. -/
private lemma isCycle_of_subgraph {α : Type*} {G₁ G₂ : SimpleGraph α}
    (P : α → Prop) (hsub : ∀ a b, G₂.Adj a b → P a → P b → G₁.Adj a b)
    {u : α} {σ : G₂.Walk u u} (hσ : σ.IsCycle) (hw : ∀ x ∈ σ.support, P x) :
    HasCycleAt G₁ u := by
  have hwalk : ∀ {a b : α} (w : G₂.Walk a b), (∀ x ∈ w.support, P x) →
      ∃ w₀ : G₁.Walk a b, w₀.support = w.support ∧ w₀.edges = w.edges := by
    intro a b w hwp
    induction w with
    | nil => exact ⟨.nil, rfl, rfl⟩
    | @cons x y z hadj q ih =>
      have hPx : P x := hwp x (SimpleGraph.Walk.start_mem_support _)
      have hqP : ∀ v ∈ q.support, P v := fun v hv =>
        hwp v (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hv)
      have hPy : P y := hqP y q.start_mem_support
      obtain ⟨q₀, hsup, hed⟩ := ih hqP
      exact ⟨.cons (hsub x y hadj hPx hPy) q₀,
        by simp [SimpleGraph.Walk.support_cons, hsup],
        by simp [SimpleGraph.Walk.edges_cons, hed]⟩
  obtain ⟨σ₀, hsup, hed⟩ := hwalk σ hw
  refine ⟨σ₀, ?_⟩
  rw [SimpleGraph.Walk.isCycle_def] at hσ ⊢
  refine ⟨?_, ?_, ?_⟩
  · rw [SimpleGraph.Walk.isTrail_def, hed]
    exact hσ.1.edges_nodup
  · intro hnil
    have hed0 : σ.edges = [] := by
      rw [← hed, hnil]
      exact SimpleGraph.Walk.edges_nil
    have hnil' : σ.Nil := SimpleGraph.Walk.edges_eq_nil.1 hed0
    exact hσ.2.1 hnil'.eq_nil
  · rw [hsup]
    exact hσ.2.2

private def ActiveIn [DecidableEq V] {Q : ℕ} {J : Finset ℕ} (S : Finset (Assign G Q)) :
    Assign G Q ⊕ Factor G Q J → Prop
  | .inl x => x ∈ S
  | .inr (.inl _) => True
  | .inr (.inr cyc) => cyc.1 ⊆ S

private lemma incGraph_adj_of_active [DecidableEq V] {Q : ℕ} {J : Finset ℕ}
    {S S' : Finset (Assign G Q)}
    {a b : Assign G Q ⊕ Factor G Q J}
    (hadj : (incGraph G Q J S').Adj a b)
    (ha : ActiveIn G S a) (hb : ActiveIn G S b) :
    (incGraph G Q J S).Adj a b := by
  cases a with
  | inl x =>
    cases b with
    | inl _ => simp [incGraph] at hadj
    | inr f =>
      refine ⟨ha, ?_, hadj.2.2⟩
      cases f with
      | inl _ => trivial
      | inr cyc => exact hb
  | inr f =>
    cases b with
    | inl x =>
      refine ⟨hb, ?_, hadj.2.2⟩
      cases f with
      | inl _ => trivial
      | inr cyc => exact ha
    | inr _ => simp [incGraph] at hadj

private lemma incGraph_hasCycleAt_of_avoid [DecidableEq V] {Q : ℕ} {J : Finset ℕ}
    {S S' : Finset (Assign G Q)} {z₀ : Assign G Q}
    {σ : (incGraph G Q J S').Walk (.inl z₀) (.inl z₀)} (hσ : σ.IsCycle)
    (hy : ∀ y : Assign G Q, .inl y ∈ σ.support → y ∈ S)
    (hcyc : ∀ cyc : AltCycleFactor G Q J, .inr (.inr cyc) ∈ σ.support → cyc.1 ⊆ S) :
    HasCycleAt (incGraph G Q J S) (.inl z₀) := by
  refine isCycle_of_subgraph (ActiveIn G S) (fun a b hadj ha hb =>
    incGraph_adj_of_active G hadj ha hb) hσ ?_
  intro u hu
  cases u with
  | inl y => exact hy y hu
  | inr f =>
    cases f with
    | inl _ => trivial
    | inr cyc => exact hcyc cyc hu

private lemma chainSym2_mem_edgeSet :
    ∀ {l : List V}, l.IsChain G.Adj → ∀ e ∈ chainSym2 l, e ∈ G.edgeSet
  | [], _, _, h => by simp [chainSym2] at h
  | [_], _, _, h => by simp [chainSym2] at h
  | a :: b :: rest, hch, e, he => by
    rw [List.isChain_cons_cons] at hch
    simp only [chainSym2, List.mem_cons] at he
    rcases he with rfl | he'
    · exact G.mem_edgeSet.2 hch.1
    · exact chainSym2_mem_edgeSet hch.2 e he'

private lemma chainSym2_nodup_of_nodup {a₀ : V} :
    ∀ {l : List V}, l.Nodup → 4 ≤ l.length → l.head? = some a₀ →
      (chainSym2 (l ++ [a₀])).Nodup := by
  intro l hnodup hlen hhead
  have hc_len : (chainSym2 (l ++ [a₀])).length = l.length := by
    rw [length_chainSym2, List.length_append, List.length_singleton]
    omega
  have hl2 : 2 ≤ (l ++ [a₀]).length := by
    rw [List.length_append, List.length_singleton]
    omega
  rw [List.nodup_iff_injective_get]
  intro i₁ i₂ heq
  have hi1 : i₁.1 < l.length := by rw [← hc_len]; exact i₁.2
  have hi2 : i₂.1 < l.length := by rw [← hc_len]; exact i₂.2
  have hg1 : (chainSym2 (l ++ [a₀]))[i₁.1]'i₁.2 =
      s((l ++ [a₀])[i₁.1]'(by simp; omega), (l ++ [a₀])[i₁.1 + 1]'(by simp; omega)) :=
    chainSym2_getElem hl2 (by simp; omega)
  have hg2 : (chainSym2 (l ++ [a₀]))[i₂.1]'i₂.2 =
      s((l ++ [a₀])[i₂.1]'(by simp; omega), (l ++ [a₀])[i₂.1 + 1]'(by simp; omega)) :=
    chainSym2_getElem hl2 (by simp; omega)
  simp only [List.get_eq_getElem] at heq
  rw [hg1, hg2, Sym2.eq_iff] at heq
  have h0eq : l[0]'(by omega) = a₀ := by
    cases l with
    | nil => simp at hlen
    | cons x _ => simpa using hhead
  rcases heq with ⟨ha, _⟩ | ⟨ha, hb⟩
  · have ha' : l[i₁.1]'hi1 = l[i₂.1]'hi2 := by
      simpa [List.getElem_append_left hi1, List.getElem_append_left hi2] using ha
    have hfin : (⟨i₁.1, hi1⟩ : Fin l.length) = ⟨i₂.1, hi2⟩ :=
      (List.nodup_iff_injective_get.1 hnodup) (by simpa using ha')
    have hval : i₁.1 = i₂.1 := Fin.mk.inj hfin
    exact Fin.ext hval
  · exfalso
    have ha_lhs : (l ++ [a₀])[i₁.1]'(by simp; omega) = l[i₁.1]'hi1 :=
      List.getElem_append_left hi1
    have hb_rhs : (l ++ [a₀])[i₂.1]'(by simp; omega) = l[i₂.1]'hi2 :=
      List.getElem_append_left hi2
    rw [ha_lhs] at ha
    rw [hb_rhs] at hb
    by_cases h2 : i₂.1 + 1 < l.length
    · rw [List.getElem_append_left h2] at ha
      have hfin1 : (⟨i₁.1, hi1⟩ : Fin l.length) = ⟨i₂.1 + 1, h2⟩ :=
        (List.nodup_iff_injective_get.1 hnodup) (by simpa using ha)
      have hidx1 : i₁.1 = i₂.1 + 1 := congrArg Fin.val hfin1
      by_cases h1 : i₁.1 + 1 < l.length
      · rw [List.getElem_append_left h1] at hb
        have hfin2 : (⟨i₁.1 + 1, h1⟩ : Fin l.length) = ⟨i₂.1, hi2⟩ :=
          (List.nodup_iff_injective_get.1 hnodup) (by simpa using hb)
        have hidx2 : i₁.1 + 1 = i₂.1 := congrArg Fin.val hfin2
        omega
      · have hi1_eq : i₁.1 + 1 = l.length := by omega
        have hlast1 : (l ++ [a₀])[i₁.1 + 1]'(by simp; omega) = l[0]'(by omega) := by
          rw [List.getElem_append_right (by omega)]
          have hsub : i₁.1 + 1 - l.length = 0 := by omega
          simp [hsub, h0eq]
        rw [hlast1] at hb
        have hfin2 : (⟨0, by omega⟩ : Fin l.length) = ⟨i₂.1, hi2⟩ :=
          (List.nodup_iff_injective_get.1 hnodup) (by simpa using hb)
        have hidx2 : 0 = i₂.1 := congrArg Fin.val hfin2
        omega
    · have hi2_eq : i₂.1 + 1 = l.length := by omega
      have hlast2 : (l ++ [a₀])[i₂.1 + 1]'(by simp; omega) = l[0]'(by omega) := by
        rw [List.getElem_append_right (by omega)]
        have hsub : i₂.1 + 1 - l.length = 0 := by omega
        simp [hsub, h0eq]
      rw [hlast2] at ha
      have hfin1 : (⟨i₁.1, hi1⟩ : Fin l.length) = ⟨0, by omega⟩ :=
        (List.nodup_iff_injective_get.1 hnodup) (by simpa using ha)
      have hi1_0 : i₁.1 = 0 := congrArg Fin.val hfin1
      have h1lt : i₁.1 + 1 < l.length := by omega
      rw [List.getElem_append_left h1lt] at hb
      have hfin2 : (⟨i₁.1 + 1, h1lt⟩ : Fin l.length) = ⟨i₂.1, hi2⟩ :=
        (List.nodup_iff_injective_get.1 hnodup) (by simpa using hb)
      have hi2_1 : i₁.1 + 1 = i₂.1 := congrArg Fin.val hfin2
      omega

lemma altCycleFactor_card_even_ge4 [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {J : Finset ℕ} (hJ_even : ∀ j ∈ J, Even j) (cyc : AltCycleFactor G Q J) :
    Even cyc.1.card ∧ 4 ≤ cyc.1.card := by
  rcases cyc.2 with ⟨u, q, c₁, c₂, hq_cyc, hq_lenJ, hc₁₂, hEq⟩
  have hev := hJ_even q.length hq_lenJ
  have hlen3 : 3 ≤ q.length := hq_cyc.three_le_length
  have hcard : cyc.1.card = q.length := by
    rw [hEq]
    exact card_altCycleAssigns_of_isCycle G hq_cyc c₁ c₂
  rw [hcard]
  exact ⟨hev, by obtain ⟨k, hk⟩ := hev; omega⟩

lemma no_altCycle_at_fresh_color [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {J : Finset ℕ} (hJ_even : ∀ j ∈ J, Even j)
    {S : Finset (Assign G Q)} {x : Assign G Q} (_hx : x ∉ S) (hc : x.2 ∉ usedColors G S)
    {cyc : AltCycleFactor G Q J} (hxcyc : x ∈ cyc.1) : ¬ cyc.1 ⊆ insert x S := by
  intro hsub
  obtain ⟨_, hj4⟩ := altCycleFactor_card_even_ge4 G hJ_even cyc
  obtain ⟨c', vs, _, hvs_len, _, hvs_chain, hedges_nodup, ⟨rest, hvs_eq⟩, hcyc_eq⟩ :=
    exists_oriented_cycle_of_mem_altCycleFactor G hJ_even cyc hxcyc
  let a₀ := (dirEdge G x.1).1
  let es := chainSym2 (vs ++ [a₀])
  have hes_len : es.length = cyc.1.card := by
    dsimp [es]
    rw [length_chainSym2, List.length_append, List.length_singleton, hvs_len]
    omega
  have h0lt : 0 < es.length := by rw [hes_len]; omega
  have h2lt : 2 < es.length := by rw [hes_len]; omega
  let e2 : Sym2 V := es.get ⟨2, h2lt⟩
  have he2_edge : e2 ∈ G.edgeSet :=
    chainSym2_mem_edgeSet G hvs_chain e2 (List.get_mem es ⟨2, h2lt⟩)
  let y₂ : Assign G Q := (⟨e2, he2_edge⟩, x.2)
  have hy₂_cyc : y₂ ∈ cyc.1 := by
    rw [hcyc_eq, mem_sym2AltAssigns_iff]
    refine ⟨⟨2, by change 2 < es.length; exact h2lt⟩, he2_edge, Prod.ext (Subtype.ext ?_) ?_⟩
    · dsimp only [y₂, e2, es, a₀]
    · simp [y₂]
  have he0_eq : es.get ⟨0, h0lt⟩ = (x.1 : Sym2 V) := by
    have hvs_len2 : 2 ≤ (vs ++ [a₀]).length := by rw [hvs_eq]; simp
    have hget := chainSym2_getElem hvs_len2 (i := 0) (by rw [hvs_eq]; simp)
    simp only [List.get_eq_getElem, es]
    rw [hget]
    have hp0 : (vs ++ [a₀])[0]'(by rw [hvs_eq]; simp) = a₀ := by simp [hvs_eq, a₀]
    have hp1 : (vs ++ [a₀])[1]'(by rw [hvs_eq]; simp) = (dirEdge G x.1).2 := by simp [hvs_eq]
    rw [hp0, hp1, ← dirEdge_eq G x.1]
  have hy₂_ne : y₂ ≠ x := by
    intro heq
    have hfst : es.get ⟨2, h2lt⟩ = es.get ⟨0, h0lt⟩ := by
      have := congrArg (fun z : Assign G Q => (z.1 : Sym2 V)) heq
      dsimp only [y₂, e2] at this
      exact this.trans he0_eq.symm
    have hfin := (List.nodup_iff_injective_get.1 hedges_nodup) hfst
    have hval : (2 : ℕ) = 0 := Fin.ext_iff.1 hfin
    omega
  have hy₂_S : y₂ ∈ S := by
    have := hsub hy₂_cyc
    rw [Finset.mem_insert] at this
    exact this.resolve_left hy₂_ne
  have hy₂_col : y₂.2 = x.2 := rfl
  exact hc (hy₂_col ▸ mem_usedColors_of_mem G hy₂_S)

lemma no_altCycle_at_fresh_vert [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {J : Finset ℕ} (hJ_even : ∀ j ∈ J, Even j)
    {S : Finset (Assign G Q)} {x : Assign G Q} (_hx : x ∉ S)
    {w : V} (hwx : w ∈ (x.1 : Sym2 V)) (hw : w ∉ usedVerts G S)
    {cyc : AltCycleFactor G Q J} (hxcyc : x ∈ cyc.1) : ¬ cyc.1 ⊆ insert x S := by
  intro hsub
  obtain ⟨_, hj4⟩ := altCycleFactor_card_even_ge4 G hJ_even cyc
  obtain ⟨c', vs, _, hvs_len, _, hvs_chain, hedges_nodup, ⟨rest, hvs_eq⟩, hcyc_eq⟩ :=
    exists_oriented_cycle_of_mem_altCycleFactor G hJ_even cyc hxcyc
  let a₀ := (dirEdge G x.1).1
  let b₀ := (dirEdge G x.1).2
  let es := chainSym2 (vs ++ [a₀])
  have hes_len : es.length = cyc.1.card := by
    dsimp [es]
    rw [length_chainSym2, List.length_append, List.length_singleton, hvs_len]
    omega
  have h0lt : 0 < es.length := by rw [hes_len]; omega
  have he0_eq : es.get ⟨0, h0lt⟩ = (x.1 : Sym2 V) := by
    have hvs_len2 : 2 ≤ (vs ++ [a₀]).length := by rw [hvs_eq]; simp
    have hget := chainSym2_getElem hvs_len2 (i := 0) (by rw [hvs_eq]; simp)
    simp only [List.get_eq_getElem, es]
    rw [hget]
    have hp0 : (vs ++ [a₀])[0]'(by rw [hvs_eq]; simp) = a₀ := by simp [hvs_eq, a₀]
    have hp1 : (vs ++ [a₀])[1]'(by rw [hvs_eq]; simp) = b₀ := by simp [hvs_eq, b₀]
    rw [hp0, hp1, ← dirEdge_eq G x.1]
  have hwa_or_b : w = a₀ ∨ w = b₀ := by
    rw [dirEdge_eq G x.1, Sym2.mem_iff] at hwx
    exact hwx
  have hpick : ∃ i : Fin es.length, i ≠ ⟨0, h0lt⟩ ∧ w ∈ es.get i := by
    rcases hwa_or_b with rfl | rfl
    · have hj_lt : es.length - 1 < es.length := by rw [hes_len]; omega
      refine ⟨⟨es.length - 1, hj_lt⟩, fun h => by
        have hval : es.length - 1 = 0 := Fin.ext_iff.1 h
        rw [hes_len] at hval; omega, ?_⟩
      have hl2 : 2 ≤ (vs ++ [a₀]).length := by rw [hvs_eq]; simp
      have hlen_app : (vs ++ [a₀]).length = es.length + 1 := by
        rw [List.length_append, List.length_singleton, hvs_len, hes_len]
      have hget := chainSym2_getElem hl2 (i := es.length - 1) (by rw [hlen_app]; omega)
      simp only [List.get_eq_getElem, es]
      rw [hget]
      have hlast : (vs ++ [a₀])[es.length - 1 + 1]'(by rw [hlen_app]; omega) = a₀ := by
        have hid : es.length - 1 + 1 = vs.length := by rw [hvs_len, hes_len]; omega
        rw [List.getElem_append_right (by omega)]
        simp [hid]
      rw [hlast]
      exact Sym2.mem_mk_right _ _
    · have h1lt : 1 < es.length := by rw [hes_len]; omega
      refine ⟨⟨1, h1lt⟩, fun h => by have hval : (1 : ℕ) = 0 := Fin.ext_iff.1 h; omega, ?_⟩
      have hl2 : 2 ≤ (vs ++ [a₀]).length := by rw [hvs_eq]; simp
      have hlen_app : (vs ++ [a₀]).length = es.length + 1 := by
        rw [List.length_append, List.length_singleton, hvs_len, hes_len]
      have hget := chainSym2_getElem hl2 (i := 1) (by rw [hlen_app]; omega)
      simp only [List.get_eq_getElem, es]
      rw [hget]
      have hp1 : (vs ++ [a₀])[1]'(by rw [hlen_app]; omega) = b₀ := by simp [hvs_eq, b₀]
      rw [hp1]
      exact Sym2.mem_mk_left _ _
  rcases hpick with ⟨i, hi0, hwi⟩
  have hei_edge : es.get i ∈ G.edgeSet :=
    chainSym2_mem_edgeSet G hvs_chain _ (List.get_mem es i)
  let yi : Assign G Q := (⟨es.get i, hei_edge⟩, if i.1 % 2 = 0 then x.2 else c')
  have hyi_cyc : yi ∈ cyc.1 := by
    rw [hcyc_eq, mem_sym2AltAssigns_iff]
    refine ⟨i, hei_edge, Prod.ext (Subtype.ext ?_) ?_⟩
    · simp [yi, es, a₀]
    · simp [yi]
  have hyi_ne : yi ≠ x := by
    intro heq
    have hfst : es.get i = es.get ⟨0, h0lt⟩ := by
      have := congrArg (fun z : Assign G Q => (z.1 : Sym2 V)) heq
      dsimp only [yi] at this
      exact this.trans he0_eq.symm
    exact hi0 ((List.nodup_iff_injective_get.1 hedges_nodup) hfst)
  have hyi_S : yi ∈ S := by
    have := hsub hyi_cyc
    rw [Finset.mem_insert] at this
    exact this.resolve_left hyi_ne
  exact hw (mem_usedVerts_of_mem G hyi_S hwi)

/-- Step 0 fresh preservation: if `x₀ ∉ U` and `x₀.2 ∉ usedColors U`, then `x₀` lies
on no cycle in `I(U ∪ {x₀})`. -/
lemma singleton_fresh_step0_preserves [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {J : Finset ℕ} (hJ_even : ∀ j ∈ J, Even j)
    {U : Finset (Assign G Q)} {x₀ : Assign G Q}
    (hx₀ : x₀ ∉ U) (hc₀ : x₀.2 ∉ usedColors G U) :
    ¬ HasCycleAt (incGraph G Q J (insert x₀ U)) (.inl x₀) := by
  refine not_hasCycleAt_of_unique_link (.inl x₀ : Assign G Q ⊕ Factor G Q J) ?_
  intro y₁ y₂ hadj1 hadj2 hz1 hz2
  have huniq : ∀ y, (incGraph G Q J (insert x₀ U)).Adj (.inl x₀) y →
      (∃ z ≠ (.inl x₀ : Assign G Q ⊕ Factor G Q J),
        (incGraph G Q J (insert x₀ U)).Adj y z) →
      y = .inr (.inl (.inl x₀.1)) := by
    intro y hadj ⟨z, hzx, hadjz⟩
    cases y with
    | inl _ => simp [incGraph] at hadj
    | inr f =>
      cases z with
      | inr _ => simp [incGraph] at hadjz
      | inl w =>
        have hw_ne : w ≠ x₀ := fun h => hzx (congrArg (Sum.inl : Assign G Q → _) h)
        have hwU : w ∈ U := by
          have := hadjz.1
          rw [Finset.mem_insert] at this
          exact this.resolve_left hw_ne
        cases f with
        | inr cyc =>
          exact absurd hadj.2.1 (no_altCycle_at_fresh_color G hJ_even hx₀ hc₀ hadj.2.2)
        | inl r =>
          cases r with
          | inl e' =>
            have he : x₀.1 = e' := hadj.2.2
            subst he
            rfl
          | inr vc =>
            have hc1 : x₀.2 = vc.2 := hadj.2.2.1
            have hc2 : w.2 = vc.2 := hadjz.2.2.1
            exact absurd (hc1.trans hc2.symm ▸ mem_usedColors_of_mem G hwU) hc₀
  exact (huniq y₁ hadj1 hz1).trans (huniq y₂ hadj2 hz2).symm

/-- Shared singleton-extension cycle-exclusion lemma for Job and VC fresh steps. -/
private lemma singleton_fresh_preserves [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {J : Finset ℕ} {S : Finset (Assign G Q)} {z₀ z : Assign G Q}
    (hno_z₀ : ¬ HasCycleAt (incGraph G Q J S) (.inl z₀)) (hzS : z ∉ S)
    (f₀ : Factor G Q J)
    (huniq_f : ∀ f : Factor G Q J,
      (incGraph G Q J (insert z S)).Adj (.inl z) (.inr f) →
      (∃ w ≠ (.inl z : Assign G Q ⊕ Factor G Q J), (incGraph G Q J (insert z S)).Adj (.inr f) w) →
      f = f₀)
    (hno_cyc : ∀ cyc : AltCycleFactor G Q J, z ∈ cyc.1 → ¬ cyc.1 ⊆ insert z S) :
    ¬ HasCycleAt (incGraph G Q J (insert z S)) (.inl z₀) := by
  rintro ⟨σ, hσ⟩
  have hno_sup : (.inl z : Assign G Q ⊕ Factor G Q J) ∉ σ.support := by
    refine not_mem_support_of_unique_link hσ (.inl z) ?_
    intro y₁ y₂ hadj1 hadj2 hw1 hw2
    cases y₁ with
    | inl _ => simp [incGraph] at hadj1
    | inr f₁ =>
      cases y₂ with
      | inl _ => simp [incGraph] at hadj2
      | inr f₂ =>
        congr 1
        exact (huniq_f f₁ hadj1 hw1).trans (huniq_f f₂ hadj2 hw2).symm
  refine hno_z₀ (incGraph_hasCycleAt_of_avoid G hσ ?_ ?_)
  · intro y hy
    have hy_ne : y ≠ z := fun h => hno_sup (h ▸ hy)
    have hdeg := exists_two_cycle_neighbors_with_deg hσ hy
    rcases hdeg with ⟨u₁, _, _, hadj1, _⟩
    cases u₁ with
    | inl _ => simp [incGraph] at hadj1
    | inr _ =>
      have hy_ins := hadj1.1
      simp only [Finset.mem_insert] at hy_ins
      exact hy_ins.resolve_left hy_ne
  · intro cyc hcyc_sup
    have hdeg := exists_two_cycle_neighbors_with_deg hσ hcyc_sup
    rcases hdeg with ⟨u₁, _, _, hadj1, _⟩
    cases u₁ with
    | inr _ => simp [incGraph] at hadj1
    | inl y =>
      have hsub : cyc.1 ⊆ insert z S := hadj1.2.1
      have hz_not : z ∉ cyc.1 := fun hz => hno_cyc cyc hz hsub
      intro w hw
      have hw_ins := hsub hw
      simp only [Finset.mem_insert] at hw_ins
      exact hw_ins.resolve_left (fun hwz => hz_not (hwz ▸ hw))

/-- Job fresh step preserves `¬ HasCycleAt (.inl z₀)`. -/
lemma singleton_fresh_job_preserves [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {J : Finset ℕ} (hJ_even : ∀ j ∈ J, Even j)
    {S : Finset (Assign G Q)} {z₀ z : Assign G Q}
    (_hz₀_mem : z₀ ∈ S) (hno_z₀ : ¬ HasCycleAt (incGraph G Q J S) (.inl z₀))
    (hzS : z ∉ S) (hc_fresh : z.2 ∉ usedColors G S) :
    ¬ HasCycleAt (incGraph G Q J (insert z S)) (.inl z₀) := by
  refine singleton_fresh_preserves G hno_z₀ hzS (.inl (.inl z.1)) ?_
    (fun cyc hxcyc => no_altCycle_at_fresh_color G hJ_even hzS hc_fresh hxcyc)
  intro f hadj ⟨w, hw_ne, hadjw⟩
  cases w with
  | inr _ => simp [incGraph] at hadjw
  | inl y =>
    have hy_ne : y ≠ z := fun h => hw_ne (congrArg (Sum.inl : Assign G Q → _) h)
    have hyS : y ∈ S := (Finset.mem_insert.1 hadjw.1).resolve_left hy_ne
    cases f with
    | inr cyc =>
      exact absurd hadj.2.1 (no_altCycle_at_fresh_color G hJ_even hzS hc_fresh hadj.2.2)
    | inl r =>
      cases r with
      | inl e' =>
        have : z.1 = e' := hadj.2.2
        subst this
        rfl
      | inr vc =>
        have hcz : z.2 = vc.2 := hadj.2.2.1
        have hcy : y.2 = vc.2 := hadjw.2.2.1
        exact absurd (hcz.trans hcy.symm ▸ mem_usedColors_of_mem G hyS) hc_fresh

/-- Vertex-color fresh step preserves `¬ HasCycleAt (.inl z₀)`. -/
lemma singleton_fresh_vc_preserves [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {J : Finset ℕ} (hJ_even : ∀ j ∈ J, Even j)
    {S : Finset (Assign G Q)} {z₀ z : Assign G Q}
    (_hz₀_mem : z₀ ∈ S) (hno_z₀ : ¬ HasCycleAt (incGraph G Q J S) (.inl z₀))
    (hzS : z ∉ S) {v w : V} (hv : v ∈ (z.1 : Sym2 V)) (hw : w ∈ (z.1 : Sym2 V))
    (hvw : w ≠ v) (hw_fresh : w ∉ usedVerts G S) :
    ¬ HasCycleAt (incGraph G Q J (insert z S)) (.inl z₀) := by
  refine singleton_fresh_preserves G hno_z₀ hzS (.inl (.inr (v, z.2))) ?_
    (fun cyc hxcyc => no_altCycle_at_fresh_vert G hJ_even hzS hw hw_fresh hxcyc)
  intro f hadj ⟨u, hu_ne, hadju⟩
  cases u with
  | inr _ => simp [incGraph] at hadju
  | inl y =>
    have hy_ne : y ≠ z := fun h => hu_ne (congrArg (Sum.inl : Assign G Q → _) h)
    have hyS : y ∈ S := (Finset.mem_insert.1 hadju.1).resolve_left hy_ne
    cases f with
    | inr cyc =>
      exact absurd hadj.2.1 (no_altCycle_at_fresh_vert G hJ_even hzS hw hw_fresh hadj.2.2)
    | inl r =>
      cases r with
      | inl e' =>
        have h1 : z.1 = e' := hadj.2.2
        have h2 : y.1 = e' := hadju.2.2
        have hwy : w ∈ (y.1 : Sym2 V) := by rwa [h2, ← h1]
        exact absurd (mem_usedVerts_of_mem G hyS hwy) hw_fresh
      | inr vc =>
        have hcz : z.2 = vc.2 := hadj.2.2.1
        have hvc_z : vc.1 ∈ (z.1 : Sym2 V) := hadj.2.2.2
        have hvc_y : vc.1 ∈ (y.1 : Sym2 V) := hadju.2.2.2
        have hv_mem := hv
        have hw_mem := hw
        rw [dirEdge_eq G z.1, Sym2.mem_iff] at hv_mem hw_mem hvc_z
        have hvc1 : vc.1 = v := by
          rcases hvc_z with h1 | h1
          · rcases hv_mem with h2 | h2
            · exact h1.trans h2.symm
            · rcases hw_mem with h3 | h3
              · exact absurd (h1.trans h3.symm ▸ mem_usedVerts_of_mem G hyS hvc_y) hw_fresh
              · exact absurd (h2.trans h3.symm) hvw.symm
          · rcases hv_mem with h2 | h2
            · rcases hw_mem with h3 | h3
              · exact absurd (h2.trans h3.symm) hvw.symm
              · exact absurd (h1.trans h3.symm ▸ mem_usedVerts_of_mem G hyS hvc_y) hw_fresh
            · exact h1.trans h2.symm
        exact congrArg (Sum.inl ∘ Sum.inr) (Prod.ext hvc1 hcz.symm)

private lemma altCycleFactor_two_neighbors_at [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {J : Finset ℕ} (hJ_even : ∀ j ∈ J, Even j)
    (cyc : AltCycleFactor G Q J) {x : Assign G Q} (hx : x ∈ cyc.1)
    {v : V} (hv : v ∈ (x.1 : Sym2 V)) :
    ∃ y ∈ cyc.1, y ≠ x ∧ v ∈ (y.1 : Sym2 V) := by
  obtain ⟨_, hj4⟩ := altCycleFactor_card_even_ge4 G hJ_even cyc
  obtain ⟨c', vs, _, hvs_len, _, hvs_chain, hedges_nodup, ⟨rest, hvs_eq⟩, hcyc_eq⟩ :=
    exists_oriented_cycle_of_mem_altCycleFactor G hJ_even cyc hx
  let a₀ := (dirEdge G x.1).1
  let b₀ := (dirEdge G x.1).2
  let es := chainSym2 (vs ++ [a₀])
  have hes_len : es.length = cyc.1.card := by
    dsimp [es]
    rw [length_chainSym2, List.length_append, List.length_singleton, hvs_len]
    omega
  have h0lt : 0 < es.length := by rw [hes_len]; omega
  have he0_eq : es.get ⟨0, h0lt⟩ = (x.1 : Sym2 V) := by
    have hl2 : 2 ≤ (vs ++ [a₀]).length := by rw [hvs_eq]; simp
    have hget := chainSym2_getElem hl2 (i := 0) (by rw [hvs_eq]; simp)
    simp only [List.get_eq_getElem, es]
    rw [hget]
    have hp0 : (vs ++ [a₀])[0]'(by rw [hvs_eq]; simp) = a₀ := by simp [hvs_eq, a₀]
    have hp1 : (vs ++ [a₀])[1]'(by rw [hvs_eq]; simp) = b₀ := by simp [hvs_eq, b₀]
    rw [hp0, hp1, ← dirEdge_eq G x.1]
  rw [dirEdge_eq G x.1, Sym2.mem_iff] at hv
  have hpick : ∃ i : Fin es.length, i ≠ ⟨0, h0lt⟩ ∧ v ∈ es.get i := by
    rcases hv with rfl | rfl
    · have hj_lt : es.length - 1 < es.length := by rw [hes_len]; omega
      refine ⟨⟨es.length - 1, hj_lt⟩, fun h => by
        have hv : es.length - 1 = 0 := Fin.ext_iff.1 h
        rw [hes_len] at hv; omega, ?_⟩
      have hl2 : 2 ≤ (vs ++ [a₀]).length := by rw [hvs_eq]; simp
      have hlen_app : (vs ++ [a₀]).length = es.length + 1 := by
        rw [List.length_append, List.length_singleton, hvs_len, hes_len]
      have hget := chainSym2_getElem hl2 (i := es.length - 1) (by rw [hlen_app]; omega)
      simp only [List.get_eq_getElem, es]
      rw [hget]
      have hlast : (vs ++ [a₀])[es.length - 1 + 1]'(by rw [hlen_app]; omega) = a₀ := by
        have hid : es.length - 1 + 1 = vs.length := by rw [hvs_len, hes_len]; omega
        rw [List.getElem_append_right (by omega)]
        simp [hid]
      rw [hlast]
      exact Sym2.mem_mk_right _ _
    · have h1lt : 1 < es.length := by rw [hes_len]; omega
      refine ⟨⟨1, h1lt⟩, fun h => by have hv : (1 : ℕ) = 0 := Fin.ext_iff.1 h; omega, ?_⟩
      have hl2 : 2 ≤ (vs ++ [a₀]).length := by rw [hvs_eq]; simp
      have hlen_app : (vs ++ [a₀]).length = es.length + 1 := by
        rw [List.length_append, List.length_singleton, hvs_len, hes_len]
      have hget := chainSym2_getElem hl2 (i := 1) (by rw [hlen_app]; omega)
      simp only [List.get_eq_getElem, es]
      rw [hget]
      have hp1 : (vs ++ [a₀])[1]'(by rw [hlen_app]; omega) = b₀ := by simp [hvs_eq, b₀]
      rw [hp1]
      exact Sym2.mem_mk_left _ _
  rcases hpick with ⟨i, hi0, hvi⟩
  have hei_edge : es.get i ∈ G.edgeSet :=
    chainSym2_mem_edgeSet G hvs_chain _ (List.get_mem es i)
  let yi : Assign G Q := (⟨es.get i, hei_edge⟩, if i.1 % 2 = 0 then x.2 else c')
  refine ⟨yi, ?_, ?_, hvi⟩
  · rw [hcyc_eq, mem_sym2AltAssigns_iff]
    refine ⟨i, hei_edge, Prod.ext (Subtype.ext ?_) ?_⟩
    · dsimp only [yi, es, a₀]
    · simp [yi]
  · intro heq
    have hfst : es.get i = es.get ⟨0, h0lt⟩ := by
      have := congrArg (fun z : Assign G Q => (z.1 : Sym2 V)) heq
      dsimp only [yi] at this
      exact this.trans he0_eq.symm
    exact hi0 ((List.nodup_iff_injective_get.1 hedges_nodup) hfst)

private lemma altCycleFactor_filter_color_card [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {J : Finset ℕ} (hJ_even : ∀ j ∈ J, Even j)
    (cyc : AltCycleFactor G Q J) {x₀ : Assign G Q} (hx₀ : x₀ ∈ cyc.1)
    (c' : Fin Q) (hc' : ∃ y ∈ cyc.1, y.2 = c') :
    2 * (cyc.1.filter (fun y => y.2 = c')).card = cyc.1.card := by
  obtain ⟨hev, hj4⟩ := altCycleFactor_card_even_ge4 G hJ_even cyc
  obtain ⟨c₂, vs, hc₂, hvs_len, _, hvs_chain, hedges_nodup, _, hcyc_eq⟩ :=
    exists_oriented_cycle_of_mem_altCycleFactor G hJ_even cyc hx₀
  let a₀ := (dirEdge G x₀.1).1
  let es := chainSym2 (vs ++ [a₀])
  have hes_len : es.length = cyc.1.card := by
    dsimp [es]
    rw [length_chainSym2, List.length_append, List.length_singleton, hvs_len]
    omega
  obtain ⟨y, hy, hyc⟩ := hc'
  have hy_mem := hy
  rw [hcyc_eq, mem_sym2AltAssigns_iff] at hy_mem
  rcases hy_mem with ⟨iy, _, hyeq⟩
  have hc_or : c' = x₀.2 ∨ c' = c₂ := by
    have := congrArg Prod.snd hyeq
    rw [hyc] at this
    dsimp only at this
    split_ifs at this
    · exact Or.inl this
    · exact Or.inr this
  rcases hev with ⟨half, hhalf⟩
  have h2half : cyc.1.card = 2 * half := by omega
  have hes_2half : es.length = 2 * half := hes_len.trans h2half
  let phi : Fin es.length → Assign G Q := fun i =>
    (⟨es.get i, chainSym2_mem_edgeSet G hvs_chain _ (List.get_mem es i)⟩,
      if i.1 % 2 = 0 then x₀.2 else c₂)
  have hphi_inj : Function.Injective phi := by
    intro i₁ i₂ h
    have hfst : es.get i₁ = es.get i₂ := by
      have := congrArg (fun z : Assign G Q => (z.1 : Sym2 V)) h
      simpa [phi] using this
    exact (List.nodup_iff_injective_get.1 hedges_nodup) hfst
  have hcyc_img : cyc.1 = Finset.univ.image phi := by
    ext z
    rw [hcyc_eq, mem_sym2AltAssigns_iff, Finset.mem_image]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, Finset.mem_univ _, rfl⟩
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, chainSym2_mem_edgeSet G hvs_chain _ (List.get_mem es i), rfl⟩
  have hfilt_card : (cyc.1.filter (fun z => z.2 = c')).card = half := by
    rw [hcyc_img]
    have hcard_half : half = (Finset.univ : Finset (Fin half)).card := by simp
    rw [hcard_half]
    symm
    rcases hc_or with rfl | rfl
    · refine Finset.card_bij (s := (Finset.univ : Finset (Fin half)))
        (fun m _ => phi ⟨2 * m.1, by omega⟩) ?_ ?_ ?_
      · intro m _
        rw [Finset.mem_filter, Finset.mem_image]
        exact ⟨⟨⟨2 * m.1, by omega⟩, Finset.mem_univ _, rfl⟩, by simp [phi]⟩
      · intro m₁ _ m₂ _ h
        have hi := hphi_inj h
        have hval : 2 * m₁.1 = 2 * m₂.1 := Fin.ext_iff.1 hi
        exact Fin.ext (by omega)
      · intro z hz
        rw [Finset.mem_filter, Finset.mem_image] at hz
        rcases hz with ⟨⟨i, _, rfl⟩, hcol⟩
        have hpar : i.1 % 2 = 0 := by
          dsimp [phi] at hcol
          split_ifs at hcol with hm
          · exact hm
          · exact absurd hcol hc₂
        refine ⟨⟨i.1 / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        congr 1
        ext
        dsimp only
        omega
    · refine Finset.card_bij (s := (Finset.univ : Finset (Fin half)))
        (fun m _ => phi ⟨2 * m.1 + 1, by omega⟩) ?_ ?_ ?_
      · intro m _
        rw [Finset.mem_filter, Finset.mem_image]
        exact ⟨⟨⟨2 * m.1 + 1, by omega⟩, Finset.mem_univ _, rfl⟩, by simp [phi]⟩
      · intro m₁ _ m₂ _ h
        have hi := hphi_inj h
        have hval : 2 * m₁.1 + 1 = 2 * m₂.1 + 1 := Fin.ext_iff.1 hi
        exact Fin.ext (by omega)
      · intro z hz
        rw [Finset.mem_filter, Finset.mem_image] at hz
        rcases hz with ⟨⟨i, _, rfl⟩, hcol⟩
        have hpar : i.1 % 2 = 1 := by
          dsimp [phi] at hcol
          split_ifs at hcol with hm
          · exact absurd hcol hc₂.symm
          · omega
        refine ⟨⟨i.1 / 2, by omega⟩, Finset.mem_univ _, ?_⟩
        congr 1
        ext
        dsimp only
        omega
  omega

/-- Cycle factor fresh step preserves `¬ HasCycleAt (.inl z₀)`. -/
lemma cyc_fresh_preserves [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {J : Finset ℕ} (hJ_even : ∀ j ∈ J, Even j)
    {S : Finset (Assign G Q)} {z₀ z_prev : Assign G Q}
    (_hz₀_mem : z₀ ∈ S) (hno_z₀ : ¬ HasCycleAt (incGraph G Q J S) (.inl z₀))
    (hz_prev : z_prev ∈ S) {cyc : AltCycleFactor G Q J}
    (hfresh : IsFreshOnePin G z_prev (usedColors G S) (usedVerts G S) cyc) :
    ¬ HasCycleAt (incGraph G Q J (S ∪ cyc.1)) (.inl z₀) := by
  rcases hfresh with ⟨c', rest, hc'_ne, hrest_len, hnodup_v, hch_v, hcyc_eq, hc'_fresh, hrest_fresh⟩
  let a₀ := (dirEdge G z_prev.1).1
  let b₀ := (dirEdge G z_prev.1).2
  have hab_ne : a₀ ≠ b₀ := dirEdge_ne G z_prev.1
  let vs_c : List V := a₀ :: b₀ :: rest
  let es_c := chainSym2 (vs_c ++ [a₀])
  obtain ⟨hj_even, hj4⟩ := altCycleFactor_card_even_ge4 G hJ_even cyc
  let j := cyc.1.card
  have hj4' : 4 ≤ j := hj4
  have hj0 : 0 < j := by omega
  have hvs_len : vs_c.length = j := by
    simp only [vs_c, List.length_cons, hrest_len]
    omega
  have hes_len : es_c.length = j := by
    dsimp [es_c]
    rw [length_chainSym2, List.length_append, List.length_singleton, hvs_len]
    omega
  have hl2 : 2 ≤ (vs_c ++ [a₀]).length := by simp [vs_c]
  have hvs_app_len : (vs_c ++ [a₀]).length = j + 1 := by
    rw [List.length_append, hvs_len, List.length_singleton]
  have hes_nodup : es_c.Nodup :=
    chainSym2_nodup_of_nodup hnodup_v (by rw [hvs_len]; exact hj4') rfl
  let assignAt (t : Fin j) : Assign G Q :=
    (⟨es_c.get ⟨t.1, by rw [hes_len]; exact t.2⟩,
      chainSym2_mem_edgeSet G hch_v _ (List.get_mem _ _)⟩,
     if t.1 % 2 = 0 then z_prev.2 else c')
  have hassign_inj : Function.Injective assignAt := by
    intro t₁ t₂ h
    have hfst : es_c.get ⟨t₁.1, by rw [hes_len]; exact t₁.2⟩ =
        es_c.get ⟨t₂.1, by rw [hes_len]; exact t₂.2⟩ := by
      have := congrArg (fun z : Assign G Q => (z.1 : Sym2 V)) h
      dsimp only [assignAt] at this
      exact this
    have hi := (List.nodup_iff_injective_get.1 hes_nodup) hfst
    have hval : t₁.1 = t₂.1 := Fin.mk.inj hi
    exact Fin.ext hval
  have hassign0 : assignAt ⟨0, hj0⟩ = z_prev := by
    apply Prod.ext
    · apply Subtype.ext
      simp only [assignAt, List.get_eq_getElem]
      rw [chainSym2_getElem hl2 (i := 0) (by rw [hvs_app_len]; omega)]
      have h0 : (vs_c ++ [a₀])[0]'(by rw [hvs_app_len]; omega) = a₀ := by simp [vs_c, a₀]
      have h1 : (vs_c ++ [a₀])[1]'(by rw [hvs_app_len]; omega) = b₀ := by simp [vs_c, b₀]
      rw [h0, h1, ← dirEdge_eq G z_prev.1]
    · simp [assignAt]
  have hcyc_iff : ∀ y : Assign G Q, y ∈ cyc.1 ↔ ∃ t : Fin j, y = assignAt t := by
    intro y
    rw [hcyc_eq]
    unfold decodeOnePin
    dsimp only [a₀, b₀] at *
    rw [mem_sym2AltAssigns_iff]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨⟨i.1, by rw [← hes_len]; exact i.2⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨⟨t.1, by rw [hes_len]; exact t.2⟩,
        chainSym2_mem_edgeSet G hch_v _ (List.get_mem _ _), rfl⟩
  have he_get_eq : ∀ t : Fin j,
      (assignAt t).1.1 = s((vs_c ++ [a₀])[t.1]'(by rw [hvs_app_len]; omega),
        (vs_c ++ [a₀])[t.1 + 1]'(by rw [hvs_app_len]; omega)) := by
    intro t
    simp only [assignAt, List.get_eq_getElem]
    exact chainSym2_getElem hl2 (i := t.1) (by rw [hvs_app_len]; omega)
  have hrest_mem_vs : ∀ {k : ℕ} (hk2 : 2 ≤ k) (hkj : k < j),
      vs_c[k]'(by rw [hvs_len]; exact hkj) ∈ rest := by
    intro k hk2 hkj
    have : k - 2 < rest.length := by rw [hrest_len]; omega
    have hget : vs_c[k]'(by rw [hvs_len]; exact hkj) = rest[k - 2]'this := by
      rcases k with _ | _ | m
      · omega
      · omega
      · simp [vs_c]
    rw [hget]
    exact List.getElem_mem this
  have hmem_assign_iff_rest : ∀ {k : ℕ} (hk2 : 2 ≤ k) (hkj : k < j) {w : Assign G Q},
      w ∈ S ∪ cyc.1 → (vs_c[k]'(by rw [hvs_len]; exact hkj)) ∈ (w.1 : Sym2 V) →
      w = assignAt ⟨k - 1, by omega⟩ ∨ w = assignAt ⟨k, hkj⟩ := by
    intro k hk2 hkj w hw hv_w
    have hv_rest := hrest_mem_vs hk2 hkj
    have hw_not_S : w ∉ S := fun h => hrest_fresh _ hv_rest (mem_usedVerts_of_mem G h hv_w)
    have hw_cyc : w ∈ cyc.1 := (Finset.mem_union.1 hw).resolve_left hw_not_S
    rcases (hcyc_iff w).1 hw_cyc with ⟨t, rfl⟩
    rw [he_get_eq t, Sym2.mem_iff] at hv_w
    rcases hv_w with hv_l | hv_r
    · rw [List.getElem_append_left (by rw [hvs_len]; exact t.2)] at hv_l
      have hfin : (⟨t.1, by rw [hvs_len]; exact t.2⟩ : Fin vs_c.length) = ⟨k, by rw [hvs_len]; exact hkj⟩ :=
        (List.nodup_iff_injective_get.1 hnodup_v) (by simpa [vs_c] using hv_l.symm)
      have htk : t.1 = k := congrArg Fin.val hfin
      right
      congr 1
      exact Fin.ext htk
    · by_cases ht1 : t.1 + 1 < j
      · rw [List.getElem_append_left (by rw [hvs_len]; exact ht1)] at hv_r
        have hfin : (⟨t.1 + 1, by rw [hvs_len]; exact ht1⟩ : Fin vs_c.length) = ⟨k, by rw [hvs_len]; exact hkj⟩ :=
          (List.nodup_iff_injective_get.1 hnodup_v) (by simpa [vs_c] using hv_r.symm)
        have htk : t.1 + 1 = k := congrArg Fin.val hfin
        have hkm1 : k - 1 < j := by omega
        have hteq : t = ⟨k - 1, hkm1⟩ := Fin.ext (by dsimp only; omega)
        left
        rw [hteq]
      · have htj : t.1 + 1 = j := by omega
        have hlast : (vs_c ++ [a₀])[t.1 + 1]'(by rw [hvs_app_len]; omega) =
            vs_c[0]'(by rw [hvs_len]; exact hj0) := by
          have : (vs_c ++ [a₀])[t.1 + 1]'(by rw [hvs_app_len]; omega) = a₀ := by
            rw [List.getElem_append_right (by rw [hvs_len]; omega)]
            have hsub : t.1 + 1 - vs_c.length = 0 := by rw [hvs_len]; omega
            simp [hsub]
          rw [this]
          simp [vs_c, a₀]
        rw [hlast] at hv_r
        have hfin : (⟨0, by rw [hvs_len]; exact hj0⟩ : Fin vs_c.length) = ⟨k, by rw [hvs_len]; exact hkj⟩ :=
          (List.nodup_iff_injective_get.1 hnodup_v) (by simpa [vs_c] using hv_r.symm)
        have hk0 : 0 = k := congrArg Fin.val hfin
        omega
  have hy_has_rest : ∀ t : Fin j, t ≠ ⟨0, hj0⟩ →
      ∃ k : ℕ, ∃ (_ : 2 ≤ k), ∃ hkj : k < j,
        (vs_c[k]'(by rw [hvs_len]; exact hkj)) ∈ ((assignAt t).1 : Sym2 V) := by
    intro t ht0
    have ht1 : 1 ≤ t.1 := by
      have : t.1 ≠ 0 := fun h => ht0 (Fin.ext h)
      omega
    by_cases ht_ge2 : 2 ≤ t.1
    · refine ⟨t.1, ht_ge2, t.2, ?_⟩
      rw [he_get_eq t, List.getElem_append_left (by rw [hvs_len]; exact t.2)]
      exact Sym2.mem_mk_left _ _
    · have ht_eq1 : t.1 = 1 := by omega
      have h2j : 2 < j := by omega
      refine ⟨2, le_rfl, h2j, ?_⟩
      rw [he_get_eq t]
      have hcongr : (vs_c ++ [a₀])[t.1 + 1]'(by rw [hvs_app_len]; omega) =
          vs_c[2]'(by rw [hvs_len]; exact h2j) := by
        rw [List.getElem_append_left (by rw [hvs_len]; omega)]
        congr 1; omega
      rw [hcongr]
      exact Sym2.mem_mk_right _ _
  have hy_not_S : ∀ t : Fin j, t ≠ ⟨0, hj0⟩ → assignAt t ∉ S := by
    intro t ht0 hmem
    obtain ⟨k, hk2, hkj, hvin⟩ := hy_has_rest t ht0
    exact hrest_fresh _ (hrest_mem_vs hk2 hkj) (mem_usedVerts_of_mem G hmem hvin)
  have hcyc_unique : ∀ cyc' : AltCycleFactor G Q J,
      cyc'.1 ⊆ S ∪ cyc.1 →
      (∃ t : Fin j, t ≠ ⟨0, hj0⟩ ∧ assignAt t ∈ cyc'.1) → cyc' = cyc := by
    intro cyc' hsub' ⟨t₀, ht₀, hmem_t0⟩
    have hprop_step : ∀ {k : ℕ} (hk2 : 2 ≤ k) (hkj : k < j),
        (∃ a ∈ cyc'.1, (vs_c[k]'(by rw [hvs_len]; exact hkj)) ∈ (a.1 : Sym2 V)) →
        assignAt ⟨k - 1, by omega⟩ ∈ cyc'.1 ∧ assignAt ⟨k, hkj⟩ ∈ cyc'.1 := by
      intro k hk2 hkj ⟨a, ha_mem, ha_v⟩
      obtain ⟨b, hb_mem, hba, hb_v⟩ := altCycleFactor_two_neighbors_at G hJ_even cyc' ha_mem ha_v
      rcases hmem_assign_iff_rest hk2 hkj (hsub' ha_mem) ha_v with rfl | rfl
      · rcases hmem_assign_iff_rest hk2 hkj (hsub' hb_mem) hb_v with hb1 | hb2
        · exact absurd hb1 hba
        · exact ⟨ha_mem, hb2 ▸ hb_mem⟩
      · rcases hmem_assign_iff_rest hk2 hkj (hsub' hb_mem) hb_v with hb1 | hb2
        · exact ⟨hb1 ▸ hb_mem, ha_mem⟩
        · exact absurd hb2 hba
    obtain ⟨k₀, hk₀2, hk₀j, hk₀v⟩ := hy_has_rest t₀ ht₀
    have hdown : ∀ m : ℕ, 2 ≤ m → m ≤ k₀ → ∀ hm : m < j,
        assignAt ⟨m - 1, by omega⟩ ∈ cyc'.1 ∧ assignAt ⟨m, hm⟩ ∈ cyc'.1 := by
      intro m hm2 hmk hm
      have hdiff : ∀ d : ℕ, d ≤ k₀ - 2 →
          assignAt ⟨k₀ - d - 1, by omega⟩ ∈ cyc'.1 ∧ assignAt ⟨k₀ - d, by omega⟩ ∈ cyc'.1 := by
        intro d hd
        induction d with
        | zero =>
          simpa using hprop_step hk₀2 hk₀j ⟨assignAt t₀, hmem_t0, hk₀v⟩
        | succ d ih =>
          obtain ⟨h_prev, _⟩ := ih (by omega)
          have hk2' : 2 ≤ k₀ - d - 1 := by omega
          have hkj' : k₀ - d - 1 < j := by omega
          have hv' : (vs_c[k₀ - d - 1]'(by rw [hvs_len]; exact hkj')) ∈
              ((assignAt ⟨k₀ - d - 1, by omega⟩).1 : Sym2 V) := by
            rw [he_get_eq ⟨k₀ - d - 1, by omega⟩, List.getElem_append_left (by rw [hvs_len]; omega)]
            exact Sym2.mem_mk_left _ _
          simpa [Nat.sub_sub] using hprop_step hk2' hkj' ⟨_, h_prev, hv'⟩
      have hres := hdiff (k₀ - m) (by omega)
      have heq1 : k₀ - (k₀ - m) = m := by omega
      simpa [heq1] using hres
    have hup : ∀ m : ℕ, k₀ ≤ m → ∀ hm : m < j,
        assignAt ⟨m - 1, by omega⟩ ∈ cyc'.1 ∧ assignAt ⟨m, hm⟩ ∈ cyc'.1 := by
      intro m hkm hm
      have hadd : ∀ d : ℕ, ∀ hd : k₀ + d < j,
          assignAt ⟨k₀ + d - 1, by omega⟩ ∈ cyc'.1 ∧ assignAt ⟨k₀ + d, hd⟩ ∈ cyc'.1 := by
        intro d hd
        induction d with
        | zero =>
          simpa using hprop_step hk₀2 hk₀j ⟨assignAt t₀, hmem_t0, hk₀v⟩
        | succ d ih =>
          obtain ⟨_, h_cur⟩ := ih (by omega)
          have hk2' : 2 ≤ k₀ + d + 1 := by omega
          have hkj' : k₀ + d + 1 < j := hd
          have hv' : (vs_c[k₀ + d + 1]'(by rw [hvs_len]; exact hkj')) ∈
              ((assignAt ⟨k₀ + d, by omega⟩).1 : Sym2 V) := by
            rw [he_get_eq ⟨k₀ + d, by omega⟩]
            have hidx_eq : (vs_c ++ [a₀])[((⟨k₀ + d, by omega⟩ : Fin j).1 + 1)]'(by rw [hvs_app_len]; dsimp only; omega) =
                vs_c[k₀ + d + 1]'(by rw [hvs_len]; exact hkj') := by
              rw [List.getElem_append_left (by rw [hvs_len]; dsimp only; omega)]
            rw [hidx_eq]
            exact Sym2.mem_mk_right _ _
          have hstep := hprop_step hk2' hkj' ⟨_, h_cur, hv'⟩
          simpa [Nat.add_assoc] using hstep
      have hres := hadd (m - k₀) (by omega)
      have heq1 : k₀ + (m - k₀) = m := by omega
      refine ⟨?_, ?_⟩
      · have hfin1 : (⟨k₀ + (m - k₀) - 1, by omega⟩ : Fin j) = ⟨m - 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [← hfin1]
        exact hres.1
      · have hfin2 : (⟨k₀ + (m - k₀), by omega⟩ : Fin j) = ⟨m, hm⟩ := Fin.ext heq1
        rw [← hfin2]
        exact hres.2
    have hall_tail : ∀ t : Fin j, t ≠ ⟨0, hj0⟩ → assignAt t ∈ cyc'.1 := by
      intro t ht0
      have ht1 : 1 ≤ t.1 := by
        have : t.1 ≠ 0 := fun h => ht0 (Fin.ext h)
        omega
      by_cases ht_eq1 : t.1 = 1
      · have h2j : 2 < j := by omega
        have h2 := (hdown 2 le_rfl hk₀2 h2j).1
        have hfin_t : (⟨2 - 1, by omega⟩ : Fin j) = t := Fin.ext (by dsimp only; omega)
        rwa [← hfin_t]
      · by_cases htle : t.1 ≤ k₀
        · exact (hdown t.1 (by omega) htle t.2).2
        · exact (hup t.1 (by omega) t.2).2
    have h1j : 1 < j := by omega
    have h2j : 2 < j := by omega
    have hc'_in_cyc' : ∃ y ∈ cyc'.1, y.2 = c' :=
      ⟨assignAt ⟨1, h1j⟩, hall_tail ⟨1, h1j⟩ (fun h => by have hval : (1 : ℕ) = 0 := Fin.ext_iff.1 h; omega),
        by simp [assignAt]⟩
    have hz_in_cyc' : ∃ y ∈ cyc'.1, y.2 = z_prev.2 :=
      ⟨assignAt ⟨2, h2j⟩, hall_tail ⟨2, h2j⟩ (fun h => by have hval : (2 : ℕ) = 0 := Fin.ext_iff.1 h; omega),
        by simp [assignAt]⟩
    have hsub_erase : cyc.1.erase z_prev ⊆ cyc'.1 := by
      intro y hy
      rw [Finset.mem_erase] at hy
      rcases (hcyc_iff y).1 hy.2 with ⟨t, rfl⟩
      exact hall_tail t (fun h => hy.1 (by rw [h, hassign0]))
    have hfilt_eq : cyc'.1.filter (fun w => w.2 = c') = cyc.1.filter (fun w => w.2 = c') := by
      ext w
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hw', rfl⟩
        refine ⟨?_, rfl⟩
        rcases Finset.mem_union.1 (hsub' hw') with hwS | hwc
        · exact absurd (mem_usedColors_of_mem G hwS) hc'_fresh
        · exact hwc
      · rintro ⟨hwc, rfl⟩
        refine ⟨hsub_erase (Finset.mem_erase.2 ⟨fun h => hc'_ne (congrArg Prod.snd h), hwc⟩), rfl⟩
    have hcard_eq : cyc'.1.card = j := by
      have h1 := altCycleFactor_filter_color_card G hJ_even cyc' hmem_t0 c' hc'_in_cyc'
      have h2 := altCycleFactor_filter_color_card G hJ_even cyc
        ((hcyc_iff _).2 ⟨⟨0, hj0⟩, hassign0.symm⟩) c'
        ⟨assignAt ⟨1, h1j⟩, (hcyc_iff _).2 ⟨⟨1, h1j⟩, rfl⟩, by simp [assignAt]⟩
      rw [hfilt_eq] at h1
      omega
    have hz_in_cyc : z_prev ∈ cyc.1 := (hcyc_iff z_prev).2 ⟨⟨0, hj0⟩, hassign0.symm⟩
    have herase_card : (cyc.1.erase z_prev).card = j - 1 := Finset.card_erase_of_mem hz_in_cyc
    have hsdiff_card : (cyc'.1 \ cyc.1.erase z_prev).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub_erase, hcard_eq, herase_card]
      omega
    obtain ⟨z', hz'_eq⟩ := Finset.card_eq_one.1 hsdiff_card
    have hz'_mem_sdiff : z' ∈ cyc'.1 \ cyc.1.erase z_prev := by rw [hz'_eq]; simp
    have hz'_cyc' : z' ∈ cyc'.1 := (Finset.mem_sdiff.1 hz'_mem_sdiff).1
    have hz'_not_er : z' ∉ cyc.1.erase z_prev := (Finset.mem_sdiff.1 hz'_mem_sdiff).2
    have hmem_z'_or : ∀ w ∈ cyc'.1, w ∉ cyc.1.erase z_prev → w = z' := by
      intro w hw1 hw2
      have : w ∈ cyc'.1 \ cyc.1.erase z_prev := Finset.mem_sdiff.2 ⟨hw1, hw2⟩
      rw [hz'_eq, Finset.mem_singleton] at this
      exact this
    have hb0_in : b₀ ∈ (z'.1 : Sym2 V) := by
      have h1mem : assignAt ⟨1, h1j⟩ ∈ cyc'.1 :=
        hall_tail ⟨1, h1j⟩ (fun h => by have hval : (1 : ℕ) = 0 := Fin.ext_iff.1 h; omega)
      have hb1 : b₀ ∈ ((assignAt ⟨1, h1j⟩).1 : Sym2 V) := by
        rw [he_get_eq ⟨1, h1j⟩, List.getElem_append_left (by rw [hvs_len]; exact h1j)]
        simp [vs_c, b₀]
      obtain ⟨u, hu_cyc', hu_ne, hu_b0⟩ := altCycleFactor_two_neighbors_at G hJ_even cyc' h1mem hb1
      have hu_not_er : u ∉ cyc.1.erase z_prev := by
        intro huer
        rw [Finset.mem_erase] at huer
        rcases (hcyc_iff u).1 huer.2 with ⟨t, rfl⟩
        have ht0 : t.1 ≠ 0 := fun h => huer.1 ((congrArg assignAt (Fin.ext h)).trans hassign0)
        have ht1 : t.1 ≠ 1 := fun h => hu_ne (congrArg assignAt (Fin.ext h))
        rw [he_get_eq t, Sym2.mem_iff] at hu_b0
        rcases hu_b0 with hb_l | hb_r
        · rw [List.getElem_append_left (by rw [hvs_len]; exact t.2)] at hb_l
          have hfin : (⟨t.1, by rw [hvs_len]; exact t.2⟩ : Fin vs_c.length) = ⟨1, by rw [hvs_len]; exact h1j⟩ :=
            (List.nodup_iff_injective_get.1 hnodup_v) (by simpa [vs_c, b₀] using hb_l.symm)
          have h1eq : t.1 = 1 := congrArg Fin.val hfin
          exact ht1 h1eq
        · by_cases htl : t.1 + 1 < j
          · rw [List.getElem_append_left (by rw [hvs_len]; exact htl)] at hb_r
            have hfin : (⟨t.1 + 1, by rw [hvs_len]; exact htl⟩ : Fin vs_c.length) = ⟨1, by rw [hvs_len]; exact h1j⟩ :=
              (List.nodup_iff_injective_get.1 hnodup_v) (by simpa [vs_c, b₀] using hb_r.symm)
            have h1eq : t.1 + 1 = 1 := congrArg Fin.val hfin
            omega
          · have htj : t.1 + 1 = j := by omega
            rw [List.getElem_append_right (by rw [hvs_len]; omega)] at hb_r
            have hsub0 : t.1 + 1 - vs_c.length = 0 := by rw [hvs_len]; omega
            simp only [hsub0, List.getElem_cons_zero] at hb_r
            exact hab_ne hb_r.symm
      rw [← hmem_z'_or u hu_cyc' hu_not_er]
      exact hu_b0
    have ha0_in : a₀ ∈ (z'.1 : Sym2 V) := by
      have hj1_lt : j - 1 < j := by omega
      have hj1mem : assignAt ⟨j - 1, hj1_lt⟩ ∈ cyc'.1 :=
        hall_tail ⟨j - 1, hj1_lt⟩ (fun h => by have hval : j - 1 = 0 := Fin.ext_iff.1 h; omega)
      have ha1 : a₀ ∈ ((assignAt ⟨j - 1, hj1_lt⟩).1 : Sym2 V) := by
        rw [he_get_eq ⟨j - 1, hj1_lt⟩]
        have hlen_sub : (vs_c ++ [a₀])[j - 1 + 1]'(by rw [hvs_app_len]; omega) = a₀ := by
          rw [List.getElem_append_right (by rw [hvs_len]; omega)]
          have : j - 1 + 1 - vs_c.length = 0 := by rw [hvs_len]; omega
          simp [this]
        rw [hlen_sub]
        exact Sym2.mem_mk_right _ _
      obtain ⟨u, hu_cyc', hu_ne, hu_a0⟩ := altCycleFactor_two_neighbors_at G hJ_even cyc' hj1mem ha1
      have hu_not_er : u ∉ cyc.1.erase z_prev := by
        intro huer
        rw [Finset.mem_erase] at huer
        rcases (hcyc_iff u).1 huer.2 with ⟨t, rfl⟩
        have ht0 : t.1 ≠ 0 := fun h => huer.1 ((congrArg assignAt (Fin.ext h)).trans hassign0)
        have htj1 : t.1 ≠ j - 1 := fun h => hu_ne (congrArg assignAt (Fin.ext h))
        rw [he_get_eq t, Sym2.mem_iff] at hu_a0
        rcases hu_a0 with ha_l | ha_r
        · rw [List.getElem_append_left (by rw [hvs_len]; exact t.2)] at ha_l
          have hfin : (⟨t.1, by rw [hvs_len]; exact t.2⟩ : Fin vs_c.length) = ⟨0, by rw [hvs_len]; exact hj0⟩ :=
            (List.nodup_iff_injective_get.1 hnodup_v) (by simpa [vs_c, a₀] using ha_l.symm)
          have h0eq : t.1 = 0 := congrArg Fin.val hfin
          exact ht0 h0eq
        · by_cases htl : t.1 + 1 < j
          · rw [List.getElem_append_left (by rw [hvs_len]; exact htl)] at ha_r
            have hfin : (⟨t.1 + 1, by rw [hvs_len]; exact htl⟩ : Fin vs_c.length) = ⟨0, by rw [hvs_len]; exact hj0⟩ :=
              (List.nodup_iff_injective_get.1 hnodup_v) (by simpa [vs_c, a₀] using ha_r.symm)
            have h0eq : t.1 + 1 = 0 := congrArg Fin.val hfin
            omega
          · exact htj1 (by omega)
      rw [← hmem_z'_or u hu_cyc' hu_not_er]
      exact hu_a0
    have hz'_edge : z'.1 = z_prev.1 := by
      apply Subtype.ext
      rw [dirEdge_eq G z'.1] at ha0_in hb0_in
      rw [Sym2.mem_iff] at ha0_in hb0_in
      rw [dirEdge_eq G z'.1, dirEdge_eq G z_prev.1]
      rcases ha0_in with h1 | h1 <;> rcases hb0_in with h2 | h2
      · exact absurd (h1.trans h2.symm) hab_ne
      · rw [← h1, ← h2]
      · rw [← h1, ← h2, Sym2.eq_swap]
      · exact absurd (h1.trans h2.symm) hab_ne
    have hz'_col_ne : z'.2 ≠ c' := by
      intro hc_eq
      have hz'_f : z' ∈ cyc'.1.filter (fun w => w.2 = c') := Finset.mem_filter.2 ⟨hz'_cyc', hc_eq⟩
      rw [hfilt_eq, Finset.mem_filter] at hz'_f
      exact hz'_not_er (Finset.mem_erase.2 ⟨fun h => hc'_ne (hc_eq ▸ congrArg Prod.snd h), hz'_f.1⟩)
    have hcols_cyc' : ∀ w ∈ cyc'.1, w.2 = z_prev.2 ∨ w.2 = c' := by
      obtain ⟨c₂', vs', hc₂', _, _, _, _, _, hcyc'_eq⟩ :=
        exists_oriented_cycle_of_mem_altCycleFactor G hJ_even cyc' hmem_t0
      have has_col : ∀ w ∈ cyc'.1, w.2 = (assignAt t₀).2 ∨ w.2 = c₂' := by
        intro w hw
        rw [hcyc'_eq, mem_sym2AltAssigns_iff] at hw
        rcases hw with ⟨i, _, rfl⟩
        dsimp only
        split_ifs <;> simp
      rcases hc'_in_cyc' with ⟨yc, hyc, hycc⟩
      rcases hz_in_cyc' with ⟨yz, hyz, hyzc⟩
      have hc'_or := has_col yc hyc
      have hz_or := has_col yz hyz
      rw [hycc] at hc'_or
      rw [hyzc] at hz_or
      intro w hw
      rcases hc'_or with hca | hcb <;> rcases hz_or with hza | hzb
      · exact absurd (hca.trans hza.symm) hc'_ne
      · rcases has_col w hw with hw1 | hw2
        · right; exact hw1.trans hca.symm
        · left; exact hw2.trans hzb.symm
      · rcases has_col w hw with hw1 | hw2
        · left; exact hw1.trans hza.symm
        · right; exact hw2.trans hcb.symm
      · exact absurd (hcb.trans hzb.symm) hc'_ne
    have hz'_col : z'.2 = z_prev.2 := (hcols_cyc' z' hz'_cyc').resolve_right hz'_col_ne
    have hz'_eq_prev : z' = z_prev := Prod.ext hz'_edge hz'_col
    apply Subtype.ext
    ext w
    constructor
    · intro hw
      by_cases hwer : w ∈ cyc.1.erase z_prev
      · exact Finset.erase_subset _ _ hwer
      · have hwz' : w ∈ cyc'.1 \ cyc.1.erase z_prev := Finset.mem_sdiff.2 ⟨hw, hwer⟩
        rw [hz'_eq, Finset.mem_singleton, hz'_eq_prev] at hwz'
        rwa [hwz']
    · intro hw
      by_cases hwz : w = z_prev
      · rw [hwz, ← hz'_eq_prev]
        exact hz'_cyc'
      · exact hsub_erase (Finset.mem_erase.2 ⟨hwz, hw⟩)
  -- Vertex-membership uniqueness helper for resource uniqueness
  have hvertex_edge_unique : ∀ (t₁ t₂ : Fin j) (v : V),
      v ∈ ((assignAt t₁).1 : Sym2 V) → v ∈ ((assignAt t₂).1 : Sym2 V) →
      t₁.1 % 2 = t₂.1 % 2 → t₁ = t₂ := by
    intro t₁ t₂ v hv1 hv2 hpar
    have hidx_of : ∀ (t : Fin j), v ∈ ((assignAt t).1 : Sym2 V) →
        ∃ k : Fin j, vs_c[k.1]'(by rw [hvs_len]; exact k.2) = v ∧
          (t = k ∨ (t.1 + 1) % j = k.1) := by
      intro t hv
      rw [he_get_eq t, Sym2.mem_iff] at hv
      rcases hv with h_l | h_r
      · rw [List.getElem_append_left (by rw [hvs_len]; exact t.2)] at h_l
        exact ⟨t, h_l.symm, Or.inl rfl⟩
      · by_cases htl : t.1 + 1 < j
        · rw [List.getElem_append_left (by rw [hvs_len]; exact htl)] at h_r
          refine ⟨⟨t.1 + 1, htl⟩, h_r.symm, Or.inr (Nat.mod_eq_of_lt htl)⟩
        · have htj : t.1 + 1 = j := by omega
          have hl : (vs_c ++ [a₀])[t.1 + 1]'(by rw [hvs_app_len]; omega) =
              vs_c[0]'(by rw [hvs_len]; exact hj0) := by
            rw [List.getElem_append_right (by rw [hvs_len]; omega)]
            have hsub : t.1 + 1 - vs_c.length = 0 := by rw [hvs_len]; omega
            simp [vs_c, a₀]
          rw [hl] at h_r
          refine ⟨⟨0, hj0⟩, h_r.symm, Or.inr (by simp [htj])⟩
    rcases hidx_of t₁ hv1 with ⟨k₁, hk1v, hrel1⟩
    rcases hidx_of t₂ hv2 with ⟨k₂, hk2v, hrel2⟩
    have hfin_k : (⟨k₁.1, by rw [hvs_len]; exact k₁.2⟩ : Fin vs_c.length) =
        ⟨k₂.1, by rw [hvs_len]; exact k₂.2⟩ :=
      (List.nodup_iff_injective_get.1 hnodup_v) (by simpa using hk1v.trans hk2v.symm)
    have hk12 : k₁ = k₂ := by
      have hval := congrArg Fin.val hfin_k
      exact Fin.ext hval
    subst hk12
    rcases hj_even with ⟨half, hhalf⟩
    have hj_2half : j = 2 * half := by
      change cyc.1.card = 2 * half
      rw [hhalf, two_mul]
    have hj_par : ∀ a : ℕ, (a + 1) % j % 2 ≠ a % 2 := by
      intro a
      rw [hj_2half, Nat.mod_mod_of_dvd (a + 1) ⟨half, rfl⟩]
      omega
    rcases hrel1 with rfl | h1 <;> rcases hrel2 with rfl | h2
    · rfl
    · exfalso; rw [← h2] at hpar; exact absurd hpar (hj_par t₂.1)
    · exfalso; rw [← h1] at hpar; exact absurd hpar.symm (hj_par t₁.1)
    · ext
      by_cases ha1 : t₁.1 + 1 < j <;> by_cases ha2 : t₂.1 + 1 < j
      · rw [Nat.mod_eq_of_lt ha1] at h1
        rw [Nat.mod_eq_of_lt ha2] at h2
        omega
      · have htj2 : t₂.1 + 1 = j := by omega
        rw [htj2, Nat.mod_self] at h2
        rw [Nat.mod_eq_of_lt ha1] at h1
        omega
      · have htj1 : t₁.1 + 1 = j := by omega
        rw [htj1, Nat.mod_self] at h1
        rw [Nat.mod_eq_of_lt ha2] at h2
        omega
      · omega
  -- Resource uniqueness for `t ≠ 0`
  have hres_unique : ∀ (t : Fin j) (ht0 : t ≠ ⟨0, hj0⟩) (r : Res G Q) (w : Assign G Q),
      w ∈ S ∪ cyc.1 → meets G (J := J) (assignAt t) (.inl r) → meets G (J := J) w (.inl r) →
      w = assignAt t := by
    intro t ht0 r w hwS hma hmw
    cases r with
    | inl e' =>
      have he1 : (assignAt t).1 = e' := hma
      have he2 : w.1 = e' := hmw
      obtain ⟨k, hk2, hkj, hvin⟩ := hy_has_rest t ht0
      have hw_not_S : w ∉ S := fun h =>
        hrest_fresh _ (hrest_mem_vs hk2 hkj) (mem_usedVerts_of_mem G h (by rwa [he2, ← he1]))
      rcases (hcyc_iff w).1 ((Finset.mem_union.1 hwS).resolve_left hw_not_S) with ⟨t', rfl⟩
      have hfst : es_c.get ⟨t'.1, by rw [hes_len]; exact t'.2⟩ =
          es_c.get ⟨t.1, by rw [hes_len]; exact t.2⟩ := by
        have := congrArg Subtype.val (he2.trans he1.symm)
        dsimp only [assignAt] at this
        exact this
      have htt : t'.1 = t.1 := Fin.mk.inj ((List.nodup_iff_injective_get.1 hes_nodup) hfst)
      congr 1; exact Fin.ext htt
    | inr vc =>
      have hc1 : (assignAt t).2 = vc.2 := hma.1
      have hc2 : w.2 = vc.2 := hmw.1
      have hv1 : vc.1 ∈ ((assignAt t).1 : Sym2 V) := hma.2
      have hv2 : vc.1 ∈ (w.1 : Sym2 V) := hmw.2
      have ht1 : 1 ≤ t.1 := by have : t.1 ≠ 0 := fun h => ht0 (Fin.ext h); omega
      have hw_not_S : w ∉ S := by
        by_cases hv_rest : vc.1 ∈ rest
        · exact fun h => hrest_fresh _ hv_rest (mem_usedVerts_of_mem G h hv2)
        · -- Then `t = 1` (`b₀`) or `t = j - 1` (`a₀`), so color is `c'`!
          have ht_odd : t.1 % 2 = 1 := by
            rw [he_get_eq t, Sym2.mem_iff] at hv1
            rcases hv1 with h_l | h_r
            · rw [List.getElem_append_left (by rw [hvs_len]; exact t.2)] at h_l
              by_cases ht2 : 2 ≤ t.1
              · exact absurd (h_l ▸ hrest_mem_vs ht2 t.2) hv_rest
              · have : t.1 = 1 := by omega
                simp [this]
            · by_cases htl : t.1 + 1 < j
              · rw [List.getElem_append_left (by rw [hvs_len]; exact htl)] at h_r
                exact absurd (h_r ▸ hrest_mem_vs (by omega) htl) hv_rest
              · obtain ⟨m, hm⟩ := hj_even
                omega
          have hcol_c' : vc.2 = c' := by
            rw [← hc1]
            simp [assignAt, ht_odd]
          exact fun h => hc'_fresh (hc2.trans hcol_c' ▸ mem_usedColors_of_mem G h)
      rcases (hcyc_iff w).1 ((Finset.mem_union.1 hwS).resolve_left hw_not_S) with ⟨t', rfl⟩
      have hpar : t'.1 % 2 = t.1 % 2 := by
        have := hc2.trans hc1.symm
        dsimp [assignAt] at this
        split_ifs at this with hp1 hp2
        · omega
        · exact absurd this hc'_ne.symm
        · exact absurd this hc'_ne
        · omega
      congr 1
      exact hvertex_edge_unique t' t vc.1 hv2 hv1 hpar
  -- Now prove no cycle `σ` in `incGraph ... (S ∪ cyc.1)` at `.inl z₀`!
  rintro ⟨σ, hσ⟩
  have hno_sup_tail : ∀ t : Fin j, t ≠ ⟨0, hj0⟩ →
      (.inl (assignAt t) : Assign G Q ⊕ Factor G Q J) ∉ σ.support := by
    intro t ht0
    refine not_mem_support_of_unique_link hσ (.inl (assignAt t)) ?_
    intro y₁ y₂ hadj1 hadj2 ⟨w₁, hw1_ne, hadjw1⟩ ⟨w₂, hw2_ne, hadjw2⟩
    have hmust_cyc : ∀ y : Assign G Q ⊕ Factor G Q J,
        (incGraph G Q J (S ∪ cyc.1)).Adj (.inl (assignAt t)) y →
        (∃ w ≠ .inl (assignAt t), (incGraph G Q J (S ∪ cyc.1)).Adj y w) →
        y = .inr (.inr cyc) := by
      intro y hadj ⟨w, hw_ne, hadjw⟩
      cases y with
      | inl _ => simp [incGraph] at hadj
      | inr f =>
        cases w with
        | inr _ => simp [incGraph] at hadjw
        | inl a =>
          have ha_ne : a ≠ assignAt t := fun h => hw_ne (congrArg Sum.inl h)
          cases f with
          | inl r =>
            exact absurd (hres_unique t ht0 r a hadjw.1 hadj.2.2 hadjw.2.2) ha_ne
          | inr cyc' =>
            congr 2
            exact hcyc_unique cyc' hadj.2.1 ⟨t, ht0, hadj.2.2⟩
    exact (hmust_cyc y₁ hadj1 ⟨w₁, hw1_ne, hadjw1⟩).trans
      (hmust_cyc y₂ hadj2 ⟨w₂, hw2_ne, hadjw2⟩).symm
  have hno_cyc_node : (.inr (.inr cyc) : Assign G Q ⊕ Factor G Q J) ∉ σ.support := by
    intro hmem
    obtain ⟨u₁, u₂, hne, hadj1, hadj2, hsup1, hsup2, _, _⟩ :=
      exists_two_cycle_neighbors_with_deg hσ hmem
    cases u₁ with
    | inr _ => simp [incGraph] at hadj1
    | inl y₁ =>
      cases u₂ with
      | inr _ => simp [incGraph] at hadj2
      | inl y₂ =>
        rcases (hcyc_iff y₁).1 hadj1.2.2 with ⟨t₁, rfl⟩
        rcases (hcyc_iff y₂).1 hadj2.2.2 with ⟨t₂, rfl⟩
        by_cases ht1 : t₁ = ⟨0, hj0⟩
        · have ht2 : t₂ ≠ ⟨0, hj0⟩ := fun h => hne (by rw [ht1, h])
          exact hno_sup_tail t₂ ht2 hsup2
        · exact hno_sup_tail t₁ ht1 hsup1
  refine hno_z₀ (incGraph_hasCycleAt_of_avoid G hσ ?_ ?_)
  · intro y hy
    obtain ⟨u₁, _, _, hadj1, _⟩ := exists_two_cycle_neighbors_with_deg hσ hy
    cases u₁ with
    | inl _ => simp [incGraph] at hadj1
    | inr _ =>
      rcases Finset.mem_union.1 hadj1.1 with hyS | hyC
      · exact hyS
      · rcases (hcyc_iff y).1 hyC with ⟨t, rfl⟩
        by_cases ht0 : t = ⟨0, hj0⟩
        · rwa [ht0, hassign0]
        · exact absurd hy (hno_sup_tail t ht0)
  · intro cyc' hcyc_sup
    obtain ⟨u₁, _, _, hadj1, _⟩ := exists_two_cycle_neighbors_with_deg hσ hcyc_sup
    cases u₁ with
    | inr _ => simp [incGraph] at hadj1
    | inl y =>
      have hsub' : cyc'.1 ⊆ S ∪ cyc.1 := hadj1.2.1
      intro w hw
      rcases Finset.mem_union.1 (hsub' hw) with hwS | hwC
      · exact hwS
      · rcases (hcyc_iff w).1 hwC with ⟨t, rfl⟩
        by_cases ht0 : t = ⟨0, hj0⟩
        · rwa [ht0, hassign0]
        · exfalso
          have heq : cyc' = cyc := hcyc_unique cyc' hsub' ⟨t, ht0, hw⟩
          exact hno_cyc_node (heq ▸ hcyc_sup)

end FreshExclusion

section TranscriptAndDeterminism

variable {V : Type*} (G : SimpleGraph V)

private def IsBipartiteChain {α β : Type*} (G' : SimpleGraph (α ⊕ β)) (cur : α) :
    List (β × α) → Prop
  | [] => True
  | (f, z') :: rest =>
      G'.Adj (.inl cur) (.inr f) ∧ G'.Adj (.inr f) (.inl z') ∧ IsBipartiteChain G' z' rest

private lemma altCycleFactor_card_mem_J [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {J : Finset ℕ} (cyc : AltCycleFactor G Q J) : cyc.1.card ∈ J := by
  rcases cyc.2 with ⟨_, q, c₁, c₂, hq_cyc, hq_lenJ, _, hEq⟩
  have hcard : cyc.1.card = q.length := by
    rw [hEq]
    exact card_altCycleAssigns_of_isCycle G hq_cyc c₁ c₂
  rwa [hcard]

private lemma bipartite_walk_decompose_aux {α β : Type*} {G' : SimpleGraph (α ⊕ β)}
    (hleft : ∀ a₁ a₂, ¬ G'.Adj (.inl a₁) (.inl a₂))
    (hright : ∀ b₁ b₂, ¬ G'.Adj (.inr b₁) (.inr b₂)) :
    ∀ (n : ℕ) {a b : α} (w : G'.Walk (.inl a) (.inl b)), w.length ≤ n →
      ∃ steps : List (β × α),
        2 * steps.length = w.length ∧
        IsBipartiteChain G' a steps ∧
        (∀ y : α, Sum.inl y ∈ w.support → y = a ∨ ∃ p ∈ steps, p.2 = y) ∧
        (∀ f : β, Sum.inr f ∈ w.support → ∃ p ∈ steps, p.1 = f)
  | 0, a, b, w, hw0 => by
    cases w with
    | nil =>
      refine ⟨[], rfl, trivial, ?_, ?_⟩
      · intro y hy
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, Sum.inl.injEq] at hy
        exact Or.inl hy
      · intro f hf
        simp at hf
    | cons _ _ =>
      simp [SimpleGraph.Walk.length_cons] at hw0
  | n + 1, a, b, w, hwn => by
    cases w with
    | nil =>
      refine ⟨[], rfl, trivial, ?_, ?_⟩
      · intro y hy
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton, Sum.inl.injEq] at hy
        exact Or.inl hy
      · intro f hf
        simp at hf
    | cons hadj1 w1 =>
      rename_i u
      cases u with
      | inl a' => exact absurd hadj1 (hleft a a')
      | inr f =>
        cases w1 with
        | cons hadj2 w2 =>
          rename_i v
          cases v with
          | inr f' => exact absurd hadj2 (hright f f')
          | inl z' =>
            have hw2_len : w2.length ≤ n := by
              simp only [SimpleGraph.Walk.length_cons] at hwn
              omega
            obtain ⟨steps', hlen', hchain', hy', hf'⟩ :=
              bipartite_walk_decompose_aux hleft hright n w2 hw2_len
            refine ⟨(f, z') :: steps', ?_, ⟨hadj1, hadj2, hchain'⟩, ?_, ?_⟩
            · simp only [List.length_cons, SimpleGraph.Walk.length_cons]
              omega
            · intro y hy
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons, Sum.inl.injEq] at hy
              rcases hy with rfl | h_in | h_sup
              · exact Or.inl rfl
              · cases h_in
              · rcases hy' y h_sup with hyz' | ⟨p, hp, rfl⟩
                · subst hyz'
                  exact Or.inr ⟨(f, y), List.mem_cons_self, rfl⟩
                · exact Or.inr ⟨p, List.mem_cons_of_mem _ hp, rfl⟩
            · intro f'' hf
              simp only [SimpleGraph.Walk.support_cons, List.mem_cons, Sum.inr.injEq] at hf
              rcases hf with h_a | rfl | h_sup
              · cases h_a
              · exact ⟨(f'', z'), List.mem_cons_self, rfl⟩
              · rcases hf' f'' h_sup with ⟨p, hp, rfl⟩
                exact ⟨p, List.mem_cons_of_mem _ hp, rfl⟩

private lemma bipartite_walk_decompose {α β : Type*} {G' : SimpleGraph (α ⊕ β)}
    (hleft : ∀ a₁ a₂, ¬ G'.Adj (.inl a₁) (.inl a₂))
    (hright : ∀ b₁ b₂, ¬ G'.Adj (.inr b₁) (.inr b₂))
    {a b : α} (w : G'.Walk (.inl a) (.inl b)) :
      ∃ steps : List (β × α),
        2 * steps.length = w.length ∧
        IsBipartiteChain G' a steps ∧
        (∀ y : α, Sum.inl y ∈ w.support → y = a ∨ ∃ p ∈ steps, p.2 = y) ∧
        (∀ f : β, Sum.inr f ∈ w.support → ∃ p ∈ steps, p.1 = f) :=
  bipartite_walk_decompose_aux hleft hright w.length w le_rfl

private def stepAdd [DecidableEq V] {Q : ℕ} {J : Finset ℕ} :
    Factor G Q J × Assign G Q → Finset (Assign G Q)
  | (.inl _, z') => {z'}
  | (.inr cyc, _) => cyc.1

private def finalSet [DecidableEq V] {Q : ℕ} {J : Finset ℕ} (S : Finset (Assign G Q)) :
    List (Factor G Q J × Assign G Q) → Finset (Assign G Q)
  | [] => S
  | st :: rest => finalSet (S ∪ stepAdd G st) rest

private lemma subset_finalSet [DecidableEq V] {Q : ℕ} {J : Finset ℕ} :
    ∀ (steps : List (Factor G Q J × Assign G Q)) (S : Finset (Assign G Q)),
      S ⊆ finalSet G S steps
  | [], _ => Finset.Subset.refl _
  | st :: rest, S =>
    Finset.Subset.trans Finset.subset_union_left (subset_finalSet rest (S ∪ stepAdd G st))

private lemma stepAdd_subset_finalSet [DecidableEq V] {Q : ℕ} {J : Finset ℕ} :
    ∀ (steps : List (Factor G Q J × Assign G Q)) (S : Finset (Assign G Q))
      {st : Factor G Q J × Assign G Q}, st ∈ steps → stepAdd G st ⊆ finalSet G S steps
  | [], _, _, h => by simp at h
  | st₀ :: rest, S, st, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | hrest
    · exact Finset.Subset.trans Finset.subset_union_right (subset_finalSet G rest _)
    · exact stepAdd_subset_finalSet rest (S ∪ stepAdd G st₀) hrest

private lemma finalSet_subset_of_steps [DecidableEq V] {Q : ℕ} {J : Finset ℕ} :
    ∀ (steps : List (Factor G Q J × Assign G Q)) {S S₀ : Finset (Assign G Q)},
      S ⊆ S₀ → (∀ st ∈ steps, stepAdd G st ⊆ S₀) → finalSet G S steps ⊆ S₀
  | [], _, _, hS, _ => hS
  | st :: rest, S, S₀, hS, hsteps => by
    refine finalSet_subset_of_steps rest
      (Finset.union_subset hS (hsteps st List.mem_cons_self))
      (fun u hu => hsteps u (List.mem_cons_of_mem _ hu))

private lemma card_stepAdd_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (p : Params) {Q : ℕ}
    (st : Factor G Q p.J × Assign G Q) : (stepAdd G st).card ≤ p.g := by
  rcases st with ⟨f, z'⟩
  cases f with
  | inl _ =>
    simp only [stepAdd, Finset.card_singleton]
    have := p.hg_ge
    omega
  | inr cyc =>
    have hj := altCycleFactor_card_mem_J G cyc
    simp only [Params.J, Finset.mem_filter, Finset.mem_Icc] at hj
    simp only [stepAdd]
    omega

private lemma card_finalSet_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (p : Params) {Q : ℕ} :
    ∀ (steps : List (Factor G Q p.J × Assign G Q)) (S : Finset (Assign G Q)),
      (finalSet G S steps).card ≤ S.card + steps.length * p.g
  | [], S => by simp [finalSet]
  | st :: rest, S => by
    have ih := card_finalSet_le p rest (S ∪ stepAdd G st)
    have hadd := card_stepAdd_le G p st
    have hunion : (S ∪ stepAdd G st).card ≤ S.card + p.g :=
      (Finset.card_union_le S (stepAdd G st)).trans (Nat.add_le_add_left hadd S.card)
    simp only [finalSet, List.length_cons]
    rw [Nat.add_mul, Nat.one_mul]
    omega

private lemma sym2_eq_of_mem_mem_ne {V : Type*} {e : Sym2 V} {v w : V}
    (hv : v ∈ e) (hw : w ∈ e) (hvw : v ≠ w) : e = s(v, w) := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hv hw
    rw [Sym2.eq_iff]
    rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
    · exact absurd rfl hvw
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hvw

private lemma exists_other_endpoint [DecidableEq V] (e : G.edgeSet) {v : V} (_hv : v ∈ (e : Sym2 V)) :
    ∃ w : V, w ∈ (e : Sym2 V) ∧ w ≠ v := by
  let a := (dirEdge G e).1
  let b := (dirEdge G e).2
  have hab : a ≠ b := dirEdge_ne G e
  have heq : (e : Sym2 V) = s(a, b) := dirEdge_eq G e
  by_cases ha : a = v
  · refine ⟨b, ?_, fun h => hab (ha.trans h.symm)⟩
    rw [heq]
    exact Sym2.mem_mk_right _ _
  · refine ⟨a, ?_, ha⟩
    rw [heq]
    exact Sym2.mem_mk_left _ _

private lemma one_le_d (p : Params) {D : ℕ} (hD : 1 ≤ D) : 1 ≤ p.d D := by
  unfold Params.d
  refine Nat.le_floor ?_
  have h1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  simpa using Real.one_le_rpow h1 p.ν_pos.le

private lemma pEdge_le_d_div_D (p : Params) {D : ℕ} (hD : 1 ≤ D) :
    p.pEdge D ≤ (p.d D : ℝ) / (D : ℝ) := by
  unfold Params.pEdge
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hDpos (p.D_le_Q D)

private lemma J_card_le (p : Params) : p.J.card ≤ p.g := by
  have hsub : p.J ⊆ Finset.Icc 1 p.g := by
    intro j hj
    simp only [Params.J, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    omega
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma mem_J_bounds (p : Params) {j : ℕ} (hj : j ∈ p.J) : 4 ≤ j ∧ j ≤ p.g := by
  simp only [Params.J, Finset.mem_filter, Finset.mem_Icc] at hj
  omega

end TranscriptAndDeterminism

section SingleWitnessSum

variable {V : Type*}

private noncomputable def cBranch (p : Params) : ℝ :=
  9 + 3 * (p.g : ℝ) ^ 2 + 6 * (p.g : ℝ) ^ 3 + 3 * (p.g : ℝ) ^ 3 * (2 * (p.g : ℝ)) ^ p.g

private lemma nine_le_cBranch (p : Params) : (9 : ℝ) ≤ cBranch p := by
  unfold cBranch
  have h1 : 0 ≤ 3 * (p.g : ℝ) ^ 2 + 6 * (p.g : ℝ) ^ 3 +
      3 * (p.g : ℝ) ^ 3 * (2 * (p.g : ℝ)) ^ p.g := by positivity
  linarith

private lemma cBranch_pos (p : Params) : 0 < cBranch p :=
  lt_of_lt_of_le (by norm_num) (nine_le_cBranch p)

private def AttachProp [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) (D : ℕ)
    (Cont : Finset (Assign G (p.Q D)) → GlobalSample G (p.Q D) → Prop) :
    Finset (Assign G (p.Q D)) → Assign G (p.Q D) → ℕ → Bool → GlobalSample G (p.Q D) → Prop
  | S, _, 0, needBreak, s => needBreak = false ∧ Cont S s
  | S, cur, r + 1, needBreak, s =>
      (∃ z' ∈ S, AttachProp G p D Cont S z' r needBreak s) ∨
      (∃ c ∈ usedColors G S, let z' : Assign G (p.Q D) := (cur.1, c);
        z' ∉ S ∧ AttachProp G p D Cont (insert z' S) z' r false s) ∨
      (∃ c : Fin (p.Q D), let z' : Assign G (p.Q D) := (cur.1, c);
        z' ∉ S ∧ c ∉ usedColors G S ∧
        AttachProp G p D Cont (insert z' S) z' r needBreak s) ∨
      (∃ v ∈ (cur.1 : Sym2 V).toFinset, ∃ w ∈ usedVerts G S,
        ∃ hwAdj : G.Adj v w,
          let z' : Assign G (p.Q D) := (⟨s(v, w), G.mem_edgeSet.2 hwAdj⟩, cur.2);
          z' ∉ S ∧ AttachProp G p D Cont (insert z' S) z' r false s) ∨
      (∃ v ∈ (cur.1 : Sym2 V).toFinset, ∃ e' ∈ incidentEdgesFinset G v,
        let z' : Assign G (p.Q D) := (e', cur.2);
        z' ∉ S ∧ AttachProp G p D Cont (insert z' S) z' r needBreak s) ∨
      (∃ j ∈ p.J, ∃ cyc : AltCycleFactor G (p.Q D) p.J,
        cyc.1.card = j ∧ cyc.1 ⊆ S ∧ cur ∈ cyc.1 ∧
        ∃ z' ∈ cyc.1, AttachProp G p D Cont S z' r needBreak s) ∨
      (∃ j ∈ p.J, ∃ b ∈ Finset.Ico 2 j, ∃ P ∈ S.powersetCard b,
        ∃ cyc : AltCycleFactor G (p.Q D) p.J,
          cyc.1.card = j ∧ cyc.1 ∩ S = P ∧
          ∃ z' ∈ cyc.1, AttachProp G p D Cont (S ∪ cyc.1) z' r false s) ∨
      (∃ j ∈ p.J, ∃ cyc : AltCycleFactor G (p.Q D) p.J,
        cyc.1.card = j ∧ cur ∈ cyc.1 ∧ cyc.1 ∩ S = {cur} ∧
        ¬ IsFreshOnePin G cur (usedColors G S) (usedVerts G S) cyc ∧
        ∃ z' ∈ cyc.1, AttachProp G p D Cont (S ∪ cyc.1) z' r false s) ∨
      (∃ j ∈ p.J, ∃ cyc : AltCycleFactor G (p.Q D) p.J,
        cyc.1.card = j ∧ cur ∈ cyc.1 ∧ cyc.1 ∩ S = {cur} ∧
        IsFreshOnePin G cur (usedColors G S) (usedVerts G S) cyc ∧
        ∃ z' ∈ cyc.1, AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s)

private lemma attachProp_false_of_steps [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) (D : ℕ)
    (Cont : Finset (Assign G (p.Q D)) → GlobalSample G (p.Q D) → Prop)
    (S₀ : Finset (Assign G (p.Q D))) (s : GlobalSample G (p.Q D)) :
    ∀ (steps : List (Factor G (p.Q D) p.J × Assign G (p.Q D)))
      (S : Finset (Assign G (p.Q D))) (cur : Assign G (p.Q D)),
      S ⊆ S₀ →
      cur ∈ S →
      IsBipartiteChain (incGraph G (p.Q D) p.J S₀) cur steps →
      (∀ st ∈ steps, stepAdd G st ⊆ S₀) →
      Cont (finalSet G S steps) s →
      AttachProp G p D Cont S cur steps.length false s
  | [], S, _, _, _, _, _, hCont => ⟨rfl, hCont⟩
  | (f, z') :: rest, S, cur, hSS₀, hcurS, ⟨hadj1, hadj2, hrest⟩, hsteps, hCont => by
    have hS'_sub : S ∪ stepAdd G (f, z') ⊆ S₀ :=
      Finset.union_subset hSS₀ (hsteps (f, z') List.mem_cons_self)
    have hrest_steps : ∀ st ∈ rest, stepAdd G st ⊆ S₀ :=
      fun st hst => hsteps st (List.mem_cons_of_mem _ hst)
    simp only [List.length_cons, AttachProp]
    have hCont' : Cont (finalSet G (S ∪ stepAdd G (f, z')) rest) s := by
      simpa [finalSet] using hCont
    have ih := fun hz'mem =>
      attachProp_false_of_steps G p D Cont S₀ s rest (S ∪ stepAdd G (f, z')) z'
        hS'_sub hz'mem hrest hrest_steps hCont'
    cases f with
    | inl r =>
      cases r with
      | inl e =>
        have hcur_e : cur.1 = e := hadj1.2.2
        have hz_e : z'.1 = e := hadj2.2.2
        let st₀ : Factor G (p.Q D) p.J × Assign G (p.Q D) := (.inl (.inl e), z')
        have hS'_eq : S ∪ stepAdd G st₀ = S ∪ {z'} := rfl
        by_cases hzS : z' ∈ S
        · have hS'' : S ∪ stepAdd G st₀ = S := by
            rw [hS'_eq, Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hzS)]
          refine Or.inl ⟨z', hzS, ?_⟩
          have ih' := ih (by rw [hS'']; exact hzS)
          rwa [hS''] at ih'
        · have hS'' : S ∪ stepAdd G st₀ = insert z' S := by
            rw [hS'_eq, Finset.union_comm, Finset.singleton_union]
          have ih' := ih (by rw [hS'']; exact Finset.mem_insert_self _ _)
          rw [hS''] at ih'
          have hz_eq : z' = (cur.1, z'.2) := Prod.ext (hz_e.trans hcur_e.symm) rfl
          by_cases hc : z'.2 ∈ usedColors G S
          · right; left
            refine ⟨z'.2, hc, ?_⟩
            rw [← hz_eq]
            exact ⟨hzS, ih'⟩
          · right; right; left
            refine ⟨z'.2, ?_⟩
            rw [← hz_eq]
            exact ⟨hzS, hc, ih'⟩
      | inr vc =>
        have hcur_vc : cur.2 = vc.2 ∧ vc.1 ∈ (cur.1 : Sym2 V) := hadj1.2.2
        have hz_vc : z'.2 = vc.2 ∧ vc.1 ∈ (z'.1 : Sym2 V) := hadj2.2.2
        let st₀ : Factor G (p.Q D) p.J × Assign G (p.Q D) := (.inl (.inr vc), z')
        have hS'_eq : S ∪ stepAdd G st₀ = S ∪ {z'} := rfl
        by_cases hzS : z' ∈ S
        · have hS'' : S ∪ stepAdd G st₀ = S := by
            rw [hS'_eq, Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hzS)]
          refine Or.inl ⟨z', hzS, ?_⟩
          have ih' := ih (by rw [hS'']; exact hzS)
          rwa [hS''] at ih'
        · have hS'' : S ∪ stepAdd G st₀ = insert z' S := by
            rw [hS'_eq, Finset.union_comm, Finset.singleton_union]
          have ih' := ih (by rw [hS'']; exact Finset.mem_insert_self _ _)
          rw [hS''] at ih'
          have hz_col : z'.2 = cur.2 := hz_vc.1.trans hcur_vc.1.symm
          have hv_mem : vc.1 ∈ (cur.1 : Sym2 V).toFinset := by
            simpa [Sym2.mem_toFinset] using hcur_vc.2
          have he_mem : z'.1 ∈ incidentEdgesFinset G vc.1 := by
            simp only [incidentEdgesFinset, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hz_vc.2
          right; right; right; right; left
          refine ⟨vc.1, hv_mem, z'.1, he_mem, ?_⟩
          have hz_eq : z' = (z'.1, cur.2) := Prod.ext rfl hz_col
          rw [← hz_eq]
          exact ⟨hzS, ih'⟩
    | inr cyc =>
      have hcur_cyc : cur ∈ cyc.1 := hadj1.2.2
      have hz_cyc : z' ∈ cyc.1 := hadj2.2.2
      have ih' := ih (Finset.mem_union_right _ hz_cyc)
      have hj : cyc.1.card ∈ p.J := altCycleFactor_card_mem_J G cyc
      let P := cyc.1 ∩ S
      have hP_pos : 1 ≤ P.card :=
        Finset.card_pos.2 ⟨cur, Finset.mem_inter.2 ⟨hcur_cyc, hcurS⟩⟩
      have hP_le : P.card ≤ cyc.1.card := Finset.card_le_card Finset.inter_subset_left
      by_cases hPj : P.card = cyc.1.card
      · have hP_eq : P = cyc.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hsub : cyc.1 ⊆ S := by
          intro y hy
          exact (Finset.mem_inter.1 (hP_eq.symm ▸ hy)).2
        have hS'' : S ∪ stepAdd G (.inr cyc, z') = S :=
          Finset.union_eq_left.2 hsub
        rw [hS''] at ih'
        right; right; right; right; right; left
        exact ⟨cyc.1.card, hj, cyc, rfl, hsub, hcur_cyc, z', hz_cyc, ih'⟩
      · by_cases hP2 : 2 ≤ P.card
        · right; right; right; right; right; right; left
          refine ⟨cyc.1.card, hj, P.card, Finset.mem_Ico.2 ⟨hP2, by omega⟩, P, ?_,
            cyc, rfl, rfl, z', hz_cyc, ih'⟩
          exact Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, rfl⟩
        · have hP1 : P.card = 1 := by omega
          have hP_sing : P = {cur} := by
            rcases Finset.card_eq_one.1 hP1 with ⟨w, hw⟩
            have hcurP : cur ∈ P := Finset.mem_inter.2 ⟨hcur_cyc, hcurS⟩
            rw [hw, Finset.mem_singleton] at hcurP
            rwa [← hcurP] at hw
          classical
          by_cases hfresh : IsFreshOnePin G cur (usedColors G S) (usedVerts G S) cyc
          · right; right; right; right; right; right; right; right
            exact ⟨cyc.1.card, hj, cyc, rfl, hcur_cyc, hP_sing, hfresh, z', hz_cyc, ih'⟩
          · right; right; right; right; right; right; right; left
            exact ⟨cyc.1.card, hj, cyc, rfl, hcur_cyc, hP_sing, hfresh, z', hz_cyc, ih'⟩

private lemma attachProp_true_of_break [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) (D : ℕ)
    (Cont : Finset (Assign G (p.Q D)) → GlobalSample G (p.Q D) → Prop)
    (S₀ : Finset (Assign G (p.Q D))) (s : GlobalSample G (p.Q D))
    (x₀ : Assign G (p.Q D)) :
    ∀ (steps : List (Factor G (p.Q D) p.J × Assign G (p.Q D)))
      (S : Finset (Assign G (p.Q D))) (cur : Assign G (p.Q D)),
      x₀ ∈ S →
      S ⊆ S₀ →
      cur ∈ S →
      ¬ HasCycleAt (incGraph G (p.Q D) p.J S) (.inl x₀) →
      HasCycleAt (incGraph G (p.Q D) p.J (finalSet G S steps)) (.inl x₀) →
      IsBipartiteChain (incGraph G (p.Q D) p.J S₀) cur steps →
      (∀ st ∈ steps, stepAdd G st ⊆ S₀) →
      Cont (finalSet G S steps) s →
      AttachProp G p D Cont S cur steps.length true s
  | [], S, _, _, _, _, hno, hyes, _, _, _ => by
    simp only [finalSet] at hyes
    exact absurd hyes hno
  | (f, z') :: rest, S, cur, hx₀S, hSS₀, hcurS, hnoS, hyesFinal,
      ⟨hadj1, hadj2, hrest⟩, hsteps, hCont => by
    have hJ_even : ∀ k ∈ p.J, Even k := fun k hk => by
      simp only [Params.J, Finset.mem_filter] at hk; exact hk.2
    have hS'_sub : S ∪ stepAdd G (f, z') ⊆ S₀ :=
      Finset.union_subset hSS₀ (hsteps (f, z') List.mem_cons_self)
    have hrest_steps : ∀ st ∈ rest, stepAdd G st ⊆ S₀ :=
      fun st hst => hsteps st (List.mem_cons_of_mem _ hst)
    have hCont' : Cont (finalSet G (S ∪ stepAdd G (f, z')) rest) s := by
      simpa [finalSet] using hCont
    have hyesFinal' : HasCycleAt (incGraph G (p.Q D) p.J
        (finalSet G (S ∪ stepAdd G (f, z')) rest)) (.inl x₀) := by
      simpa [finalSet] using hyesFinal
    have hif_false : ∀ hz'mem,
        AttachProp G p D Cont (S ∪ stepAdd G (f, z')) z' rest.length false s :=
      fun hz'mem => attachProp_false_of_steps G p D Cont S₀ s rest (S ∪ stepAdd G (f, z')) z'
        hS'_sub hz'mem hrest hrest_steps hCont'
    have hif_true : ∀ hx₀' hz'mem
        (hno' : ¬ HasCycleAt (incGraph G (p.Q D) p.J (S ∪ stepAdd G (f, z'))) (.inl x₀)),
        AttachProp G p D Cont (S ∪ stepAdd G (f, z')) z' rest.length true s :=
      fun hx₀' hz'mem hno' =>
        attachProp_true_of_break G p D Cont S₀ s x₀ rest (S ∪ stepAdd G (f, z')) z'
          hx₀' hS'_sub hz'mem hno' hyesFinal' hrest hrest_steps hCont'
    simp only [List.length_cons, AttachProp]
    cases f with
    | inl r =>
      cases r with
      | inl e =>
        have hcur_e : cur.1 = e := hadj1.2.2
        have hz_e : z'.1 = e := hadj2.2.2
        let st₀ : Factor G (p.Q D) p.J × Assign G (p.Q D) := (.inl (.inl e), z')
        have hS'_eq : S ∪ stepAdd G st₀ = S ∪ {z'} := rfl
        by_cases hzS : z' ∈ S
        · have hS'' : S ∪ stepAdd G st₀ = S := by
            rw [hS'_eq, Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hzS)]
          have ih' := hif_true (by rw [hS'']; exact hx₀S) (by rw [hS'']; exact hzS)
            (by rw [hS'']; exact hnoS)
          rw [hS''] at ih'
          exact Or.inl ⟨z', hzS, ih'⟩
        · have hS'' : S ∪ stepAdd G st₀ = insert z' S := by
            rw [hS'_eq, Finset.union_comm, Finset.singleton_union]
          have hz_eq : z' = (cur.1, z'.2) := Prod.ext (hz_e.trans hcur_e.symm) rfl
          by_cases hc : z'.2 ∈ usedColors G S
          · right; left
            refine ⟨z'.2, hc, ?_⟩
            rw [← hz_eq]
            have ihf := hif_false (by rw [hS'']; exact Finset.mem_insert_self _ _)
            rw [hS''] at ihf
            exact ⟨hzS, ihf⟩
          · right; right; left
            refine ⟨z'.2, ?_⟩
            rw [← hz_eq]
            have hno_ins : ¬ HasCycleAt (incGraph G (p.Q D) p.J (insert z' S)) (.inl x₀) :=
              singleton_fresh_job_preserves G hJ_even hx₀S hnoS hzS hc
            have iht := hif_true
              (by rw [hS'']; exact Finset.mem_insert_of_mem hx₀S)
              (by rw [hS'']; exact Finset.mem_insert_self _ _)
              (by rw [hS'']; exact hno_ins)
            rw [hS''] at iht
            exact ⟨hzS, hc, iht⟩
      | inr vc =>
        have hcur_vc : cur.2 = vc.2 ∧ vc.1 ∈ (cur.1 : Sym2 V) := hadj1.2.2
        have hz_vc : z'.2 = vc.2 ∧ vc.1 ∈ (z'.1 : Sym2 V) := hadj2.2.2
        let st₀ : Factor G (p.Q D) p.J × Assign G (p.Q D) := (.inl (.inr vc), z')
        have hS'_eq : S ∪ stepAdd G st₀ = S ∪ {z'} := rfl
        by_cases hzS : z' ∈ S
        · have hS'' : S ∪ stepAdd G st₀ = S := by
            rw [hS'_eq, Finset.union_eq_left.2 (Finset.singleton_subset_iff.2 hzS)]
          have ih' := hif_true (by rw [hS'']; exact hx₀S) (by rw [hS'']; exact hzS)
            (by rw [hS'']; exact hnoS)
          rw [hS''] at ih'
          exact Or.inl ⟨z', hzS, ih'⟩
        · have hS'' : S ∪ stepAdd G st₀ = insert z' S := by
            rw [hS'_eq, Finset.union_comm, Finset.singleton_union]
          have hz_col : z'.2 = cur.2 := hz_vc.1.trans hcur_vc.1.symm
          obtain ⟨w, hw_mem, hw_ne⟩ := exists_other_endpoint G z'.1 hz_vc.2
          have hv_mem : vc.1 ∈ (cur.1 : Sym2 V).toFinset := by
            simpa [Sym2.mem_toFinset] using hcur_vc.2
          by_cases hw_used : w ∈ usedVerts G S
          · right; right; right; left
            have he_sym2 : (z'.1 : Sym2 V) = s(vc.1, w) :=
              sym2_eq_of_mem_mem_ne hz_vc.2 hw_mem hw_ne.symm
            have hwAdj : G.Adj vc.1 w := by
              rw [← G.mem_edgeSet, ← he_sym2]
              exact z'.1.2
            refine ⟨vc.1, hv_mem, w, hw_used, hwAdj, ?_⟩
            have hz_eq : z' = (⟨s(vc.1, w), G.mem_edgeSet.2 hwAdj⟩, cur.2) :=
              Prod.ext (Subtype.ext he_sym2) hz_col
            rw [← hz_eq]
            have ihf := hif_false (by rw [hS'']; exact Finset.mem_insert_self _ _)
            rw [hS''] at ihf
            exact ⟨hzS, ihf⟩
          · right; right; right; right; left
            have he_mem : z'.1 ∈ incidentEdgesFinset G vc.1 := by
              simp only [incidentEdgesFinset, Finset.mem_filter, Finset.mem_univ, true_and]
              exact hz_vc.2
            refine ⟨vc.1, hv_mem, z'.1, he_mem, ?_⟩
            have hz_eq : z' = (z'.1, cur.2) := Prod.ext rfl hz_col
            rw [← hz_eq]
            have hno_ins : ¬ HasCycleAt (incGraph G (p.Q D) p.J (insert z' S)) (.inl x₀) :=
              singleton_fresh_vc_preserves G hJ_even hx₀S hnoS hzS hz_vc.2 hw_mem hw_ne hw_used
            have iht := hif_true
              (by rw [hS'']; exact Finset.mem_insert_of_mem hx₀S)
              (by rw [hS'']; exact Finset.mem_insert_self _ _)
              (by rw [hS'']; exact hno_ins)
            rw [hS''] at iht
            exact ⟨hzS, iht⟩
    | inr cyc =>
      have hcur_cyc : cur ∈ cyc.1 := hadj1.2.2
      have hz_cyc : z' ∈ cyc.1 := hadj2.2.2
      have hj : cyc.1.card ∈ p.J := altCycleFactor_card_mem_J G cyc
      let P := cyc.1 ∩ S
      have hP_pos : 1 ≤ P.card :=
        Finset.card_pos.2 ⟨cur, Finset.mem_inter.2 ⟨hcur_cyc, hcurS⟩⟩
      have hP_le : P.card ≤ cyc.1.card := Finset.card_le_card Finset.inter_subset_left
      by_cases hPj : P.card = cyc.1.card
      · have hP_eq : P = cyc.1 :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have hsub : cyc.1 ⊆ S := fun y hy => (Finset.mem_inter.1 (hP_eq.symm ▸ hy)).2
        have hS'' : S ∪ stepAdd G (.inr cyc, z') = S := Finset.union_eq_left.2 hsub
        have iht := hif_true (by rw [hS'']; exact hx₀S) (by rw [hS'']; exact hsub hz_cyc)
          (by rw [hS'']; exact hnoS)
        rw [hS''] at iht
        right; right; right; right; right; left
        exact ⟨cyc.1.card, hj, cyc, rfl, hsub, hcur_cyc, z', hz_cyc, iht⟩
      · by_cases hP2 : 2 ≤ P.card
        · right; right; right; right; right; right; left
          refine ⟨cyc.1.card, hj, P.card, Finset.mem_Ico.2 ⟨hP2, by omega⟩, P, ?_,
            cyc, rfl, rfl, z', hz_cyc, hif_false (Finset.mem_union_right _ hz_cyc)⟩
          exact Finset.mem_powersetCard.2 ⟨Finset.inter_subset_right, rfl⟩
        · have hP1 : P.card = 1 := by omega
          have hP_sing : P = {cur} := by
            rcases Finset.card_eq_one.1 hP1 with ⟨w, hw⟩
            have hcurP : cur ∈ P := Finset.mem_inter.2 ⟨hcur_cyc, hcurS⟩
            rw [hw, Finset.mem_singleton] at hcurP
            rwa [← hcurP] at hw
          classical
          by_cases hfresh : IsFreshOnePin G cur (usedColors G S) (usedVerts G S) cyc
          · right; right; right; right; right; right; right; right
            have hno_un : ¬ HasCycleAt (incGraph G (p.Q D) p.J (S ∪ cyc.1)) (.inl x₀) :=
              cyc_fresh_preserves G hJ_even hx₀S hnoS hcurS hfresh
            exact ⟨cyc.1.card, hj, cyc, rfl, hcur_cyc, hP_sing, hfresh, z', hz_cyc,
              hif_true (Finset.mem_union_left _ hx₀S) (Finset.mem_union_right _ hz_cyc) hno_un⟩
          · right; right; right; right; right; right; right; left
            exact ⟨cyc.1.card, hj, cyc, rfl, hcur_cyc, hP_sing, hfresh, z', hz_cyc,
              hif_false (Finset.mem_union_right _ hz_cyc)⟩

private lemma card_filter_subset_le_pow {α : Type*} [DecidableEq α]
    {V' : Type*} [Fintype V'] [DecidableEq V'] (f : α → Finset V') [Fintype α]
    (hf : Function.Injective f) (S : Finset V') (j : ℕ) :
    (Finset.univ.filter (fun a : α => (f a).card = j ∧ f a ⊆ S)).card ≤ S.card ^ j := by
  classical
  have hmaps : Set.MapsTo f (Finset.univ.filter (fun a : α => (f a).card = j ∧ f a ⊆ S))
      (S.powersetCard j) := by
    intro a ha
    rw [Finset.mem_coe, Finset.mem_filter] at ha
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨ha.2.2, ha.2.1⟩
  calc
    (Finset.univ.filter (fun a : α => (f a).card = j ∧ f a ⊆ S)).card
      ≤ (S.powersetCard j).card := Finset.card_le_card_of_injOn f hmaps (fun _ _ _ _ h => hf h)
    _ = Nat.choose S.card j := Finset.card_powersetCard j S
    _ ≤ S.card ^ j := by
      have hdesc : S.card.descFactorial j = j.factorial * Nat.choose S.card j :=
        Nat.descFactorial_eq_factorial_mul_choose S.card j
      have h1 : Nat.choose S.card j ≤ j.factorial * Nat.choose S.card j :=
        Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
      exact h1.trans (hdesc ▸ Nat.descFactorial_le_pow S.card j)

private lemma card_toFinset_le_two {V' : Type*} [DecidableEq V'] (e : Sym2 V') :
    e.toFinset.card ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    have hsub : s(a, b).toFinset ⊆ ({a, b} : Finset V') := by
      intro v hv
      simp only [Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      exact hv
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma probOf_insert_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {D : ℕ}
    (S : Finset (Assign G (p.Q D))) (z' : Assign G (p.Q D)) (hz' : z' ∉ S) :
    (p.pEdge D) ^ (insert z' S).card = (p.pEdge D) ^ S.card * p.pEdge D := by
  rw [Finset.card_insert_of_notMem hz', pow_succ]

private lemma probOf_union_sdiff_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {D : ℕ}
    (S F : Finset (Assign G (p.Q D))) :
    (p.pEdge D) ^ (S ∪ F).card = (p.pEdge D) ^ S.card * (p.pEdge D) ^ (F \ S).card := by
  have hcard : (S ∪ F).card = S.card + (F \ S).card := by
    have hun : S ∪ F = S ∪ (F \ S) := by simp [Finset.union_sdiff_self_eq_union]
    rw [hun, Finset.card_union_of_disjoint disjoint_sdiff_self_right]
  rw [hcard, pow_add]

private lemma card_sdiff_eq_of_inter [DecidableEq V]
    {A B P : Finset V} (hinter : A ∩ B = P) : (A \ B).card = A.card - P.card := by
  have hsub : P ⊆ A := hinter ▸ Finset.inter_subset_left
  have hsdiff : A \ B = A \ P := by
    ext x
    simp only [Finset.mem_sdiff, ← hinter, Finset.mem_inter]
    tauto
  rw [hsdiff, Finset.card_sdiff_of_subset hsub]

private lemma branch8_prob_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : G.maxDegree ≤ D)
    (Cont : Finset (Assign G (p.Q D)) → GlobalSample G (p.Q D) → Prop)
    (S : Finset (Assign G (p.Q D))) (cur : Assign G (p.Q D))
    (r : ℕ) (M W Bfac : ℝ)
    (hM1 : 1 ≤ M) (hW0 : 0 ≤ W) (hBfac0 : 0 ≤ Bfac) (hS_le_M : (S.card : ℝ) ≤ M)
    (hDinv_le_B : (D : ℝ)⁻¹ ≤ Bfac)
    (ih_false : ∀ (cyc : AltCycleFactor G (p.Q D) p.J) (z' : Assign G (p.Q D)),
      (sampleDist G p (by omega : 1 ≤ D)).probOf
        {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s} ≤
        (p.pEdge D) ^ (S ∪ cyc.1).card * W) :
    (sampleDist G p (by omega : 1 ≤ D)).probOf
        {s | ∃ j ∈ p.J, ∃ cyc : AltCycleFactor G (p.Q D) p.J,
          cyc.1.card = j ∧ cur ∈ cyc.1 ∧ cyc.1 ∩ S = {cur} ∧
          ¬ IsFreshOnePin G cur (usedColors G S) (usedVerts G S) cyc ∧
          ∃ z' ∈ cyc.1, AttachProp G p D Cont (S ∪ cyc.1) z' r false s} ≤
      ((p.g : ℝ) ^ 2 + 6 * (p.g : ℝ) ^ 3) * M ^ p.g * (p.d D : ℝ) ^ p.g *
        Bfac * ((p.pEdge D) ^ S.card * W) := by
  classical
  let μ := sampleDist G p (by omega : 1 ≤ D)
  let q := p.pEdge D
  have hq0 : 0 ≤ q := p.pEdge_nonneg D
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hq_divD : q ≤ (p.d D : ℝ) / (D : ℝ) := pEdge_le_d_div_D p hD
  have hQ_le_3D : (p.Q D : ℝ) ≤ 3 * (D : ℝ) := p.Q_le_three_D hD
  have hg6 : 6 ≤ p.g := p.hg_ge
  have hd1 : (1 : ℝ) ≤ (p.d D : ℝ) := by exact_mod_cast one_le_d p hD
  have hM_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → M ^ k₁ ≤ M ^ k₂ :=
    fun hk => pow_le_pow_right₀ hM1 hk
  have hd_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → (p.d D : ℝ) ^ k₁ ≤ (p.d D : ℝ) ^ k₂ :=
    fun hk => pow_le_pow_right₀ hd1 hk
  let F8 : ℕ → Finset (AltCycleFactor G (p.Q D) p.J) := fun j =>
    Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
      cyc.1.card = j ∧ cur ∈ cyc.1 ∧ cyc.1 ∩ S = {cur} ∧
      ¬ IsFreshOnePin G cur (usedColors G S) (usedVerts G S) cyc)
  have hsub : {s | ∃ j ∈ p.J, ∃ cyc : AltCycleFactor G (p.Q D) p.J,
      cyc.1.card = j ∧ cur ∈ cyc.1 ∧ cyc.1 ∩ S = {cur} ∧
      ¬ IsFreshOnePin G cur (usedColors G S) (usedVerts G S) cyc ∧
      ∃ z' ∈ cyc.1, AttachProp G p D Cont (S ∪ cyc.1) z' r false s} ⊆
      ⋃ j ∈ p.J, ⋃ cyc ∈ F8 j, ⋃ z' ∈ cyc.1,
        {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s} := by
    intro s ⟨j, hj, cyc, hcard, hcur, hinter, hnf, z', hz', hs⟩
    exact Set.mem_biUnion hj (Set.mem_biUnion
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcard, hcur, hinter, hnf⟩)
      (Set.mem_biUnion hz' hs))
  calc
    μ.probOf _ ≤ ∑ j ∈ p.J, ∑ cyc ∈ F8 j, ∑ z' ∈ cyc.1,
        μ.probOf {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s} := by
      refine (μ.probOf_mono hsub).trans ((μ.probOf_biUnion_le p.J
        (fun j => ⋃ cyc ∈ F8 j, ⋃ z' ∈ cyc.1,
          {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s})).trans ?_)
      refine Finset.sum_le_sum fun j _ => (μ.probOf_biUnion_le (F8 j)
        (fun cyc => ⋃ z' ∈ cyc.1,
          {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s})).trans ?_
      exact Finset.sum_le_sum fun cyc _ => μ.probOf_biUnion_le cyc.1
        (fun z' => {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s})
    _ ≤ ∑ j ∈ p.J, ((1 + 6 * (p.g : ℝ)) * M * (D : ℝ) ^ (j - 2)) *
        ((p.g : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 1) * W)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_bounds := mem_J_bounds p hj
      have hcyc_inner : ∀ cyc ∈ F8 j,
          ∑ z' ∈ cyc.1, μ.probOf {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s} ≤
            (p.g : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 1) * W) := by
        intro cyc hcyc
        have hcyc_spec := (Finset.mem_filter.1 hcyc).2
        have hsdiff_card : (cyc.1 \ S).card = j - 1 := by
          rw [card_sdiff_eq_of_inter hcyc_spec.2.2.1, hcyc_spec.1, Finset.card_singleton]
        calc
          ∑ z' ∈ cyc.1, μ.probOf {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s}
            ≤ ∑ _z' ∈ cyc.1, q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 1) * W := by
              refine Finset.sum_le_sum fun z' _ => ?_
              have h := ih_false cyc z'
              rw [probOf_union_sdiff_eq G p S cyc.1, hsdiff_card] at h
              have hpow : q ^ (j - 1) ≤ ((p.d D : ℝ) / (D : ℝ)) ^ (j - 1) :=
                pow_le_pow_left₀ hq0 hq_divD (j - 1)
              have h1 : q ^ S.card * q ^ (j - 1) * W ≤
                  q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 1) * W :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow (pow_nonneg hq0 _)) hW0
              exact (h.trans_eq (by dsimp [q])).trans h1
          _ = (cyc.1.card : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 1) * W) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (p.g : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 1) * W) := by
              have hc : (cyc.1.card : ℝ) ≤ (p.g : ℝ) := by
                exact_mod_cast (hcyc_spec.1.symm ▸ hj_bounds.2)
              exact mul_le_mul_of_nonneg_right hc (by positivity)
      have hcnt : ((F8 j).card : ℝ) ≤ (1 + 6 * (p.g : ℝ)) * M * (D : ℝ) ^ (j - 2) := by
        have hnat : (F8 j).card ≤
            (usedColors G S).card * D ^ (j - 2) +
            (j - 2) * (usedVerts G S).card * (p.Q D - 1) * D ^ (j - 3) := by
          refine le_trans (Finset.card_le_card_of_injOn id ?_ (fun _ _ _ _ h => h))
            (card_altCycleFactors_one_pin_nonfresh_le G p hdeg hj cur
              (usedColors G S) (usedVerts G S))
          intro cyc hcyc
          rw [Finset.mem_coe, Finset.mem_filter] at hcyc ⊢
          exact ⟨hcyc.1, hcyc.2.1, hcyc.2.2.1, hcyc.2.2.2.2⟩
        have hR : ((F8 j).card : ℝ) ≤
            ((usedColors G S).card : ℝ) * (D : ℝ) ^ (j - 2) +
            ((j - 2 : ℕ) : ℝ) * ((usedVerts G S).card : ℝ) *
              ((p.Q D - 1 : ℕ) : ℝ) * (D : ℝ) ^ (j - 3) := by
          exact_mod_cast hnat
        have huc : ((usedColors G S).card : ℝ) ≤ M :=
          (by exact_mod_cast card_usedColors_le G S : ((usedColors G S).card : ℝ) ≤ S.card).trans
            hS_le_M
        have huv : ((usedVerts G S).card : ℝ) ≤ 2 * M :=
          (by exact_mod_cast card_usedVerts_le G S : ((usedVerts G S).card : ℝ) ≤ 2 * S.card).trans
            (mul_le_mul_of_nonneg_left hS_le_M zero_le_two)
        have hQ1 : ((p.Q D - 1 : ℕ) : ℝ) ≤ 3 * (D : ℝ) := by
          have hnatQ : p.Q D - 1 ≤ p.Q D := Nat.sub_le _ _
          exact (by exact_mod_cast hnatQ : ((p.Q D - 1 : ℕ) : ℝ) ≤ (p.Q D : ℝ)).trans hQ_le_3D
        have hj2 : ((j - 2 : ℕ) : ℝ) ≤ (p.g : ℝ) := by exact_mod_cast (by omega : j - 2 ≤ p.g)
        have hDexp : (D : ℝ) * (D : ℝ) ^ (j - 3) = (D : ℝ) ^ (j - 2) := by
          rw [← pow_succ', show j - 3 + 1 = j - 2 from by omega]
        have hterm1 : ((usedColors G S).card : ℝ) * (D : ℝ) ^ (j - 2) ≤ M * (D : ℝ) ^ (j - 2) :=
          mul_le_mul_of_nonneg_right huc (pow_nonneg hDpos.le _)
        have hterm2 : ((j - 2 : ℕ) : ℝ) * ((usedVerts G S).card : ℝ) *
              ((p.Q D - 1 : ℕ) : ℝ) * (D : ℝ) ^ (j - 3) ≤
            (p.g : ℝ) * (2 * M) * (3 * (D : ℝ)) * (D : ℝ) ^ (j - 3) := by
          have ha := mul_le_mul hj2 huv (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          have hb := mul_le_mul ha hQ1 (Nat.cast_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right hb (pow_nonneg hDpos.le _)
        refine hR.trans ((add_le_add hterm1 hterm2).trans_eq ?_)
        calc
          M * (D : ℝ) ^ (j - 2) + (p.g : ℝ) * (2 * M) * (3 * (D : ℝ)) * (D : ℝ) ^ (j - 3)
            = M * (D : ℝ) ^ (j - 2) + 6 * (p.g : ℝ) * M * ((D : ℝ) * (D : ℝ) ^ (j - 3)) := by ring
          _ = M * (D : ℝ) ^ (j - 2) + 6 * (p.g : ℝ) * M * (D : ℝ) ^ (j - 2) := by rw [hDexp]
          _ = (1 + 6 * (p.g : ℝ)) * M * (D : ℝ) ^ (j - 2) := by ring
      calc
        ∑ cyc ∈ F8 j, ∑ z' ∈ cyc.1,
            μ.probOf {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s}
          ≤ ∑ _cyc ∈ F8 j, (p.g : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 1) * W) :=
            Finset.sum_le_sum hcyc_inner
        _ = ((F8 j).card : ℝ) *
              ((p.g : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 1) * W)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcnt (by positivity)
    _ ≤ ∑ _j ∈ p.J, ((p.g : ℝ) + 6 * (p.g : ℝ) ^ 2) * M ^ p.g * (p.d D : ℝ) ^ p.g *
          Bfac * (q ^ S.card * W) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_bounds := mem_J_bounds p hj
      have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
      have hDexp : (D : ℝ) ^ (j - 1) = (D : ℝ) ^ (j - 2) * (D : ℝ) := by
        rw [← pow_succ, show j - 2 + 1 = j - 1 from by omega]
      have hpow_D : (D : ℝ) ^ (j - 2) * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 1) =
          (p.d D : ℝ) ^ (j - 1) * (D : ℝ)⁻¹ := by
        have ha : (D : ℝ) ^ (j - 2) ≠ 0 := pow_ne_zero _ hDne
        calc
          (D : ℝ) ^ (j - 2) * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 1)
            = ((D : ℝ) ^ (j - 2) * ((D : ℝ) ^ (j - 2))⁻¹) * ((p.d D : ℝ) ^ (j - 1) * (D : ℝ)⁻¹) := by
              rw [div_pow, hDexp, div_eq_mul_inv, mul_inv]
              ring
          _ = (p.d D : ℝ) ^ (j - 1) * (D : ℝ)⁻¹ := by rw [mul_inv_cancel₀ ha, one_mul]
      have hM_le : M ≤ M ^ p.g := by
        calc M = M ^ 1 := (pow_one M).symm
          _ ≤ M ^ p.g := hM_mono (by omega)
      have hd_le : (p.d D : ℝ) ^ (j - 1) ≤ (p.d D : ℝ) ^ p.g := hd_mono (by omega : j - 1 ≤ p.g)
      have h1 : (p.d D : ℝ) ^ (j - 1) * (D : ℝ)⁻¹ ≤ (p.d D : ℝ) ^ p.g * Bfac :=
        mul_le_mul hd_le hDinv_le_B (inv_nonneg.2 hDpos.le) (pow_nonneg (Nat.cast_nonneg _) _)
      calc
        ((1 + 6 * (p.g : ℝ)) * M * (D : ℝ) ^ (j - 2)) *
            ((p.g : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 1) * W))
          = ((p.g : ℝ) + 6 * (p.g : ℝ) ^ 2) * M *
              ((D : ℝ) ^ (j - 2) * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 1)) * (q ^ S.card * W) := by ring
        _ = ((p.g : ℝ) + 6 * (p.g : ℝ) ^ 2) * M *
              ((p.d D : ℝ) ^ (j - 1) * (D : ℝ)⁻¹) * (q ^ S.card * W) := by rw [hpow_D]
        _ ≤ ((p.g : ℝ) + 6 * (p.g : ℝ) ^ 2) * M ^ p.g *
              ((p.d D : ℝ) ^ p.g * Bfac) * (q ^ S.card * W) := by
            have h0M : 0 ≤ M := le_trans zero_le_one hM1
            have hc0 : 0 ≤ (p.g : ℝ) + 6 * (p.g : ℝ) ^ 2 := by positivity
            have hleft : ((p.g : ℝ) + 6 * (p.g : ℝ) ^ 2) * M ≤
                ((p.g : ℝ) + 6 * (p.g : ℝ) ^ 2) * M ^ p.g :=
              mul_le_mul_of_nonneg_left hM_le hc0
            have hmid := mul_le_mul hleft h1
              (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (inv_nonneg.2 hDpos.le))
              (mul_nonneg hc0 (pow_nonneg h0M _))
            exact mul_le_mul_of_nonneg_right hmid (mul_nonneg (pow_nonneg hq0 _) hW0)
        _ = _ := by ring
    _ ≤ (p.g : ℝ) * (((p.g : ℝ) + 6 * (p.g : ℝ) ^ 2) * M ^ p.g * (p.d D : ℝ) ^ p.g *
          Bfac * (q ^ S.card * W)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hJ : (p.J.card : ℝ) ≤ (p.g : ℝ) := by exact_mod_cast J_card_le p
      exact mul_le_mul_of_nonneg_right hJ (by positivity)
    _ = ((p.g : ℝ) ^ 2 + 6 * (p.g : ℝ) ^ 3) * M ^ p.g * (p.d D : ℝ) ^ p.g *
          Bfac * (q ^ S.card * W) := by ring

private lemma branch9_prob_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : G.maxDegree ≤ D)
    (Cont : Finset (Assign G (p.Q D)) → GlobalSample G (p.Q D) → Prop)
    (S : Finset (Assign G (p.Q D))) (cur : Assign G (p.Q D))
    (r : ℕ) (needBreak : Bool) (M W Bfac : ℝ)
    (hM1 : 1 ≤ M) (hW0 : 0 ≤ W) (hBfac0 : 0 ≤ Bfac)
    (ih_nb : ∀ (cyc : AltCycleFactor G (p.Q D) p.J) (z' : Assign G (p.Q D)),
      (sampleDist G p (by omega : 1 ≤ D)).probOf
        {s | AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s} ≤
        (p.pEdge D) ^ (S ∪ cyc.1).card * (W * Bfac)) :
    (sampleDist G p (by omega : 1 ≤ D)).probOf
        {s | ∃ j ∈ p.J, ∃ cyc : AltCycleFactor G (p.Q D) p.J,
          cyc.1.card = j ∧ cur ∈ cyc.1 ∧ cyc.1 ∩ S = {cur} ∧
          IsFreshOnePin G cur (usedColors G S) (usedVerts G S) cyc ∧
          ∃ z' ∈ cyc.1, AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s} ≤
      (p.g : ℝ) ^ 2 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * ((p.pEdge D) ^ S.card * W) := by
  classical
  let μ := sampleDist G p (by omega : 1 ≤ D)
  let q := p.pEdge D
  have hq0 : 0 ≤ q := p.pEdge_nonneg D
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hQ_pos : 0 < p.Q D := p.Q_pos (by omega : 0 < D)
  have hQ_cast_pos : (0 : ℝ) < (p.Q D : ℝ) := by exact_mod_cast hQ_pos
  have hq_divD : q ≤ (p.d D : ℝ) / (D : ℝ) := pEdge_le_d_div_D p hD
  have hg6 : 6 ≤ p.g := p.hg_ge
  have hd1 : (1 : ℝ) ≤ (p.d D : ℝ) := by exact_mod_cast one_le_d p hD
  have hM_ge1_pow : ∀ k : ℕ, 1 ≤ M ^ k := fun k => one_le_pow₀ hM1
  have hd_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → (p.d D : ℝ) ^ k₁ ≤ (p.d D : ℝ) ^ k₂ :=
    fun hk => pow_le_pow_right₀ hd1 hk
  let F9 : ℕ → Finset (AltCycleFactor G (p.Q D) p.J) := fun j =>
    Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
      cyc.1.card = j ∧ cur ∈ cyc.1 ∧ cyc.1 ∩ S = {cur} ∧
      IsFreshOnePin G cur (usedColors G S) (usedVerts G S) cyc)
  have hsub : {s | ∃ j ∈ p.J, ∃ cyc : AltCycleFactor G (p.Q D) p.J,
      cyc.1.card = j ∧ cur ∈ cyc.1 ∧ cyc.1 ∩ S = {cur} ∧
      IsFreshOnePin G cur (usedColors G S) (usedVerts G S) cyc ∧
      ∃ z' ∈ cyc.1, AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s} ⊆
      ⋃ j ∈ p.J, ⋃ cyc ∈ F9 j, ⋃ z' ∈ cyc.1,
        {s | AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s} := by
    intro s ⟨j, hj, cyc, hcard, hcur, hinter, hfr, z', hz', hs⟩
    exact Set.mem_biUnion hj (Set.mem_biUnion
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcard, hcur, hinter, hfr⟩)
      (Set.mem_biUnion hz' hs))
  calc
    μ.probOf {s | ∃ j ∈ p.J, ∃ cyc : AltCycleFactor G (p.Q D) p.J,
        cyc.1.card = j ∧ cur ∈ cyc.1 ∧ cyc.1 ∩ S = {cur} ∧
        IsFreshOnePin G cur (usedColors G S) (usedVerts G S) cyc ∧
        ∃ z' ∈ cyc.1, AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s}
      ≤ ∑ j ∈ p.J, ∑ cyc ∈ F9 j, ∑ z' ∈ cyc.1,
          μ.probOf {s | AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s} := by
        refine (μ.probOf_mono hsub).trans ((μ.probOf_biUnion_le p.J
          (fun j => ⋃ cyc ∈ F9 j, ⋃ z' ∈ cyc.1,
            {s | AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s})).trans ?_)
        refine Finset.sum_le_sum fun j _ => (μ.probOf_biUnion_le (F9 j)
          (fun cyc => ⋃ z' ∈ cyc.1,
            {s | AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s})).trans ?_
        exact Finset.sum_le_sum fun cyc _ => μ.probOf_biUnion_le cyc.1
          (fun z' => {s | AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s})
    _ ≤ ∑ j ∈ p.J, ((p.Q D : ℝ) * (D : ℝ) ^ (j - 2)) *
        ((p.g : ℝ) * (q ^ S.card * q * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2) * (W * Bfac))) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_bounds := mem_J_bounds p hj
      have hcyc_inner : ∀ cyc ∈ F9 j,
          ∑ z' ∈ cyc.1, μ.probOf {s | AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s} ≤
            (p.g : ℝ) * (q ^ S.card * q * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2) * (W * Bfac)) := by
        intro cyc hcyc
        have hcyc_spec := (Finset.mem_filter.1 hcyc).2
        have hsdiff_card : (cyc.1 \ S).card = j - 1 := by
          rw [card_sdiff_eq_of_inter hcyc_spec.2.2.1, hcyc_spec.1, Finset.card_singleton]
        calc
          ∑ z' ∈ cyc.1, μ.probOf {s | AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s}
            ≤ ∑ _z' ∈ cyc.1, q ^ S.card * q * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2) *
                (W * Bfac) := by
              refine Finset.sum_le_sum fun z' _ => ?_
              have h := ih_nb cyc z'
              rw [probOf_union_sdiff_eq G p S cyc.1, hsdiff_card] at h
              have hj1 : j - 1 = 1 + (j - 2) := by omega
              have hpow : q ^ (j - 1) = q * q ^ (j - 2) := by rw [hj1, pow_add, pow_one]
              have hqpow : q ^ (j - 2) ≤ ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2) :=
                pow_le_pow_left₀ hq0 hq_divD (j - 2)
              calc
                μ.probOf {s | AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s}
                  ≤ q ^ S.card * q ^ (j - 1) * (W * Bfac) :=
                    h.trans_eq (by dsimp [q])
                _ = q ^ S.card * q * q ^ (j - 2) * (W * Bfac) := by rw [hpow]; ring
                _ ≤ q ^ S.card * q * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2) * (W * Bfac) :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hqpow (mul_nonneg (pow_nonneg hq0 _) hq0))
                      (mul_nonneg hW0 hBfac0)
          _ = (cyc.1.card : ℝ) *
                (q ^ S.card * q * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2) * (W * Bfac)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (p.g : ℝ) *
                (q ^ S.card * q * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2) * (W * Bfac)) := by
              have hc : (cyc.1.card : ℝ) ≤ (p.g : ℝ) := by
                exact_mod_cast (hcyc_spec.1.symm ▸ hj_bounds.2)
              exact mul_le_mul_of_nonneg_right hc (by positivity)
      have hcnt : ((F9 j).card : ℝ) ≤ (p.Q D : ℝ) * (D : ℝ) ^ (j - 2) := by
        have hnat : (F9 j).card ≤ (p.Q D - 1) * D ^ (j - 2) := by
          refine le_trans (Finset.card_le_card_of_injOn id ?_ (fun _ _ _ _ h => h))
            (card_altCycleFactors_one_pin_le G p hdeg hj cur)
          intro cyc hcyc
          rw [Finset.mem_coe, Finset.mem_filter] at hcyc ⊢
          exact ⟨hcyc.1, hcyc.2.1, hcyc.2.2.1⟩
        have hQ1 : (p.Q D - 1) * D ^ (j - 2) ≤ p.Q D * D ^ (j - 2) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        exact_mod_cast hnat.trans hQ1
      calc
        ∑ cyc ∈ F9 j, ∑ z' ∈ cyc.1,
            μ.probOf {s | AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s}
          ≤ ∑ _cyc ∈ F9 j,
              (p.g : ℝ) * (q ^ S.card * q * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2) * (W * Bfac)) :=
            Finset.sum_le_sum hcyc_inner
        _ = ((F9 j).card : ℝ) * ((p.g : ℝ) * (q ^ S.card * q * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2) *
              (W * Bfac))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcnt
              (mul_nonneg (Nat.cast_nonneg _)
                (mul_nonneg
                  (mul_nonneg (mul_nonneg (pow_nonneg hq0 _) hq0)
                    (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hDpos.le) _))
                  (mul_nonneg hW0 hBfac0)))
    _ ≤ ∑ _j ∈ p.J, (p.g : ℝ) * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj_bounds := mem_J_bounds p hj
      have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
      have hQq : (p.Q D : ℝ) * q = (p.d D : ℝ) := by
        dsimp [q, Params.pEdge]
        rw [mul_div_cancel₀ _ hQ_cast_pos.ne']
      have hpowD : (D : ℝ) ^ (j - 2) * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2) =
          (p.d D : ℝ) ^ (j - 2) := by
        rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hDne)]
      have hd_le : (p.d D : ℝ) ^ (j - 1) ≤ (p.d D : ℝ) ^ p.g :=
        hd_mono (by omega : j - 1 ≤ p.g)
      have hpow_d : (p.d D : ℝ) * (p.d D : ℝ) ^ (j - 2) = (p.d D : ℝ) ^ (j - 1) := by
        rw [← pow_succ', show j - 2 + 1 = j - 1 from by omega]
      calc
        ((p.Q D : ℝ) * (D : ℝ) ^ (j - 2)) *
            ((p.g : ℝ) * (q ^ S.card * q * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2) * (W * Bfac)))
          = (p.g : ℝ) * ((p.Q D : ℝ) * q) *
              ((D : ℝ) ^ (j - 2) * ((p.d D : ℝ) / (D : ℝ)) ^ (j - 2)) *
              Bfac * (q ^ S.card * W) := by ring
        _ = (p.g : ℝ) * (p.d D : ℝ) ^ (j - 1) * Bfac * (q ^ S.card * W) := by
            rw [hQq, hpowD]; ring_nf; rw [← hpow_d]; ring
        _ ≤ (p.g : ℝ) * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W) := by
            have h0M : 0 ≤ M := le_trans zero_le_one hM1
            have h1 : (p.g : ℝ) * (p.d D : ℝ) ^ (j - 1) ≤
                (p.g : ℝ) * M ^ p.g * (p.d D : ℝ) ^ p.g := by
              have ha : (p.g : ℝ) * 1 ≤ (p.g : ℝ) * M ^ p.g :=
                mul_le_mul_of_nonneg_left (hM_ge1_pow p.g) (Nat.cast_nonneg _)
              calc
                (p.g : ℝ) * (p.d D : ℝ) ^ (j - 1)
                  = (p.g : ℝ) * 1 * (p.d D : ℝ) ^ (j - 1) := by ring
                _ ≤ (p.g : ℝ) * M ^ p.g * (p.d D : ℝ) ^ p.g :=
                  mul_le_mul ha hd_le (pow_nonneg (Nat.cast_nonneg _) _)
                    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0M _))
            have h2 : (p.g : ℝ) * (p.d D : ℝ) ^ (j - 1) * Bfac ≤
                (p.g : ℝ) * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac :=
              mul_le_mul_of_nonneg_right h1 hBfac0
            exact mul_le_mul_of_nonneg_right h2 (mul_nonneg (pow_nonneg hq0 _) hW0)
    _ ≤ (p.g : ℝ) * ((p.g : ℝ) * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hJ : (p.J.card : ℝ) ≤ (p.g : ℝ) := by exact_mod_cast J_card_le p
      have hnonneg : 0 ≤ (p.g : ℝ) * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (le_trans zero_le_one hM1) _)) (pow_nonneg (Nat.cast_nonneg _) _))
          hBfac0) (mul_nonneg (pow_nonneg hq0 _) hW0)
      exact mul_le_mul_of_nonneg_right hJ hnonneg
    _ = (p.g : ℝ) ^ 2 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W) := by ring

private lemma probOf_attachProp_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : G.maxDegree ≤ D)
    (Cont : Finset (Assign G (p.Q D)) → GlobalSample G (p.Q D) → Prop)
    (M Ψ : ℝ) (hM1 : 1 ≤ M) (hΨ0 : 0 ≤ Ψ)
    (hCont : ∀ S' : Finset (Assign G (p.Q D)), (S'.card : ℝ) ≤ M →
      (sampleDist G p (by omega : 1 ≤ D)).probOf {s | Cont S' s} ≤
        (p.pEdge D) ^ S'.card * Ψ) :
    ∀ (r : ℕ) (S : Finset (Assign G (p.Q D))) (cur : Assign G (p.Q D)) (needBreak : Bool),
      (S.card : ℝ) + (r : ℝ) * (p.g : ℝ) ≤ M →
      (sampleDist G p (by omega : 1 ≤ D)).probOf {s | AttachProp G p D Cont S cur r needBreak s} ≤
        (p.pEdge D) ^ S.card *
          ((cBranch p * M ^ p.g * (p.d D : ℝ) ^ p.g) ^ r *
            (if needBreak then (D : ℝ)⁻¹ else 1)) * Ψ := by
  classical
  let μ := sampleDist G p (by omega : 1 ≤ D)
  let q := p.pEdge D
  have hq0 : 0 ≤ q := p.pEdge_nonneg D
  have hd1 : (1 : ℝ) ≤ (p.d D : ℝ) := by exact_mod_cast one_le_d p hD
  have hD1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hDpos : (0 : ℝ) < (D : ℝ) := by positivity
  have hDinv_le : (D : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hD1
  have hQ_pos : 0 < p.Q D := p.Q_pos (by omega : 0 < D)
  have hQ_cast_pos : (0 : ℝ) < (p.Q D : ℝ) := by exact_mod_cast hQ_pos
  have hq_divD : q ≤ (p.d D : ℝ) / (D : ℝ) := pEdge_le_d_div_D p hD
  have hD_le_Q : (D : ℝ) ≤ (p.Q D : ℝ) := p.D_le_Q D
  have hQ_le_3D : (p.Q D : ℝ) ≤ 3 * (D : ℝ) := p.Q_le_three_D hD
  have hg6 : 6 ≤ p.g := p.hg_ge
  have hg_pos : 0 < p.g := by omega
  have hM_ge1_pow : ∀ k : ℕ, 1 ≤ M ^ k := fun k => one_le_pow₀ hM1
  have hM_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → M ^ k₁ ≤ M ^ k₂ :=
    fun hk => pow_le_pow_right₀ hM1 hk
  have hd_mono : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → (p.d D : ℝ) ^ k₁ ≤ (p.d D : ℝ) ^ k₂ :=
    fun hk => pow_le_pow_right₀ hd1 hk
  have hd_ge1_pow : ∀ k : ℕ, (1 : ℝ) ≤ (p.d D : ℝ) ^ k := fun k => one_le_pow₀ hd1
  intro r
  induction r with
  | zero =>
    intro S cur needBreak hSr
    cases needBreak
    · simp only [AttachProp, Bool.false_eq_true, ↓reduceIte, pow_zero, mul_one,
        true_and]
      have hSM : (S.card : ℝ) ≤ M := by
        have : (0 : ℝ) ≤ ((0 : ℕ) : ℝ) * (p.g : ℝ) := by positivity
        linarith
      exact hCont S hSM
    · have hemp : {s : GlobalSample G (p.Q D) | AttachProp G p D Cont S cur 0 true s} = ∅ := by
        ext s; simp [AttachProp]
      rw [hemp, μ.probOf_empty]
      positivity
  | succ r ih =>
    intro S cur needBreak hSr
    have hS_le_M : (S.card : ℝ) ≤ M := by
      have : (0 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (p.g : ℝ) := by positivity
      linarith
    have hS_ins_bound : ∀ z' : Assign G (p.Q D),
        ((insert z' S).card : ℝ) + (r : ℝ) * (p.g : ℝ) ≤ M := by
      intro z'
      have hc : (insert z' S).card ≤ S.card + 1 := Finset.card_insert_le _ _
      have hcR : ((insert z' S).card : ℝ) ≤ (S.card : ℝ) + (p.g : ℝ) := by
        exact_mod_cast hc.trans (Nat.add_le_add_left (by omega : 1 ≤ p.g) S.card)
      have hr : ((r + 1 : ℕ) : ℝ) * (p.g : ℝ) = (r : ℝ) * (p.g : ℝ) + (p.g : ℝ) := by
        push_cast; ring
      linarith
    have hS_cyc_bound : ∀ cyc : AltCycleFactor G (p.Q D) p.J,
        ((S ∪ cyc.1).card : ℝ) + (r : ℝ) * (p.g : ℝ) ≤ M := by
      intro cyc
      have hj := mem_J_bounds p (altCycleFactor_card_mem_J G cyc)
      have hc : (S ∪ cyc.1).card ≤ S.card + cyc.1.card := Finset.card_union_le _ _
      have hcR : ((S ∪ cyc.1).card : ℝ) ≤ (S.card : ℝ) + (p.g : ℝ) := by
        exact_mod_cast hc.trans (Nat.add_le_add_left hj.2 S.card)
      have hr : ((r + 1 : ℕ) : ℝ) * (p.g : ℝ) = (r : ℝ) * (p.g : ℝ) + (p.g : ℝ) := by
        push_cast; ring
      linarith
    have hS_same_bound : (S.card : ℝ) + (r : ℝ) * (p.g : ℝ) ≤ M := by
      have hr : ((r : ℕ) : ℝ) * (p.g : ℝ) ≤ ((r + 1 : ℕ) : ℝ) * (p.g : ℝ) := by
        gcongr; norm_num
      linarith
    let W := (cBranch p * M ^ p.g * (p.d D : ℝ) ^ p.g) ^ r * Ψ
    have hW0 : 0 ≤ W :=
      mul_nonneg
        (pow_nonneg
          (mul_nonneg (mul_nonneg (cBranch_pos p).le (pow_nonneg (by positivity) _))
            (pow_nonneg (Nat.cast_nonneg _) _)) _)
        hΨ0
    let Bfac : ℝ := if needBreak then (D : ℝ)⁻¹ else 1
    have hBfac0 : 0 ≤ Bfac := by dsimp [Bfac]; split_ifs <;> positivity
    have hBfac_le1 : Bfac ≤ 1 := by
      dsimp [Bfac]; split_ifs with h
      · exact hDinv_le
      · exact le_rfl
    have hDinv_le_B : (D : ℝ)⁻¹ ≤ Bfac := by
      dsimp [Bfac]; split_ifs with h
      · exact le_rfl
      · exact hDinv_le
    -- Shorthand for event containment & union bound over the 9 branches
    let E1 := {s | ∃ z' ∈ S, AttachProp G p D Cont S z' r needBreak s}
    let E2 := {s | ∃ c ∈ usedColors G S, let z' : Assign G (p.Q D) := (cur.1, c);
      z' ∉ S ∧ AttachProp G p D Cont (insert z' S) z' r false s}
    let E3 := {s | ∃ c : Fin (p.Q D), let z' : Assign G (p.Q D) := (cur.1, c);
      z' ∉ S ∧ c ∉ usedColors G S ∧ AttachProp G p D Cont (insert z' S) z' r needBreak s}
    let E4 := {s | ∃ v ∈ (cur.1 : Sym2 V).toFinset, ∃ w ∈ usedVerts G S,
      ∃ hwAdj : G.Adj v w,
        let z' : Assign G (p.Q D) := (⟨s(v, w), G.mem_edgeSet.2 hwAdj⟩, cur.2);
        z' ∉ S ∧ AttachProp G p D Cont (insert z' S) z' r false s}
    let E5 := {s | ∃ v ∈ (cur.1 : Sym2 V).toFinset, ∃ e' ∈ incidentEdgesFinset G v,
      let z' : Assign G (p.Q D) := (e', cur.2);
      z' ∉ S ∧ AttachProp G p D Cont (insert z' S) z' r needBreak s}
    let E6 := {s | ∃ j ∈ p.J, ∃ cyc : AltCycleFactor G (p.Q D) p.J,
      cyc.1.card = j ∧ cyc.1 ⊆ S ∧ cur ∈ cyc.1 ∧
      ∃ z' ∈ cyc.1, AttachProp G p D Cont S z' r needBreak s}
    let E7 := {s | ∃ j ∈ p.J, ∃ b ∈ Finset.Ico 2 j, ∃ P ∈ S.powersetCard b,
      ∃ cyc : AltCycleFactor G (p.Q D) p.J,
        cyc.1.card = j ∧ cyc.1 ∩ S = P ∧
        ∃ z' ∈ cyc.1, AttachProp G p D Cont (S ∪ cyc.1) z' r false s}
    let E8 := {s | ∃ j ∈ p.J, ∃ cyc : AltCycleFactor G (p.Q D) p.J,
      cyc.1.card = j ∧ cur ∈ cyc.1 ∧ cyc.1 ∩ S = {cur} ∧
      ¬ IsFreshOnePin G cur (usedColors G S) (usedVerts G S) cyc ∧
      ∃ z' ∈ cyc.1, AttachProp G p D Cont (S ∪ cyc.1) z' r false s}
    let E9 := {s | ∃ j ∈ p.J, ∃ cyc : AltCycleFactor G (p.Q D) p.J,
      cyc.1.card = j ∧ cur ∈ cyc.1 ∧ cyc.1 ∩ S = {cur} ∧
      IsFreshOnePin G cur (usedColors G S) (usedVerts G S) cyc ∧
      ∃ z' ∈ cyc.1, AttachProp G p D Cont (S ∪ cyc.1) z' r needBreak s}
    have hsub9 : {s | AttachProp G p D Cont S cur (r + 1) needBreak s} ⊆
        E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6 ∪ E7 ∪ E8 ∪ E9 := by
      intro s hs
      rcases hs with h | h | h | h | h | h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    have hE1 : μ.probOf E1 ≤ 1 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W) := by
      have hsub : E1 ⊆ ⋃ z' ∈ S, {s | AttachProp G p D Cont S z' r needBreak s} := by
        intro s ⟨z', hz', hs⟩
        exact Set.mem_biUnion hz' hs
      calc
        μ.probOf E1 ≤ ∑ z' ∈ S, μ.probOf {s | AttachProp G p D Cont S z' r needBreak s} :=
          (μ.probOf_mono hsub).trans (μ.probOf_biUnion_le S _)
        _ ≤ ∑ _z' ∈ S, q ^ S.card * (W * Bfac) := by
          refine Finset.sum_le_sum fun z' _ => ?_
          have h := ih S z' needBreak hS_same_bound
          exact h.trans_eq (by dsimp [W, Bfac, q]; ring)
        _ = (S.card : ℝ) * (q ^ S.card * (W * Bfac)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (1 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac) * (q ^ S.card * W) := by
          have hS_Mpg : (S.card : ℝ) ≤ M ^ p.g :=
            hS_le_M.trans (by
              calc M = M ^ 1 := (pow_one M).symm
                _ ≤ M ^ p.g := hM_mono (by omega))
          have h1 : (S.card : ℝ) ≤ 1 * M ^ p.g * (p.d D : ℝ) ^ p.g := by
            have hd := hd_ge1_pow p.g
            nlinarith
          have hnonneg : 0 ≤ q ^ S.card * W * Bfac := by positivity
          calc
            (S.card : ℝ) * (q ^ S.card * (W * Bfac))
              = (S.card : ℝ) * (q ^ S.card * W * Bfac) := by ring
            _ ≤ (1 * M ^ p.g * (p.d D : ℝ) ^ p.g) * (q ^ S.card * W * Bfac) :=
              mul_le_mul_of_nonneg_right h1 hnonneg
            _ = (1 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac) * (q ^ S.card * W) := by ring
    have hE2 : μ.probOf E2 ≤ 1 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W) := by
      have hsub : E2 ⊆ ⋃ c ∈ usedColors G S,
          {s | (cur.1, c) ∉ S ∧ AttachProp G p D Cont (insert (cur.1, c) S) (cur.1, c) r false s} := by
        intro s ⟨c, hc, hs⟩
        exact Set.mem_biUnion hc hs
      calc
        μ.probOf E2 ≤ ∑ c ∈ usedColors G S, μ.probOf
            {s | (cur.1, c) ∉ S ∧ AttachProp G p D Cont (insert (cur.1, c) S) (cur.1, c) r false s} :=
          (μ.probOf_mono hsub).trans (μ.probOf_biUnion_le _ _)
        _ ≤ ∑ _c ∈ usedColors G S, q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * W) := by
          refine Finset.sum_le_sum fun c _ => ?_
          by_cases hmem : (cur.1, c) ∈ S
          · have hemp : {s : GlobalSample G (p.Q D) | (cur.1, c) ∉ S ∧
                AttachProp G p D Cont (insert (cur.1, c) S) (cur.1, c) r false s} = ∅ := by
              ext s; simp [hmem]
            rw [hemp, μ.probOf_empty]
            positivity
          · have hsub' : {s : GlobalSample G (p.Q D) | (cur.1, c) ∉ S ∧
                AttachProp G p D Cont (insert (cur.1, c) S) (cur.1, c) r false s} ⊆
                {s | AttachProp G p D Cont (insert (cur.1, c) S) (cur.1, c) r false s} :=
              fun _ h => h.2
            have hih := (μ.probOf_mono hsub').trans
              (ih (insert (cur.1, c) S) (cur.1, c) false (hS_ins_bound (cur.1, c)))
            simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hih
            rw [probOf_insert_le G p S (cur.1, c) hmem] at hih
            calc
              _ ≤ q ^ S.card * q * W := hih.trans_eq (by dsimp [W, q]; ring)
              _ ≤ q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * W) := by
                rw [mul_assoc (q ^ S.card)]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hq_divD hW0) (pow_nonneg hq0 _)
        _ = ((usedColors G S).card : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * W)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ M * (p.d D : ℝ) * (D : ℝ)⁻¹ * (q ^ S.card * W) := by
          have huc : ((usedColors G S).card : ℝ) ≤ M := by
            have : (usedColors G S).card ≤ S.card := card_usedColors_le G S
            exact (by exact_mod_cast this : ((usedColors G S).card : ℝ) ≤ (S.card : ℝ)).trans hS_le_M
          have hnonneg : 0 ≤ q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * W) := by positivity
          calc
            ((usedColors G S).card : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * W))
              ≤ M * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * W)) :=
                mul_le_mul_of_nonneg_right huc hnonneg
            _ = M * (p.d D : ℝ) * (D : ℝ)⁻¹ * (q ^ S.card * W) := by rw [div_eq_mul_inv]; ring
        _ ≤ (1 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac) * (q ^ S.card * W) := by
          have hM_le : M ≤ M ^ p.g := by
            calc M = M ^ 1 := (pow_one M).symm
              _ ≤ M ^ p.g := hM_mono (by omega)
          have hd_le : (p.d D : ℝ) ≤ (p.d D : ℝ) ^ p.g := by
            calc (p.d D : ℝ) = (p.d D : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (p.d D : ℝ) ^ p.g := hd_mono (by omega)
          have h1 : M * (p.d D : ℝ) ≤ 1 * M ^ p.g * (p.d D : ℝ) ^ p.g := by
            nlinarith [hM_le, hd_le, hM1, hd1]
          have h2 : M * (p.d D : ℝ) * (D : ℝ)⁻¹ ≤
              1 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac :=
            mul_le_mul h1 hDinv_le_B (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hE3 : μ.probOf E3 ≤ 1 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W) := by
      let f3 : Fin (p.Q D) → Set (GlobalSample G (p.Q D)) := fun c =>
        {s | (cur.1, c) ∉ S ∧ AttachProp G p D Cont (insert (cur.1, c) S) (cur.1, c) r needBreak s}
      have hsub : E3 ⊆ ⋃ c ∈ (Finset.univ : Finset (Fin (p.Q D))), f3 c := by
        intro s ⟨c, hs1, _, hs3⟩
        exact Set.mem_biUnion (Finset.mem_univ c) ⟨hs1, hs3⟩
      calc
        μ.probOf E3 ≤ ∑ c : Fin (p.Q D), μ.probOf (f3 c) :=
          (μ.probOf_mono hsub).trans (μ.probOf_biUnion_le Finset.univ f3)
        _ ≤ ∑ _c : Fin (p.Q D), q ^ S.card * (q * (W * Bfac)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          dsimp [f3]
          by_cases hmem : (cur.1, c) ∈ S
          · have hemp : {s : GlobalSample G (p.Q D) | (cur.1, c) ∉ S ∧
                AttachProp G p D Cont (insert (cur.1, c) S) (cur.1, c) r needBreak s} = ∅ := by
              ext s; simp [hmem]
            rw [hemp, μ.probOf_empty]
            positivity
          · have hsub' : {s : GlobalSample G (p.Q D) | (cur.1, c) ∉ S ∧
                AttachProp G p D Cont (insert (cur.1, c) S) (cur.1, c) r needBreak s} ⊆
                {s | AttachProp G p D Cont (insert (cur.1, c) S) (cur.1, c) r needBreak s} :=
              fun _ h => h.2
            have hih := (μ.probOf_mono hsub').trans
              (ih (insert (cur.1, c) S) (cur.1, c) needBreak (hS_ins_bound (cur.1, c)))
            rw [probOf_insert_le G p S (cur.1, c) hmem] at hih
            exact hih.trans_eq (by dsimp [W, Bfac, q]; ring)
        _ = ((p.Q D : ℝ)) * (q ^ S.card * (q * (W * Bfac))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = (p.d D : ℝ) * Bfac * (q ^ S.card * W) := by
          have hQq : (p.Q D : ℝ) * q = (p.d D : ℝ) := by
            dsimp [q, Params.pEdge]
            field_simp [hQ_cast_pos.ne']
          calc
            (p.Q D : ℝ) * (q ^ S.card * (q * (W * Bfac)))
              = ((p.Q D : ℝ) * q) * Bfac * (q ^ S.card * W) := by ring
            _ = (p.d D : ℝ) * Bfac * (q ^ S.card * W) := by rw [hQq]
        _ ≤ (1 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac) * (q ^ S.card * W) := by
          have hd_le : (p.d D : ℝ) ≤ (p.d D : ℝ) ^ p.g := by
            calc (p.d D : ℝ) = (p.d D : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (p.d D : ℝ) ^ p.g := hd_mono (by omega)
          have h1 : (p.d D : ℝ) ≤ 1 * M ^ p.g * (p.d D : ℝ) ^ p.g := by
            nlinarith [hM_ge1_pow p.g, hd_le, hd1]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 hBfac0) (by positivity)
    have hE4 : μ.probOf E4 ≤ 4 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W) := by
      let P4 : Finset (V × V) :=
        ((cur.1 : Sym2 V).toFinset ×ˢ usedVerts G S).filter (fun vw => G.Adj vw.1 vw.2)
      have hsub : E4 ⊆ ⋃ vw ∈ P4,
          {s | ∃ hwAdj : G.Adj vw.1 vw.2,
            let z' : Assign G (p.Q D) := (⟨s(vw.1, vw.2), G.mem_edgeSet.2 hwAdj⟩, cur.2);
            z' ∉ S ∧ AttachProp G p D Cont (insert z' S) z' r false s} := by
        intro s ⟨v, hv, w, hw, hwAdj, hz⟩
        exact Set.mem_iUnion₂.2 ⟨(v, w),
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hv, hw⟩, hwAdj⟩, hwAdj, hz⟩
      calc
        μ.probOf E4 ≤ ∑ vw ∈ P4, μ.probOf
            {s | ∃ hwAdj : G.Adj vw.1 vw.2,
              let z' : Assign G (p.Q D) := (⟨s(vw.1, vw.2), G.mem_edgeSet.2 hwAdj⟩, cur.2);
              z' ∉ S ∧ AttachProp G p D Cont (insert z' S) z' r false s} :=
          (μ.probOf_mono hsub).trans (μ.probOf_biUnion_le P4
            (fun vw => {s | ∃ hwAdj : G.Adj vw.1 vw.2,
              let z' : Assign G (p.Q D) := (⟨s(vw.1, vw.2), G.mem_edgeSet.2 hwAdj⟩, cur.2);
              z' ∉ S ∧ AttachProp G p D Cont (insert z' S) z' r false s}))
        _ ≤ ∑ _vw ∈ P4, q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * W) := by
          refine Finset.sum_le_sum fun vw hvw => ?_
          have hwAdj : G.Adj vw.1 vw.2 := (Finset.mem_filter.1 hvw).2
          let z' : Assign G (p.Q D) := (⟨s(vw.1, vw.2), G.mem_edgeSet.2 hwAdj⟩, cur.2)
          by_cases hmem : z' ∈ S
          · have hemp : {s : GlobalSample G (p.Q D) | ∃ hwAdj' : G.Adj vw.1 vw.2,
                let z'' : Assign G (p.Q D) := (⟨s(vw.1, vw.2), G.mem_edgeSet.2 hwAdj'⟩, cur.2);
                z'' ∉ S ∧ AttachProp G p D Cont (insert z'' S) z'' r false s} = ∅ := by
              ext s
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
              intro _ hnot
              exact hnot.1 hmem
            rw [hemp, μ.probOf_empty]
            positivity
          · have hsub' : {s : GlobalSample G (p.Q D) | ∃ hwAdj' : G.Adj vw.1 vw.2,
                let z'' : Assign G (p.Q D) := (⟨s(vw.1, vw.2), G.mem_edgeSet.2 hwAdj'⟩, cur.2);
                z'' ∉ S ∧ AttachProp G p D Cont (insert z'' S) z'' r false s} ⊆
                {s | AttachProp G p D Cont (insert z' S) z' r false s} := by
              rintro s ⟨_, _, hatt⟩; exact hatt
            have hih := (μ.probOf_mono hsub').trans
              (ih (insert z' S) z' false (hS_ins_bound z'))
            simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at hih
            rw [probOf_insert_le G p S z' hmem] at hih
            calc
              _ ≤ q ^ S.card * q * W := hih.trans_eq (by dsimp [W, q]; ring)
              _ ≤ q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * W) := by
                rw [mul_assoc (q ^ S.card)]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hq_divD hW0) (pow_nonneg hq0 _)
        _ = (P4.card : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * W)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (4 * M) * (p.d D : ℝ) * (D : ℝ)⁻¹ * (q ^ S.card * W) := by
          have hP4_card : P4.card ≤ 4 * S.card := by
            calc
              P4.card ≤ ((cur.1 : Sym2 V).toFinset ×ˢ usedVerts G S).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
              _ = (cur.1 : Sym2 V).toFinset.card * (usedVerts G S).card := Finset.card_product _ _
              _ ≤ 2 * (2 * S.card) :=
                Nat.mul_le_mul (card_toFinset_le_two _) (card_usedVerts_le G S)
              _ = 4 * S.card := by ring
          have hP4_M : (P4.card : ℝ) ≤ 4 * M :=
            (by exact_mod_cast hP4_card : (P4.card : ℝ) ≤ 4 * (S.card : ℝ)).trans (by linarith)
          have hnonneg : 0 ≤ q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * W) := by positivity
          calc
            (P4.card : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * W))
              ≤ (4 * M) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * W)) :=
                mul_le_mul_of_nonneg_right hP4_M hnonneg
            _ = (4 * M) * (p.d D : ℝ) * (D : ℝ)⁻¹ * (q ^ S.card * W) := by rw [div_eq_mul_inv]; ring
        _ ≤ (4 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac) * (q ^ S.card * W) := by
          have hM_le : M ≤ M ^ p.g := by
            calc M = M ^ 1 := (pow_one M).symm
              _ ≤ M ^ p.g := hM_mono (by omega)
          have hd_le : (p.d D : ℝ) ≤ (p.d D : ℝ) ^ p.g := by
            calc (p.d D : ℝ) = (p.d D : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (p.d D : ℝ) ^ p.g := hd_mono (by omega)
          have h1 : 4 * M * (p.d D : ℝ) ≤ 4 * M ^ p.g * (p.d D : ℝ) ^ p.g := by
            nlinarith [hM_le, hd_le, hM1, hd1]
          have h2 : 4 * M * (p.d D : ℝ) * (D : ℝ)⁻¹ ≤
              4 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac :=
            mul_le_mul h1 hDinv_le_B (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have hE5 : μ.probOf E5 ≤ 2 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W) := by
      have hsub : E5 ⊆ ⋃ v ∈ (cur.1 : Sym2 V).toFinset, ⋃ e' ∈ incidentEdgesFinset G v,
          {s | (e', cur.2) ∉ S ∧ AttachProp G p D Cont (insert (e', cur.2) S) (e', cur.2) r needBreak s} := by
        intro s ⟨v, hv, e', he', hs⟩
        exact Set.mem_biUnion hv (Set.mem_biUnion he' hs)
      calc
        μ.probOf E5 ≤ ∑ v ∈ (cur.1 : Sym2 V).toFinset, ∑ e' ∈ incidentEdgesFinset G v,
            μ.probOf {s | (e', cur.2) ∉ S ∧
              AttachProp G p D Cont (insert (e', cur.2) S) (e', cur.2) r needBreak s} := by
          refine (μ.probOf_mono hsub).trans ((μ.probOf_biUnion_le (cur.1 : Sym2 V).toFinset
            (fun v => ⋃ e' ∈ incidentEdgesFinset G v,
              {s | (e', cur.2) ∉ S ∧
                AttachProp G p D Cont (insert (e', cur.2) S) (e', cur.2) r needBreak s})).trans ?_)
          exact Finset.sum_le_sum fun v _ => μ.probOf_biUnion_le (incidentEdgesFinset G v)
            (fun e' => {s | (e', cur.2) ∉ S ∧
              AttachProp G p D Cont (insert (e', cur.2) S) (e', cur.2) r needBreak s})
        _ ≤ ∑ v ∈ (cur.1 : Sym2 V).toFinset, ∑ _e' ∈ incidentEdgesFinset G v,
            q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * (W * Bfac)) := by
          refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun e' _ => ?_
          by_cases hmem : (e', cur.2) ∈ S
          · have hemp : {s : GlobalSample G (p.Q D) | (e', cur.2) ∉ S ∧
                AttachProp G p D Cont (insert (e', cur.2) S) (e', cur.2) r needBreak s} = ∅ := by
              ext s; simp [hmem]
            rw [hemp, μ.probOf_empty]
            positivity
          · have hsub' : {s : GlobalSample G (p.Q D) | (e', cur.2) ∉ S ∧
                AttachProp G p D Cont (insert (e', cur.2) S) (e', cur.2) r needBreak s} ⊆
                {s | AttachProp G p D Cont (insert (e', cur.2) S) (e', cur.2) r needBreak s} :=
              fun _ h => h.2
            have hih := (μ.probOf_mono hsub').trans
              (ih (insert (e', cur.2) S) (e', cur.2) needBreak (hS_ins_bound (e', cur.2)))
            rw [probOf_insert_le G p S (e', cur.2) hmem] at hih
            calc
              _ ≤ q ^ S.card * q * (W * Bfac) := hih.trans_eq (by dsimp [W, Bfac, q]; ring)
              _ ≤ q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * (W * Bfac)) := by
                rw [mul_assoc (q ^ S.card)]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hq_divD (mul_nonneg hW0 hBfac0)) (pow_nonneg hq0 _)
        _ ≤ ∑ _v ∈ (cur.1 : Sym2 V).toFinset,
            (D : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * (W * Bfac))) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hinc : ((incidentEdgesFinset G v).card : ℝ) ≤ (D : ℝ) := by
            exact_mod_cast card_incidentEdgesFinset_le G v hdeg
          exact mul_le_mul_of_nonneg_right hinc (by positivity)
        _ ≤ (2 : ℝ) * ((D : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * (W * Bfac)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have h2 : ((cur.1 : Sym2 V).toFinset.card : ℝ) ≤ 2 := by
            exact_mod_cast card_toFinset_le_two _
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = 2 * (p.d D : ℝ) * Bfac * (q ^ S.card * W) := by
          have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
          have hmul_div : (D : ℝ) * ((p.d D : ℝ) / (D : ℝ)) = (p.d D : ℝ) :=
            mul_div_cancel₀ _ hDne
          calc
            (2 : ℝ) * ((D : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ) * (W * Bfac))))
              = 2 * ((D : ℝ) * ((p.d D : ℝ) / (D : ℝ))) * Bfac * (q ^ S.card * W) := by ring
            _ = 2 * (p.d D : ℝ) * Bfac * (q ^ S.card * W) := by rw [hmul_div]
        _ ≤ (2 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac) * (q ^ S.card * W) := by
          have hd_le : (p.d D : ℝ) ≤ (p.d D : ℝ) ^ p.g := by
            calc (p.d D : ℝ) = (p.d D : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (p.d D : ℝ) ^ p.g := hd_mono (by omega)
          have h1 : 2 * (p.d D : ℝ) ≤ 2 * M ^ p.g * (p.d D : ℝ) ^ p.g := by
            nlinarith [hM_ge1_pow p.g, hd_le, hd1]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 hBfac0) (by positivity)
    have hE6 : μ.probOf E6 ≤
        (p.g : ℝ) ^ 2 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W) := by
      have hsub : E6 ⊆ ⋃ j ∈ p.J,
          ⋃ cyc ∈ Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
            cyc.1.card = j ∧ cyc.1 ⊆ S),
          ⋃ z' ∈ cyc.1, {s | AttachProp G p D Cont S z' r needBreak s} := by
        intro s ⟨j, hj, cyc, hcard, hcycS, _, z', hz', hs⟩
        exact Set.mem_biUnion hj (Set.mem_biUnion
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcard, hcycS⟩) (Set.mem_biUnion hz' hs))
      calc
        μ.probOf E6 ≤ ∑ j ∈ p.J,
            ∑ cyc ∈ Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
              cyc.1.card = j ∧ cyc.1 ⊆ S),
            ∑ z' ∈ cyc.1, μ.probOf {s | AttachProp G p D Cont S z' r needBreak s} := by
          refine (μ.probOf_mono hsub).trans ((μ.probOf_biUnion_le p.J
            (fun j => ⋃ cyc ∈ Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
                cyc.1.card = j ∧ cyc.1 ⊆ S),
              ⋃ z' ∈ cyc.1, {s | AttachProp G p D Cont S z' r needBreak s})).trans ?_)
          refine Finset.sum_le_sum fun j _ => (μ.probOf_biUnion_le
            (Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
              cyc.1.card = j ∧ cyc.1 ⊆ S))
            (fun cyc => ⋃ z' ∈ cyc.1, {s | AttachProp G p D Cont S z' r needBreak s})).trans ?_
          exact Finset.sum_le_sum fun cyc _ => μ.probOf_biUnion_le cyc.1
            (fun z' => {s | AttachProp G p D Cont S z' r needBreak s})
        _ ≤ ∑ j ∈ p.J,
            ∑ _cyc ∈ Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
              cyc.1.card = j ∧ cyc.1 ⊆ S),
            (p.g : ℝ) * (q ^ S.card * (W * Bfac)) := by
          refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun cyc hcyc => ?_
          have hcard : cyc.1.card = j := (Finset.mem_filter.1 hcyc).2.1
          have hj_le : j ≤ p.g := (mem_J_bounds p hj).2
          calc
            ∑ z' ∈ cyc.1, μ.probOf {s | AttachProp G p D Cont S z' r needBreak s}
              ≤ ∑ _z' ∈ cyc.1, q ^ S.card * (W * Bfac) := by
                refine Finset.sum_le_sum fun z' _ => ?_
                have h := ih S z' needBreak hS_same_bound
                exact h.trans_eq (by dsimp [W, Bfac, q]; ring)
            _ = (cyc.1.card : ℝ) * (q ^ S.card * (W * Bfac)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (p.g : ℝ) * (q ^ S.card * (W * Bfac)) := by
                have hc : (cyc.1.card : ℝ) ≤ (p.g : ℝ) := by
                  exact_mod_cast (hcard.symm ▸ hj_le)
                exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ ≤ ∑ _j ∈ p.J, M ^ p.g * ((p.g : ℝ) * (q ^ S.card * (W * Bfac))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hj_le : j ≤ p.g := (mem_J_bounds p hj).2
          have hcnt : ((Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
              cyc.1.card = j ∧ cyc.1 ⊆ S)).card : ℝ) ≤ M ^ p.g := by
            have hnat := card_filter_subset_le_pow (Subtype.val : AltCycleFactor G (p.Q D) p.J → _)
              Subtype.val_injective S j
            have hR : ((Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
                cyc.1.card = j ∧ cyc.1 ⊆ S)).card : ℝ) ≤ (S.card : ℝ) ^ j := by
              exact_mod_cast hnat
            exact hR.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hS_le_M j).trans (hM_mono hj_le))
          exact mul_le_mul_of_nonneg_right hcnt (by positivity)
        _ ≤ (p.g : ℝ) * (M ^ p.g * ((p.g : ℝ) * (q ^ S.card * (W * Bfac)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hJ : (p.J.card : ℝ) ≤ (p.g : ℝ) := by exact_mod_cast J_card_le p
          exact mul_le_mul_of_nonneg_right hJ (by positivity)
        _ ≤ ((p.g : ℝ) ^ 2 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac) * (q ^ S.card * W) := by
          have h1 : (p.g : ℝ) ^ 2 * M ^ p.g ≤ (p.g : ℝ) ^ 2 * M ^ p.g * (p.d D : ℝ) ^ p.g := by
            calc
              (p.g : ℝ) ^ 2 * M ^ p.g = (p.g : ℝ) ^ 2 * M ^ p.g * 1 := by ring
              _ ≤ (p.g : ℝ) ^ 2 * M ^ p.g * (p.d D : ℝ) ^ p.g :=
                mul_le_mul_of_nonneg_left (hd_ge1_pow p.g) (by positivity)
          calc
            (p.g : ℝ) * (M ^ p.g * ((p.g : ℝ) * (q ^ S.card * (W * Bfac))))
              = ((p.g : ℝ) ^ 2 * M ^ p.g) * Bfac * (q ^ S.card * W) := by ring
            _ ≤ ((p.g : ℝ) ^ 2 * M ^ p.g * (p.d D : ℝ) ^ p.g) * Bfac * (q ^ S.card * W) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 hBfac0) (by positivity)
            _ = ((p.g : ℝ) ^ 2 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac) * (q ^ S.card * W) := by ring
    have hE7 : μ.probOf E7 ≤
        3 * (p.g : ℝ) ^ 3 * (2 * (p.g : ℝ)) ^ p.g * M ^ p.g * (p.d D : ℝ) ^ p.g *
          Bfac * (q ^ S.card * W) := by
      have hsub : E7 ⊆ ⋃ j ∈ p.J, ⋃ b ∈ Finset.Ico 2 j, ⋃ P ∈ S.powersetCard b,
          ⋃ cyc ∈ Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
            cyc.1.card = j ∧ cyc.1 ∩ S = P),
          ⋃ z' ∈ cyc.1, {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s} := by
        intro s ⟨j, hj, b, hb, P, hP, cyc, hcard, hinter, z', hz', hs⟩
        exact Set.mem_biUnion hj (Set.mem_biUnion hb (Set.mem_biUnion hP
          (Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcard, hinter⟩)
            (Set.mem_biUnion hz' hs))))
      calc
        μ.probOf E7 ≤ ∑ j ∈ p.J, ∑ b ∈ Finset.Ico 2 j, ∑ P ∈ S.powersetCard b,
            ∑ cyc ∈ Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
              cyc.1.card = j ∧ cyc.1 ∩ S = P),
            ∑ z' ∈ cyc.1, μ.probOf {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s} := by
          refine (μ.probOf_mono hsub).trans ((μ.probOf_biUnion_le p.J
            (fun j => ⋃ b ∈ Finset.Ico 2 j, ⋃ P ∈ S.powersetCard b,
              ⋃ cyc ∈ Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
                cyc.1.card = j ∧ cyc.1 ∩ S = P),
              ⋃ z' ∈ cyc.1, {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s})).trans ?_)
          refine Finset.sum_le_sum fun j _ => (μ.probOf_biUnion_le (Finset.Ico 2 j)
            (fun b => ⋃ P ∈ S.powersetCard b,
              ⋃ cyc ∈ Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
                cyc.1.card = j ∧ cyc.1 ∩ S = P),
              ⋃ z' ∈ cyc.1, {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s})).trans ?_
          refine Finset.sum_le_sum fun b _ => (μ.probOf_biUnion_le (S.powersetCard b)
            (fun P => ⋃ cyc ∈ Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
                cyc.1.card = j ∧ cyc.1 ∩ S = P),
              ⋃ z' ∈ cyc.1, {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s})).trans ?_
          refine Finset.sum_le_sum fun P _ => (μ.probOf_biUnion_le
            (Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
              cyc.1.card = j ∧ cyc.1 ∩ S = P))
            (fun cyc => ⋃ z' ∈ cyc.1, {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s})).trans ?_
          exact Finset.sum_le_sum fun cyc _ => μ.probOf_biUnion_le cyc.1
            (fun z' => {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s})
        _ ≤ ∑ j ∈ p.J, ∑ b ∈ Finset.Ico 2 j, ∑ _P ∈ S.powersetCard b,
            (3 * (2 * (p.g : ℝ)) ^ p.g * (D : ℝ) ^ (j - b - 1)) *
              ((p.g : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - b) * W)) := by
          refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun b hb =>
            Finset.sum_le_sum fun P hP => ?_
          have hb_bounds := Finset.mem_Ico.1 hb
          have hP_card : P.card = b := (Finset.mem_powersetCard.1 hP).2
          have hj_le : j ≤ p.g := (mem_J_bounds p hj).2
          have hcyc_inner : ∀ cyc ∈ Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
              cyc.1.card = j ∧ cyc.1 ∩ S = P),
              ∑ z' ∈ cyc.1, μ.probOf {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s} ≤
                (p.g : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - b) * W) := by
            intro cyc hcyc
            have hcyc_spec := (Finset.mem_filter.1 hcyc).2
            have hsdiff_card : (cyc.1 \ S).card = j - b := by
              rw [card_sdiff_eq_of_inter hcyc_spec.2, hcyc_spec.1, hP_card]
            calc
              ∑ z' ∈ cyc.1, μ.probOf {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s}
                ≤ ∑ _z' ∈ cyc.1, q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - b) * W := by
                  refine Finset.sum_le_sum fun z' _ => ?_
                  have h := ih (S ∪ cyc.1) z' false (hS_cyc_bound cyc)
                  simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h
                  rw [probOf_union_sdiff_eq G p S cyc.1, hsdiff_card] at h
                  have hpow : q ^ (j - b) ≤ ((p.d D : ℝ) / (D : ℝ)) ^ (j - b) :=
                    pow_le_pow_left₀ hq0 hq_divD (j - b)
                  have h1 : q ^ S.card * q ^ (j - b) * W ≤
                      q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - b) * W := by
                    gcongr
                  exact (h.trans_eq (by dsimp [W, q]; ring)).trans h1
              _ = (cyc.1.card : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - b) * W) := by
                  simp [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (p.g : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - b) * W) := by
                  have hc : (cyc.1.card : ℝ) ≤ (p.g : ℝ) := by
                    exact_mod_cast (hcyc_spec.1.symm ▸ hj_le)
                  exact mul_le_mul_of_nonneg_right hc (by positivity)
          have hcnt : ((Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
              cyc.1.card = j ∧ cyc.1 ∩ S = P)).card : ℝ) ≤
              3 * (2 * (p.g : ℝ)) ^ p.g * (D : ℝ) ^ (j - b - 1) := by
            have hsubf : Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
                cyc.1.card = j ∧ cyc.1 ∩ S = P) ⊆
                Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
                  cyc.1.card = j ∧ P ⊆ cyc.1) := by
              intro cyc hcyc
              rw [Finset.mem_filter] at hcyc ⊢
              exact ⟨hcyc.1, hcyc.2.1, hcyc.2.2 ▸ Finset.inter_subset_left⟩
            have hnat := (Finset.card_le_card hsubf).trans
              (card_altCycleFactors_pin_le G p hD (by
                have := p.Q_le_three_D hD
                exact_mod_cast this) hdeg hj
                (by omega : 2 ≤ P.card) (by omega : P.card < j))
            rw [hP_card] at hnat
            exact_mod_cast hnat
          calc
            ∑ cyc ∈ Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
                cyc.1.card = j ∧ cyc.1 ∩ S = P),
              ∑ z' ∈ cyc.1, μ.probOf {s | AttachProp G p D Cont (S ∪ cyc.1) z' r false s}
              ≤ ∑ _cyc ∈ Finset.univ.filter (fun cyc : AltCycleFactor G (p.Q D) p.J =>
                  cyc.1.card = j ∧ cyc.1 ∩ S = P),
                (p.g : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - b) * W) :=
                Finset.sum_le_sum hcyc_inner
            _ = _ * ((p.g : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - b) * W)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ _ := mul_le_mul_of_nonneg_right hcnt (by positivity)
        _ ≤ ∑ j ∈ p.J, ∑ b ∈ Finset.Ico 2 j,
            M ^ p.g * (3 * (p.g : ℝ) * (2 * (p.g : ℝ)) ^ p.g * (p.d D : ℝ) ^ p.g * Bfac *
              (q ^ S.card * W)) := by
          refine Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun b hb => ?_
          have hb_bounds := Finset.mem_Ico.1 hb
          have hj_le : j ≤ p.g := (mem_J_bounds p hj).2
          have hP_cnt : ((S.powersetCard b).card : ℝ) ≤ M ^ p.g := by
            rw [Finset.card_powersetCard]
            have hnat : Nat.choose S.card b ≤ S.card ^ b := by
              have hdesc := Nat.descFactorial_eq_factorial_mul_choose S.card b
              have h1 : Nat.choose S.card b ≤ b.factorial * Nat.choose S.card b :=
                Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)
              exact h1.trans (hdesc ▸ Nat.descFactorial_le_pow S.card b)
            have hR : ((Nat.choose S.card b : ℕ) : ℝ) ≤ (S.card : ℝ) ^ b := by exact_mod_cast hnat
            exact hR.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hS_le_M b).trans
              (hM_mono (by omega : b ≤ p.g)))
          have hpow_D : (D : ℝ) ^ (j - b - 1) * ((p.d D : ℝ) / (D : ℝ)) ^ (j - b) =
              (p.d D : ℝ) ^ (j - b) * (D : ℝ)⁻¹ := by
            have hjb1 : 1 ≤ j - b := by omega
            have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
            have hDexp : (D : ℝ) ^ (j - b) = (D : ℝ) ^ (j - b - 1) * (D : ℝ) := by
              rw [← pow_succ, show j - b - 1 + 1 = j - b from by omega]
            rw [div_pow, hDexp]
            have hDpow_ne : (D : ℝ) ^ (j - b - 1) ≠ 0 := pow_ne_zero _ hDne
            field_simp [hDne, hDpow_ne]
          have hd_le : (p.d D : ℝ) ^ (j - b) ≤ (p.d D : ℝ) ^ p.g :=
            hd_mono (by omega : j - b ≤ p.g)
          rw [Finset.sum_const, nsmul_eq_mul]
          calc
            ((S.powersetCard b).card : ℝ) *
                ((3 * (2 * (p.g : ℝ)) ^ p.g * (D : ℝ) ^ (j - b - 1)) *
                  ((p.g : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - b) * W)))
              ≤ M ^ p.g *
                  ((3 * (2 * (p.g : ℝ)) ^ p.g * (D : ℝ) ^ (j - b - 1)) *
                    ((p.g : ℝ) * (q ^ S.card * ((p.d D : ℝ) / (D : ℝ)) ^ (j - b) * W))) :=
                mul_le_mul_of_nonneg_right hP_cnt (by positivity)
            _ = M ^ p.g * (3 * (p.g : ℝ) * (2 * (p.g : ℝ)) ^ p.g *
                  ((D : ℝ) ^ (j - b - 1) * ((p.d D : ℝ) / (D : ℝ)) ^ (j - b)) *
                  (q ^ S.card * W)) := by ring
            _ = M ^ p.g * (3 * (p.g : ℝ) * (2 * (p.g : ℝ)) ^ p.g *
                  ((p.d D : ℝ) ^ (j - b) * (D : ℝ)⁻¹) * (q ^ S.card * W)) := by rw [hpow_D]
            _ ≤ M ^ p.g * (3 * (p.g : ℝ) * (2 * (p.g : ℝ)) ^ p.g *
                  ((p.d D : ℝ) ^ p.g * Bfac) * (q ^ S.card * W)) := by
                have h1 : (p.d D : ℝ) ^ (j - b) * (D : ℝ)⁻¹ ≤ (p.d D : ℝ) ^ p.g * Bfac :=
                  mul_le_mul hd_le hDinv_le_B (by positivity) (by positivity)
                gcongr
            _ = _ := by ring
        _ ≤ ∑ j ∈ p.J, (p.g : ℝ) * (M ^ p.g * (3 * (p.g : ℝ) * (2 * (p.g : ℝ)) ^ p.g *
              (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W))) := by
          refine Finset.sum_le_sum fun j hj => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          have hj_le : j ≤ p.g := (mem_J_bounds p hj).2
          have hIco : ((Finset.Ico 2 j).card : ℝ) ≤ (p.g : ℝ) := by
            rw [Nat.card_Ico]; exact_mod_cast (by omega : j - 2 ≤ p.g)
          exact mul_le_mul_of_nonneg_right hIco (by positivity)
        _ ≤ (p.g : ℝ) * ((p.g : ℝ) * (M ^ p.g * (3 * (p.g : ℝ) * (2 * (p.g : ℝ)) ^ p.g *
              (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hJ : (p.J.card : ℝ) ≤ (p.g : ℝ) := by exact_mod_cast J_card_le p
          exact mul_le_mul_of_nonneg_right hJ (by positivity)
        _ = 3 * (p.g : ℝ) ^ 3 * (2 * (p.g : ℝ)) ^ p.g * M ^ p.g * (p.d D : ℝ) ^ p.g *
              Bfac * (q ^ S.card * W) := by ring
    have hE8 : μ.probOf E8 ≤
        ((p.g : ℝ) ^ 2 + 6 * (p.g : ℝ) ^ 3) * M ^ p.g * (p.d D : ℝ) ^ p.g *
          Bfac * (q ^ S.card * W) :=
      branch8_prob_le G p hD hdeg Cont S cur r M W Bfac hM1 hW0 hBfac0 hS_le_M
        hDinv_le_B
        (fun cyc z' => by
          have h := ih (S ∪ cyc.1) z' false (hS_cyc_bound cyc)
          simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at h
          exact h.trans_eq (by dsimp [W]; ring))
    have hE9 : μ.probOf E9 ≤
        (p.g : ℝ) ^ 2 * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W) :=
      branch9_prob_le G p hD hdeg Cont S cur r needBreak M W Bfac hM1 hW0 hBfac0
        (fun cyc z' => by
          have h := ih (S ∪ cyc.1) z' needBreak (hS_cyc_bound cyc)
          exact h.trans_eq (by dsimp [W, Bfac]; ring))
    have hsum9 : μ.probOf {s | AttachProp G p D Cont S cur (r + 1) needBreak s} ≤
        μ.probOf E1 + μ.probOf E2 + μ.probOf E3 + μ.probOf E4 + μ.probOf E5 +
          μ.probOf E6 + μ.probOf E7 + μ.probOf E8 + μ.probOf E9 := by
      have hm := μ.probOf_mono hsub9
      have u1 := μ.probOf_union_le (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6 ∪ E7 ∪ E8) E9
      have u2 := μ.probOf_union_le (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6 ∪ E7) E8
      have u3 := μ.probOf_union_le (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 ∪ E6) E7
      have u4 := μ.probOf_union_le (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5) E6
      have u5 := μ.probOf_union_le (E1 ∪ E2 ∪ E3 ∪ E4) E5
      have u6 := μ.probOf_union_le (E1 ∪ E2 ∪ E3) E4
      have u7 := μ.probOf_union_le (E1 ∪ E2) E3
      have u8 := μ.probOf_union_le E1 E2
      linarith
    have hcoeff :
        (1 + 1 + 1 + 4 + 2 + (p.g : ℝ) ^ 2 + 3 * (p.g : ℝ) ^ 3 * (2 * (p.g : ℝ)) ^ p.g +
          ((p.g : ℝ) ^ 2 + 6 * (p.g : ℝ) ^ 3) + (p.g : ℝ) ^ 2) = cBranch p := by
      unfold cBranch
      ring
    calc
      μ.probOf {s | AttachProp G p D Cont S cur (r + 1) needBreak s}
        ≤ (1 + 1 + 1 + 4 + 2 + (p.g : ℝ) ^ 2 + 3 * (p.g : ℝ) ^ 3 * (2 * (p.g : ℝ)) ^ p.g +
            ((p.g : ℝ) ^ 2 + 6 * (p.g : ℝ) ^ 3) + (p.g : ℝ) ^ 2) *
            M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W) := by linarith
      _ = cBranch p * M ^ p.g * (p.d D : ℝ) ^ p.g * Bfac * (q ^ S.card * W) := by rw [hcoeff]
      _ = q ^ S.card * ((cBranch p * M ^ p.g * (p.d D : ℝ) ^ p.g) ^ (r + 1) * Bfac) * Ψ := by
          dsimp [W]
          rw [pow_succ']
          ring

end SingleWitnessSum

section TailProb

variable {V : Type*}

/-- Assignments at edge `e₀` remaining on a short incidence cycle in `S₀(s)`. -/
noncomputable def badAtJob [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) (D : ℕ)
    (s : GlobalSample G (p.Q D)) (e₀ : G.edgeSet) : Finset (Assign G (p.Q D)) := by
  classical
  exact Finset.univ.filter fun x : Assign G (p.Q D) =>
    x ∈ sampleFinset G s ∧ x.1 = e₀ ∧ OnShortIncCycle G (p.Q D) p.J (sampleFinset G s) p.T x

lemma mem_badAtJob_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) (D : ℕ)
    (s : GlobalSample G (p.Q D)) (e₀ : G.edgeSet) (x : Assign G (p.Q D)) :
    x ∈ badAtJob G p D s e₀ ↔
      x ∈ sampleFinset G s ∧ x.1 = e₀ ∧ OnShortIncCycle G (p.Q D) p.J (sampleFinset G s) p.T x := by
  classical
  unfold badAtJob
  rw [Finset.mem_filter]
  simp

private def ShortChain [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) (D : ℕ) (e₀ : G.edgeSet) :
    ℕ → Finset (Assign G (p.Q D)) → GlobalSample G (p.Q D) → Prop
  | 0, U, s => U ⊆ sampleFinset G s
  | r + 1, U, s =>
      let Cont := fun S' s' => S'.card ≤ U.card + p.B ∧ ShortChain G p D e₀ r S' s'
      (∃ x₀ : Assign G (p.Q D), x₀ ∉ U ∧ x₀.1 = e₀ ∧ x₀.2 ∈ usedColors G U ∧
        ShortChain G p D e₀ r (insert x₀ U) s) ∨
      (∃ x₀ : Assign G (p.Q D), x₀ ∉ U ∧ x₀.1 = e₀ ∧ x₀.2 ∉ usedColors G U ∧
        ∃ m ∈ Finset.Icc 2 (p.T / 2),
          AttachProp G p D Cont (insert x₀ U) x₀ m true s)

private lemma mem_snd_of_mem_steps [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {Q : ℕ} {J : Finset ℕ} {S₀ : Finset (Assign G Q)} :
    ∀ {cur : Assign G Q} (steps : List (Factor G Q J × Assign G Q)),
      IsBipartiteChain (incGraph G Q J S₀) cur steps →
      ∀ {st : Factor G Q J × Assign G Q}, st ∈ steps →
        st.2 ∈ S₀ ∧ meets G st.2 st.1 ∧
          (∀ cyc : AltCycleFactor G Q J, st.1 = .inr cyc → cyc.1 ⊆ S₀)
  | _, [], _, _, h => by simp at h
  | cur, (f, z') :: rest, ⟨hadj1, hadj2, hrest⟩, st, hst => by
    simp only [List.mem_cons] at hst
    rcases hst with rfl | hmem
    · refine ⟨hadj2.1, hadj2.2.2, fun cyc hcyc => ?_⟩
      subst hcyc
      exact hadj1.2.1
    · exact mem_snd_of_mem_steps rest hrest hmem

private lemma shortChain_of_badAtJob [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) (D : ℕ)
    (s : GlobalSample G (p.Q D)) (e₀ : G.edgeSet) (l : ℕ)
    (hl : l ≤ (badAtJob G p D s e₀).card) :
    ∀ (r : ℕ) (U : Finset (Assign G (p.Q D))),
      U ⊆ sampleFinset G s →
      U.card + r * p.B ≤ l →
      ShortChain G p D e₀ r U s
  | 0, U, hUs, _ => hUs
  | r + 1, U, hUs, hbound => by
    have hB_pos : 1 ≤ p.B := by
      unfold Params.B; omega
    have hUlt : U.card < (badAtJob G p D s e₀).card := by
      have : U.card < U.card + (r + 1) * p.B := by
        have : 1 ≤ (r + 1) * p.B := Nat.mul_pos (by omega) hB_pos
        omega
      omega
    have hne : (badAtJob G p D s e₀ \ U).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact absurd (Finset.card_le_card hempty) (by omega)
    rcases hne with ⟨x₀, hx₀mem⟩
    rw [Finset.mem_sdiff, mem_badAtJob_iff] at hx₀mem
    rcases hx₀mem with ⟨⟨hx₀_samp, hx₀_e, hx₀_cyc⟩, hx₀_notU⟩
    by_cases hc : x₀.2 ∈ usedColors G U
    · left
      refine ⟨x₀, hx₀_notU, hx₀_e, hc, ?_⟩
      refine shortChain_of_badAtJob G p D s e₀ l hl r (insert x₀ U) ?_ ?_
      · exact Finset.insert_subset_iff.2 ⟨hx₀_samp, hUs⟩
      · have hcard : (insert x₀ U).card = U.card + 1 := Finset.card_insert_of_notMem hx₀_notU
        rw [Nat.add_mul, Nat.one_mul] at hbound
        omega
    · right
      have hJ_even : ∀ j ∈ p.J, Even j := fun j hj => by
        simp only [Params.J, Finset.mem_filter] at hj; exact hj.2
      have hno0 : ¬ HasCycleAt (incGraph G (p.Q D) p.J (insert x₀ U)) (.inl x₀) :=
        singleton_fresh_step0_preserves G hJ_even hx₀_notU hc
      rcases hx₀_cyc with ⟨σ, hσ_cyc, hσ_len⟩
      have hleft : ∀ a₁ a₂ : Assign G (p.Q D),
          ¬ (incGraph G (p.Q D) p.J (sampleFinset G s)).Adj (.inl a₁) (.inl a₂) := by
        intro a₁ a₂ h; simp [incGraph] at h
      have hright : ∀ b₁ b₂ : Factor G (p.Q D) p.J,
          ¬ (incGraph G (p.Q D) p.J (sampleFinset G s)).Adj (.inr b₁) (.inr b₂) := by
        intro b₁ b₂ h; simp [incGraph] at h
      obtain ⟨steps, hlen, hchain, hy_sup, hf_sup⟩ :=
        bipartite_walk_decompose hleft hright σ
      have h3len : 3 ≤ σ.length := hσ_cyc.three_le_length
      have hm_bounds : steps.length ∈ Finset.Icc 2 (p.T / 2) := by
        rw [Finset.mem_Icc]
        omega
      have hsteps_sub : ∀ st ∈ steps, stepAdd G st ⊆ sampleFinset G s := by
        intro st hst
        obtain ⟨hz'_samp, _, hcyc_sub⟩ := mem_snd_of_mem_steps steps hchain hst
        rcases st with ⟨f, z'⟩
        cases f with
        | inl _ => simpa [stepAdd] using hz'_samp
        | inr cyc => exact hcyc_sub cyc rfl
      have hU0_sub : insert x₀ U ⊆ sampleFinset G s := Finset.insert_subset_iff.2 ⟨hx₀_samp, hUs⟩
      let S_final := finalSet G (insert x₀ U) steps
      have hSfin_sub : S_final ⊆ sampleFinset G s :=
        finalSet_subset_of_steps G steps hU0_sub hsteps_sub
      have hyes_fin : HasCycleAt (incGraph G (p.Q D) p.J S_final) (.inl x₀) := by
        refine incGraph_hasCycleAt_of_avoid G hσ_cyc ?_ ?_
        · intro y hy
          rcases hy_sup y hy with rfl | ⟨st, hst, rfl⟩
          · exact subset_finalSet G steps _ (Finset.mem_insert_self _ _)
          · have hmeet := (mem_snd_of_mem_steps steps hchain hst).2.1
            refine stepAdd_subset_finalSet G steps _ hst ?_
            rcases st with ⟨f, z'⟩
            cases f with
            | inl _ => simp [stepAdd]
            | inr cyc => exact hmeet
        · intro cyc hcyc_sup
          rcases hf_sup (.inr cyc) hcyc_sup with ⟨st, hst, hfst⟩
          rcases st with ⟨f, z'⟩
          dsimp only at hfst
          subst hfst
          exact stepAdd_subset_finalSet G steps _ hst
      have hSfin_card : S_final.card ≤ U.card + p.B := by
        have hc := card_finalSet_le G p steps (insert x₀ U)
        have hc0 : (insert x₀ U).card = U.card + 1 := Finset.card_insert_of_notMem hx₀_notU
        have hlen_le : steps.length ≤ p.T := by omega
        have hm_mul : steps.length * p.g ≤ p.g * p.T := by
          rw [mul_comm]
          exact Nat.mul_le_mul_left p.g hlen_le
        dsimp only [S_final]
        unfold Params.B
        omega
      have hcont : S_final.card ≤ U.card + p.B ∧ ShortChain G p D e₀ r S_final s := by
        refine ⟨hSfin_card, shortChain_of_badAtJob G p D s e₀ l hl r S_final hSfin_sub ?_⟩
        rw [Nat.add_mul, Nat.one_mul] at hbound
        omega
      refine ⟨x₀, hx₀_notU, hx₀_e, hc, steps.length, hm_bounds, ?_⟩
      exact attachProp_true_of_break G p D
        (fun S' s' => S'.card ≤ U.card + p.B ∧ ShortChain G p D e₀ r S' s')
        (sampleFinset G s) s x₀ steps (insert x₀ U) x₀
        (Finset.mem_insert_self _ _) hU0_sub (Finset.mem_insert_self _ _)
        hno0 hyes_fin hchain hsteps_sub hcont

private noncomputable def cStepTotal (p : Params) : ℝ :=
  1 + (p.T : ℝ) * (cBranch p) ^ (p.T / 2)

private lemma exists_nat_rpow_ge (C c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ D : ℕ, N ≤ D → C ≤ (D : ℝ) ^ c := by
  let C' : ℝ := max C 1
  have hC'1 : 1 ≤ C' := le_max_right _ _
  have hC'0 : 0 ≤ C' := le_trans zero_le_one hC'1
  refine ⟨max 1 (Nat.ceil (C' ^ c⁻¹)), le_max_left _ _, fun D hD => ?_⟩
  have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
  have hDceil : Nat.ceil (C' ^ c⁻¹) ≤ D := le_trans (le_max_right _ _) hD
  have hbase : C' ^ c⁻¹ ≤ (D : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hDceil)
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hC'0 _) hbase hc.le
  rw [← Real.rpow_mul hC'0, inv_mul_cancel₀ hc.ne', Real.rpow_one] at hpow
  exact (le_max_left C 1).trans hpow

private lemma witness_single_step_bound (p : Params) :
    ∃ D_wit : ℕ, 1 ≤ D_wit ∧ ∀ D : ℕ, D_wit ≤ D →
      let M : ℝ := ((D : ℝ) ^ p.θ) + (p.B : ℝ) + 3
      cStepTotal p * M ^ p.A * (p.d D : ℝ) ^ p.B * (D : ℝ)⁻¹ ≤ (D : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hθ : 0 < p.θ := p.θ_pos
  have hexp : (p.A : ℝ) * p.θ + (p.B : ℝ) * p.ν < 1 / 4 := p.witness_exp_ineq
  have hC0 : 0 < cStepTotal p := by
    unfold cStepTotal
    have hc := cBranch_pos p
    positivity
  let K0 : ℝ := cStepTotal p * 2 ^ p.A
  obtain ⟨N1, _, hN1⟩ := exists_nat_rpow_ge ((p.B : ℝ) + 3) p.θ hθ
  obtain ⟨N2, _, hN2⟩ := exists_nat_rpow_ge K0 (1 / 4) (by norm_num)
  refine ⟨max 2 (max N1 N2), by omega, fun D hD => ?_⟩
  have hD1 : 1 ≤ D := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hB3_le : (p.B : ℝ) + 3 ≤ (D : ℝ) ^ p.θ := hN1 D (by omega)
  have hK0_le : K0 ≤ (D : ℝ) ^ (1 / 4 : ℝ) := hN2 D (by omega)
  let M : ℝ := (D : ℝ) ^ p.θ + (p.B : ℝ) + 3
  have hM_le : M ≤ 2 * (D : ℝ) ^ p.θ := by dsimp [M]; linarith
  have hd_le : (p.d D : ℝ) ≤ (D : ℝ) ^ p.ν := by
    unfold Params.d
    exact Nat.floor_le (Real.rpow_nonneg hD_pos.le _)
  have hpow1 : M ^ p.A ≤ (2 * (D : ℝ) ^ p.θ) ^ p.A :=
    pow_le_pow_left₀ (by dsimp [M]; positivity) hM_le p.A
  have hpow2 : (p.d D : ℝ) ^ p.B ≤ ((D : ℝ) ^ p.ν) ^ p.B :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le p.B
  have hexp_rw1 : ((D : ℝ) ^ p.θ) ^ p.A = (D : ℝ) ^ ((p.A : ℝ) * p.θ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le, mul_comm]
  have hexp_rw2 : ((D : ℝ) ^ p.ν) ^ p.B = (D : ℝ) ^ ((p.B : ℝ) * p.ν) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le, mul_comm]
  have hprod_exp : (D : ℝ) ^ ((p.A : ℝ) * p.θ) * (D : ℝ) ^ ((p.B : ℝ) * p.ν) * (D : ℝ)⁻¹ ≤
      (D : ℝ) ^ (-(3 / 4 : ℝ)) := by
    rw [← Real.rpow_neg_one (D : ℝ), ← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]
    exact Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith)
  have hcombine : (D : ℝ) ^ (1 / 4 : ℝ) * (D : ℝ) ^ (-(3 / 4 : ℝ)) = (D : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add hD_pos]
    norm_num
  calc
    cStepTotal p * M ^ p.A * (p.d D : ℝ) ^ p.B * (D : ℝ)⁻¹
      ≤ cStepTotal p * (2 * (D : ℝ) ^ p.θ) ^ p.A * ((D : ℝ) ^ p.ν) ^ p.B * (D : ℝ)⁻¹ := by
        gcongr
    _ = K0 * ((D : ℝ) ^ ((p.A : ℝ) * p.θ) * (D : ℝ) ^ ((p.B : ℝ) * p.ν) * (D : ℝ)⁻¹) := by
        rw [mul_pow, hexp_rw1, hexp_rw2]
        dsimp [K0]
        ring
    _ ≤ (D : ℝ) ^ (1 / 4 : ℝ) * (D : ℝ) ^ (-(3 / 4 : ℝ)) :=
        mul_le_mul hK0_le hprod_exp (by positivity) (by positivity)
    _ = (D : ℝ) ^ (-(1 / 2 : ℝ)) := hcombine

private lemma probOf_shortChain_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) {D : ℕ} (hD : 1 ≤ D)
    (hdeg : G.maxDegree ≤ D) (e₀ : G.edgeSet) (l : ℕ)
    (hl_le : (l : ℝ) ≤ (D : ℝ) ^ p.θ)
    (hstep : let M : ℝ := (D : ℝ) ^ p.θ + (p.B : ℝ) + 3
      cStepTotal p * M ^ p.A * (p.d D : ℝ) ^ p.B * (D : ℝ)⁻¹ ≤ (D : ℝ) ^ (-(1 / 2 : ℝ))) :
    ∀ (r : ℕ) (U : Finset (Assign G (p.Q D))),
      U.card + r * p.B ≤ l →
      (sampleDist G p (by omega : 1 ≤ D)).probOf {s | ShortChain G p D e₀ r U s} ≤
        (p.pEdge D) ^ U.card * ((D : ℝ) ^ (-(1 / 2 : ℝ))) ^ r := by
  classical
  let μ := sampleDist G p (by omega : 1 ≤ D)
  let q := p.pEdge D
  have hq0 : 0 ≤ q := p.pEdge_nonneg D
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hQ_pos : 0 < p.Q D := p.Q_pos (by omega : 0 < D)
  have hQ_cast_pos : (0 : ℝ) < (p.Q D : ℝ) := by exact_mod_cast hQ_pos
  have hq_divD : q ≤ (p.d D : ℝ) / (D : ℝ) := pEdge_le_d_div_D p hD
  have hd1 : (1 : ℝ) ≤ (p.d D : ℝ) := by exact_mod_cast one_le_d p hD
  let M : ℝ := (D : ℝ) ^ p.θ + (p.B : ℝ) + 3
  have hM1 : 1 ≤ M := by
    have : 0 ≤ (D : ℝ) ^ p.θ := Real.rpow_nonneg hD_pos.le _
    dsimp [M]; linarith
  have hcB1 : 1 ≤ cBranch p := le_trans (by norm_num) (nine_le_cBranch p)
  have hB_pos : 1 ≤ p.B := by unfold Params.B; omega
  have hg6 : 6 ≤ p.g := p.hg_ge
  have hT_pos : 1 ≤ p.T := by unfold Params.T; omega
  intro r
  induction r with
  | zero =>
    intro U _
    simp only [ShortChain, pow_zero, mul_one]
    exact le_of_eq (sampleDist_probOf_subset G p (by omega : 1 ≤ D) U)
  | succ r ih =>
    intro U hbound
    have hU_le_l : U.card ≤ l := by
      have : 1 ≤ (r + 1) * p.B := Nat.mul_pos (by omega) hB_pos
      omega
    have hUM : (U.card : ℝ) ≤ M := by
      have hUR : (U.card : ℝ) ≤ (l : ℝ) := by exact_mod_cast hU_le_l
      dsimp [M]
      linarith
    let Ψ : ℝ := ((D : ℝ) ^ (-(1 / 2 : ℝ))) ^ r
    have hΨ0 : 0 ≤ Ψ := by positivity
    let Cont := fun (S' : Finset (Assign G (p.Q D))) (s' : GlobalSample G (p.Q D)) =>
      S'.card ≤ U.card + p.B ∧ ShortChain G p D e₀ r S' s'
    let E_reuse := {s | ∃ x₀ : Assign G (p.Q D), x₀ ∉ U ∧ x₀.1 = e₀ ∧
      x₀.2 ∈ usedColors G U ∧ ShortChain G p D e₀ r (insert x₀ U) s}
    let E_cyc := {s | ∃ x₀ : Assign G (p.Q D), x₀ ∉ U ∧ x₀.1 = e₀ ∧
      x₀.2 ∉ usedColors G U ∧ ∃ m ∈ Finset.Icc 2 (p.T / 2),
        AttachProp G p D Cont (insert x₀ U) x₀ m true s}
    have hsplit : {s | ShortChain G p D e₀ (r + 1) U s} = E_reuse ∪ E_cyc := by
      ext s; rfl
    have hE_reuse : μ.probOf E_reuse ≤
        (1 * M ^ p.A * (p.d D : ℝ) ^ p.B * (D : ℝ)⁻¹) * (q ^ U.card * Ψ) := by
      have hsub : E_reuse ⊆ ⋃ c ∈ usedColors G U,
          {s | (e₀, c) ∉ U ∧ ShortChain G p D e₀ r (insert (e₀, c) U) s} := by
        intro s ⟨x₀, hx₀U, hx₀e, hx₀c, hs⟩
        have hx₀_eq : x₀ = (e₀, x₀.2) := Prod.ext hx₀e rfl
        rw [hx₀_eq] at hx₀U hs
        exact Set.mem_biUnion hx₀c ⟨hx₀U, hs⟩
      calc
        μ.probOf E_reuse ≤ ∑ c ∈ usedColors G U,
            μ.probOf {s | (e₀, c) ∉ U ∧ ShortChain G p D e₀ r (insert (e₀, c) U) s} :=
          (μ.probOf_mono hsub).trans (μ.probOf_biUnion_le _ _)
        _ ≤ ∑ _c ∈ usedColors G U, q ^ U.card * ((p.d D : ℝ) / (D : ℝ) * Ψ) := by
          refine Finset.sum_le_sum fun c _ => ?_
          by_cases hmem : (e₀, c) ∈ U
          · have hemp : {s : GlobalSample G (p.Q D) | (e₀, c) ∉ U ∧
                ShortChain G p D e₀ r (insert (e₀, c) U) s} = ∅ := by
              ext s; simp [hmem]
            rw [hemp, μ.probOf_empty]
            positivity
          · have hsub' : {s : GlobalSample G (p.Q D) | (e₀, c) ∉ U ∧
                ShortChain G p D e₀ r (insert (e₀, c) U) s} ⊆
                {s | ShortChain G p D e₀ r (insert (e₀, c) U) s} := fun _ h => h.2
            have hbound' : (insert (e₀, c) U).card + r * p.B ≤ l := by
              rw [Finset.card_insert_of_notMem hmem]
              have hBrw : (r + 1) * p.B = r * p.B + p.B := by ring
              rw [hBrw] at hbound
              omega
            have hih := (μ.probOf_mono hsub').trans (ih (insert (e₀, c) U) hbound')
            rw [probOf_insert_le G p U (e₀, c) hmem] at hih
            calc
              _ ≤ q ^ U.card * q * Ψ := hih.trans_eq (by ring)
              _ ≤ q ^ U.card * ((p.d D : ℝ) / (D : ℝ) * Ψ) := by
                rw [mul_assoc (q ^ U.card)]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hq_divD hΨ0) (pow_nonneg hq0 _)
        _ = ((usedColors G U).card : ℝ) * (q ^ U.card * ((p.d D : ℝ) / (D : ℝ) * Ψ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ M * (p.d D : ℝ) * (D : ℝ)⁻¹ * (q ^ U.card * Ψ) := by
          have huc : ((usedColors G U).card : ℝ) ≤ M :=
            (by exact_mod_cast card_usedColors_le G U : ((usedColors G U).card : ℝ) ≤ U.card).trans
              hUM
          have hnonneg : 0 ≤ q ^ U.card * ((p.d D : ℝ) / (D : ℝ) * Ψ) := by positivity
          calc
            ((usedColors G U).card : ℝ) * (q ^ U.card * ((p.d D : ℝ) / (D : ℝ) * Ψ))
              ≤ M * (q ^ U.card * ((p.d D : ℝ) / (D : ℝ) * Ψ)) :=
                mul_le_mul_of_nonneg_right huc hnonneg
            _ = M * (p.d D : ℝ) * (D : ℝ)⁻¹ * (q ^ U.card * Ψ) := by rw [div_eq_mul_inv]; ring
        _ ≤ (1 * M ^ p.A * (p.d D : ℝ) ^ p.B * (D : ℝ)⁻¹) * (q ^ U.card * Ψ) := by
          have hA1 : 1 ≤ p.A := by unfold Params.A; nlinarith
          have hM_le : M ≤ M ^ p.A := by
            calc M = M ^ 1 := (pow_one M).symm
              _ ≤ M ^ p.A := pow_le_pow_right₀ hM1 hA1
          have hd_le : (p.d D : ℝ) ≤ (p.d D : ℝ) ^ p.B := by
            calc (p.d D : ℝ) = (p.d D : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (p.d D : ℝ) ^ p.B := pow_le_pow_right₀ hd1 hB_pos
          rw [one_mul]
          gcongr
    have hE_cyc : μ.probOf E_cyc ≤
        ((p.T : ℝ) * (cBranch p) ^ (p.T / 2) * M ^ p.A * (p.d D : ℝ) ^ p.B * (D : ℝ)⁻¹) *
          (q ^ U.card * Ψ) := by
      have hCont_bound : ∀ S' : Finset (Assign G (p.Q D)), (S'.card : ℝ) ≤ M →
          μ.probOf {s | Cont S' s} ≤ q ^ S'.card * Ψ := by
        intro S' _
        by_cases hcard : S'.card ≤ U.card + p.B
        · have hsub' : {s : GlobalSample G (p.Q D) | Cont S' s} ⊆
              {s | ShortChain G p D e₀ r S' s} := fun _ h => h.2
          have hbound' : S'.card + r * p.B ≤ l := by
            rw [Nat.add_mul, Nat.one_mul] at hbound
            omega
          exact (μ.probOf_mono hsub').trans (ih S' hbound')
        · have hemp : {s : GlobalSample G (p.Q D) | Cont S' s} = ∅ := by
            ext s; simp [Cont, hcard]
          rw [hemp, μ.probOf_empty]
          positivity
      let fCyc : Fin (p.Q D) → Set (GlobalSample G (p.Q D)) := fun c =>
        ⋃ m ∈ Finset.Icc 2 (p.T / 2),
          {s | (e₀, c) ∉ U ∧ AttachProp G p D Cont (insert (e₀, c) U) (e₀, c) m true s}
      have hsub : E_cyc ⊆ ⋃ c ∈ (Finset.univ : Finset (Fin (p.Q D))), fCyc c := by
        intro s ⟨x₀, hx₀U, hx₀e, _, m, hm, hs⟩
        have hx₀_eq : x₀ = (e₀, x₀.2) := Prod.ext hx₀e rfl
        rw [hx₀_eq] at hx₀U hs
        exact Set.mem_biUnion (Finset.mem_univ x₀.2) (Set.mem_biUnion hm ⟨hx₀U, hs⟩)
      calc
        μ.probOf E_cyc ≤ ∑ c : Fin (p.Q D), ∑ m ∈ Finset.Icc 2 (p.T / 2),
            μ.probOf {s | (e₀, c) ∉ U ∧
              AttachProp G p D Cont (insert (e₀, c) U) (e₀, c) m true s} := by
          refine (μ.probOf_mono hsub).trans ((μ.probOf_biUnion_le Finset.univ fCyc).trans ?_)
          exact Finset.sum_le_sum fun c _ => μ.probOf_biUnion_le (Finset.Icc 2 (p.T / 2))
            (fun m => {s | (e₀, c) ∉ U ∧
              AttachProp G p D Cont (insert (e₀, c) U) (e₀, c) m true s})
        _ ≤ ∑ _c : Fin (p.Q D),
            ((p.T : ℝ) * q ^ U.card * q *
              ((cBranch p) ^ (p.T / 2) * M ^ p.A * (p.d D : ℝ) ^ (p.B - 1) * (D : ℝ)⁻¹ * Ψ)) := by
          refine Finset.sum_le_sum fun c _ => ?_
          have hm_le_bound : ∀ m ∈ Finset.Icc 2 (p.T / 2),
              μ.probOf {s | (e₀, c) ∉ U ∧
                AttachProp G p D Cont (insert (e₀, c) U) (e₀, c) m true s} ≤
                q ^ U.card * q *
                  ((cBranch p) ^ (p.T / 2) * M ^ p.A * (p.d D : ℝ) ^ (p.B - 1) *
                    (D : ℝ)⁻¹ * Ψ) := by
            intro m hm
            have hm_le : m ≤ p.T / 2 := (Finset.mem_Icc.1 hm).2
            have hm_T : m ≤ p.T := hm_le.trans (Nat.div_le_self _ _)
            by_cases hmem : (e₀, c) ∈ U
            · have hemp : {s : GlobalSample G (p.Q D) | (e₀, c) ∉ U ∧
                  AttachProp G p D Cont (insert (e₀, c) U) (e₀, c) m true s} = ∅ := by
                ext s; simp [hmem]
              rw [hemp, μ.probOf_empty]
              positivity
            · have hsub' : {s : GlobalSample G (p.Q D) | (e₀, c) ∉ U ∧
                  AttachProp G p D Cont (insert (e₀, c) U) (e₀, c) m true s} ⊆
                  {s | AttachProp G p D Cont (insert (e₀, c) U) (e₀, c) m true s} :=
                fun _ h => h.2
              have hS'_cap : ((insert (e₀, c) U).card : ℝ) + (m : ℝ) * (p.g : ℝ) ≤ M := by
                have hc : (insert (e₀, c) U).card = U.card + 1 :=
                  Finset.card_insert_of_notMem hmem
                have hmg : 1 + m * p.g ≤ p.B := by
                  unfold Params.B
                  have := Nat.mul_le_mul_left p.g hm_T
                  rw [mul_comm] at this
                  omega
                have hnat : (insert (e₀, c) U).card + m * p.g ≤ l + p.B := by omega
                have hR : ((insert (e₀, c) U).card : ℝ) + (m : ℝ) * (p.g : ℝ) ≤ (l : ℝ) + (p.B : ℝ) := by
                  exact_mod_cast hnat
                dsimp [M]; linarith
              have hatt := (μ.probOf_mono hsub').trans
                (probOf_attachProp_le G p hD hdeg Cont M Ψ hM1 hΨ0 hCont_bound
                  m (insert (e₀, c) U) (e₀, c) true hS'_cap)
              simp only [↓reduceIte] at hatt
              rw [probOf_insert_le G p U (e₀, c) hmem] at hatt
              have hmg_A : p.g * m ≤ p.A := by
                unfold Params.A
                have : p.g * m ≤ p.g * p.T := Nat.mul_le_mul_left p.g hm_T
                have hpt : p.g * p.T ≤ 10 * (p.g + 2) * (p.T + 2) :=
                  Nat.mul_le_mul (by omega) (by omega)
                exact this.trans hpt
              have hmg_B1 : p.g * m ≤ p.B - 1 := by
                unfold Params.B
                have := Nat.mul_le_mul_left p.g hm_T
                omega
              have hcBm : (cBranch p) ^ m ≤ (cBranch p) ^ (p.T / 2) :=
                pow_le_pow_right₀ hcB1 hm_le
              have hMm : (M ^ p.g) ^ m ≤ M ^ p.A := by
                rw [← pow_mul]
                exact pow_le_pow_right₀ hM1 hmg_A
              have hdm : ((p.d D : ℝ) ^ p.g) ^ m ≤ (p.d D : ℝ) ^ (p.B - 1) := by
                rw [← pow_mul]
                exact pow_le_pow_right₀ hd1 hmg_B1
              have hpow_split : (cBranch p * M ^ p.g * (p.d D : ℝ) ^ p.g) ^ m =
                  (cBranch p) ^ m * (M ^ p.g) ^ m * ((p.d D : ℝ) ^ p.g) ^ m := by
                rw [mul_pow, mul_pow]
              rw [hpow_split] at hatt
              calc
                μ.probOf {s | (e₀, c) ∉ U ∧
                    AttachProp G p D Cont (insert (e₀, c) U) (e₀, c) m true s}
                  ≤ q ^ U.card * q *
                      ((cBranch p) ^ m * (M ^ p.g) ^ m * ((p.d D : ℝ) ^ p.g) ^ m *
                        (D : ℝ)⁻¹ * Ψ) := hatt.trans_eq (by dsimp [Ψ, q]; ring)
                _ ≤ q ^ U.card * q *
                      ((cBranch p) ^ (p.T / 2) * M ^ p.A * (p.d D : ℝ) ^ (p.B - 1) *
                        (D : ℝ)⁻¹ * Ψ) := by
                    gcongr
          calc
            ∑ m ∈ Finset.Icc 2 (p.T / 2),
                μ.probOf {s | (e₀, c) ∉ U ∧
                  AttachProp G p D Cont (insert (e₀, c) U) (e₀, c) m true s}
              ≤ ∑ _m ∈ Finset.Icc 2 (p.T / 2),
                  q ^ U.card * q *
                    ((cBranch p) ^ (p.T / 2) * M ^ p.A * (p.d D : ℝ) ^ (p.B - 1) *
                      (D : ℝ)⁻¹ * Ψ) :=
                Finset.sum_le_sum hm_le_bound
            _ = ((Finset.Icc 2 (p.T / 2)).card : ℝ) *
                  (q ^ U.card * q *
                    ((cBranch p) ^ (p.T / 2) * M ^ p.A * (p.d D : ℝ) ^ (p.B - 1) *
                      (D : ℝ)⁻¹ * Ψ)) := by
                simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (p.T : ℝ) *
                  (q ^ U.card * q *
                    ((cBranch p) ^ (p.T / 2) * M ^ p.A * (p.d D : ℝ) ^ (p.B - 1) *
                      (D : ℝ)⁻¹ * Ψ)) := by
                have hIcc : ((Finset.Icc 2 (p.T / 2)).card : ℝ) ≤ (p.T : ℝ) := by
                  rw [Nat.card_Icc]
                  exact_mod_cast (by omega : p.T / 2 + 1 - 2 ≤ p.T)
                exact mul_le_mul_of_nonneg_right hIcc (by positivity)
            _ = _ := by ring
        _ = (p.Q D : ℝ) * ((p.T : ℝ) * q ^ U.card * q *
              ((cBranch p) ^ (p.T / 2) * M ^ p.A * (p.d D : ℝ) ^ (p.B - 1) * (D : ℝ)⁻¹ * Ψ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = ((p.T : ℝ) * (cBranch p) ^ (p.T / 2) * M ^ p.A * (p.d D : ℝ) ^ p.B * (D : ℝ)⁻¹) *
              (q ^ U.card * Ψ) := by
          have hQq : (p.Q D : ℝ) * q = (p.d D : ℝ) := by
            dsimp [q, Params.pEdge]
            field_simp [hQ_cast_pos.ne']
          have hdB : (p.d D : ℝ) * (p.d D : ℝ) ^ (p.B - 1) = (p.d D : ℝ) ^ p.B := by
            rw [← pow_succ', show p.B - 1 + 1 = p.B from by omega]
          calc
            (p.Q D : ℝ) * ((p.T : ℝ) * q ^ U.card * q *
                ((cBranch p) ^ (p.T / 2) * M ^ p.A * (p.d D : ℝ) ^ (p.B - 1) * (D : ℝ)⁻¹ * Ψ))
              = (p.T : ℝ) * (cBranch p) ^ (p.T / 2) * M ^ p.A *
                  (((p.Q D : ℝ) * q) * (p.d D : ℝ) ^ (p.B - 1)) * (D : ℝ)⁻¹ *
                  (q ^ U.card * Ψ) := by ring
            _ = _ := by rw [hQq, hdB]
    have htotal : μ.probOf {s | ShortChain G p D e₀ (r + 1) U s} ≤
        cStepTotal p * M ^ p.A * (p.d D : ℝ) ^ p.B * (D : ℝ)⁻¹ * (q ^ U.card * Ψ) := by
      have hu := μ.probOf_union_le E_reuse E_cyc
      rw [← hsplit] at hu
      have hsum : (1 * M ^ p.A * (p.d D : ℝ) ^ p.B * (D : ℝ)⁻¹ +
          (p.T : ℝ) * (cBranch p) ^ (p.T / 2) * M ^ p.A * (p.d D : ℝ) ^ p.B * (D : ℝ)⁻¹) =
          cStepTotal p * M ^ p.A * (p.d D : ℝ) ^ p.B * (D : ℝ)⁻¹ := by
        unfold cStepTotal; ring
      have hle := add_le_add hE_reuse hE_cyc
      rw [← add_mul, hsum] at hle
      exact hu.trans hle
    calc
      μ.probOf {s | ShortChain G p D e₀ (r + 1) U s}
        ≤ (cStepTotal p * M ^ p.A * (p.d D : ℝ) ^ p.B * (D : ℝ)⁻¹) * (q ^ U.card * Ψ) := htotal
      _ ≤ (D : ℝ) ^ (-(1 / 2 : ℝ)) * (q ^ U.card * Ψ) :=
        mul_le_mul_of_nonneg_right hstep (by positivity)
      _ = q ^ U.card * ((D : ℝ) ^ (-(1 / 2 : ℝ))) ^ (r + 1) := by
        dsimp [Ψ]; rw [pow_succ']; ring

/-- Exponential upper bound on the number of short-cycle assignments at any edge `e₀`. -/
theorem shortIncCycle_tail_exp_le (p : Params) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D → ∀ (hD : 1 ≤ D),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.maxDegree ≤ D →
        ∀ e₀ : G.edgeSet,
          (sampleDist G p hD).probOf
            {s | Nat.floor ((D : ℝ) ^ p.θ) ≤ (badAtJob G p D s e₀).card} ≤
            Real.exp (- (D : ℝ) ^ (p.θ / 2)) := by
  obtain ⟨D_wit, hDwit_pos, hDwit⟩ := witness_single_step_bound p
  obtain ⟨D_l1, _, hDl1⟩ := exists_nat_rpow_ge (2 : ℝ) p.θ p.θ_pos
  obtain ⟨D_l2, _, hDl2⟩ := exists_nat_rpow_ge (2 * (p.B : ℝ)) p.θ p.θ_pos
  have hθ2_pos : 0 < p.θ / 2 := div_pos p.θ_pos (by norm_num)
  obtain ⟨D_k, _, hDk⟩ := exists_nat_rpow_ge (8 * (p.B : ℝ)) (p.θ / 2) hθ2_pos
  let D_log : ℕ := Nat.ceil (Real.exp 1) + 1
  refine ⟨max D_wit (max D_log (max (max D_l1 D_l2) D_k)),
    le_trans hDwit_pos (le_max_left _ _), fun D hD hD1 n G _ hdeg e₀ => ?_⟩
  have hDw : D_wit ≤ D := le_trans (le_max_left _ _) hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (Nat.succ_le_iff.1 hD1)
  have hDl_log : D_log ≤ D :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hD)
  have hDl1' : D_l1 ≤ D :=
    le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD)))
  have hDl2' : D_l2 ≤ D :=
    le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD)))
  have hDk' : D_k ≤ D :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD))
  let l := Nat.floor ((D : ℝ) ^ p.θ)
  let k := l / p.B
  have hl_le : (l : ℝ) ≤ (D : ℝ) ^ p.θ := Nat.floor_le (Real.rpow_nonneg hD_pos.le _)
  have hk_bound : (∅ : Finset (Assign G (p.Q D))).card + k * p.B ≤ l := by
    simp only [Finset.card_empty, zero_add]
    exact Nat.div_mul_le_self l p.B
  have hsub : {s : GlobalSample G (p.Q D) | l ≤ (badAtJob G p D s e₀).card} ⊆
      {s | ShortChain G p D e₀ k ∅ s} := by
    intro s hs
    exact shortChain_of_badAtJob G p D s e₀ l hs k ∅ (Finset.empty_subset _) hk_bound
  have hprob := ((sampleDist G p hD1).probOf_mono hsub).trans
    (probOf_shortChain_le G p hD1 hdeg e₀ l hl_le (hDwit D hDw) k ∅ hk_bound)
  simp only [Finset.card_empty, pow_zero, one_mul] at hprob
  have hB_pos : 1 ≤ p.B := by unfold Params.B; omega
  have hB_posR : (0 : ℝ) < (p.B : ℝ) := by exact_mod_cast hB_pos
  have h2_le_Dθ : (2 : ℝ) ≤ (D : ℝ) ^ p.θ := hDl1 D hDl1'
  have h2B_le_Dθ : 2 * (p.B : ℝ) ≤ (D : ℝ) ^ p.θ := hDl2 D hDl2'
  have hl_gt : (D : ℝ) ^ p.θ / 2 ≤ (l : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((D : ℝ) ^ p.θ)
    linarith
  have hpB_le_l : p.B ≤ l := by
    have hR : (p.B : ℝ) ≤ (l : ℝ) := by linarith
    exact_mod_cast hR
  have hk_pos : 1 ≤ k := Nat.div_pos hpB_le_l hB_pos
  have hl_lt : l < (k + 1) * p.B := by
    simpa [k, mul_comm] using Nat.lt_mul_div_succ l hB_pos
  have hk_mul : l ≤ 2 * k * p.B := by
    have : (k + 1) * p.B ≤ (2 * k) * p.B := Nat.mul_le_mul_right p.B (by omega)
    omega
  have hk_ge : (D : ℝ) ^ p.θ / (4 * (p.B : ℝ)) ≤ (k : ℝ) := by
    have hlR : (l : ℝ) ≤ 2 * (k : ℝ) * (p.B : ℝ) := by exact_mod_cast hk_mul
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h8B_le : 8 * (p.B : ℝ) ≤ (D : ℝ) ^ (p.θ / 2) := hDk D hDk'
  have hDθ_split : (D : ℝ) ^ p.θ = (D : ℝ) ^ (p.θ / 2) * (D : ℝ) ^ (p.θ / 2) := by
    rw [← Real.rpow_add hD_pos]
    congr 1
    ring
  have hk_half : (D : ℝ) ^ (p.θ / 2) ≤ (k : ℝ) / 2 := by
    have h1 : (D : ℝ) ^ (p.θ / 2) ≤ (D : ℝ) ^ p.θ / (8 * (p.B : ℝ)) := by
      rw [le_div_iff₀ (by positivity), hDθ_split]
      exact mul_le_mul_of_nonneg_left h8B_le (Real.rpow_nonneg hD_pos.le _)
    have h2 : (D : ℝ) ^ p.θ / (8 * (p.B : ℝ)) = ((D : ℝ) ^ p.θ / (4 * (p.B : ℝ))) / 2 := by ring
    linarith
  have hlog_ge : (1 : ℝ) ≤ Real.log (D : ℝ) := by
    have hexp_le : Real.exp 1 ≤ (D : ℝ) := by
      have hceil : Nat.ceil (Real.exp 1) ≤ D := by
        dsimp [D_log] at hDl_log
        omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (D : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp_le
  have hpow_exp : ((D : ℝ) ^ (-(1 / 2 : ℝ))) ^ k =
      Real.exp (- ((k : ℝ) / 2) * Real.log (D : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le, Real.rpow_def_of_pos hD_pos]
    congr 1
    ring
  have hexp_le : - ((k : ℝ) / 2) * Real.log (D : ℝ) ≤ - (D : ℝ) ^ (p.θ / 2) := by
    have h1 : (D : ℝ) ^ (p.θ / 2) ≤ ((k : ℝ) / 2) * Real.log (D : ℝ) := by
      calc
        (D : ℝ) ^ (p.θ / 2) = (D : ℝ) ^ (p.θ / 2) * 1 := (mul_one _).symm
        _ ≤ ((k : ℝ) / 2) * Real.log (D : ℝ) :=
          mul_le_mul hk_half hlog_ge zero_le_one (by positivity)
    linarith
  calc
    (sampleDist G p hD1).probOf
        {s | Nat.floor ((D : ℝ) ^ p.θ) ≤ (badAtJob G p D s e₀).card}
      ≤ ((D : ℝ) ^ (-(1 / 2 : ℝ))) ^ k := hprob
    _ = Real.exp (- ((k : ℝ) / 2) * Real.log (D : ℝ)) := hpow_exp
    _ ≤ Real.exp (- (D : ℝ) ^ (p.θ / 2)) := Real.exp_le_exp.2 hexp_le

end TailProb

end AECC.IncidencePruning
