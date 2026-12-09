import AECC.Defs
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.List.Rotate

/-!
# Pinned Alternating Cycle Factor Counting Bounds

Provides deterministic degree-based upper bounds on alternating cycle factors
`AltCycleFactor G Q p.J` used in Section 2.1 of the paper:
- `card_incidentEdgesFinset_le`: at most `D` edges incident to any vertex `v`.
- `card_altCycleFactors_one_pin_le`: at most `(Q - 1) * D ^ (j - 2)` size-`j` cycle factors
  containing one fixed assignment `x`.
- `card_altCycleFactors_one_pin_nonfresh_le`: refined 1-pin bound when a cycle factor fails
  `IsFreshOnePin` wrt `(C_used, V_used)`.
- `card_altCycleFactors_pin_le`: for `2 ≤ P.card < j`, at most `C_pin * D ^ (j - P.card - 1)`
  size-`j` cycle factors containing `P`, with `C_pin = 3 * (2 * p.g) ^ p.g`.
-/

namespace AECC.IncidencePruning

open scoped BigOperators

section BasicCounting

variable {V : Type*} (G : SimpleGraph V)

private lemma exists_sym2_endpoints (e : G.edgeSet) : ∃ p : V × V, (e : Sym2 V) = s(p.1, p.2) := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ a b => exact ⟨(a, b), rfl⟩

/-- Canonical ordered endpoint pair `(a, b)` for an undirected edge `e`. -/
noncomputable def dirEdge (e : G.edgeSet) : V × V :=
  Classical.choose (exists_sym2_endpoints G e)

lemma dirEdge_eq (e : G.edgeSet) : (e : Sym2 V) = s((dirEdge G e).1, (dirEdge G e).2) :=
  Classical.choose_spec (exists_sym2_endpoints G e)

lemma dirEdge_adj (e : G.edgeSet) : G.Adj (dirEdge G e).1 (dirEdge G e).2 := by
  rw [← G.mem_edgeSet, ← dirEdge_eq G e]
  exact e.2

lemma dirEdge_ne (e : G.edgeSet) : (dirEdge G e).1 ≠ (dirEdge G e).2 :=
  (dirEdge_adj G e).ne

/-- Finset of edges of `G` incident to vertex `v`. -/
noncomputable def incidentEdgesFinset [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v : V) : Finset G.edgeSet :=
  Finset.univ.filter fun e => v ∈ (e : Sym2 V)

lemma card_incidentEdgesFinset_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v : V) {D : ℕ} (hdeg : G.maxDegree ≤ D) :
    (incidentEdgesFinset G v).card ≤ D := by
  classical
  let other : G.edgeSet → V := fun e =>
    if h : ∃ w : V, G.Adj v w ∧ (e : Sym2 V) = s(v, w) then Classical.choose h else v
  have hmaps : Set.MapsTo other (incidentEdgesFinset G v) (G.neighborFinset v) := by
    intro e he
    rw [Finset.mem_coe, incidentEdgesFinset, Finset.mem_filter] at he
    have hex : ∃ w : V, G.Adj v w ∧ (e : Sym2 V) = s(v, w) := by
      rcases e with ⟨z, hz⟩
      induction z using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at he
        rcases he.2 with rfl | rfl
        · exact ⟨b, G.mem_edgeSet.1 hz, rfl⟩
        · exact ⟨a, (G.mem_edgeSet.1 hz).symm, Sym2.eq_swap⟩
    have hspec := Classical.choose_spec hex
    rw [Finset.mem_coe, G.mem_neighborFinset]
    simpa [other, hex] using hspec.1
  have hinj : Set.InjOn other (incidentEdgesFinset G v) := by
    intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_coe, incidentEdgesFinset, Finset.mem_filter] at he₁ he₂
    have hex₁ : ∃ w : V, G.Adj v w ∧ (e₁ : Sym2 V) = s(v, w) := by
      rcases e₁ with ⟨z, hz⟩
      induction z using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at he₁
        rcases he₁.2 with rfl | rfl
        · exact ⟨b, G.mem_edgeSet.1 hz, rfl⟩
        · exact ⟨a, (G.mem_edgeSet.1 hz).symm, Sym2.eq_swap⟩
    have hex₂ : ∃ w : V, G.Adj v w ∧ (e₂ : Sym2 V) = s(v, w) := by
      rcases e₂ with ⟨z, hz⟩
      induction z using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at he₂
        rcases he₂.2 with rfl | rfl
        · exact ⟨b, G.mem_edgeSet.1 hz, rfl⟩
        · exact ⟨a, (G.mem_edgeSet.1 hz).symm, Sym2.eq_swap⟩
    have h1 := (Classical.choose_spec hex₁).2
    have h2 := (Classical.choose_spec hex₂).2
    have hcho : Classical.choose hex₁ = Classical.choose hex₂ := by
      simpa [other, hex₁, hex₂] using heq
    apply Subtype.ext
    rw [h1, h2, hcho]
  calc
    (incidentEdgesFinset G v).card ≤ (G.neighborFinset v).card :=
      Finset.card_le_card_of_injOn other hmaps hinj
    _ = G.degree v := G.card_neighborFinset_eq_degree (v := v)
    _ ≤ D := le_trans (G.degree_le_maxDegree v) hdeg

/-- All `G.Adj`-chains of length `k` starting from `v` (omitting the leading `v`). -/
noncomputable def adjListsFrom [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (v : V) : ℕ → Finset (List V)
  | 0 => {[]}
  | k + 1 => (G.neighborFinset v).biUnion fun w => (adjListsFrom w k).image (w :: ·)

lemma card_adjListsFrom_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {D : ℕ} (hdeg : G.maxDegree ≤ D) :
    ∀ (k : ℕ) (v : V), (adjListsFrom G v k).card ≤ D ^ k
  | 0, v => by simp [adjListsFrom]
  | k + 1, v => by
    unfold adjListsFrom
    calc
      ((G.neighborFinset v).biUnion fun w => (adjListsFrom G w k).image (w :: ·)).card ≤
          ∑ w ∈ G.neighborFinset v, ((adjListsFrom G w k).image (w :: ·)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ w ∈ G.neighborFinset v, (adjListsFrom G w k).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _w ∈ G.neighborFinset v, D ^ k :=
        Finset.sum_le_sum fun w _ => card_adjListsFrom_le hdeg k w
      _ = (G.neighborFinset v).card * D ^ k := by simp
      _ ≤ D * D ^ k := by
        refine Nat.mul_le_mul_right _ ?_
        rw [G.card_neighborFinset_eq_degree (v := v)]
        exact le_trans (G.degree_le_maxDegree v) hdeg
      _ = D ^ (k + 1) := by ring

lemma mem_adjListsFrom_of_chain [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    ∀ {k : ℕ} {v : V} {l : List V}, (v :: l).IsChain G.Adj → l.length = k → l ∈ adjListsFrom G v k
  | 0, v, l, _, hlen => by
    have hnil : l = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp [adjListsFrom]
  | k + 1, v, l, hch, hlen => by
    rcases l with _ | ⟨w, l'⟩
    · simp at hlen
    · rw [List.isChain_cons_cons] at hch
      unfold adjListsFrom
      refine Finset.mem_biUnion.2 ⟨w, (G.mem_neighborFinset v w).2 hch.1, ?_⟩
      refine Finset.mem_image.2 ⟨l', mem_adjListsFrom_of_chain hch.2 (by simpa using hlen), rfl⟩

lemma isChain_drop_append {xs : List V} {u : V} (hxu : (xs ++ [u]).IsChain G.Adj) :
    xs.IsChain G.Adj := by
  induction xs with
  | nil => exact .nil
  | cons z zs ih =>
    cases zs with
    | nil => exact .singleton z
    | cons w ws =>
      simp only [List.cons_append, List.isChain_cons_cons] at hxu ⊢
      exact ⟨hxu.1, ih hxu.2⟩

lemma isChain_sublist_drop_take :
    ∀ {xs : List V} (i k : ℕ), xs.IsChain G.Adj → ((xs.drop i).take k).IsChain G.Adj := by
  intro xs i k hch
  have hdrop : ∀ (l : List V) (m : ℕ), l.IsChain G.Adj → (l.drop m).IsChain G.Adj := by
    intro l m hm
    induction m generalizing l with
    | zero => simpa using hm
    | succ m ih =>
      cases l with
      | nil => simp
      | cons a t =>
        cases t with
        | nil => simp
        | cons b t' =>
          rw [List.isChain_cons_cons] at hm
          simpa using ih (b :: t') hm.2
  have htake : ∀ (l : List V) (m : ℕ), l.IsChain G.Adj → (l.take m).IsChain G.Adj := by
    intro l m hm
    induction m generalizing l with
    | zero => simp
    | succ m ih =>
      cases l with
      | nil => simp
      | cons a t =>
        cases t with
        | nil => simp
        | cons b t' =>
          cases m with
          | zero => simp
          | succ m' =>
            rw [List.isChain_cons_cons] at hm
            simpa [List.take_succ_cons] using List.isChain_cons_cons.mpr ⟨hm.1, ih (b :: t') hm.2⟩
  exact htake (xs.drop i) k (hdrop xs i hch)

end BasicCounting

section CycleNormalization

variable {V : Type*} (G : SimpleGraph V)

/-- Sym2 edges along a vertex list. -/
def chainSym2 : List V → List (Sym2 V)
  | [] => []
  | [_] => []
  | x :: y :: rest => s(x, y) :: chainSym2 (y :: rest)

lemma length_chainSym2 : ∀ l : List V, (chainSym2 l).length = l.length - 1
  | [] => rfl
  | [_] => rfl
  | _ :: y :: rest => by
    have ih := length_chainSym2 (y :: rest)
    simp only [chainSym2, List.length_cons] at ih ⊢
    omega

lemma chainSym2_support_eq_edges {u w : V} (p : G.Walk u w) :
    chainSym2 p.support = p.edges := by
  induction p with
  | nil => simp [chainSym2]
  | @cons a b c hadj q ih =>
    cases q with
    | nil => simp [chainSym2]
    | cons hadj' q' =>
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, chainSym2] at ih ⊢
      congr 1

lemma isChain_adj_support {u w : V} (p : G.Walk u w) : p.support.IsChain G.Adj := by
  induction p with
  | nil => exact List.isChain_singleton _
  | @cons a b c hadj q ih =>
    cases q with
    | nil => exact List.isChain_pair.mpr hadj
    | cons hadj' q' =>
      simp only [SimpleGraph.Walk.support_cons] at ih ⊢
      exact List.isChain_cons_cons.mpr ⟨hadj, ih⟩

lemma chainSym2_getElem {l : List V} (hl : 2 ≤ l.length) {i : ℕ} (hi : i + 1 < l.length) :
    (chainSym2 l)[i]'(by rw [length_chainSym2]; omega) = s(l[i]'(by omega), l[i + 1]'hi) := by
  induction l generalizing i with
  | nil => simp at hl
  | cons a t ih =>
    cases t with
    | nil => simp at hl
    | cons b t' =>
      cases i with
      | zero => simp [chainSym2]
      | succ i' =>
        have hi' : i' + 1 < (b :: t').length := by simpa using hi
        have hl' : 2 ≤ (b :: t').length := by simp at hi; simp; omega
        simpa [chainSym2] using ih hl' hi'

/-- Alternating assignment finset induced by an arbitrary `List (Sym2 V)` and two colors. -/
noncomputable def sym2AltAssigns [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} (es : List (Sym2 V)) (c₁ c₂ : Fin Q) : Finset (Assign G Q) := by
  classical
  exact (Finset.univ : Finset (Fin es.length)).biUnion fun i =>
    if h : es.get i ∈ G.edgeSet then
      {(⟨es.get i, h⟩, if i.1 % 2 = 0 then c₁ else c₂)}
    else ∅

lemma mem_sym2AltAssigns_iff [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {es : List (Sym2 V)} {c₁ c₂ : Fin Q} {x : Assign G Q} :
    x ∈ sym2AltAssigns G es c₁ c₂ ↔
      ∃ i : Fin es.length, ∃ h : es.get i ∈ G.edgeSet,
        x = (⟨es.get i, h⟩, if i.1 % 2 = 0 then c₁ else c₂) := by
  classical
  simp only [sym2AltAssigns, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    by_cases he : es.get i ∈ G.edgeSet
    · simp only [he, ↓reduceDIte, Finset.mem_singleton] at hi
      exact ⟨i, he, hi⟩
    · simp only [he, ↓reduceDIte] at hi
      simp at hi
  · rintro ⟨i, he, rfl⟩
    refine ⟨i, ?_⟩
    simp only [he, ↓reduceDIte, Finset.mem_singleton]

lemma altCycleAssigns_eq_sym2AltAssigns [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {u : V} (p : G.Walk u u) (c₁ c₂ : Fin Q) :
    altCycleAssigns G p c₁ c₂ = sym2AltAssigns G p.edges c₁ c₂ := by
  classical
  ext x
  rw [mem_sym2AltAssigns_iff]
  simp only [altCycleAssigns, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, p.edges_subset_edgeSet (List.get_mem p.edges i), rfl⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, rfl⟩

private lemma sym2AltAssigns_rotate_one [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} (a : Sym2 V) (es : List (Sym2 V))
    (heven : Even (a :: es).length) (c₁ c₂ : Fin Q) :
    sym2AltAssigns G (es ++ [a]) c₁ c₂ = sym2AltAssigns G (a :: es) c₂ c₁ := by
  have hodd : es.length % 2 = 1 := by
    obtain ⟨k, hk⟩ := heven
    simp only [List.length_cons] at hk
    omega
  ext x
  rw [mem_sym2AltAssigns_iff, mem_sym2AltAssigns_iff]
  constructor
  · rintro ⟨⟨i, hi⟩, he, rfl⟩
    by_cases hilt : i < es.length
    · have hget : (es ++ [a]).get ⟨i, hi⟩ = (a :: es).get ⟨i + 1, by simp; omega⟩ := by
        simp [List.getElem_append_left hilt]
      refine ⟨⟨i + 1, by simp; omega⟩, hget ▸ he, Prod.ext (Subtype.ext hget) ?_⟩
      dsimp only
      split_ifs <;> try rfl
      all_goals omega
    · have hieq : i = es.length := by simp at hi; omega
      subst hieq
      have hget : (es ++ [a]).get ⟨es.length, hi⟩ = (a :: es).get ⟨0, by simp⟩ := by simp
      refine ⟨⟨0, by simp⟩, hget ▸ he, Prod.ext (Subtype.ext hget) ?_⟩
      simp [hodd]
  · rintro ⟨⟨i, hi⟩, he, rfl⟩
    cases i with
    | zero =>
      have hget : (a :: es).get ⟨0, hi⟩ = (es ++ [a]).get ⟨es.length, by simp⟩ := by simp
      refine ⟨⟨es.length, by simp⟩, hget ▸ he, Prod.ext (Subtype.ext hget) ?_⟩
      simp [hodd]
    | succ i' =>
      have hilt : i' < es.length := by simpa using hi
      have hget : (a :: es).get ⟨i' + 1, hi⟩ = (es ++ [a]).get ⟨i', by simp; omega⟩ := by
        simp [List.getElem_append_left hilt]
      refine ⟨⟨i', by simp; omega⟩, hget ▸ he, Prod.ext (Subtype.ext hget) ?_⟩
      dsimp only
      split_ifs <;> try rfl
      all_goals omega

private lemma sym2AltAssigns_rotate [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {Q : ℕ} :
    ∀ (n : ℕ) (es : List (Sym2 V)), Even es.length → ∀ (c₁ c₂ : Fin Q),
      sym2AltAssigns G (es.rotate n) c₁ c₂ = sym2AltAssigns G es c₁ c₂ ∨
      sym2AltAssigns G (es.rotate n) c₁ c₂ = sym2AltAssigns G es c₂ c₁
  | 0, es, _, c₁, c₂ => Or.inl (by simp)
  | n + 1, [], _, c₁, c₂ => Or.inl (by simp)
  | n + 1, a :: es, heven, c₁, c₂ => by
    rw [List.rotate_cons_succ]
    have heven' : Even (es ++ [a]).length := by simpa using heven
    rcases sym2AltAssigns_rotate n (es ++ [a]) heven' c₁ c₂ with h | h
    · rw [h, sym2AltAssigns_rotate_one G a es heven c₁ c₂]
      exact Or.inr rfl
    · rw [h, sym2AltAssigns_rotate_one G a es heven c₂ c₁]
      exact Or.inl rfl

private lemma sym2AltAssigns_reverse [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} (es : List (Sym2 V)) (heven : Even es.length) (c₁ c₂ : Fin Q) :
    sym2AltAssigns G es.reverse c₁ c₂ = sym2AltAssigns G es c₂ c₁ := by
  obtain ⟨h, hlen⟩ := heven
  ext x
  rw [mem_sym2AltAssigns_iff, mem_sym2AltAssigns_iff]
  constructor
  · rintro ⟨⟨i, hi⟩, he, rfl⟩
    have hilt : i < es.length := by simpa using hi
    have hjlt : es.length - 1 - i < es.length := by omega
    have hget : es.reverse.get ⟨i, hi⟩ = es.get ⟨es.length - 1 - i, hjlt⟩ := by
      simp [List.getElem_reverse]
    refine ⟨⟨es.length - 1 - i, hjlt⟩, hget ▸ he, Prod.ext (Subtype.ext hget) ?_⟩
    dsimp only
    split_ifs <;> try rfl
    all_goals omega
  · rintro ⟨⟨i, hi⟩, he, rfl⟩
    have hjlt : es.length - 1 - i < es.reverse.length := by simp; omega
    have hget : es.get ⟨i, hi⟩ = es.reverse.get ⟨es.length - 1 - i, hjlt⟩ := by
      simp [List.getElem_reverse]
      congr 1
      omega
    refine ⟨⟨es.length - 1 - i, hjlt⟩, hget ▸ he, Prod.ext (Subtype.ext hget) ?_⟩
    dsimp only
    split_ifs <;> try rfl
    all_goals omega

private lemma sym2AltAssigns_isRotated [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {es₁ es₂ : List (Sym2 V)}
    (hrot : es₁ ~r es₂) (heven : Even es₁.length) (c₁ c₂ : Fin Q) :
    sym2AltAssigns G es₁ c₁ c₂ = sym2AltAssigns G es₂ c₁ c₂ ∨
    sym2AltAssigns G es₁ c₁ c₂ = sym2AltAssigns G es₂ c₂ c₁ := by
  obtain ⟨n, rfl⟩ := hrot.symm
  have heven₂ : Even es₂.length := by simpa [List.length_rotate] using heven
  exact sym2AltAssigns_rotate G n es₂ heven₂ c₁ c₂

lemma card_altCycleAssigns_of_isCycle [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {u : V} {p : G.Walk u u} (hp : p.IsCycle) (c₁ c₂ : Fin Q) :
    (altCycleAssigns G p c₁ c₂).card = p.length := by
  classical
  unfold altCycleAssigns
  rw [Finset.card_image_of_injective]
  · simp [SimpleGraph.Walk.length_edges]
  · intro i j hij
    have hfst := congrArg (fun x : Assign G Q => (x.1 : Sym2 V)) hij
    dsimp only at hfst
    exact (List.nodup_iff_injective_get.1 hp.edges_nodup) hfst

private lemma mem_support_of_mem_edges_cc {u w : V} (q : G.Walk u w) {e₀ : Sym2 V}
    (he₀ : e₀ ∈ q.edges) {v : V} (hv : v ∈ e₀) : v ∈ q.support := by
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

private lemma isCycle_mem_edges_head_eq {a b : V} {q : G.Walk a a}
    (hq : q.IsCycle) (he : s(a, b) ∈ q.edges) :
    b = q.snd ∨ b = q.penultimate := by
  have hadj_ab : G.Adj a b := G.mem_edgeSet.1 (q.edges_subset_edgeSet he)
  have hb_ne : b ≠ a := hadj_ab.ne.symm
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.1 he
  have hklen : k < q.length := by simpa [SimpleGraph.Walk.length_edges] using hk
  have hed : q.edges[k] = s(q.getVert k, q.getVert (k + 1)) := q.getElem_edges hk
  rw [hed, Sym2.eq_iff] at hget
  rcases hget with ⟨hka, hkb⟩ | ⟨hkb, hka⟩
  · have hk0 : k = 0 ∨ k = q.length := (hq.getVert_endpoint_iff hklen.le).1 hka
    rcases hk0 with rfl | hk_len
    · left
      have h1 : q.getVert 1 = q.snd := by cases q with | nil => simp at hq | cons _ _ => rfl
      rw [← h1]
      exact hkb.symm
    · omega
  · have hk1 : k + 1 = 0 ∨ k + 1 = q.length := (hq.getVert_endpoint_iff (by omega)).1 hka
    rcases hk1 with hk0 | hk_len
    · omega
    · right
      have hk_eq : k = q.length - 1 := by omega
      subst hk_eq
      simpa [SimpleGraph.Walk.penultimate] using hkb.symm

private lemma walk_dropLast_cons_prefix {a₀ b₀ : V} :
    ∀ {u w : V} (q : G.Walk u w), u = a₀ → w = a₀ → q.length ≥ 3 → q.snd = b₀ →
      ∃ rest : List V, q.support.dropLast = a₀ :: b₀ :: rest
  | _, _, .nil, _, _, hlen, _ => by simp at hlen
  | _, _, .cons _ (.nil), _, _, hlen, _ => by simp at hlen
  | _, _, .cons (v := b₁) hadj (.cons hadj' q2), hu, _, _, hsnd => by
    subst hu
    have hb : b₁ = b₀ := by simpa [SimpleGraph.Walk.snd] using hsnd
    subst hb
    refine ⟨q2.support.dropLast, ?_⟩
    simp [List.dropLast_cons_of_ne_nil, q2.support_ne_nil]

lemma exists_oriented_cycle_of_mem_altCycleFactor [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q : ℕ} {J : Finset ℕ} (hJ_even : ∀ j ∈ J, Even j)
    (cyc : AltCycleFactor G Q J) {x₀ : Assign G Q} (hx₀ : x₀ ∈ cyc.1) :
    ∃ (c' : Fin Q) (vs : List V),
      c' ≠ x₀.2 ∧
      vs.length = cyc.1.card ∧
      vs.Nodup ∧
      (vs ++ [(dirEdge G x₀.1).1]).IsChain G.Adj ∧
      (chainSym2 (vs ++ [(dirEdge G x₀.1).1])).Nodup ∧
      (∃ rest : List V, vs = (dirEdge G x₀.1).1 :: (dirEdge G x₀.1).2 :: rest) ∧
      cyc.1 = sym2AltAssigns G (chainSym2 (vs ++ [(dirEdge G x₀.1).1])) x₀.2 c' := by
  rcases cyc.2 with ⟨u, q, c₁, c₂, hq_cyc, hq_lenJ, hc₁₂, hEq⟩
  have heven : Even q.length := hJ_even q.length hq_lenJ
  have hcard : cyc.1.card = q.length := by
    rw [hEq]
    exact card_altCycleAssigns_of_isCycle G hq_cyc c₁ c₂
  let a₀ := (dirEdge G x₀.1).1
  let b₀ := (dirEdge G x₀.1).2
  have hx₀_edge : (x₀.1 : Sym2 V) ∈ q.edges := by
    rw [hEq] at hx₀
    simp only [altCycleAssigns, Finset.mem_image, Finset.mem_univ, true_and] at hx₀
    rcases hx₀ with ⟨i, hi⟩
    have hfst := congrArg (fun z : Assign G Q => (z.1 : Sym2 V)) hi
    dsimp only at hfst
    rw [← hfst]
    exact List.get_mem q.edges i
  have ha₀_sup : a₀ ∈ q.support :=
    mem_support_of_mem_edges_cc G q hx₀_edge (by simp [a₀, dirEdge_eq G x₀.1])
  let q₁ := q.rotate a₀ ha₀_sup
  have hq₁_cyc : q₁.IsCycle := hq_cyc.rotate ha₀_sup
  have hq₁_len : q₁.length = q.length := q.length_rotate a₀ ha₀_sup
  have hq₁_edge : s(a₀, b₀) ∈ q₁.edges := by
    have : s(a₀, b₀) = (x₀.1 : Sym2 V) := (dirEdge_eq G x₀.1).symm
    rw [this]
    exact (q.rotate_edges a₀ ha₀_sup).mem_iff.2 hx₀_edge
  have hq₁_rot := sym2AltAssigns_isRotated G (q.rotate_edges a₀ ha₀_sup).symm
    (by simpa using heven) c₁ c₂
  have hb₀_pos : b₀ = q₁.snd ∨ b₀ = q₁.penultimate :=
    isCycle_mem_edges_head_eq G hq₁_cyc hq₁_edge
  have hq₂ : ∃ (q₂ : G.Walk a₀ a₀),
      q₂.IsCycle ∧ q₂.length = q.length ∧ q₂.snd = b₀ ∧
      (cyc.1 = sym2AltAssigns G q₂.edges c₁ c₂ ∨ cyc.1 = sym2AltAssigns G q₂.edges c₂ c₁) := by
    rcases hb₀_pos with hb | hb
    · refine ⟨q₁, hq₁_cyc, hq₁_len, hb.symm, ?_⟩
      rw [hEq, altCycleAssigns_eq_sym2AltAssigns]
      exact hq₁_rot
    · refine ⟨q₁.reverse, hq₁_cyc.reverse, by simpa using hq₁_len, ?_, ?_⟩
      · simpa [SimpleGraph.Walk.snd_reverse] using hb.symm
      · rw [hEq, altCycleAssigns_eq_sym2AltAssigns, SimpleGraph.Walk.edges_reverse]
        rw [sym2AltAssigns_reverse G q₁.edges (by simpa [hq₁_len] using heven) c₁ c₂]
        rw [sym2AltAssigns_reverse G q₁.edges (by simpa [hq₁_len] using heven) c₂ c₁]
        rcases hq₁_rot with h | h
        · exact Or.inr h
        · exact Or.inl h
  rcases hq₂ with ⟨q₂, hq₂_cyc, hq₂_len, hq₂_snd, hcyc_eq⟩
  have hq₂_len3 : 3 ≤ q₂.length := hq₂_cyc.three_le_length
  have hq₂_pos : 0 < q₂.edges.length := by rw [SimpleGraph.Walk.length_edges]; omega
  have hq₂_edge0 : q₂.edges.get ⟨0, hq₂_pos⟩ = (x₀.1 : Sym2 V) := by
    have h0 : q₂.edges[0]'hq₂_pos = s(q₂.getVert 0, q₂.getVert 1) := q₂.getElem_edges hq₂_pos
    have hv1 : q₂.getVert 1 = q₂.snd := by cases q₂ with | nil => simp at hq₂_cyc | cons _ _ => rfl
    simp only [List.get_eq_getElem]
    rw [h0, SimpleGraph.Walk.getVert_zero, hv1, hq₂_snd, dirEdge_eq G x₀.1]
  have hx₀_col :
      (cyc.1 = sym2AltAssigns G q₂.edges x₀.2 c₂ ∧ x₀.2 = c₁ ∧ c₂ ≠ x₀.2) ∨
      (cyc.1 = sym2AltAssigns G q₂.edges x₀.2 c₁ ∧ x₀.2 = c₂ ∧ c₁ ≠ x₀.2) := by
    rcases hcyc_eq with h1 | h2
    · have hx0' : x₀ ∈ sym2AltAssigns G q₂.edges c₁ c₂ := h1 ▸ hx₀
      rw [mem_sym2AltAssigns_iff] at hx0'
      rcases hx0' with ⟨i, _, hi⟩
      have hfst : q₂.edges.get i = (x₀.1 : Sym2 V) := by
        have := congrArg (fun z : Assign G Q => (z.1 : Sym2 V)) hi
        exact Eq.symm (by simpa using this)
      have hi0 : i = ⟨0, hq₂_pos⟩ :=
        (List.nodup_iff_injective_get.1 hq₂_cyc.edges_nodup) (hfst.trans hq₂_edge0.symm)
      subst hi0
      have hsnd := congrArg Prod.snd hi
      simp only [Nat.zero_mod, ↓reduceIte] at hsnd
      left
      refine ⟨?_, hsnd, ?_⟩
      · simpa [hsnd] using h1
      · exact hsnd ▸ hc₁₂.symm
    · have hx0' : x₀ ∈ sym2AltAssigns G q₂.edges c₂ c₁ := h2 ▸ hx₀
      rw [mem_sym2AltAssigns_iff] at hx0'
      rcases hx0' with ⟨i, _, hi⟩
      have hfst : q₂.edges.get i = (x₀.1 : Sym2 V) := by
        have := congrArg (fun z : Assign G Q => (z.1 : Sym2 V)) hi
        exact Eq.symm (by simpa using this)
      have hi0 : i = ⟨0, hq₂_pos⟩ :=
        (List.nodup_iff_injective_get.1 hq₂_cyc.edges_nodup) (hfst.trans hq₂_edge0.symm)
      subst hi0
      have hsnd := congrArg Prod.snd hi
      simp only [Nat.zero_mod, ↓reduceIte] at hsnd
      right
      refine ⟨?_, hsnd, ?_⟩
      · simpa [hsnd] using h2
      · exact hsnd ▸ hc₁₂
  let vs := q₂.support.dropLast
  have hvs_len : vs.length = cyc.1.card := by
    have hsup : q₂.support.length = q₂.length + 1 := SimpleGraph.Walk.length_support q₂
    simp only [vs, List.length_dropLast, hsup, hcard, hq₂_len]
    omega
  have hvs_nodup : vs.Nodup := hq₂_cyc.nodup_dropLast_support
  have hvs_append : vs ++ [a₀] = q₂.support := by
    have hne : q₂.support ≠ [] := q₂.support_ne_nil
    have hlast : q₂.support.getLast hne = a₀ := q₂.getLast_support
    have hdl := List.dropLast_append_getLast hne
    change q₂.support.dropLast ++ [a₀] = q₂.support
    convert hdl
    exact hlast.symm
  have hvs_chain : (vs ++ [a₀]).IsChain G.Adj := by
    rw [hvs_append]
    exact isChain_adj_support G q₂
  have hvs_prefix : ∃ rest : List V, vs = a₀ :: b₀ :: rest :=
    walk_dropLast_cons_prefix G q₂ rfl rfl hq₂_len3 hq₂_snd
  have hedges_eq : chainSym2 (vs ++ [a₀]) = q₂.edges := by
    rw [hvs_append]
    exact chainSym2_support_eq_edges G q₂
  have hedges_nodup : (chainSym2 (vs ++ [a₀])).Nodup := by
    rw [hedges_eq]
    exact hq₂_cyc.edges_nodup
  rcases hx₀_col with ⟨hcyc, _, hc'⟩ | ⟨hcyc, _, hc'⟩
  · exact ⟨c₂, vs, hc', hvs_len, hvs_nodup, hvs_chain, hedges_nodup, hvs_prefix,
      by rw [hedges_eq]; exact hcyc⟩
  · exact ⟨c₁, vs, hc', hvs_len, hvs_nodup, hvs_chain, hedges_nodup, hvs_prefix,
      by rw [hedges_eq]; exact hcyc⟩

end CycleNormalization

section OnePinBounds

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Reconstructs a size-`j` alternating cycle assignment set from root `(e₀, c₀)`,
second color `c'`, and internal vertex list `rest`. -/
noncomputable def decodeOnePin {Q : ℕ} (e₀ : G.edgeSet) (c₀ : Fin Q) (c' : Fin Q)
    (rest : List V) : Finset (Assign G Q) :=
  let a₀ := (dirEdge G e₀).1
  let b₀ := (dirEdge G e₀).2
  sym2AltAssigns G (chainSym2 (a₀ :: b₀ :: rest ++ [a₀])) c₀ c'

/-- Fresh 1-pin completion predicate relative to used colors `C_used` and used vertices `V_used`. -/
def IsFreshOnePin {Q : ℕ} {J : Finset ℕ} (x : Assign G Q)
    (C_used : Finset (Fin Q)) (V_used : Finset V) (cyc : AltCycleFactor G Q J) : Prop :=
  let a₀ := (dirEdge G x.1).1
  let b₀ := (dirEdge G x.1).2
  ∃ (c' : Fin Q) (rest : List V),
    c' ≠ x.2 ∧
    rest.length = cyc.1.card - 2 ∧
    (a₀ :: b₀ :: rest).Nodup ∧
    (a₀ :: b₀ :: rest ++ [a₀]).IsChain G.Adj ∧
    cyc.1 = decodeOnePin G x.1 x.2 c' rest ∧
    c' ∉ C_used ∧
    ∀ v ∈ rest, v ∉ V_used

/-- **1-pin bound**: at most `(Q - 1) * D ^ (j - 2)` size-`j` alternating cycle factors
contain a fixed assignment `x`. -/
theorem card_altCycleFactors_one_pin_le (p : Params) {Q D j : ℕ}
    (hdeg : G.maxDegree ≤ D) (_hj : j ∈ p.J) (x : Assign G Q) :
    (Finset.univ.filter (fun cyc : AltCycleFactor G Q p.J =>
      cyc.1.card = j ∧ x ∈ cyc.1)).card ≤ (Q - 1) * D ^ (j - 2) := by
  have hJ_even : ∀ k ∈ p.J, Even k := by
    intro k hk; simp only [Params.J, Finset.mem_filter] at hk; exact hk.2
  let a₀ := (dirEdge G x.1).1
  let b₀ := (dirEdge G x.1).2
  let target : Finset (Fin Q × List V) :=
    (Finset.univ.erase x.2) ×ˢ adjListsFrom G b₀ (j - 2)
  let Fset := Finset.univ.filter (fun cyc : AltCycleFactor G Q p.J =>
    cyc.1.card = j ∧ x ∈ cyc.1)
  have hsub :
      Fset.image Subtype.val ⊆ target.image (fun pr => decodeOnePin G x.1 x.2 pr.1 pr.2) := by
    intro F hF
    rw [Finset.mem_image] at hF
    rcases hF with ⟨cyc, hcyc, rfl⟩
    rw [Finset.mem_filter] at hcyc
    rcases hcyc.2 with ⟨hcard, hxmem⟩
    obtain ⟨c', vs, hc', hvs_len, _, hvs_chain, _, ⟨rest, hvs_eq⟩, hcyc_eq⟩ :=
      exists_oriented_cycle_of_mem_altCycleFactor G hJ_even cyc hxmem
    have hrest_len : rest.length = j - 2 := by
      rw [hvs_eq] at hvs_len
      simp only [List.length_cons] at hvs_len
      omega
    have hch_b0 : (b₀ :: rest).IsChain G.Adj := by
      rw [hvs_eq] at hvs_chain
      have hch1 := (List.isChain_cons_cons.mp (by simpa using hvs_chain)).2
      exact isChain_drop_append G hch1
    have hrest_mem : rest ∈ adjListsFrom G b₀ (j - 2) :=
      mem_adjListsFrom_of_chain G hch_b0 hrest_len
    refine Finset.mem_image.2 ⟨(c', rest),
      Finset.mem_product.2 ⟨Finset.mem_erase.2 ⟨hc', Finset.mem_univ _⟩, hrest_mem⟩, ?_⟩
    dsimp only [decodeOnePin]
    rw [← hvs_eq]
    exact hcyc_eq.symm
  calc
    Fset.card = (Fset.image (Subtype.val : AltCycleFactor G Q p.J → Finset (Assign G Q))).card :=
      (Finset.card_image_of_injective Fset Subtype.val_injective).symm
    _ ≤ (target.image (fun pr => decodeOnePin G x.1 x.2 pr.1 pr.2)).card := Finset.card_le_card hsub
    _ ≤ target.card := Finset.card_image_le
    _ = (Finset.univ.erase x.2).card * (adjListsFrom G b₀ (j - 2)).card := Finset.card_product _ _
    _ ≤ (Q - 1) * D ^ (j - 2) := by
      refine Nat.mul_le_mul ?_ (card_adjListsFrom_le G hdeg (j - 2) b₀)
      simp [Finset.card_erase_of_mem (Finset.mem_univ x.2)]

/-- **1-pin non-fresh bound**: size-`j` cycle factors containing `x` that fail `IsFreshOnePin`. -/
theorem card_altCycleFactors_one_pin_nonfresh_le (p : Params) {Q D j : ℕ}
    (hdeg : G.maxDegree ≤ D) (_hj : j ∈ p.J) (x : Assign G Q)
    (C_used : Finset (Fin Q)) (V_used : Finset V) :
    (Finset.univ.filter (fun cyc : AltCycleFactor G Q p.J =>
      cyc.1.card = j ∧ x ∈ cyc.1 ∧ ¬ IsFreshOnePin G x C_used V_used cyc)).card ≤
      C_used.card * D ^ (j - 2) + (j - 2) * V_used.card * (Q - 1) * D ^ (j - 3) := by
  have hJ_even : ∀ k ∈ p.J, Even k := by
    intro k hk; simp only [Params.J, Finset.mem_filter] at hk; exact hk.2
  let a₀ := (dirEdge G x.1).1
  let b₀ := (dirEdge G x.1).2
  let Fset := Finset.univ.filter (fun cyc : AltCycleFactor G Q p.J =>
    cyc.1.card = j ∧ x ∈ cyc.1 ∧ ¬ IsFreshOnePin G x C_used V_used cyc)
  let Tcol : Finset (Finset (Assign G Q)) :=
    (C_used ×ˢ adjListsFrom G b₀ (j - 2)).image (fun pr => decodeOnePin G x.1 x.2 pr.1 pr.2)
  let Tvert : Finset (Finset (Assign G Q)) :=
    ((Finset.univ : Finset (Fin (j - 2))).biUnion fun r =>
      ((Finset.univ.erase x.2) ×ˢ V_used).biUnion fun cv =>
        (adjListsFrom G b₀ r.1 ×ˢ adjListsFrom G cv.2 (j - 3 - r.1)).image
          fun ls => decodeOnePin G x.1 x.2 cv.1 (ls.1 ++ cv.2 :: ls.2))
  have hsub : Fset.image Subtype.val ⊆ Tcol ∪ Tvert := by
    intro F hF
    rw [Finset.mem_image] at hF
    rcases hF with ⟨cyc, hcyc, rfl⟩
    rw [Finset.mem_filter] at hcyc
    rcases hcyc.2 with ⟨hcard, hxmem, hnotfresh⟩
    obtain ⟨c', vs, hc', hvs_len, hvs_nodup, hvs_chain, _, ⟨rest, hvs_eq⟩, hcyc_eq⟩ :=
      exists_oriented_cycle_of_mem_altCycleFactor G hJ_even cyc hxmem
    have hrest_len : rest.length = j - 2 := by
      rw [hvs_eq] at hvs_len
      simp only [List.length_cons] at hvs_len
      omega
    have hch_b0 : (b₀ :: rest).IsChain G.Adj := by
      rw [hvs_eq] at hvs_chain
      exact isChain_drop_append G (List.isChain_cons_cons.mp (by simpa using hvs_chain)).2
    have hfail : c' ∈ C_used ∨ ∃ v ∈ rest, v ∈ V_used := by
      by_contra hok
      push Not at hok
      apply hnotfresh
      refine ⟨c', rest, hc', by simpa [hcard] using hrest_len, ?_, ?_, ?_, hok.1, hok.2⟩
      · simpa [a₀, b₀, ← hvs_eq] using hvs_nodup
      · simpa [a₀, b₀, ← hvs_eq] using hvs_chain
      · dsimp only [decodeOnePin]
        rw [← hvs_eq]
        exact hcyc_eq
    rcases hfail with hc_used | ⟨v, hv_rest, hv_used⟩
    · refine Finset.mem_union_left _ (Finset.mem_image.2 ⟨(c', rest), ?_, ?_⟩)
      · exact Finset.mem_product.2 ⟨hc_used, mem_adjListsFrom_of_chain G hch_b0 hrest_len⟩
      · dsimp only [decodeOnePin]
        rw [← hvs_eq]
        exact hcyc_eq.symm
    · refine Finset.mem_union_right _ ?_
      obtain ⟨r, hr_lt, hget⟩ := List.mem_iff_getElem.1 hv_rest
      have hr_j2 : r < j - 2 := by omega
      let l₁ := rest.take r
      let l₂ := rest.drop (r + 1)
      have hsplit : rest = l₁ ++ v :: l₂ := by
        have h1 : l₁ ++ rest.drop r = rest := List.take_append_drop r rest
        have h2 : rest.drop r = rest[r]'hr_lt :: l₂ := List.drop_eq_getElem_cons hr_lt
        rw [h2, hget] at h1
        exact h1.symm
      have hl₁_len : l₁.length = r := by
        simp [l₁, List.length_take, Nat.min_eq_left hr_lt.le]
      have hl₂_len : l₂.length = j - 3 - r := by
        simp [l₂, List.length_drop]
        omega
      have hl₁_mem : l₁ ∈ adjListsFrom G b₀ r := by
        have hsub1 : (b₀ :: l₁).IsChain G.Adj := by
          have : b₀ :: l₁ = (b₀ :: rest).take (r + 1) := by simp [l₁]
          rw [this]
          exact isChain_sublist_drop_take G 0 (r + 1) hch_b0
        exact mem_adjListsFrom_of_chain G hsub1 hl₁_len
      have hl₂_mem : l₂ ∈ adjListsFrom G v (j - 3 - r) := by
        have hdrop : ((b₀ :: rest).drop (r + 1)).IsChain G.Adj := by
          have h1 := isChain_sublist_drop_take G (r + 1) (rest.length + 1) hch_b0
          rwa [List.take_of_length_le (by simp [List.length_drop]; omega)] at h1
        have hsub2 : ((b₀ :: rest).drop (r + 1)) = v :: l₂ := by
          rw [List.drop_succ_cons]
          have hcons : rest.drop r = rest[r]'hr_lt :: rest.drop (r + 1) :=
            List.drop_eq_getElem_cons hr_lt
          simpa [hget, l₂] using hcons
        rw [hsub2] at hdrop
        exact mem_adjListsFrom_of_chain G hdrop hl₂_len
      rw [Finset.mem_biUnion]
      refine ⟨⟨r, hr_j2⟩, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨(c', v), ?_, ?_⟩⟩
      · exact Finset.mem_product.2 ⟨Finset.mem_erase.2 ⟨hc', Finset.mem_univ _⟩, hv_used⟩
      · refine Finset.mem_image.2 ⟨(l₁, l₂), Finset.mem_product.2 ⟨hl₁_mem, hl₂_mem⟩, ?_⟩
        dsimp only [decodeOnePin]
        rw [← hsplit, ← hvs_eq]
        exact hcyc_eq.symm
  have hTcol : Tcol.card ≤ C_used.card * D ^ (j - 2) := by
    calc
      Tcol.card ≤ (C_used ×ˢ adjListsFrom G b₀ (j - 2)).card := Finset.card_image_le
      _ = C_used.card * (adjListsFrom G b₀ (j - 2)).card := Finset.card_product _ _
      _ ≤ C_used.card * D ^ (j - 2) := Nat.mul_le_mul_left _ (card_adjListsFrom_le G hdeg _ _)
  have hTvert : Tvert.card ≤ (j - 2) * V_used.card * (Q - 1) * D ^ (j - 3) := by
    calc
      Tvert.card ≤
          ∑ r : Fin (j - 2),
            (((Finset.univ.erase x.2) ×ˢ V_used).biUnion fun cv =>
              (adjListsFrom G b₀ r.1 ×ˢ adjListsFrom G cv.2 (j - 3 - r.1)).image
                fun ls => decodeOnePin G x.1 x.2 cv.1 (ls.1 ++ cv.2 :: ls.2)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ r : Fin (j - 2),
            ∑ cv ∈ (Finset.univ.erase x.2) ×ˢ V_used,
              ((adjListsFrom G b₀ r.1 ×ˢ adjListsFrom G cv.2 (j - 3 - r.1)).image
                fun ls => decodeOnePin G x.1 x.2 cv.1 (ls.1 ++ cv.2 :: ls.2)).card := by
        refine Finset.sum_le_sum fun r _ => Finset.card_biUnion_le
      _ ≤ ∑ r : Fin (j - 2),
            ∑ cv ∈ (Finset.univ.erase x.2) ×ˢ V_used,
              (adjListsFrom G b₀ r.1).card * (adjListsFrom G cv.2 (j - 3 - r.1)).card := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun cv _ => ?_
        exact Finset.card_image_le.trans (Finset.card_product _ _).le
      _ ≤ ∑ r : Fin (j - 2),
            ∑ _cv ∈ (Finset.univ.erase x.2) ×ˢ V_used, D ^ r.1 * D ^ (j - 3 - r.1) := by
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun cv _ => ?_
        exact Nat.mul_le_mul (card_adjListsFrom_le G hdeg _ _) (card_adjListsFrom_le G hdeg _ _)
      _ = ∑ r : Fin (j - 2),
            ((Finset.univ.erase x.2) ×ˢ V_used).card * D ^ (j - 3) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        have hexp : r.1 + (j - 3 - r.1) = j - 3 := by
          have := r.2
          omega
        rw [← pow_add, hexp, Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ _r : Fin (j - 2), ((Q - 1) * V_used.card) * D ^ (j - 3) := by
        refine Finset.sum_le_sum fun r _ => Nat.mul_le_mul_right _ ?_
        rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ x.2), Finset.card_univ,
          Fintype.card_fin]
      _ = (j - 2) * ((Q - 1) * V_used.card * D ^ (j - 3)) := by
        simp [Finset.sum_const, mul_assoc]
      _ = (j - 2) * V_used.card * (Q - 1) * D ^ (j - 3) := by ring
  calc
    Fset.card = (Fset.image (Subtype.val : AltCycleFactor G Q p.J → Finset (Assign G Q))).card :=
      (Finset.card_image_of_injective Fset Subtype.val_injective).symm
    _ ≤ (Tcol ∪ Tvert).card := Finset.card_le_card hsub
    _ ≤ Tcol.card + Tvert.card := Finset.card_union_le _ _
    _ ≤ C_used.card * D ^ (j - 2) + (j - 2) * V_used.card * (Q - 1) * D ^ (j - 3) :=
      Nat.add_le_add hTcol hTvert

end OnePinBounds

section MultiPinBounds

open Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Previous pinned index `≤ t` in `I_pin` (default `⟨0, hj0⟩`). -/
private def prevPin {j : ℕ} (hj0 : 0 < j) (I_pin : Finset (Fin j)) (t : Fin j) : Fin j :=
  if h : (I_pin.filter (fun i => i ≤ t)).Nonempty then
    (I_pin.filter (fun i => i ≤ t)).max' h
  else ⟨0, hj0⟩

/-- Next pinned index `> i.1` in `I_pin`, or `j` if `i` is the last pin. -/
private def nextPin {j : ℕ} (I_pin : Finset (Fin j)) (i : Fin j) : ℕ :=
  let above := (I_pin.image Fin.val).filter (fun k => i.1 < k)
  if h : above.Nonempty then above.min' h else j

private def gapLen {j : ℕ} (I_pin : Finset (Fin j)) (i : Fin j) : ℕ :=
  nextPin I_pin i - i.1 - 1

private lemma prevPin_mem {j : ℕ} (hj0 : 0 < j) {I_pin : Finset (Fin j)}
    (h0 : (⟨0, hj0⟩ : Fin j) ∈ I_pin) (t : Fin j) : prevPin hj0 I_pin t ∈ I_pin := by
  have hne : (I_pin.filter (fun i => i ≤ t)).Nonempty :=
    ⟨⟨0, hj0⟩, Finset.mem_filter.2 ⟨h0, Fin.le_def.2 (Nat.zero_le _)⟩⟩
  simp only [prevPin, hne, ↓reduceDIte]
  exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).1

private lemma prevPin_le {j : ℕ} (hj0 : 0 < j) {I_pin : Finset (Fin j)}
    (h0 : (⟨0, hj0⟩ : Fin j) ∈ I_pin) (t : Fin j) : prevPin hj0 I_pin t ≤ t := by
  have hne : (I_pin.filter (fun i => i ≤ t)).Nonempty :=
    ⟨⟨0, hj0⟩, Finset.mem_filter.2 ⟨h0, Fin.le_def.2 (Nat.zero_le _)⟩⟩
  simp only [prevPin, hne, ↓reduceDIte]
  exact (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2

private lemma prevPin_eq_of_mem {j : ℕ} (hj0 : 0 < j) {I_pin : Finset (Fin j)} {t : Fin j}
    (ht : t ∈ I_pin) : prevPin hj0 I_pin t = t := by
  have hne : (I_pin.filter (fun i => i ≤ t)).Nonempty :=
    ⟨t, Finset.mem_filter.2 ⟨ht, le_rfl⟩⟩
  unfold prevPin
  simp only [hne, ↓reduceDIte]
  refine le_antisymm (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2 ?_
  exact Finset.le_max' (I_pin.filter fun i => i ≤ t) t (Finset.mem_filter.2 ⟨ht, le_rfl⟩)

private lemma lt_nextPin {j : ℕ} (I_pin : Finset (Fin j)) (i : Fin j) :
    i.1 < nextPin I_pin i := by
  unfold nextPin
  dsimp only
  split_ifs with h
  · exact (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
  · exact i.2

private lemma nextPin_le {j : ℕ} (I_pin : Finset (Fin j)) (i : Fin j) :
    nextPin I_pin i ≤ j := by
  unfold nextPin
  dsimp only
  split_ifs with h
  · have hm := (Finset.mem_filter.1 (Finset.min'_mem _ h)).1
    rcases Finset.mem_image.1 hm with ⟨i', _, hi'_eq⟩
    rw [← hi'_eq]
    exact i'.2.le
  · exact le_rfl

private lemma prevPin_lt_nextPin_iff {j : ℕ} (hj0 : 0 < j) {I_pin : Finset (Fin j)}
    (h0 : (⟨0, hj0⟩ : Fin j) ∈ I_pin) {i : Fin j} (hi : i ∈ I_pin) {t : Fin j} :
    prevPin hj0 I_pin t = i ↔ i.1 ≤ t.1 ∧ t.1 < nextPin I_pin i := by
  constructor
  · intro hprev
    refine ⟨by rw [← hprev]; exact prevPin_le hj0 h0 t, ?_⟩
    by_contra hge
    push Not at hge
    unfold nextPin at hge
    dsimp only at hge
    split_ifs at hge with hne
    · have hm_mem := Finset.min'_mem _ hne
      rw [Finset.mem_filter] at hm_mem
      rcases Finset.mem_image.1 hm_mem.1 with ⟨i', hi', hval⟩
      have hi'_le : i' ≤ t := by
        change i'.1 ≤ t.1
        rw [hval]
        exact hge
      have hne_prev : (I_pin.filter (fun s => s ≤ t)).Nonempty :=
        ⟨⟨0, hj0⟩, Finset.mem_filter.2 ⟨h0, Fin.le_def.2 (Nat.zero_le _)⟩⟩
      have hle_max : i' ≤ prevPin hj0 I_pin t := by
        unfold prevPin
        simp only [hne_prev, ↓reduceDIte]
        exact Finset.le_max' _ i' (Finset.mem_filter.2 ⟨hi', hi'_le⟩)
      rw [hprev] at hle_max
      have : i'.1 ≤ i.1 := hle_max
      omega
    · have : t.1 < j := t.2
      omega
  · rintro ⟨hit, htnext⟩
    have hne_prev : (I_pin.filter (fun s => s ≤ t)).Nonempty :=
      ⟨i, Finset.mem_filter.2 ⟨hi, hit⟩⟩
    unfold prevPin
    simp only [hne_prev, ↓reduceDIte]
    refine le_antisymm ?_ (Finset.le_max' _ i (Finset.mem_filter.2 ⟨hi, hit⟩))
    have hmem := Finset.mem_filter.1 (Finset.max'_mem _ hne_prev)
    by_contra hgt
    have hi_lt : i.1 < ((I_pin.filter (fun s => s ≤ t)).max' hne_prev).1 := lt_of_not_ge hgt
    have habove : ((I_pin.image Fin.val).filter (fun k => i.1 < k)).Nonempty :=
      ⟨_, Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, hmem.1, rfl⟩, hi_lt⟩⟩
    have hmin_le : nextPin I_pin i ≤ ((I_pin.filter (fun s => s ≤ t)).max' hne_prev).1 := by
      unfold nextPin
      dsimp only
      simp only [habove, ↓reduceDIte]
      exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨_, hmem.1, rfl⟩, hi_lt⟩)
    have hmax_le : ((I_pin.filter (fun s => s ≤ t)).max' hne_prev).1 ≤ t.1 := hmem.2
    omega

private lemma sum_gapLen_eq {j : ℕ} (hj0 : 0 < j) {I_pin : Finset (Fin j)}
    (h0 : (⟨0, hj0⟩ : Fin j) ∈ I_pin) :
    ∑ i ∈ I_pin, gapLen I_pin i = j - I_pin.card := by
  let A : Finset ℕ := (Finset.range j) \ (I_pin.image Fin.val)
  have hdisj : (I_pin : Set (Fin j)).PairwiseDisjoint
      (fun i => Finset.Ioo i.1 (nextPin I_pin i)) := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_Ioo] at hk₁ hk₂
    have hk_lt : k < j := lt_of_lt_of_le hk₁.2 (nextPin_le I_pin i₁)
    have h1 := (prevPin_lt_nextPin_iff hj0 h0 hi₁ (t := ⟨k, hk_lt⟩)).2 ⟨hk₁.1.le, hk₁.2⟩
    have h2 := (prevPin_lt_nextPin_iff hj0 h0 hi₂ (t := ⟨k, hk_lt⟩)).2 ⟨hk₂.1.le, hk₂.2⟩
    exact hne (h1.symm.trans h2)
  have hunion : I_pin.biUnion (fun i => Finset.Ioo i.1 (nextPin I_pin i)) = A := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_Ioo, A, Finset.mem_sdiff, Finset.mem_range,
      Finset.mem_image]
    constructor
    · rintro ⟨i, hi, hik, hk_next⟩
      refine ⟨lt_of_lt_of_le hk_next (nextPin_le I_pin i), ?_⟩
      rintro ⟨i', hi', rfl⟩
      have h1 := (prevPin_lt_nextPin_iff hj0 h0 hi (t := i')).2 ⟨hik.le, hk_next⟩
      have h2 := prevPin_eq_of_mem hj0 hi'
      have : i = i' := h1.symm.trans h2
      subst this
      omega
    · rintro ⟨hk_lt, hk_nmem⟩
      let t : Fin j := ⟨k, hk_lt⟩
      let i := prevPin hj0 I_pin t
      have hi : i ∈ I_pin := prevPin_mem hj0 h0 t
      have hle : i.1 ≤ k := prevPin_le hj0 h0 t
      have hne_ik : i.1 ≠ k := fun heq => hk_nmem ⟨i, hi, heq⟩
      have hlt_ik : i.1 < k := lt_of_le_of_ne hle hne_ik
      have hnext := (prevPin_lt_nextPin_iff hj0 h0 hi (t := t)).1 rfl
      exact ⟨i, hi, hlt_ik, hnext.2⟩
  have hcard_A : A.card = j - I_pin.card := by
    dsimp [A]
    have hsub : I_pin.image Fin.val ⊆ Finset.range j := by
      intro k hk
      rcases Finset.mem_image.1 hk with ⟨i, _, rfl⟩
      exact Finset.mem_range.2 i.2
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range,
      Finset.card_image_of_injective _ Fin.val_injective]
  rw [← hcard_A, ← hunion, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold gapLen
  simp [Nat.card_Ioo]

private noncomputable def pinEdgeEndpoints {Q j : ℕ}
    (P : Finset (Assign G Q)) (pos : P → Fin j) (dir : P → Bool) (defaultV : V)
    (i : Fin j) : V × V :=
  if h : ∃ y : P, pos y = i then
    let y := Classical.choose h
    if dir y then dirEdge G y.1.1 else ((dirEdge G y.1.1).2, (dirEdge G y.1.1).1)
  else (defaultV, defaultV)

private noncomputable def decodePin {Q j : ℕ} (hj0 : 0 < j)
    (P : Finset (Assign G Q)) (x₀ : Assign G Q) (pos : P → Fin j) (dir : P → Bool)
    (c' : Fin Q) (gaps : Fin j → List V) : Finset (Assign G Q) :=
  let a₀ := (dirEdge G x₀.1).1
  let I_pin : Finset (Fin j) := Finset.univ.image pos
  let vertAt : Fin j → V := fun t =>
    let i := prevPin hj0 I_pin t
    let ep := pinEdgeEndpoints G P pos dir a₀ i
    if t = i then ep.1
    else if t.1 = i.1 + 1 then ep.2
    else
      let idx := t.1 - (i.1 + 2)
      if _hk : idx < (gaps i).length then (gaps i)[idx] else a₀
  let vs : List V := List.ofFn vertAt
  sym2AltAssigns G (chainSym2 (vs ++ [a₀])) x₀.2 c'

/-- Shared reconstruction lemma: any size-`j` cycle factor containing `P` and `x₀ ∈ P`
with second color `c'` is decoded by `decodePin` from an injective `pos : P → Fin j`,
orientation `dir : P → Bool`, and gap lists `gaps` lying in `adjListsFrom`. -/
private lemma decodePin_of_cycle {Q j : ℕ} (hj0 : 0 < j) {J_set : Finset ℕ}
    {P : Finset (Assign G Q)} {x₀ : Assign G Q} (hx₀ : x₀ ∈ P)
    (cyc : AltCycleFactor G Q J_set) (hcard : cyc.1.card = j) (hPsub : P ⊆ cyc.1)
    (c' : Fin Q)
    (hc'_spec : ∃ (vs : List V),
      vs.length = j ∧
      (vs ++ [(dirEdge G x₀.1).1]).IsChain G.Adj ∧
      (chainSym2 (vs ++ [(dirEdge G x₀.1).1])).Nodup ∧
      (∃ rest : List V, vs = (dirEdge G x₀.1).1 :: (dirEdge G x₀.1).2 :: rest) ∧
      cyc.1 = sym2AltAssigns G (chainSym2 (vs ++ [(dirEdge G x₀.1).1])) x₀.2 c') :
    ∃ (pos : P → Fin j) (dir : P → Bool) (gaps : Fin j → List V),
      pos ⟨x₀, hx₀⟩ = ⟨0, hj0⟩ ∧
      Function.Injective pos ∧
      (∀ y : P, y.1.2 = (if (pos y).1 % 2 = 0 then x₀.2 else c')) ∧
      (let I_pin := Finset.univ.image pos
       gaps ∈ Fintype.piFinset fun i : Fin j =>
         if i ∈ I_pin then
           adjListsFrom G (pinEdgeEndpoints G P pos dir (dirEdge G x₀.1).1 i).2 (gapLen I_pin i - 1)
         else {[]}) ∧
      decodePin G hj0 P x₀ pos dir c' gaps = cyc.1 := by
  let a₀ := (dirEdge G x₀.1).1
  let b₀ := (dirEdge G x₀.1).2
  rcases hc'_spec with ⟨vs, hvs_len_j, hvs_chain, hedges_nodup, ⟨rest, hvs_eq⟩, hcyc_eq⟩
  have hcs_len : (chainSym2 (vs ++ [a₀])).length = j := by
    rw [length_chainSym2]; simp [hvs_len_j]
  have hy_ex : ∀ y : P, ∃ i : Fin j,
      (chainSym2 (vs ++ [a₀]))[i.1]'(by rw [hcs_len]; exact i.2) = (y.1.1 : Sym2 V) ∧
      y.1.2 = (if i.1 % 2 = 0 then x₀.2 else c') := by
    intro y
    have hyc : y.1 ∈ cyc.1 := hPsub y.2
    rw [hcyc_eq, mem_sym2AltAssigns_iff] at hyc
    rcases hyc with ⟨⟨i, hi⟩, _, hmem⟩
    refine ⟨⟨i, by rw [← hcs_len]; exact hi⟩, ?_, ?_⟩
    · exact (congrArg (fun z : Assign G Q => (z.1 : Sym2 V)) hmem).symm
    · exact congrArg Prod.snd hmem
  let pos : P → Fin j := fun y => Classical.choose (hy_ex y)
  have hpos_spec : ∀ y : P,
      (chainSym2 (vs ++ [a₀]))[(pos y).1]'(by rw [hcs_len]; exact (pos y).2) = (y.1.1 : Sym2 V) ∧
      y.1.2 = (if (pos y).1 % 2 = 0 then x₀.2 else c') :=
    fun y => Classical.choose_spec (hy_ex y)
  have hj2 : 2 ≤ (vs ++ [a₀]).length := by
    rw [hvs_eq]
    simp
  have hvs_len1 : (vs ++ [a₀]).length = j + 1 := by
    rw [List.length_append, hvs_len_j, List.length_singleton]
  have hdir_ex : ∀ y : P, ∃ b : Bool,
      (vs ++ [a₀])[(pos y).1]'(by rw [hvs_len1]; omega) =
        (if b then (dirEdge G y.1.1).1 else (dirEdge G y.1.1).2) ∧
      (vs ++ [a₀])[(pos y).1 + 1]'(by rw [hvs_len1]; omega) =
        (if b then (dirEdge G y.1.1).2 else (dirEdge G y.1.1).1) := by
    intro y
    have hget := chainSym2_getElem hj2 (i := (pos y).1) (by rw [hvs_len1]; omega)
    have heq := (hpos_spec y).1
    rw [hget, dirEdge_eq G y.1.1, Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨true, by simpa using h1, by simpa using h2⟩
    · exact ⟨false, by simpa using h1, by simpa using h2⟩
  let dir : P → Bool := fun y => Classical.choose (hdir_ex y)
  have hdir_spec : ∀ y : P,
      (vs ++ [a₀])[(pos y).1]'(by rw [hvs_len1]; omega) =
        (if dir y then (dirEdge G y.1.1).1 else (dirEdge G y.1.1).2) ∧
      (vs ++ [a₀])[(pos y).1 + 1]'(by rw [hvs_len1]; omega) =
        (if dir y then (dirEdge G y.1.1).2 else (dirEdge G y.1.1).1) :=
    fun y => Classical.choose_spec (hdir_ex y)
  have hpos0 : pos ⟨x₀, hx₀⟩ = ⟨0, hj0⟩ := by
    have hj_gt1 : 1 < j := by
      have : 2 ≤ vs.length := by rw [hvs_eq]; simp
      omega
    have h0_eq : (chainSym2 (vs ++ [a₀]))[0]'(by rw [hcs_len]; exact hj0) = (x₀.1 : Sym2 V) := by
      have hget := chainSym2_getElem hj2 (i := 0) (by rw [hvs_len1]; omega)
      have h0 : (vs ++ [a₀])[0]'(by rw [hvs_len1]; omega) = a₀ := by simp [hvs_eq, a₀]
      have h1 : (vs ++ [a₀])[1]'(by rw [hvs_len1]; omega) = b₀ := by simp [hvs_eq, b₀]
      rw [hget, h0, h1, ← dirEdge_eq G x₀.1]
    have hpk := (hpos_spec ⟨x₀, hx₀⟩).1.trans h0_eq.symm
    have hinj_get := (List.nodup_iff_injective_get.1 hedges_nodup)
      (a₁ := ⟨(pos ⟨x₀, hx₀⟩).1, by rw [hcs_len]; exact (pos ⟨x₀, hx₀⟩).2⟩)
      (a₂ := ⟨0, by rw [hcs_len]; exact hj0⟩) (by simpa using hpk)
    ext
    simpa using congrArg Fin.val hinj_get
  have hpos_inj : Function.Injective pos := by
    intro y₁ y₂ heq_pos
    have hfst_eq : (y₁.1.1 : Sym2 V) = (y₂.1.1 : Sym2 V) := by
      rw [← (hpos_spec y₁).1, ← (hpos_spec y₂).1, heq_pos]
    have hcol_eq : y₁.1.2 = y₂.1.2 := by
      rw [(hpos_spec y₁).2, (hpos_spec y₂).2, heq_pos]
    exact Subtype.ext (Prod.ext (Subtype.ext hfst_eq) hcol_eq)
  let I_pin : Finset (Fin j) := Finset.univ.image pos
  have h0_mem : (⟨0, hj0⟩ : Fin j) ∈ I_pin :=
    Finset.mem_image.2 ⟨⟨x₀, hx₀⟩, Finset.mem_univ _, hpos0⟩
  let gaps : Fin j → List V := fun i =>
    if i ∈ I_pin then (vs.drop (i.1 + 2)).take (gapLen I_pin i - 1) else []
  have hep_eq : ∀ {y : P} {i : Fin j}, pos y = i →
      pinEdgeEndpoints G P pos dir a₀ i =
        (if dir y then (dirEdge G y.1.1).1 else (dirEdge G y.1.1).2,
         if dir y then (dirEdge G y.1.1).2 else (dirEdge G y.1.1).1) := by
    intro y i hyi
    have hex : ∃ z : P, pos z = i := ⟨y, hyi⟩
    have hz : Classical.choose hex = y := hpos_inj ((Classical.choose_spec hex).trans hyi.symm)
    dsimp only [pinEdgeEndpoints]
    simp only [hex, ↓reduceDIte, hz]
    cases dir y <;> simp
  have hep_vs : ∀ {i : Fin j}, i ∈ I_pin →
      (pinEdgeEndpoints G P pos dir a₀ i).1 = vs[i.1]'(by rw [hvs_len_j]; exact i.2) ∧
      (∀ hi1 : i.1 + 1 < j,
        (pinEdgeEndpoints G P pos dir a₀ i).2 = vs[i.1 + 1]'(by rw [hvs_len_j]; exact hi1)) := by
    intro i hi
    rcases Finset.mem_image.1 hi with ⟨y, _, hyi⟩
    rw [hep_eq hyi]
    have hds := hdir_spec y
    simp only [hyi] at hds
    refine ⟨?_, fun hi1 => ?_⟩
    · have hleft : (vs ++ [a₀])[i.1]'(by rw [hvs_len1]; omega) =
          vs[i.1]'(by rw [hvs_len_j]; exact i.2) :=
        List.getElem_append_left (by rw [hvs_len_j]; exact i.2)
      rw [← hleft]; exact hds.1.symm
    · have hleft : (vs ++ [a₀])[i.1 + 1]'(by rw [hvs_len1]; omega) =
          vs[i.1 + 1]'(by rw [hvs_len_j]; exact hi1) :=
        List.getElem_append_left (by rw [hvs_len_j]; exact hi1)
      rw [← hleft]; exact hds.2.symm
  have hgaps_mem : gaps ∈ Fintype.piFinset fun i : Fin j =>
      if i ∈ I_pin then
        adjListsFrom G (pinEdgeEndpoints G P pos dir a₀ i).2 (gapLen I_pin i - 1)
      else {[]} := by
    rw [Fintype.mem_piFinset]
    intro i
    split_ifs with hi
    · dsimp [gaps]
      simp only [hi, ↓reduceIte]
      rcases le_or_gt (gapLen I_pin i) 1 with hg1 | hg2
      · have hzero : gapLen I_pin i - 1 = 0 := by omega
        rw [hzero]; simp [adjListsFrom]
      · have hnext_le : nextPin I_pin i ≤ j := nextPin_le I_pin i
        have hi1_lt : i.1 + 1 < j := by unfold gapLen at hg2; omega
        have hi2_le : i.1 + 2 + (gapLen I_pin i - 1) ≤ j := by unfold gapLen at hg2 ⊢; omega
        have hep2 := (hep_vs hi).2 hi1_lt
        have hsub_chain : ((vs.drop (i.1 + 1)).take (gapLen I_pin i)).IsChain G.Adj :=
          isChain_sublist_drop_take G (i.1 + 1) (gapLen I_pin i) (isChain_drop_append G hvs_chain)
        have hcons_eq : (vs.drop (i.1 + 1)).take (gapLen I_pin i) =
            (pinEdgeEndpoints G P pos dir a₀ i).2 ::
              (vs.drop (i.1 + 2)).take (gapLen I_pin i - 1) := by
          have hd : vs.drop (i.1 + 1) =
              vs[i.1 + 1]'(by rw [hvs_len_j]; exact hi1_lt) :: vs.drop (i.1 + 2) :=
            List.drop_eq_getElem_cons (by rw [hvs_len_j]; exact hi1_lt)
          have hg_succ : gapLen I_pin i = (gapLen I_pin i - 1) + 1 := by omega
          rw [hd, hg_succ, List.take_succ_cons, hep2]
          simp
        rw [hcons_eq] at hsub_chain
        have hlen_g : ((vs.drop (i.1 + 2)).take (gapLen I_pin i - 1)).length =
            gapLen I_pin i - 1 := by
          rw [List.length_take, List.length_drop, hvs_len_j]
          omega
        exact mem_adjListsFrom_of_chain G hsub_chain hlen_g
    · simp [gaps, hi]
  have hvs_decode :
      List.ofFn (fun t : Fin j =>
        let i := prevPin hj0 I_pin t
        let ep := pinEdgeEndpoints G P pos dir a₀ i
        if t = i then ep.1
        else if t.1 = i.1 + 1 then ep.2
        else
          let idx := t.1 - (i.1 + 2)
          if _hk : idx < (gaps i).length then (gaps i)[idx] else a₀) = vs := by
    refine List.ext_getElem (by simp [hvs_len_j]) fun t ht1 ht2 => ?_
    have htj : t < j := by omega
    simp only [List.getElem_ofFn]
    set tf : Fin j := ⟨t, htj⟩
    set i := prevPin hj0 I_pin tf
    have hi_mem : i ∈ I_pin := prevPin_mem hj0 h0_mem tf
    have hi_le : i.1 ≤ t := prevPin_le hj0 h0_mem tf
    have hprev_iff := (prevPin_lt_nextPin_iff hj0 h0_mem hi_mem (t := tf)).1 rfl
    split_ifs with hti hti1 hhk
    · have hti_val : i.1 = t := congrArg Fin.val hti.symm
      have hep1 := (hep_vs hi_mem).1
      simpa [hti_val] using hep1
    · have hep2 := (hep_vs hi_mem).2 (by omega)
      simpa [hti1] using hep2
    · have hi2_le : i.1 + 2 ≤ t := by
        have : i.1 ≠ t := fun h => hti (Fin.ext h.symm)
        omega
      have hgap_i : gaps i = (vs.drop (i.1 + 2)).take (gapLen I_pin i - 1) := by
        dsimp [gaps]; simp only [hi_mem, ↓reduceIte]
      have htake_eq : (gaps i)[t - (i.1 + 2)]'hhk =
          ((vs.drop (i.1 + 2)).take (gapLen I_pin i - 1))[t - (i.1 + 2)]'(by rwa [← hgap_i]) := by
        simp_rw [hgap_i]
      rw [htake_eq, List.getElem_take, List.getElem_drop]
      congr 1
      omega
    · have hi2_le : i.1 + 2 ≤ t := by
        have : i.1 ≠ t := fun h => hti (Fin.ext h.symm)
        omega
      have hnext_le : nextPin I_pin i ≤ j := nextPin_le I_pin i
      have htnext : t < nextPin I_pin i := hprev_iff.2
      have hlen_gap : t - (i.1 + 2) < gapLen I_pin i - 1 := by
        unfold gapLen
        omega
      have hgap_i : gaps i = (vs.drop (i.1 + 2)).take (gapLen I_pin i - 1) := by
        dsimp [gaps]; simp only [hi_mem, ↓reduceIte]
      have hlt_len : t - (i.1 + 2) < (gaps i).length := by
        rw [hgap_i, List.length_take, List.length_drop, hvs_len_j]
        exact lt_min hlen_gap (by omega)
      exact absurd hlt_len hhk
  refine ⟨pos, dir, gaps, hpos0, hpos_inj, fun y => (hpos_spec y).2, hgaps_mem, ?_⟩
  unfold decodePin
  dsimp only
  rw [hvs_decode, ← hcyc_eq]

/-- **Multi-pin bound (`2 ≤ b < j`)**: at most `3 * (2 * p.g) ^ p.g * D ^ (j - P.card - 1)`
size-`j` alternating cycle factors contain `P`. -/
theorem card_altCycleFactors_pin_le (p : Params) {Q D j : ℕ}
    (hD : 1 ≤ D) (hQ : Q ≤ 3 * D) (hdeg : G.maxDegree ≤ D)
    (hj : j ∈ p.J) {P : Finset (Assign G Q)} (hP2 : 2 ≤ P.card) (hPj : P.card < j) :
    (Finset.univ.filter (fun cyc : AltCycleFactor G Q p.J =>
      cyc.1.card = j ∧ P ⊆ cyc.1)).card ≤
      3 * (2 * p.g) ^ p.g * D ^ (j - P.card - 1) := by
  have hJ_even : ∀ k ∈ p.J, Even k := by
    intro k hk; simp only [Params.J, Finset.mem_filter] at hk; exact hk.2
  have hj_le_g : j ≤ p.g := by
    simp only [Params.J, Finset.mem_filter, Finset.mem_Icc] at hj
    omega
  have hj_even : Even j := hJ_even j hj
  have hj0 : 0 < j := by omega
  have hPne : P.Nonempty := Finset.card_pos.1 (by omega)
  let x₀ : Assign G Q := Classical.choose hPne
  have hx₀ : x₀ ∈ P := Classical.choose_spec hPne
  let a₀ := (dirEdge G x₀.1).1
  let Fset := Finset.univ.filter (fun cyc : AltCycleFactor G Q p.J =>
    cyc.1.card = j ∧ P ⊆ cyc.1)
  by_cases hmono : ∀ y ∈ P, y.2 = x₀.2
  · -- Case 1: monochromatic `P`
    let PD : Finset (P → Fin j × Bool) :=
      Finset.univ.filter fun pd =>
        (pd ⟨x₀, hx₀⟩).1 = ⟨0, hj0⟩ ∧
        Function.Injective (fun y : P => (pd y).1) ∧
        ∀ y : P, (pd y).1.1 % 2 = 0
    let target : Finset (Finset (Assign G Q)) :=
      PD.biUnion fun pd =>
        let pos : P → Fin j := fun y => (pd y).1
        let dir : P → Bool := fun y => (pd y).2
        let I_pin : Finset (Fin j) := Finset.univ.image pos
        (Finset.univ.erase x₀.2).biUnion fun c' =>
          (Fintype.piFinset fun i : Fin j =>
            if i ∈ I_pin then
              adjListsFrom G (pinEdgeEndpoints G P pos dir a₀ i).2 (gapLen I_pin i - 1)
            else {[]}).image fun gaps =>
              decodePin G hj0 P x₀ pos dir c' gaps
    have hsub : Fset.image Subtype.val ⊆ target := by
      intro F hF
      rw [Finset.mem_image] at hF
      rcases hF with ⟨cyc, hcyc, rfl⟩
      rw [Finset.mem_filter] at hcyc
      rcases hcyc.2 with ⟨hcard, hPsub⟩
      obtain ⟨c', vs, hc', hvs_len, _, hvs_chain, hedges_nodup, hvs_pref, hcyc_eq⟩ :=
        exists_oriented_cycle_of_mem_altCycleFactor G hJ_even cyc (hPsub hx₀)
      obtain ⟨pos, dir, gaps, hpos0, hpos_inj, hcol, hgaps_mem, hdec⟩ :=
        decodePin_of_cycle G hj0 hx₀ cyc hcard hPsub c'
          ⟨vs, hvs_len.trans hcard, hvs_chain, hedges_nodup, hvs_pref, hcyc_eq⟩
      have hpos_even : ∀ y : P, (pos y).1 % 2 = 0 := by
        intro y
        have hycol := hcol y
        rw [hmono y.1 y.2] at hycol
        split_ifs at hycol with hmod
        · exact hmod
        · exact absurd hycol hc'.symm
      rw [Finset.mem_biUnion]
      refine ⟨fun y : P => (pos y, dir y),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos0, hpos_inj, hpos_even⟩,
        Finset.mem_biUnion.2 ⟨c', Finset.mem_erase.2 ⟨hc', Finset.mem_univ _⟩,
          Finset.mem_image.2 ⟨gaps, hgaps_mem, hdec⟩⟩⟩
    have hPD_card : PD.card ≤ (2 * j) ^ P.card := by
      calc
        PD.card ≤ Fintype.card (P → Fin j × Bool) := Finset.card_le_univ _
        _ = (j * 2) ^ P.card := by simp [Fintype.card_bool]
        _ = (2 * j) ^ P.card := by ring_nf
    have htarget : target.card ≤ 3 * (2 * p.g) ^ p.g * D ^ (j - P.card - 1) := by
      have hcard_each :
          ∀ pd ∈ PD,
            (let pos : P → Fin j := fun y => (pd y).1
             let dir : P → Bool := fun y => (pd y).2
             let I_pin : Finset (Fin j) := Finset.univ.image pos
             ((Finset.univ.erase x₀.2).biUnion fun c' =>
               (Fintype.piFinset fun i : Fin j =>
                 if i ∈ I_pin then
                   adjListsFrom G (pinEdgeEndpoints G P pos dir a₀ i).2 (gapLen I_pin i - 1)
                 else {[]}).image fun gaps =>
                   decodePin G hj0 P x₀ pos dir c' gaps).card) ≤
              (Q - 1) * D ^ (j - 2 * P.card) := by
        intro pd hpd
        rw [Finset.mem_filter] at hpd
        rcases hpd.2 with ⟨h0_pd, hinj_pd, heven_pd⟩
        let pos : P → Fin j := fun y => (pd y).1
        let dir : P → Bool := fun y => (pd y).2
        let I_pin : Finset (Fin j) := Finset.univ.image pos
        have h0_mem : (⟨0, hj0⟩ : Fin j) ∈ I_pin :=
          Finset.mem_image.2 ⟨⟨x₀, hx₀⟩, Finset.mem_univ _, h0_pd⟩
        have hIcard : I_pin.card = P.card := by
          dsimp [I_pin]; rw [Finset.card_image_of_injective _ hinj_pd]; simp
        have hgap_ge1 : ∀ i ∈ I_pin, 1 ≤ gapLen I_pin i := by
          intro i hi
          rcases Finset.mem_image.1 hi with ⟨y, _, rfl⟩
          have hy_even : (pos y).1 % 2 = 0 := heven_pd y
          have hnext_even : nextPin I_pin (pos y) % 2 = 0 := by
            unfold nextPin; dsimp only
            split_ifs with hne
            · have hm := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).1
              rcases Finset.mem_image.1 hm with ⟨i', hi', hval⟩
              rcases Finset.mem_image.1 hi' with ⟨y', _, rfl⟩
              rw [← hval]
              exact heven_pd y'
            · exact Nat.even_iff.1 hj_even
          have hlt := lt_nextPin I_pin (pos y)
          unfold gapLen
          omega
        have hsum_gap : ∑ i ∈ I_pin, (gapLen I_pin i - 1) = j - 2 * P.card := by
          have h1 : ∑ i ∈ I_pin, (gapLen I_pin i - 1) + I_pin.card = ∑ i ∈ I_pin, gapLen I_pin i := by
            have hadd : ∑ i ∈ I_pin, (gapLen I_pin i - 1) + ∑ _i ∈ I_pin, 1 =
                ∑ i ∈ I_pin, (gapLen I_pin i - 1 + 1) := Finset.sum_add_distrib.symm
            rw [Finset.sum_const, smul_eq_mul, mul_one] at hadd
            rw [hadd]
            exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hgap_ge1 i hi)
          have hsum0 := sum_gapLen_eq hj0 h0_mem
          rw [hIcard] at h1 hsum0
          omega
        calc
          _ ≤ ∑ _c' ∈ Finset.univ.erase x₀.2,
                (Fintype.piFinset fun i : Fin j =>
                  if i ∈ I_pin then
                    adjListsFrom G (pinEdgeEndpoints G P pos dir a₀ i).2 (gapLen I_pin i - 1)
                  else {[]}).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun c' _ => Finset.card_image_le)
          _ ≤ ∑ _c' ∈ Finset.univ.erase x₀.2, D ^ (j - 2 * P.card) := by
            refine Finset.sum_le_sum fun c' _ => ?_
            rw [Fintype.card_piFinset]
            calc
              ∏ i : Fin j,
                  (if i ∈ I_pin then
                    adjListsFrom G (pinEdgeEndpoints G P pos dir a₀ i).2 (gapLen I_pin i - 1)
                  else {[]}).card
                ≤ ∏ i : Fin j, if i ∈ I_pin then D ^ (gapLen I_pin i - 1) else 1 := by
                  refine Finset.prod_le_prod fun i _ => ?_
                  split_ifs
                  · exact card_adjListsFrom_le G hdeg _ _
                  · simp
              _ = ∏ i ∈ I_pin, D ^ (gapLen I_pin i - 1) := by
                  rw [← Finset.prod_filter]
                  simp
              _ = D ^ ∑ i ∈ I_pin, (gapLen I_pin i - 1) := by
                  rw [Finset.prod_pow_eq_pow_sum]
              _ = D ^ (j - 2 * P.card) := by rw [hsum_gap]
          _ ≤ (Q - 1) * D ^ (j - 2 * P.card) := by
            rw [Finset.sum_const, smul_eq_mul]
            refine Nat.mul_le_mul_right _ ?_
            simp [Finset.card_erase_of_mem (Finset.mem_univ x₀.2)]
      by_cases hPD : PD.Nonempty
      · have h2Pj : 2 * P.card ≤ j := by
          rcases hPD with ⟨pd, hpd⟩
          rw [Finset.mem_filter] at hpd
          rcases hpd.2 with ⟨h0_pd, hinj_pd, heven_pd⟩
          let pos : P → Fin j := fun y => (pd y).1
          let I_pin : Finset (Fin j) := Finset.univ.image pos
          have h0_mem : (⟨0, hj0⟩ : Fin j) ∈ I_pin :=
            Finset.mem_image.2 ⟨⟨x₀, hx₀⟩, Finset.mem_univ _, h0_pd⟩
          have hIcard : I_pin.card = P.card := by
            dsimp [I_pin]; rw [Finset.card_image_of_injective _ hinj_pd]; simp
          have hgap_ge1 : ∀ i ∈ I_pin, 1 ≤ gapLen I_pin i := by
            intro i hi
            rcases Finset.mem_image.1 hi with ⟨y, _, rfl⟩
            have hy_even : (pos y).1 % 2 = 0 := heven_pd y
            have hnext_even : nextPin I_pin (pos y) % 2 = 0 := by
              unfold nextPin; dsimp only
              split_ifs with hne
              · have hm := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).1
                rcases Finset.mem_image.1 hm with ⟨i', hi', hval⟩
                rcases Finset.mem_image.1 hi' with ⟨y', _, rfl⟩
                rw [← hval]
                exact heven_pd y'
              · exact Nat.even_iff.1 hj_even
            have hlt := lt_nextPin I_pin (pos y)
            unfold gapLen
            omega
          have h1 : ∑ i ∈ I_pin, (gapLen I_pin i - 1) + I_pin.card = ∑ i ∈ I_pin, gapLen I_pin i := by
            have hadd : ∑ i ∈ I_pin, (gapLen I_pin i - 1) + ∑ _i ∈ I_pin, 1 =
                ∑ i ∈ I_pin, (gapLen I_pin i - 1 + 1) := Finset.sum_add_distrib.symm
            rw [Finset.sum_const, smul_eq_mul, mul_one] at hadd
            rw [hadd]
            exact Finset.sum_congr rfl fun i hi => Nat.sub_add_cancel (hgap_ge1 i hi)
          have hsum0 := sum_gapLen_eq hj0 h0_mem
          rw [hIcard] at h1 hsum0
          omega
        calc
          target.card ≤ ∑ pd ∈ PD, (Q - 1) * D ^ (j - 2 * P.card) :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum hcard_each)
          _ = PD.card * ((Q - 1) * D ^ (j - 2 * P.card)) := by simp
          _ ≤ (2 * j) ^ P.card * ((3 * D) * D ^ (j - 2 * P.card)) :=
            Nat.mul_le_mul hPD_card (Nat.mul_le_mul (by omega) le_rfl)
          _ = 3 * (2 * j) ^ P.card * D ^ (j - 2 * P.card + 1) := by
            rw [pow_succ']
            ring
          _ ≤ 3 * (2 * p.g) ^ p.g * D ^ (j - P.card - 1) := by
            refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right hD (by omega))
            refine Nat.mul_le_mul_left 3 ?_
            exact (Nat.pow_le_pow_left (by omega) P.card).trans
              (Nat.pow_le_pow_right (by have := p.hg_ge; omega) (by omega))
      · rw [Finset.not_nonempty_iff_eq_empty] at hPD
        simp [target, hPD]
    calc
      Fset.card = (Fset.image (Subtype.val : AltCycleFactor G Q p.J → Finset (Assign G Q))).card :=
        (Finset.card_image_of_injective Fset Subtype.val_injective).symm
      _ ≤ target.card := Finset.card_le_card hsub
      _ ≤ 3 * (2 * p.g) ^ p.g * D ^ (j - P.card - 1) := htarget
  · -- Case 2: `P` contains an assignment of color `c_alt ≠ x₀.2`
    push Not at hmono
    rcases hmono with ⟨y_alt, hy_alt, hcol_alt⟩
    let PD : Finset (P → Fin j × Bool) :=
      Finset.univ.filter fun pd =>
        (pd ⟨x₀, hx₀⟩).1 = ⟨0, hj0⟩ ∧
        Function.Injective (fun y : P => (pd y).1)
    let target : Finset (Finset (Assign G Q)) :=
      PD.biUnion fun pd =>
        let pos : P → Fin j := fun y => (pd y).1
        let dir : P → Bool := fun y => (pd y).2
        let I_pin : Finset (Fin j) := Finset.univ.image pos
        (Fintype.piFinset fun i : Fin j =>
          if i ∈ I_pin then
            adjListsFrom G (pinEdgeEndpoints G P pos dir a₀ i).2 (gapLen I_pin i - 1)
          else {[]}).image fun gaps =>
            decodePin G hj0 P x₀ pos dir y_alt.2 gaps
    have hsub : Fset.image Subtype.val ⊆ target := by
      intro F hF
      rw [Finset.mem_image] at hF
      rcases hF with ⟨cyc, hcyc, rfl⟩
      rw [Finset.mem_filter] at hcyc
      rcases hcyc.2 with ⟨hcard, hPsub⟩
      obtain ⟨c', vs, hc', hvs_len, _, hvs_chain, hedges_nodup, hvs_pref, hcyc_eq⟩ :=
        exists_oriented_cycle_of_mem_altCycleFactor G hJ_even cyc (hPsub hx₀)
      have hc'_eq : c' = y_alt.2 := by
        have hyc : y_alt ∈ cyc.1 := hPsub hy_alt
        rw [hcyc_eq, mem_sym2AltAssigns_iff] at hyc
        rcases hyc with ⟨i, _, hmem⟩
        have hsnd := (congrArg Prod.snd hmem).symm
        dsimp only at hsnd
        split_ifs at hsnd
        · exact absurd hsnd.symm hcol_alt
        · exact hsnd
      subst hc'_eq
      obtain ⟨pos, dir, gaps, hpos0, hpos_inj, _, hgaps_mem, hdec⟩ :=
        decodePin_of_cycle G hj0 hx₀ cyc hcard hPsub y_alt.2
          ⟨vs, hvs_len.trans hcard, hvs_chain, hedges_nodup, hvs_pref, hcyc_eq⟩
      rw [Finset.mem_biUnion]
      refine ⟨fun y : P => (pos y, dir y),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hpos0, hpos_inj⟩,
        Finset.mem_image.2 ⟨gaps, hgaps_mem, hdec⟩⟩
    have hPD_card : PD.card ≤ (2 * j) ^ P.card := by
      calc
        PD.card ≤ Fintype.card (P → Fin j × Bool) := Finset.card_le_univ _
        _ = (j * 2) ^ P.card := by simp [Fintype.card_bool]
        _ = (2 * j) ^ P.card := by ring_nf
    have htarget : target.card ≤ 3 * (2 * p.g) ^ p.g * D ^ (j - P.card - 1) := by
      have hcard_each :
          ∀ pd ∈ PD,
            (let pos : P → Fin j := fun y => (pd y).1
             let dir : P → Bool := fun y => (pd y).2
             let I_pin : Finset (Fin j) := Finset.univ.image pos
             ((Fintype.piFinset fun i : Fin j =>
               if i ∈ I_pin then
                 adjListsFrom G (pinEdgeEndpoints G P pos dir a₀ i).2 (gapLen I_pin i - 1)
               else {[]}).image fun gaps =>
                 decodePin G hj0 P x₀ pos dir y_alt.2 gaps).card) ≤
              D ^ (j - P.card - 1) := by
        intro pd hpd
        rw [Finset.mem_filter] at hpd
        rcases hpd.2 with ⟨h0_pd, hinj_pd⟩
        let pos : P → Fin j := fun y => (pd y).1
        let dir : P → Bool := fun y => (pd y).2
        let I_pin : Finset (Fin j) := Finset.univ.image pos
        have h0_mem : (⟨0, hj0⟩ : Fin j) ∈ I_pin :=
          Finset.mem_image.2 ⟨⟨x₀, hx₀⟩, Finset.mem_univ _, h0_pd⟩
        have hIcard : I_pin.card = P.card := by
          dsimp [I_pin]; rw [Finset.card_image_of_injective _ hinj_pd]; simp
        have hsum_pos : 0 < ∑ i ∈ I_pin, gapLen I_pin i := by
          rw [sum_gapLen_eq hj0 h0_mem, hIcard]
          omega
        have hex_ge1 : ∃ i ∈ I_pin, 1 ≤ gapLen I_pin i := by
          by_contra hzero
          push Not at hzero
          have : ∑ i ∈ I_pin, gapLen I_pin i = 0 :=
            Finset.sum_eq_zero fun i hi => by have := hzero i hi; omega
          omega
        rcases hex_ge1 with ⟨i_pos, hi_pos, hg_pos⟩
        have hsum_le : ∑ i ∈ I_pin, (gapLen I_pin i - 1) ≤ j - P.card - 1 := by
          have hsplit1 : (gapLen I_pin i_pos - 1) + ∑ i ∈ I_pin.erase i_pos, (gapLen I_pin i - 1) =
              ∑ i ∈ I_pin, (gapLen I_pin i - 1) :=
            Finset.add_sum_erase I_pin (fun i => gapLen I_pin i - 1) hi_pos
          have hsplit2 : gapLen I_pin i_pos + ∑ i ∈ I_pin.erase i_pos, gapLen I_pin i =
              ∑ i ∈ I_pin, gapLen I_pin i :=
            Finset.add_sum_erase I_pin (gapLen I_pin) hi_pos
          have htail : ∑ i ∈ I_pin.erase i_pos, (gapLen I_pin i - 1) ≤
              ∑ i ∈ I_pin.erase i_pos, gapLen I_pin i :=
            Finset.sum_le_sum fun i _ => Nat.sub_le _ 1
          have hsum_eq := sum_gapLen_eq hj0 h0_mem
          rw [hIcard] at hsum_eq
          omega
        calc
          _ ≤ (Fintype.piFinset fun i : Fin j =>
                if i ∈ I_pin then
                  adjListsFrom G (pinEdgeEndpoints G P pos dir a₀ i).2 (gapLen I_pin i - 1)
                else {[]}).card := Finset.card_image_le
          _ = ∏ i : Fin j,
                (if i ∈ I_pin then
                  adjListsFrom G (pinEdgeEndpoints G P pos dir a₀ i).2 (gapLen I_pin i - 1)
                else {[]}).card := Fintype.card_piFinset _
          _ ≤ ∏ i : Fin j, if i ∈ I_pin then D ^ (gapLen I_pin i - 1) else 1 := by
              refine Finset.prod_le_prod fun i _ => ?_
              split_ifs
              · exact card_adjListsFrom_le G hdeg _ _
              · simp
          _ = ∏ i ∈ I_pin, D ^ (gapLen I_pin i - 1) := by
              rw [← Finset.prod_filter]; simp
          _ = D ^ ∑ i ∈ I_pin, (gapLen I_pin i - 1) := by
              rw [Finset.prod_pow_eq_pow_sum]
          _ ≤ D ^ (j - P.card - 1) := Nat.pow_le_pow_right hD hsum_le
      calc
        target.card ≤ ∑ _pd ∈ PD, D ^ (j - P.card - 1) :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum hcard_each)
        _ = PD.card * D ^ (j - P.card - 1) := by simp
        _ ≤ (2 * j) ^ P.card * D ^ (j - P.card - 1) := Nat.mul_le_mul_right _ hPD_card
        _ ≤ 3 * (2 * p.g) ^ p.g * D ^ (j - P.card - 1) := by
          refine Nat.mul_le_mul_right _ ?_
          have hpow : (2 * j) ^ P.card ≤ (2 * p.g) ^ p.g :=
            (Nat.pow_le_pow_left (by omega) P.card).trans
              (Nat.pow_le_pow_right (by have := p.hg_ge; omega) (by omega))
          omega
    calc
      Fset.card = (Fset.image (Subtype.val : AltCycleFactor G Q p.J → Finset (Assign G Q))).card :=
        (Finset.card_image_of_injective Fset Subtype.val_injective).symm
      _ ≤ target.card := Finset.card_le_card hsub
      _ ≤ 3 * (2 * p.g) ^ p.g * D ^ (j - P.card - 1) := htarget

end MultiPinBounds

end AECC.IncidencePruning
