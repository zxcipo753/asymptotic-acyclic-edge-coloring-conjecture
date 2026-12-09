import AECC.SpecGate
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Fintype.List
import Mathlib.Data.List.Chain
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Canonical Simple Cycles and Counting Bounds for Section 7.2

Provides canonical list representations of simple cycles passing through a fixed edge
`e : G.edgeSet` in a finite simple graph `G`, extraction from Mathlib's `SimpleGraph.Walk.IsCycle`,
even/odd alternating edge partitions (`evenSublist`, `oddSublist`), and deterministic degree-based
cardinality bounds for:
1. Incident edges (`card_incidentEdges_le` : `≤ 2 * D`)
2. Proper-bichromatic cycles through `e` (`card_bichromaticCanonCycles_le` : `≤ D`)
3. General cycles of length `k` through `e` (`card_canonCyclesOfLen_le` : `≤ D ^ (k - 2)`)
4. Mixed alternating cycles of even length `2 * h` through `e` (`card_mixedCanonCycles_le` : `≤ D ^ (h - 1)` per parity)
-/

namespace AECC.LocalCut

open scoped BigOperators

section ListHelpers

/-- Even-indexed elements of a list (`0, 2, 4, ...`). -/
def evenSublist {α : Type*} : List α → List α
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evenSublist rest

/-- Odd-indexed elements of a list (`1, 3, 5, ...`). -/
def oddSublist {α : Type*} : List α → List α
  | [] => []
  | [_] => []
  | _ :: b :: rest => b :: oddSublist rest

lemma evenSublist_sublist {α : Type*} : ∀ l : List α, (evenSublist l).Sublist l
  | [] => List.Sublist.refl []
  | [a] => List.Sublist.refl [a]
  | a :: b :: rest =>
      List.Sublist.cons_cons a (List.Sublist.cons b (evenSublist_sublist rest))

lemma oddSublist_sublist {α : Type*} : ∀ l : List α, (oddSublist l).Sublist l
  | [] => List.Sublist.refl []
  | [a] => List.Sublist.cons a (List.Sublist.refl [])
  | a :: b :: rest =>
      List.Sublist.cons a (List.Sublist.cons_cons b (oddSublist_sublist rest))

lemma mem_evenSublist_or_oddSublist {α : Type*} :
    ∀ {l : List α} {x : α}, x ∈ l → x ∈ evenSublist l ∨ x ∈ oddSublist l
  | [], _, hx => by simp at hx
  | [a], x, hx => by
      simp only [List.mem_singleton] at hx
      subst hx
      exact Or.inl (by simp [evenSublist])
  | a :: b :: rest, x, hx => by
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx'
      · exact Or.inl (by simp [evenSublist])
      · exact Or.inr (by simp [oddSublist])
      · rcases mem_evenSublist_or_oddSublist hx' with h | h
        · exact Or.inl (by simp [evenSublist, h])
        · exact Or.inr (by simp [oddSublist, h])

lemma evenSublist_disjoint_oddSublist {α : Type*} :
    ∀ {l : List α}, l.Nodup → List.Disjoint (evenSublist l) (oddSublist l)
  | [], _ => by simp [evenSublist]
  | [_], _ => by simp [oddSublist]
  | a :: b :: rest, hnd => by
      have ha_not : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
      have hnd1 : (b :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have hb_not : b ∉ rest := (List.nodup_cons.mp hnd1).1
      have hnd2 : rest.Nodup := (List.nodup_cons.mp hnd1).2
      have ih := evenSublist_disjoint_oddSublist hnd2
      intro x hx1 hx2
      simp only [evenSublist, List.mem_cons] at hx1
      simp only [oddSublist, List.mem_cons] at hx2
      rcases hx1 with rfl | hx1' <;> rcases hx2 with rfl | hx2'
      · exact ha_not List.mem_cons_self
      · exact ha_not (List.mem_cons_of_mem _ ((oddSublist_sublist rest).subset hx2'))
      · exact hb_not ((evenSublist_sublist rest).subset hx1')
      · exact ih hx1' hx2'

lemma length_evenSublist_of_even {α : Type*} :
    ∀ {l : List α} {h : ℕ}, l.length = 2 * h → (evenSublist l).length = h
  | [], h, hl => by
      simp only [List.length_nil] at hl
      have : h = 0 := by omega
      subst this; rfl
  | [a], h, hl => by
      simp only [List.length_singleton] at hl
      omega
  | a :: b :: rest, h, hl => by
      simp only [List.length_cons] at hl
      cases h with
      | zero => omega
      | succ h' =>
          have ih := length_evenSublist_of_even (l := rest) (h := h') (by omega)
          simpa [evenSublist] using congrArg Nat.succ ih

lemma length_oddSublist_of_even {α : Type*} :
    ∀ {l : List α} {h : ℕ}, l.length = 2 * h → (oddSublist l).length = h
  | [], h, hl => by
      simp only [List.length_nil] at hl
      have : h = 0 := by omega
      subst this; rfl
  | [a], h, hl => by
      simp only [List.length_singleton] at hl
      omega
  | a :: b :: rest, h, hl => by
      simp only [List.length_cons] at hl
      cases h with
      | zero => omega
      | succ h' =>
          have ih := length_oddSublist_of_even (l := rest) (h := h') (by omega)
          simpa [oddSublist] using congrArg Nat.succ ih

lemma getLast_mem_evenSublist_of_odd {α : Type*} :
    ∀ {l : List α} (hne : l ≠ []), l.length % 2 = 1 → l.getLast hne ∈ evenSublist l
  | [], hne, _ => absurd rfl hne
  | [a], _, _ => by simp [evenSublist]
  | [a, b], _, hodd => by simp at hodd
  | a :: b :: c :: rest, _, hodd => by
      have hne' : c :: rest ≠ [] := List.cons_ne_nil c rest
      have hodd' : (c :: rest).length % 2 = 1 := by
        simp only [List.length_cons] at hodd ⊢
        omega
      have ih := getLast_mem_evenSublist_of_odd hne' hodd'
      have hlast : (a :: b :: c :: rest).getLast (List.cons_ne_nil a _) =
          (c :: rest).getLast hne' := rfl
      rw [hlast]
      simp [evenSublist, ih]

lemma getLast_mem_oddSublist_of_even {α : Type*} :
    ∀ {l : List α} (hne : l ≠ []), l.length % 2 = 0 → l.getLast hne ∈ oddSublist l
  | [], hne, _ => absurd rfl hne
  | [a], _, hev => by simp at hev
  | [a, b], _, _ => by simp [oddSublist]
  | a :: b :: c :: rest, _, hev => by
      have hne' : c :: rest ≠ [] := List.cons_ne_nil c rest
      have hev' : (c :: rest).length % 2 = 0 := by
        simp only [List.length_cons] at hev ⊢
        omega
      have ih := getLast_mem_oddSublist_of_even hne' hev'
      have hlast : (a :: b :: c :: rest).getLast (List.cons_ne_nil a _) =
          (c :: rest).getLast hne' := rfl
      rw [hlast]
      simp [oddSublist, ih]

lemma getElem_mem_even_or_odd {α : Type*} :
    ∀ {xs : List α} {j : ℕ} (hj : j < xs.length),
      (j % 2 = 0 → xs[j]'hj ∈ evenSublist xs) ∧
      (j % 2 = 1 → xs[j]'hj ∈ oddSublist xs)
  | [], j, hj => by simp at hj
  | [a], j, hj => by
      have : j = 0 := by simpa using hj
      subst this
      simp [evenSublist]
  | a :: b :: rest, j, hj => by
      cases j with
      | zero => simp [evenSublist]
      | succ j' =>
          cases j' with
          | zero => simp [oddSublist]
          | succ j'' =>
              have hj'' : j'' < rest.length := by simpa using hj
              obtain ⟨hE, hO⟩ := getElem_mem_even_or_odd hj''
              constructor
              · intro hmod
                simp [evenSublist, hE (by omega)]
              · intro hmod
                simp [oddSublist, hO (by omega)]

end ListHelpers

section CanonCycles

variable {V : Type*} (G : SimpleGraph V)

private lemma exists_sym2_rep (e : G.edgeSet) : ∃ p : V × V, (e : Sym2 V) = s(p.1, p.2) := by
  rcases e with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ a b => exact ⟨(a, b), rfl⟩

/-- Canonical ordered endpoint pair `(u₀, v₀)` for an undirected edge `e`. -/
noncomputable def dirEdge (e : G.edgeSet) : V × V :=
  Classical.choose (exists_sym2_rep G e)

lemma dirEdge_eq (e : G.edgeSet) : (e : Sym2 V) = s((dirEdge G e).1, (dirEdge G e).2) :=
  Classical.choose_spec (exists_sym2_rep G e)

lemma dirEdge_adj (e : G.edgeSet) : G.Adj (dirEdge G e).1 (dirEdge G e).2 := by
  rw [← G.mem_edgeSet, ← dirEdge_eq G e]
  exact e.2

lemma dirEdge_ne (e : G.edgeSet) : (dirEdge G e).1 ≠ (dirEdge G e).2 :=
  (dirEdge_adj G e).ne

/-- Sym2 edges along a vertex chain. -/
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

lemma chainSym2_append_single {a b : V} {l : List V} (hl : l ≠ []) :
    chainSym2 (a :: l ++ [b]) = chainSym2 (a :: l) ++ [s(l.getLast hl, b)] := by
  induction l generalizing a with
  | nil => exact absurd rfl hl
  | cons x t ih =>
      cases t with
      | nil => simp [chainSym2]
      | cons y t' =>
          have ht : y :: t' ≠ [] := List.cons_ne_nil y t'
          have ih' := ih (a := x) ht
          simp only [List.cons_append, chainSym2] at ih' ⊢
          rw [ih']
          simp

lemma chainSym2_support_eq_edges {u v : V} (p : G.Walk u v) :
    chainSym2 p.support = p.edges := by
  induction p with
  | nil => simp [chainSym2]
  | @cons u v w hadj p ih =>
      cases p with
      | nil => simp [chainSym2]
      | cons hadj' p' =>
          simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.edges_cons, chainSym2] at ih ⊢
          congr 1

lemma isChain_adj_support {u v : V} (p : G.Walk u v) : p.support.IsChain G.Adj := by
  induction p with
  | nil => exact List.isChain_singleton _
  | @cons u v w hadj p ih =>
      cases p with
      | nil => exact List.isChain_pair.mpr hadj
      | cons hadj' p' =>
          simp only [SimpleGraph.Walk.support_cons] at ih ⊢
          exact List.isChain_cons_cons.mpr ⟨hadj, ih⟩

private lemma mem_vertices_of_mem_chainSym2 :
    ∀ {q : List V} {x y : V}, s(x, y) ∈ chainSym2 q → x ∈ q ∧ y ∈ q
  | [], _, _, h => by simp [chainSym2] at h
  | [_], _, _, h => by simp [chainSym2] at h
  | v₁ :: v₂ :: rest, x, y, h => by
      simp only [chainSym2, List.mem_cons] at h
      rcases h with heq | htail
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
      · obtain ⟨hx, hy⟩ := mem_vertices_of_mem_chainSym2 htail
        exact ⟨List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

private lemma chainSym2_append_nodup (u : V) :
    ∀ {q : List V}, q.Nodup → u ∉ q → (chainSym2 (q ++ [u])).Nodup
  | [], _, _ => by simp [chainSym2]
  | [a], _, _ => by simp [chainSym2]
  | a :: b :: rest, hnd, huq => by
      have ha_not : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
      have hnd' : (b :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have hu_not' : u ∉ b :: rest := fun h => huq (List.mem_cons_of_mem _ h)
      have ih := chainSym2_append_nodup u hnd' hu_not'
      simp only [List.cons_append, chainSym2, List.nodup_cons]
      refine ⟨fun hmem => ?_, ih⟩
      have ha_in : a ∈ b :: rest ++ [u] := (mem_vertices_of_mem_chainSym2 hmem).1
      rcases List.mem_append.mp ha_in with h1 | h2
      · exact ha_not h1
      · simp only [List.mem_singleton] at h2
        exact huq (h2 ▸ List.mem_cons_self)

private lemma mem_chainSym2_append_left (u : V) :
    ∀ {q : List V} {z : V}, q.Nodup → u ∉ q → s(u, z) ∈ chainSym2 (q ++ [u]) →
      ∃ q0 : List V, q = q0 ++ [z]
  | [], _, _, _, h => by simp [chainSym2] at h
  | [a], z, _, huq, h => by
      simp only [List.singleton_append, chainSym2, List.mem_singleton, Sym2.eq_iff] at h
      rcases h with ⟨hau, _⟩ | ⟨_, hza⟩
      · exact absurd (hau ▸ List.mem_singleton.2 rfl) huq
      · exact ⟨[], by simp [hza]⟩
  | a :: b :: rest, z, hnd, huq, h => by
      simp only [List.cons_append, chainSym2, List.mem_cons] at h
      rcases h with heq | htail
      · rw [Sym2.eq_iff] at heq
        rcases heq with ⟨hau, _⟩ | ⟨hub, _⟩
        · exact absurd (hau ▸ List.mem_cons_self) huq
        · exact absurd (by simp [hub]) huq
      · have hnd' : (b :: rest).Nodup := (List.nodup_cons.mp hnd).2
        have hu' : u ∉ b :: rest := fun h => huq (List.mem_cons_of_mem _ h)
        obtain ⟨q0, hq0⟩ := mem_chainSym2_append_left u hnd' hu' htail
        exact ⟨a :: q0, by simp [hq0]⟩

lemma chainSym2_nodup_of_cycle (u : V) :
    ∀ {l : List V}, l.Nodup → 3 ≤ l.length → l.head? = some u →
      (chainSym2 (l ++ [u])).Nodup := by
  intro l hnd hlen hhead
  cases l with
  | nil => simp at hlen
  | cons a rest =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst a
      cases rest with
      | nil => simp at hlen
      | cons b rest' =>
          have hrest_ne : rest' ≠ [] := by
            intro hnil
            subst hnil
            simp at hlen
          have hnd_tail : (b :: rest').Nodup := (List.nodup_cons.mp hnd).2
          have hu_notin : u ∉ b :: rest' := (List.nodup_cons.mp hnd).1
          simp only [List.cons_append, chainSym2, List.nodup_cons]
          refine ⟨fun hmem => ?_, chainSym2_append_nodup u hnd_tail hu_notin⟩
          obtain ⟨q0, hq0⟩ := mem_chainSym2_append_left u hnd_tail hu_notin hmem
          cases q0 with
          | nil =>
              have htail := congrArg List.tail hq0
              simp at htail
              exact hrest_ne htail
          | cons c q0' =>
              have hcb : c = b := by
                have := congrArg List.head? hq0
                simpa using this.symm
              rw [hcb] at hq0
              have htail : rest' = q0' ++ [b] := by
                have := congrArg List.tail hq0
                simpa using this
              have hb_notin : b ∉ rest' := (List.nodup_cons.mp hnd_tail).1
              exact hb_notin (htail ▸ by simp)

/-- Canonical simple cycle list starting at `dirEdge G e = (u₀, v₀)`:
`l = [u₀, v₀, x₂, ..., x_{m-1}]` with `l.Nodup`, `3 ≤ m`, `l.IsChain G.Adj`, and `G.Adj x_{m-1} u₀`. -/
def IsCanonCycle (e : G.edgeSet) (l : List V) : Prop :=
  l.Nodup ∧ 3 ≤ l.length ∧ l.IsChain G.Adj ∧
    (∃ rest : List V, l = (dirEdge G e).1 :: (dirEdge G e).2 :: rest) ∧
    (∃ hne : l ≠ [], G.Adj (l.getLast hne) (dirEdge G e).1)

lemma IsCanonCycle.ne_nil {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) : l ≠ [] :=
  hl.2.2.2.2.1

lemma IsCanonCycle.head_eq {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) :
    l.head? = some (dirEdge G e).1 := by
  rcases hl.2.2.2.1 with ⟨rest, rfl⟩
  rfl

lemma IsCanonCycle.closed_chain {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) :
    (l ++ [(dirEdge G e).1]).IsChain G.Adj := by
  rcases hl.2.2.2.2 with ⟨hne, hadj⟩
  have hchain : l.IsChain G.Adj := hl.2.2.1
  rw [← List.dropLast_append_getLast hne] at hchain ⊢
  rw [List.append_assoc]
  have hsplit : (l.dropLast ++ l.getLast hne :: [(dirEdge G e).1]).IsChain G.Adj :=
    List.isChain_split.mpr ⟨hchain, List.isChain_pair.mpr hadj⟩
  simpa using hsplit

/-- List of `G.edgeSet` edges along a `G.Adj`-chain of vertices. -/
def chainEdges : (l : List V) → l.IsChain G.Adj → List G.edgeSet
  | [], _ => []
  | [_], _ => []
  | x :: y :: rest, h =>
      ⟨s(x, y), G.mem_edgeSet.2 (List.isChain_cons_cons.mp h).1⟩ ::
        chainEdges (y :: rest) (List.isChain_cons_cons.mp h).2

lemma length_chainEdges : ∀ (l : List V) (h : l.IsChain G.Adj),
    (chainEdges G l h).length = l.length - 1
  | [], _ => rfl
  | [_], _ => rfl
  | _ :: y :: rest, h => by
      have ih := length_chainEdges (y :: rest) (List.isChain_cons_cons.mp h).2
      simp only [chainEdges, List.length_cons] at ih ⊢
      omega

lemma map_val_chainEdges : ∀ (l : List V) (h : l.IsChain G.Adj),
    (chainEdges G l h).map (fun e : G.edgeSet => (e : Sym2 V)) = chainSym2 l
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: rest, h => by
      have ih := map_val_chainEdges (y :: rest) (List.isChain_cons_cons.mp h).2
      change s(x, y) ::
          (chainEdges G (y :: rest) (List.isChain_cons_cons.mp h).2).map (fun e : G.edgeSet => (e : Sym2 V)) =
        s(x, y) :: chainSym2 (y :: rest)
      rw [ih]

lemma chainEdges_getElem {xs : List V} (hch : xs.IsChain G.Adj) {j : ℕ} (hj : j + 1 < xs.length) :
    ((chainEdges G xs hch)[j]'(by rw [length_chainEdges]; omega) : Sym2 V) =
      s(xs[j]'(by omega), xs[j + 1]'hj) := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a t ih =>
      cases t with
      | nil => simp at hj
      | cons b t' =>
          cases j with
          | zero => rfl
          | succ j' =>
              have hch' := (List.isChain_cons_cons.mp hch).2
              have hj' : j' + 1 < (b :: t').length := by simpa using hj
              simpa [chainEdges] using ih hch' hj'

lemma chainEdges_consecutive_share_vertex :
    ∀ {l : List V} (h : l.IsChain G.Adj) {i : ℕ} (hi : i + 1 < (chainEdges G l h).length),
      ∃ v : V,
        v ∈ ((chainEdges G l h)[i]'(by omega) : Sym2 V) ∧
        v ∈ ((chainEdges G l h)[i + 1]'(hi) : Sym2 V)
  | [], _, i, hi => by simp [chainEdges] at hi
  | [_], _, i, hi => by simp [chainEdges] at hi
  | [x, y], _, i, hi => by simp [chainEdges] at hi
  | x :: y :: z :: rest, h, 0, _ => ⟨y, by simp [chainEdges], by simp [chainEdges]⟩
  | x :: y :: z :: rest, h, i + 1, hi => by
      have hrest : (y :: z :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp h).2
      have hi' : i + 1 < (chainEdges G (y :: z :: rest) hrest).length := by
        simpa [chainEdges] using hi
      simpa [chainEdges] using chainEdges_consecutive_share_vertex hrest hi'

/-- Ordered edge list of a canonical cycle `l` through `e`. -/
noncomputable def canonCycleEdges {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) : List G.edgeSet :=
  chainEdges G (l ++ [(dirEdge G e).1]) hl.closed_chain

lemma length_canonCycleEdges {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) :
    (canonCycleEdges G hl).length = l.length := by
  unfold canonCycleEdges
  rw [length_chainEdges]
  simp

lemma nodup_canonCycleEdges {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) :
    (canonCycleEdges G hl).Nodup := by
  have hmap :
      ((canonCycleEdges G hl).map (fun x : G.edgeSet => (x : Sym2 V))).Nodup := by
    have heq : (canonCycleEdges G hl).map (fun x : G.edgeSet => (x : Sym2 V)) =
        chainSym2 (l ++ [(dirEdge G e).1]) := by
      unfold canonCycleEdges
      exact map_val_chainEdges G (l ++ [(dirEdge G e).1]) hl.closed_chain
    rw [heq]
    exact chainSym2_nodup_of_cycle (dirEdge G e).1 hl.1 hl.2.1 hl.head_eq
  exact List.Nodup.of_map (fun x : G.edgeSet => (x : Sym2 V)) hmap

lemma getElem_zero_canonCycleEdges {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l)
    (h0 : 0 < (canonCycleEdges G hl).length) :
    (canonCycleEdges G hl)[0]'h0 = e := by
  apply Subtype.ext
  have h1 := chainEdges_getElem G hl.closed_chain (j := 0) (by simp; have := hl.2.1; omega)
  rcases hl.2.2.2.1 with ⟨rest, hleq⟩
  have hl0 : (l ++ [(dirEdge G e).1])[0]'(by simp) = (dirEdge G e).1 := by
    simp [hleq]
  have hl1 : (l ++ [(dirEdge G e).1])[1]'(by simp; have := hl.2.1; omega) = (dirEdge G e).2 := by
    simp [hleq]
  change ((chainEdges G (l ++ [(dirEdge G e).1]) hl.closed_chain)[0]'(by
    rw [length_chainEdges]; simp; have := hl.2.1; omega) : Sym2 V) = (e : Sym2 V)
  rw [h1, hl0, hl1, ← dirEdge_eq G e]

lemma head?_canonCycleEdges {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) :
    (canonCycleEdges G hl).head? = some e := by
  have hlen : (canonCycleEdges G hl).length = l.length := length_canonCycleEdges G hl
  have h0 : 0 < (canonCycleEdges G hl).length := by rw [hlen]; have := hl.2.1; omega
  rw [List.head?_eq_getElem?]
  rw [List.getElem?_eq_getElem h0, getElem_zero_canonCycleEdges G hl h0]

lemma mem_canonCycleEdges_head {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) :
    e ∈ canonCycleEdges G hl :=
  List.mem_of_head? (head?_canonCycleEdges G hl)

lemma getElem_one_canonCycleEdges {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l)
    (y : V) (t : List V) (hr : l = (dirEdge G e).1 :: (dirEdge G e).2 :: y :: t)
    (h1 : 1 < (canonCycleEdges G hl).length) :
    ((canonCycleEdges G hl)[1]'h1 : Sym2 V) = s((dirEdge G e).2, y) := by
  have hce := chainEdges_getElem G hl.closed_chain (j := 1) (by simp [hr])
  have h1l : (l ++ [(dirEdge G e).1])[1]'(by simp [hr]) = (dirEdge G e).2 := by simp [hr]
  have h2l : (l ++ [(dirEdge G e).1])[2]'(by simp [hr]) = y := by simp [hr]
  exact hce.trans (by rw [h1l, h2l])

lemma getLast_canonCycleEdges_eq {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l)
    (hne : canonCycleEdges G hl ≠ []) :
    ((canonCycleEdges G hl).getLast hne : Sym2 V) =
      s(l.getLast hl.ne_nil, (dirEdge G e).1) := by
  have hlen : (canonCycleEdges G hl).length = l.length := length_canonCycleEdges G hl
  have h3 : 3 ≤ l.length := hl.2.1
  have hj : (l.length - 1) + 1 < (l ++ [(dirEdge G e).1]).length := by simp; omega
  have hce := chainEdges_getElem G hl.closed_chain hj
  have h_left : (l ++ [(dirEdge G e).1])[l.length - 1]'(by simp) = l.getLast hl.ne_nil := by
    rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
  have h_right : (l ++ [(dirEdge G e).1])[(l.length - 1) + 1]'hj = (dirEdge G e).1 := by
    have heq : (l.length - 1) + 1 = l.length := by omega
    simp only [heq]
    simp
  have hidx : (canonCycleEdges G hl).length - 1 = l.length - 1 := by rw [hlen]
  rw [List.getLast_eq_getElem]
  have helem_eq :
      ((canonCycleEdges G hl)[(canonCycleEdges G hl).length - 1]'(by
        have := List.length_pos_of_ne_nil hne; omega) : Sym2 V) =
      ((chainEdges G (l ++ [(dirEdge G e).1]) hl.closed_chain)[l.length - 1]'(by
        rw [length_chainEdges]; simp; omega) : Sym2 V) := by
    unfold canonCycleEdges
    have hidx_eq : (k : ℕ) → (hk : k < (chainEdges G (l ++ [(dirEdge G e).1]) hl.closed_chain).length) →
        k = l.length - 1 →
        ((chainEdges G (l ++ [(dirEdge G e).1]) hl.closed_chain)[k]'hk : Sym2 V) =
        ((chainEdges G (l ++ [(dirEdge G e).1]) hl.closed_chain)[l.length - 1]'(by
          rw [length_chainEdges]; simp; omega) : Sym2 V) := by
      intro k hk hke
      subst hke
      rfl
    exact hidx_eq _ _ hidx
  rw [helem_eq, hce, h_left, h_right]

lemma getLast_canonCycleEdges_shares_vertex {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l)
    (hne : canonCycleEdges G hl ≠ []) :
    (dirEdge G e).1 ∈ ((canonCycleEdges G hl).getLast hne : Sym2 V) ∧
    (dirEdge G e).1 ∈ (e : Sym2 V) := by
  rw [getLast_canonCycleEdges_eq G hl hne, dirEdge_eq G e]
  exact ⟨by simp, by simp⟩

/-- Finite set of edges of a canonical cycle. -/
noncomputable def canonCycleEdgeFinset {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) :
    Finset G.edgeSet := by
  classical
  exact (canonCycleEdges G hl).toFinset

lemma card_canonCycleEdgeFinset {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) :
    (canonCycleEdgeFinset G hl).card = l.length := by
  classical
  unfold canonCycleEdgeFinset
  rw [List.toFinset_card_of_nodup (nodup_canonCycleEdges G hl), length_canonCycleEdges]

lemma mem_canonCycleEdgeFinset_iff {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l)
    (e' : G.edgeSet) :
    e' ∈ canonCycleEdgeFinset G hl ↔ (e' : Sym2 V) ∈ chainSym2 (l ++ [(dirEdge G e).1]) := by
  classical
  unfold canonCycleEdgeFinset
  rw [List.mem_toFinset]
  have hmap_eq : (canonCycleEdges G hl).map (fun x : G.edgeSet => (x : Sym2 V)) =
      chainSym2 (l ++ [(dirEdge G e).1]) :=
    map_val_chainEdges G (l ++ [(dirEdge G e).1]) hl.closed_chain
  constructor
  · intro he'
    rw [← hmap_eq]
    exact List.mem_map_of_mem he'
  · intro hs
    rw [← hmap_eq] at hs
    rcases List.mem_map.mp hs with ⟨x, hx, hval⟩
    have : x = e' := Subtype.ext hval
    exact this ▸ hx

section Extraction

private lemma walk_cycle_mem_edges_rotate_helper {u v : V} (p : G.Walk u u)
    (hp : p.IsCycle) (hmem : s(u, v) ∈ p.edges) :
    v = p.snd ∨ v = p.penultimate := by
  have hcons := p.cons_tail_eq hp.not_nil
  have hedg : p.edges = s(u, p.snd) :: p.tail.edges := by
    conv_lhs => rw [← hcons]
    simp [SimpleGraph.Walk.edges_cons]
  rw [hedg, List.mem_cons] at hmem
  rcases hmem with heq | htail
  · rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, h1⟩ | ⟨h2, _⟩
    · exact Or.inl h1
    · exact absurd h2 (p.adj_snd hp.not_nil).ne
  · right
    have htail_path : p.tail.IsPath := hp.isPath_tail
    have hmem' : s(u, v) ∈ p.tail.edges := htail
    have hv : v = p.tail.penultimate := htail_path.eq_penultimate_of_mem_edges hmem'
    have htail_not_nil : ¬ p.tail.Nil := by
      intro hnil
      rw [SimpleGraph.Walk.edges_eq_nil.mpr hnil] at hmem'
      simp at hmem'
    have hpen : p.penultimate = p.tail.penultimate := by
      conv_lhs => rw [← hcons]
      exact SimpleGraph.Walk.penultimate_cons_of_not_nil (p.adj_snd hp.not_nil) p.tail htail_not_nil
    exact hv.trans hpen.symm

/-- Every simple cycle `p : G.Walk w w` passing through `e` yields a canonical cycle `l`
with `IsCanonCycle G e l`, `l.length = p.length`, and identical edge set. -/
lemma exists_canonCycle_of_isCycle [DecidableEq V] {w : V} (p : G.Walk w w) (hp : p.IsCycle)
    (e : G.edgeSet) (he : (e : Sym2 V) ∈ p.edges) :
    ∃ (l : List V) (hl : IsCanonCycle G e l),
      l.length = p.length ∧
      ∀ e' : G.edgeSet, e' ∈ canonCycleEdgeFinset G hl ↔ (e' : Sym2 V) ∈ p.edges := by
  let u₀ := (dirEdge G e).1
  let v₀ := (dirEdge G e).2
  have he_eq : (e : Sym2 V) = s(u₀, v₀) := dirEdge_eq G e
  have he_rot : s(u₀, v₀) ∈ p.edges := he_eq ▸ he
  have hu₀_mem : u₀ ∈ p.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges p he_rot
  let p₁ : G.Walk u₀ u₀ := p.rotate u₀ hu₀_mem
  have hp₁ : p₁.IsCycle := hp.rotate hu₀_mem
  have hp₁_len : p₁.length = p.length := SimpleGraph.Walk.length_rotate p u₀ hu₀_mem
  have hp₁_edges : ∀ s : Sym2 V, s ∈ p₁.edges ↔ s ∈ p.edges := fun s =>
    (SimpleGraph.Walk.rotate_edges p u₀ hu₀_mem).mem_iff
  have he_p₁ : s(u₀, v₀) ∈ p₁.edges := (hp₁_edges _).2 he_rot
  let p₂ : G.Walk u₀ u₀ := if p₁.snd = v₀ then p₁ else p₁.reverse
  have hp₂ : p₂.IsCycle := by
    dsimp [p₂]
    split_ifs
    · exact hp₁
    · exact hp₁.reverse
  have hp₂_len : p₂.length = p.length := by
    dsimp [p₂]
    split_ifs
    · exact hp₁_len
    · simpa [SimpleGraph.Walk.length_reverse] using hp₁_len
  have hp₂_edges : ∀ s : Sym2 V, s ∈ p₂.edges ↔ s ∈ p.edges := by
    intro s
    dsimp [p₂]
    split_ifs
    · exact hp₁_edges s
    · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
      exact hp₁_edges s
  have hp₂_snd : p₂.snd = v₀ := by
    rcases walk_cycle_mem_edges_rotate_helper G p₁ hp₁ he_p₁ with hsnd | hpen
    · dsimp [p₂]
      simp [hsnd.symm]
    · dsimp [p₂]
      split_ifs with h
      · exact h
      · rw [SimpleGraph.Walk.snd_reverse]
        exact hpen.symm
  let l : List V := p₂.support.dropLast
  have hl_concat : l ++ [u₀] = p₂.support := SimpleGraph.Walk.dropLast_support_concat p₂
  have hl_len : l.length = p.length := by
    have hsup := p₂.length_support
    have h1 := congrArg List.length hl_concat
    simp only [List.length_append, List.length_singleton] at h1
    omega
  have hl_nd : l.Nodup := hp₂.nodup_dropLast_support
  have hl_3 : 3 ≤ l.length := by
    rw [hl_len, ← hp₂_len]
    exact hp₂.three_le_length
  have hchain_all : (l ++ [u₀]).IsChain G.Adj := by
    rw [hl_concat]
    exact isChain_adj_support G p₂
  have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hsplit_chain : (l.dropLast ++ l.getLast hne :: [u₀]).IsChain G.Adj := by
    have hrew : l.dropLast ++ l.getLast hne :: [u₀] = l ++ [u₀] := by
      simpa [List.append_assoc] using congrArg (· ++ [u₀]) (List.dropLast_append_getLast hne)
    rw [hrew]
    exact hchain_all
  have hl_chain : l.IsChain G.Adj := by
    simpa [List.dropLast_append_getLast hne] using (List.isChain_split.mp hsplit_chain).1
  have hl_last_adj : ∃ hne : l ≠ [], G.Adj (l.getLast hne) u₀ :=
    ⟨hne, List.isChain_pair.mp (List.isChain_split.mp hsplit_chain).2⟩
  have hl_prefix : ∃ rest : List V, l = u₀ :: v₀ :: rest := by
    have hsup0 : p₂.support[0]'(by rw [p₂.length_support]; omega) = u₀ := by
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem p₂ (by omega)]
      exact SimpleGraph.Walk.getVert_zero p₂
    have hsup1 : p₂.support[1]'(by rw [p₂.length_support]; omega) = v₀ := by
      rw [← SimpleGraph.Walk.getVert_eq_support_getElem p₂ (by omega)]
      exact hp₂_snd
    have hl0 : l[0]'(by omega) = u₀ := by
      have h : (l ++ [u₀])[0]'(by simp) = l[0]'(by omega) :=
        List.getElem_append_left (by omega)
      simp only [hl_concat] at h
      exact h.symm.trans hsup0
    have hl1 : l[1]'(by omega) = v₀ := by
      have h : (l ++ [u₀])[1]'(by simp; omega) = l[1]'(by omega) :=
        List.getElem_append_left (by omega)
      simp only [hl_concat] at h
      exact h.symm.trans hsup1
    refine ⟨l.drop 2, ?_⟩
    rcases List.exists_cons_of_ne_nil hne with ⟨a, t, hat⟩
    have ht_ne : t ≠ [] := by
      intro hnil; subst hnil; simp [hat] at hl_3
    rcases List.exists_cons_of_ne_nil ht_ne with ⟨b, rest', hbt⟩
    have hlab : l = a :: b :: rest' := by rw [hat, hbt]
    have ha : a = u₀ := by simpa [hlab] using hl0
    have hb : b = v₀ := by simpa [hlab] using hl1
    rw [hlab, ha, hb]
    simp
  have hl : IsCanonCycle G e l := ⟨hl_nd, hl_3, hl_chain, hl_prefix, hl_last_adj⟩
  refine ⟨l, hl, hl_len, fun e' => ?_⟩
  rw [mem_canonCycleEdgeFinset_iff, hl_concat, chainSym2_support_eq_edges]
  exact hp₂_edges (e' : Sym2 V)

end Extraction

section Alternation

private lemma alt_list_helper {C : Type*} (ψ : G.edgeSet → C) (c₁ c₂ : C) :
    ∀ (xs : List G.edgeSet) (hne : xs ≠ []),
      (∀ x ∈ xs, ψ x = c₁ ∨ ψ x = c₂) →
      (∀ {i : ℕ} (hi : i + 1 < xs.length), ψ (xs[i]'(by omega)) ≠ ψ (xs[i + 1]'hi)) →
      (∀ x ∈ evenSublist xs, ψ x = ψ (xs[0]'(List.length_pos_of_ne_nil hne))) ∧
      (∀ x ∈ oddSublist xs, ψ x ≠ ψ (xs[0]'(List.length_pos_of_ne_nil hne)))
  | [], hne, _, _ => absurd rfl hne
  | [x₀], _, _, _ => by
      simp [evenSublist, oddSublist]
  | [x₀, x₁], _, _, hdiff => by
      have h01 : ψ x₀ ≠ ψ x₁ := hdiff (i := 0) (by simp)
      simp only [evenSublist, oddSublist, List.mem_singleton]
      exact ⟨fun x hx => hx ▸ rfl, fun x hx => hx ▸ h01.symm⟩
  | x₀ :: x₁ :: x₂ :: rest, _, hcol, hdiff => by
      have h01 : ψ x₀ ≠ ψ x₁ := hdiff (i := 0) (by simp)
      have h12 : ψ x₁ ≠ ψ x₂ := hdiff (i := 1) (by simp)
      have hc0 := hcol x₀ (by simp)
      have hc1 := hcol x₁ (by simp)
      have hc2 := hcol x₂ (by simp)
      have h02 : ψ x₂ = ψ x₀ := by
        rcases hc0 with h0 | h0 <;> rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;>
          simp_all
      have hcol' : ∀ x ∈ x₂ :: rest, ψ x = c₁ ∨ ψ x = c₂ := fun x hx =>
        hcol x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
      have hdiff' : ∀ {i : ℕ} (hi : i + 1 < (x₂ :: rest).length),
          ψ ((x₂ :: rest)[i]'(by omega)) ≠ ψ ((x₂ :: rest)[i + 1]'hi) := by
        intro i hi
        have hi2 : (i + 2) + 1 < (x₀ :: x₁ :: x₂ :: rest).length := by
          simpa using Nat.add_lt_add_right (Nat.add_lt_add_right hi 1) 1
        simpa using hdiff (i := i + 2) hi2
      obtain ⟨ihe, iho⟩ := alt_list_helper ψ c₁ c₂ (x₂ :: rest) (List.cons_ne_nil _ _) hcol' hdiff'
      simp only [evenSublist, oddSublist, List.mem_cons]
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · rcases hx with rfl | hx'
        · rfl
        · exact (ihe x hx').trans h02
      · rcases hx with rfl | hx'
        · exact h01.symm
        · exact fun h => iho x hx' (h.trans h02.symm)

/-- For any proper coloring `ψ : G.edgeSet → C` on `canonCycleEdgeFinset G hl`, if every edge
of the cycle uses one of two colors `{c₁, c₂}`, then `l.length` is even and the cycle edges
strictly alternate between `c₁` and `c₂`. -/
lemma canonCycle_bichromatic_even_alternating {C : Type*} {e : G.edgeSet} {l : List V}
    (hl : IsCanonCycle G e l) (ψ : G.edgeSet → C)
    (hprop : ∀ e₁ ∈ canonCycleEdgeFinset G hl, ∀ e₂ ∈ canonCycleEdgeFinset G hl,
      e₁ ≠ e₂ → (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → ψ e₁ ≠ ψ e₂)
    (c₁ c₂ : C)
    (hbich : ∀ e' ∈ canonCycleEdgeFinset G hl, ψ e' = c₁ ∨ ψ e' = c₂) :
    ∃ h : ℕ, 2 ≤ h ∧ l.length = 2 * h ∧
      ((∀ e' ∈ evenSublist (canonCycleEdges G hl), ψ e' = c₁) ∧
       (∀ e' ∈ oddSublist (canonCycleEdges G hl), ψ e' = c₂) ∨
       (∀ e' ∈ evenSublist (canonCycleEdges G hl), ψ e' = c₂) ∧
       (∀ e' ∈ oddSublist (canonCycleEdges G hl), ψ e' = c₁)) := by
  classical
  let es := canonCycleEdges G hl
  have hnd : es.Nodup := nodup_canonCycleEdges G hl
  have hlen3 : 3 ≤ es.length := by rw [length_canonCycleEdges]; exact hl.2.1
  have hne : es ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmem_fin : ∀ x ∈ es, x ∈ canonCycleEdgeFinset G hl := fun x hx => by
    unfold canonCycleEdgeFinset
    exact List.mem_toFinset.2 hx
  have hcol_es : ∀ x ∈ es, ψ x = c₁ ∨ ψ x = c₂ := fun x hx => hbich x (hmem_fin x hx)
  have hshare : ∀ {i : ℕ} (hi : i + 1 < es.length),
      ψ (es[i]'(by omega)) ≠ ψ (es[i + 1]'hi) := by
    intro i hi
    obtain ⟨v, hv1, hv2⟩ := chainEdges_consecutive_share_vertex G hl.closed_chain hi
    have hmem1 : es[i]'(by omega) ∈ canonCycleEdgeFinset G hl := hmem_fin _ (List.getElem_mem _)
    have hmem2 : es[i + 1]'hi ∈ canonCycleEdgeFinset G hl := hmem_fin _ (List.getElem_mem _)
    have hne_idx : (es[i]'(by omega)) ≠ (es[i + 1]'hi) := by
      intro heq
      have hfeq : (⟨i, by omega⟩ : Fin es.length) = ⟨i + 1, hi⟩ :=
        (List.nodup_iff_injective_getElem.1 hnd) heq
      simp at hfeq
    exact hprop _ hmem1 _ hmem2 hne_idx ⟨v, hv1, hv2⟩
  obtain ⟨heven, hodd⟩ := alt_list_helper G ψ c₁ c₂ es hne hcol_es hshare
  have heven_len : es.length % 2 = 0 := by
    by_contra hnot
    have hodd_len : es.length % 2 = 1 := by omega
    have hlast_mem_even := getLast_mem_evenSublist_of_odd hne hodd_len
    have hlast_eq : ψ (es.getLast hne) = ψ (es[0]'(List.length_pos_of_ne_nil hne)) :=
      heven _ hlast_mem_even
    obtain ⟨v_sh1, v_sh2⟩ := getLast_canonCycleEdges_shares_vertex G hl hne
    have h0_eq_e : es[0]'(List.length_pos_of_ne_nil hne) = e :=
      getElem_zero_canonCycleEdges G hl (List.length_pos_of_ne_nil hne)
    have hlast_ne_e : es.getLast hne ≠ e := by
      rw [← h0_eq_e, List.getLast_eq_getElem]
      intro heq
      have hfeq : (⟨es.length - 1, by omega⟩ : Fin es.length) =
          ⟨0, List.length_pos_of_ne_nil hne⟩ :=
        (List.nodup_iff_injective_getElem.1 hnd) heq
      simp at hfeq
      omega
    have hdiff_last := hprop (es.getLast hne) (hmem_fin _ (List.getLast_mem hne))
      e (hmem_fin _ (mem_canonCycleEdges_head G hl)) hlast_ne_e
      ⟨(dirEdge G e).1, v_sh1, v_sh2⟩
    rw [← h0_eq_e] at hdiff_last
    exact hdiff_last hlast_eq
  let h := es.length / 2
  have hh2 : 2 ≤ h := by omega
  have hlen_eq : l.length = 2 * h := by
    rw [← length_canonCycleEdges G hl]
    change es.length = 2 * (es.length / 2)
    omega
  refine ⟨h, hh2, hlen_eq, ?_⟩
  rcases hcol_es (es[0]'(List.length_pos_of_ne_nil hne)) (List.getElem_mem _) with hc0 | hc0
  · left
    refine ⟨fun x hx => (heven x hx).trans hc0, fun x hx => ?_⟩
    rcases hcol_es x ((oddSublist_sublist es).subset hx) with hx1 | hx2
    · exact absurd (hx1.trans hc0.symm) (hodd x hx)
    · exact hx2
  · right
    refine ⟨fun x hx => (heven x hx).trans hc0, fun x hx => ?_⟩
    rcases hcol_es x ((oddSublist_sublist es).subset hx) with hx1 | hx2
    · exact hx1
    · exact absurd (hx2.trans hc0.symm) (hodd x hx)

end Alternation

section Counting

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- All edges of `G` distinct from `e` that share a vertex with `e`. -/
noncomputable def incidentEdges (e : G.edgeSet) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e' : G.edgeSet =>
    e' ≠ e ∧ ∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma exists_other_endpoint (u : V) (e' : G.edgeSet) (hu : u ∈ (e' : Sym2 V)) :
    ∃ w : V, G.Adj u w ∧ (e' : Sym2 V) = s(u, w) := by
  rcases e' with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ a b =>
      simp only [Sym2.mem_iff] at hu
      rcases hu with rfl | rfl
      · exact ⟨b, G.mem_edgeSet.1 hz, rfl⟩
      · exact ⟨a, (G.mem_edgeSet.1 hz).symm, Sym2.eq_swap⟩

private lemma card_edges_at_vertex_le (u : V) {D : ℕ} (hdeg : G.maxDegree ≤ D) :
    (Finset.univ.filter fun e' : G.edgeSet => u ∈ (e' : Sym2 V)).card ≤ D := by
  classical
  let f : G.edgeSet → V := fun e' =>
    if h : u ∈ (e' : Sym2 V) then Classical.choose (exists_other_endpoint G u e' h) else u
  have hinj : Set.InjOn f (Finset.univ.filter fun e' : G.edgeSet => u ∈ (e' : Sym2 V)) := by
    intro e₁ he₁ e₂ he₂ hfeq
    rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    have h₁ : u ∈ (e₁ : Sym2 V) := he₁.2
    have h₂ : u ∈ (e₂ : Sym2 V) := he₂.2
    have hspec₁ := (Classical.choose_spec (exists_other_endpoint G u e₁ h₁)).2
    have hspec₂ := (Classical.choose_spec (exists_other_endpoint G u e₂ h₂)).2
    have hf1 : f e₁ = Classical.choose (exists_other_endpoint G u e₁ h₁) := by simp [f, h₁]
    have hf2 : f e₂ = Classical.choose (exists_other_endpoint G u e₂ h₂) := by simp [f, h₂]
    rw [hf1, hf2] at hfeq
    exact Subtype.ext (by rw [hspec₁, hspec₂, hfeq])
  have hmaps : Set.MapsTo f (Finset.univ.filter fun e' : G.edgeSet => u ∈ (e' : Sym2 V))
      (G.neighborFinset u) := by
    intro e' he'
    rw [Finset.mem_coe, Finset.mem_filter] at he'
    have hu : u ∈ (e' : Sym2 V) := he'.2
    have hadj := (Classical.choose_spec (exists_other_endpoint G u e' hu)).1
    have hfeq : f e' = Classical.choose (exists_other_endpoint G u e' hu) := by simp [f, hu]
    rw [Finset.mem_coe, G.mem_neighborFinset, hfeq]
    exact hadj
  calc
    (Finset.univ.filter fun e' : G.edgeSet => u ∈ (e' : Sym2 V)).card
      ≤ (G.neighborFinset u).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = G.degree u := G.card_neighborFinset_eq_degree (v := u)
    _ ≤ G.maxDegree := G.degree_le_maxDegree u
    _ ≤ D := hdeg

lemma card_incidentEdges_le (e : G.edgeSet) {D : ℕ} (hdeg : G.maxDegree ≤ D) :
    (incidentEdges G e).card ≤ 2 * D := by
  classical
  have hsub : incidentEdges G e ⊆
      (Finset.univ.filter fun e' : G.edgeSet => (dirEdge G e).1 ∈ (e' : Sym2 V)) ∪
      (Finset.univ.filter fun e' : G.edgeSet => (dirEdge G e).2 ∈ (e' : Sym2 V)) := by
    intro e' he'
    rw [incidentEdges, Finset.mem_filter] at he'
    rcases he'.2.2 with ⟨v, hve, hve'⟩
    rw [dirEdge_eq G e, Sym2.mem_iff] at hve
    rcases hve with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hve'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hve'⟩)
  calc
    (incidentEdges G e).card
      ≤ ((Finset.univ.filter fun e' : G.edgeSet => (dirEdge G e).1 ∈ (e' : Sym2 V)) ∪
          (Finset.univ.filter fun e' : G.edgeSet => (dirEdge G e).2 ∈ (e' : Sym2 V))).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun e' : G.edgeSet => (dirEdge G e).1 ∈ (e' : Sym2 V)).card +
          (Finset.univ.filter fun e' : G.edgeSet => (dirEdge G e).2 ∈ (e' : Sym2 V)).card :=
        Finset.card_union_le _ _
    _ ≤ D + D := Nat.add_le_add (card_edges_at_vertex_le G _ hdeg) (card_edges_at_vertex_le G _ hdeg)
    _ = 2 * D := by ring

/-- Finset of all `G.Adj`-chains of length `m + 1` starting at `w`. -/
noncomputable def chainsOfLen (w : V) (m : ℕ) : Finset { l : List V // l.Nodup } := by
  classical
  exact Finset.univ.filter fun l =>
    l.1.head? = some w ∧ l.1.length = m + 1 ∧ l.1.IsChain G.Adj

lemma card_chainsOfLen_le {D : ℕ} (hdeg : G.maxDegree ≤ D) :
    ∀ (m : ℕ) (w : V), (chainsOfLen G w m).card ≤ D ^ m
  | 0, w => by
      classical
      have hsub : chainsOfLen G w 0 ⊆ {⟨[w], by simp⟩} := by
        intro l hl
        rw [chainsOfLen, Finset.mem_filter] at hl
        rcases hl.2 with ⟨hhd, hlen, _⟩
        cases hl1 : l.1 with
        | nil => simp [hl1] at hlen
        | cons a t =>
            have htnil : t = [] := by
              have : (a :: t).length = 1 := hl1 ▸ hlen
              simpa using this
            subst htnil
            simp only [hl1, List.head?_cons, Option.some.injEq] at hhd
            subst a
            rw [Finset.mem_singleton]
            exact Subtype.ext hl1
      calc
        (chainsOfLen G w 0).card ≤ ({⟨[w], by simp⟩} : Finset { l : List V // l.Nodup }).card :=
          Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ = D ^ 0 := (pow_zero D).symm
  | m + 1, w => by
      classical
      let stepFinset : Finset { l : List V // l.Nodup } :=
        (G.neighborFinset w).biUnion fun y =>
          (chainsOfLen G y m).image fun r =>
            ⟨if h : w ∈ r.1 then r.1 else w :: r.1, by
              split_ifs with h
              · exact r.2
              · exact List.nodup_cons.mpr ⟨h, r.2⟩⟩
      have hsub : chainsOfLen G w (m + 1) ⊆ stepFinset := by
        intro l hl
        rw [chainsOfLen, Finset.mem_filter] at hl
        rcases hl.2 with ⟨hhd, hlen, hch⟩
        cases hl1 : l.1 with
        | nil => simp [hl1] at hlen
        | cons a rest =>
            simp only [hl1, List.head?_cons, Option.some.injEq] at hhd
            subst a
            cases rest with
            | nil => simp [hl1] at hlen
            | cons y rest' =>
                have hnd_l : (w :: y :: rest').Nodup := hl1 ▸ l.2
                have hw_not : w ∉ y :: rest' := (List.nodup_cons.mp hnd_l).1
                have hnd_r : (y :: rest').Nodup := (List.nodup_cons.mp hnd_l).2
                have hch_l : (w :: y :: rest').IsChain G.Adj := hl1 ▸ hch
                have hadj : G.Adj w y := (List.isChain_cons_cons.mp hch_l).1
                have hch_r : (y :: rest').IsChain G.Adj := (List.isChain_cons_cons.mp hch_l).2
                have hlen_r : (y :: rest').length = m + 1 := by
                  have : (w :: y :: rest').length = m + 2 := hl1 ▸ hlen
                  simpa using this
                have hr_mem : (⟨y :: rest', hnd_r⟩ : { l : List V // l.Nodup }) ∈ chainsOfLen G y m := by
                  rw [chainsOfLen, Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, rfl, hlen_r, hch_r⟩
                rw [Finset.mem_biUnion]
                refine ⟨y, (G.mem_neighborFinset w y).2 hadj,
                  Finset.mem_image.2 ⟨⟨y :: rest', hnd_r⟩, hr_mem, ?_⟩⟩
                apply Subtype.ext
                simp [hw_not, hl1]
      have hdeg_w : (G.neighborFinset w).card ≤ D := by
        rw [G.card_neighborFinset_eq_degree]
        exact le_trans (G.degree_le_maxDegree w) hdeg
      calc
        (chainsOfLen G w (m + 1)).card ≤ stepFinset.card := Finset.card_le_card hsub
        _ ≤ ∑ y ∈ G.neighborFinset w, ((chainsOfLen G y m).image _).card := Finset.card_biUnion_le
        _ ≤ ∑ y ∈ G.neighborFinset w, (chainsOfLen G y m).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ _y ∈ G.neighborFinset w, D ^ m :=
            Finset.sum_le_sum fun y _ => card_chainsOfLen_le hdeg m y
        _ = (G.neighborFinset w).card * D ^ m := by simp
        _ ≤ D * D ^ m := Nat.mul_le_mul_right _ hdeg_w
        _ = D ^ (m + 1) := (pow_succ' D m).symm

/-- Canonical cycles through `e` of exact length `k`. -/
noncomputable def canonCyclesOfLen (e : G.edgeSet) (k : ℕ) : Finset { l : List V // l.Nodup } := by
  classical
  exact Finset.univ.filter fun l => IsCanonCycle G e l.1 ∧ l.1.length = k

lemma card_canonCyclesOfLen_le (e : G.edgeSet) {k D : ℕ} (hk : 2 ≤ k) (hdeg : G.maxDegree ≤ D) :
    (canonCyclesOfLen G e k).card ≤ D ^ (k - 2) := by
  classical
  let f : { l : List V // l.Nodup } → { l : List V // l.Nodup } := fun l =>
    ⟨l.1.tail, l.2.tail⟩
  have hinj : Set.InjOn f (canonCyclesOfLen G e k) := by
    intro l₁ hl₁ l₂ hl₂ hfeq
    rw [Finset.mem_coe, canonCyclesOfLen, Finset.mem_filter] at hl₁ hl₂
    rcases hl₁.2.1.2.2.2.1 with ⟨r₁, hr₁⟩
    rcases hl₂.2.1.2.2.2.1 with ⟨r₂, hr₂⟩
    have htail : l₁.1.tail = l₂.1.tail := congrArg Subtype.val hfeq
    apply Subtype.ext
    rw [hr₁, hr₂]
    have hr_eq : (dirEdge G e).2 :: r₁ = (dirEdge G e).2 :: r₂ := by
      simpa [hr₁, hr₂] using htail
    simp [hr_eq]
  have hmaps : Set.MapsTo f (canonCyclesOfLen G e k) (chainsOfLen G (dirEdge G e).2 (k - 2)) := by
    intro l hl
    rw [Finset.mem_coe, canonCyclesOfLen, Finset.mem_filter] at hl
    rcases hl.2 with ⟨hc, hlen⟩
    rcases hc.2.2.2.1 with ⟨rest, hr⟩
    have hch : ((dirEdge G e).2 :: rest).IsChain G.Adj := by
      have h := hc.2.2.1
      rw [hr] at h
      exact (List.isChain_cons_cons.mp h).2
    have hlen_tail : l.1.tail.length = (k - 2) + 1 := by
      rw [hr] at hlen ⊢
      simp only [List.length_cons, List.tail_cons] at hlen ⊢
      omega
    rw [Finset.mem_coe, chainsOfLen, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, hlen_tail, ?_⟩
    · simp [f, hr]
    · simpa [f, hr] using hch
  exact (Finset.card_le_card_of_injOn f hmaps hinj).trans (card_chainsOfLen_le G hdeg (k - 2) _)

/-- Predicate for chains alternating between arbitrary `G`-edges (`false`) and `φ₀`-color-`a` edges (`true`). -/
def IsAltOldChain {Q₀ : ℕ} (φ₀ : G.edgeSet → Fin Q₀) (a : Fin Q₀) : Bool → List V → Prop
  | _, [] => True
  | _, [_] => True
  | true, x :: y :: rest =>
      (∃ h : G.Adj x y, φ₀ ⟨s(x, y), G.mem_edgeSet.2 h⟩ = a) ∧ IsAltOldChain φ₀ a false (y :: rest)
  | false, x :: y :: rest =>
      G.Adj x y ∧ IsAltOldChain φ₀ a true (y :: rest)

noncomputable def altChains {Q₀ : ℕ} (φ₀ : G.edgeSet → Fin Q₀) (a : Fin Q₀)
    (b : Bool) (w : V) (m : ℕ) : Finset { l : List V // l.Nodup } := by
  classical
  exact Finset.univ.filter fun l =>
    l.1.head? = some w ∧ l.1.length = m + 1 ∧ IsAltOldChain G φ₀ a b l.1

def altBound (D : ℕ) : Bool → ℕ → ℕ
  | _, 0 => 1
  | true, m + 1 => altBound D false m
  | false, m + 1 => D * altBound D true m

lemma altBound_false_two_mul (D : ℕ) : ∀ t : ℕ, altBound D false (2 * t) = D ^ t
  | 0 => rfl
  | t + 1 => by
      have h : 2 * (t + 1) = (2 * t + 1) + 1 := by omega
      rw [h, altBound, altBound, altBound_false_two_mul D t, pow_succ']

lemma card_altChains_le {Q₀ D : ℕ} (φ₀ : G.edgeSet → Fin Q₀)
    (hprop : SpecGate.IsProperEdgeColoring G Q₀ φ₀) (hdeg : G.maxDegree ≤ D) (a : Fin Q₀) :
    ∀ (m : ℕ) (b : Bool) (w : V), (altChains G φ₀ a b w m).card ≤ altBound D b m
  | 0, b, w => by
      classical
      have hsub : altChains G φ₀ a b w 0 ⊆ {⟨[w], by simp⟩} := by
        intro l hl
        rw [altChains, Finset.mem_filter] at hl
        rcases hl.2 with ⟨hhd, hlen, _⟩
        cases hl1 : l.1 with
        | nil => simp [hl1] at hlen
        | cons c t =>
            have htnil : t = [] := by
              have : (c :: t).length = 1 := hl1 ▸ hlen
              simpa using this
            subst htnil
            simp only [hl1, List.head?_cons, Option.some.injEq] at hhd
            subst c
            rw [Finset.mem_singleton]
            exact Subtype.ext hl1
      calc
        (altChains G φ₀ a b w 0).card ≤ ({⟨[w], by simp⟩} : Finset { l : List V // l.Nodup }).card :=
          Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
        _ = altBound D b 0 := rfl
  | m + 1, false, w => by
      classical
      let stepFinset : Finset { l : List V // l.Nodup } :=
        (G.neighborFinset w).biUnion fun y =>
          (altChains G φ₀ a true y m).image fun r =>
            ⟨if h : w ∈ r.1 then r.1 else w :: r.1, by
              split_ifs with h
              · exact r.2
              · exact List.nodup_cons.mpr ⟨h, r.2⟩⟩
      have hsub : altChains G φ₀ a false w (m + 1) ⊆ stepFinset := by
        intro l hl
        rw [altChains, Finset.mem_filter] at hl
        rcases hl.2 with ⟨hhd, hlen, halt⟩
        cases hl1 : l.1 with
        | nil => simp [hl1] at hlen
        | cons c rest =>
            simp only [hl1, List.head?_cons, Option.some.injEq] at hhd
            subst c
            cases rest with
            | nil => simp [hl1] at hlen
            | cons y rest' =>
                have hnd_l : (w :: y :: rest').Nodup := hl1 ▸ l.2
                have hw_not : w ∉ y :: rest' := (List.nodup_cons.mp hnd_l).1
                have hnd_r : (y :: rest').Nodup := (List.nodup_cons.mp hnd_l).2
                have halt_l : IsAltOldChain G φ₀ a false (w :: y :: rest') := hl1 ▸ halt
                rcases halt_l with ⟨hadj, halt_r⟩
                have hlen_r : (y :: rest').length = m + 1 := by
                  have : (w :: y :: rest').length = m + 2 := hl1 ▸ hlen
                  simpa using this
                have hr_mem : (⟨y :: rest', hnd_r⟩ : { l : List V // l.Nodup }) ∈ altChains G φ₀ a true y m := by
                  rw [altChains, Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, rfl, hlen_r, halt_r⟩
                rw [Finset.mem_biUnion]
                refine ⟨y, (G.mem_neighborFinset w y).2 hadj,
                  Finset.mem_image.2 ⟨⟨y :: rest', hnd_r⟩, hr_mem, ?_⟩⟩
                apply Subtype.ext
                simp [hw_not, hl1]
      have hdeg_w : (G.neighborFinset w).card ≤ D := by
        rw [G.card_neighborFinset_eq_degree]
        exact le_trans (G.degree_le_maxDegree w) hdeg
      calc
        (altChains G φ₀ a false w (m + 1)).card ≤ stepFinset.card := Finset.card_le_card hsub
        _ ≤ ∑ y ∈ G.neighborFinset w, ((altChains G φ₀ a true y m).image _).card := Finset.card_biUnion_le
        _ ≤ ∑ y ∈ G.neighborFinset w, (altChains G φ₀ a true y m).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ _y ∈ G.neighborFinset w, altBound D true m :=
            Finset.sum_le_sum fun y _ => card_altChains_le φ₀ hprop hdeg a m true y
        _ = (G.neighborFinset w).card * altBound D true m := by simp
        _ ≤ D * altBound D true m := Nat.mul_le_mul_right _ hdeg_w
        _ = altBound D false (m + 1) := rfl
  | m + 1, true, w => by
      classical
      by_cases hex : ∃ y₀ : V, ∃ h : G.Adj w y₀, φ₀ ⟨s(w, y₀), G.mem_edgeSet.2 h⟩ = a
      · rcases hex with ⟨y₀, hy₀, hcol₀⟩
        let f : { l : List V // l.Nodup } → { l : List V // l.Nodup } := fun l => ⟨l.1.tail, l.2.tail⟩
        have hy_uniq : ∀ {y : V} (hy : G.Adj w y), φ₀ ⟨s(w, y), G.mem_edgeSet.2 hy⟩ = a → y = y₀ := by
          intro y hy hcol
          by_contra hne
          let e₁ : G.edgeSet := ⟨s(w, y), G.mem_edgeSet.2 hy⟩
          let e₂ : G.edgeSet := ⟨s(w, y₀), G.mem_edgeSet.2 hy₀⟩
          have he_ne : e₁ ≠ e₂ := by
            intro heq
            have hsym := congrArg Subtype.val heq
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨_, h_yy0⟩ | ⟨_, h_yw⟩
            · exact hne h_yy0
            · exact hy.ne h_yw.symm
          exact hprop e₁ e₂ he_ne ⟨w, by simp [e₁], by simp [e₂]⟩ (hcol.trans hcol₀.symm)
        have hinj : Set.InjOn f (altChains G φ₀ a true w (m + 1)) := by
          intro l₁ hl₁ l₂ hl₂ hfeq
          rw [Finset.mem_coe, altChains, Finset.mem_filter] at hl₁ hl₂
          have hhd₁ := hl₁.2.1
          have hhd₂ := hl₂.2.1
          have htail : l₁.1.tail = l₂.1.tail := congrArg Subtype.val hfeq
          cases h1 : l₁.1 with
          | nil => simp [h1] at hhd₁
          | cons c₁ t₁ =>
              cases h2 : l₂.1 with
              | nil => simp [h2] at hhd₂
              | cons c₂ t₂ =>
                  simp only [h1, List.head?_cons, Option.some.injEq] at hhd₁
                  simp only [h2, List.head?_cons, Option.some.injEq] at hhd₂
                  have hc : c₁ = c₂ := hhd₁.trans hhd₂.symm
                  have ht : t₁ = t₂ := by simpa [f, h1, h2] using htail
                  apply Subtype.ext
                  rw [h1, h2, hc, ht]
        have hmaps : Set.MapsTo f (altChains G φ₀ a true w (m + 1)) (altChains G φ₀ a false y₀ m) := by
          intro l hl
          rw [Finset.mem_coe, altChains, Finset.mem_filter] at hl
          rcases hl.2 with ⟨hhd, hlen, halt⟩
          cases h1 : l.1 with
          | nil => simp [h1] at hlen
          | cons c rest =>
              simp only [h1, List.head?_cons, Option.some.injEq] at hhd
              subst c
              cases rest with
              | nil => simp [h1] at hlen
              | cons y rest' =>
                  have halt1 : IsAltOldChain G φ₀ a true (w :: y :: rest') := h1 ▸ halt
                  rcases halt1 with ⟨⟨hy, hcol⟩, halt_r⟩
                  have hy_eq : y = y₀ := hy_uniq hy hcol
                  subst hy_eq
                  have hlen_r : (y :: rest').length = m + 1 := by
                    have : (w :: y :: rest').length = m + 2 := h1 ▸ hlen
                    simpa using this
                  rw [Finset.mem_coe, altChains, Finset.mem_filter]
                  exact ⟨Finset.mem_univ _, by simp [f, h1], by simpa [f, h1] using hlen_r,
                    by simpa [f, h1] using halt_r⟩
        calc
          (altChains G φ₀ a true w (m + 1)).card ≤ (altChains G φ₀ a false y₀ m).card :=
            Finset.card_le_card_of_injOn f hmaps hinj
          _ ≤ altBound D false m := card_altChains_le φ₀ hprop hdeg a m false y₀
          _ = altBound D true (m + 1) := rfl
      · have hempty : altChains G φ₀ a true w (m + 1) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro l hl
          rw [altChains, Finset.mem_filter] at hl
          rcases hl.2 with ⟨hhd, hlen, halt⟩
          cases h1 : l.1 with
          | nil => simp [h1] at hlen
          | cons c rest =>
              simp only [h1, List.head?_cons, Option.some.injEq] at hhd
              subst c
              cases rest with
              | nil => simp [h1] at hlen
              | cons y rest' =>
                  have halt1 : IsAltOldChain G φ₀ a true (w :: y :: rest') := h1 ▸ halt
                  exact hex ⟨y, halt1.1⟩
        rw [hempty, Finset.card_empty]
        exact Nat.zero_le _

/-- Even-parity mixed canonical cycles of length `2 * h` through `e`:
all even-indexed edges of the cycle (starting with `e` itself) have `φ₀`-color `φ₀ e`. -/
noncomputable def mixedEvenCycles {Q₀ : ℕ} (φ₀ : G.edgeSet → Fin Q₀) (e : G.edgeSet) (h : ℕ) :
    Finset { l : List V // l.Nodup } := by
  classical
  exact Finset.univ.filter fun l =>
    ∃ hl : IsCanonCycle G e l.1, l.1.length = 2 * h ∧
      ∀ e' ∈ evenSublist (canonCycleEdges G hl), φ₀ e' = φ₀ e

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma isAltOldChain_even_of_mixedEven {Q₀ : ℕ} (φ₀ : G.edgeSet → Fin Q₀) (a : Fin Q₀) :
    ∀ {l : List V} (hch : l.IsChain G.Adj),
      (∀ e' ∈ evenSublist (chainEdges G l hch), φ₀ e' = a) →
      IsAltOldChain G φ₀ a true l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | [x, y], hch, he => by
      refine ⟨⟨(List.isChain_cons_cons.mp hch).1, ?_⟩, trivial⟩
      exact he _ (by simp [chainEdges, evenSublist])
  | x :: y :: z :: rest, hch, he => by
      have hxy : G.Adj x y := (List.isChain_cons_cons.mp hch).1
      have hrest1 : (y :: z :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
      have hyz : G.Adj y z := (List.isChain_cons_cons.mp hrest1).1
      have hrest2 : (z :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hrest1).2
      have he_head : φ₀ ⟨s(x, y), G.mem_edgeSet.2 hxy⟩ = a :=
        he _ (by simp [chainEdges, evenSublist])
      have he_tail : ∀ e' ∈ evenSublist (chainEdges G (z :: rest) hrest2), φ₀ e' = a := fun e' he' =>
        he e' (by simp [chainEdges, evenSublist, he'])
      exact ⟨⟨hxy, he_head⟩, ⟨hyz, isAltOldChain_even_of_mixedEven φ₀ a hrest2 he_tail⟩⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma isAltOldChain_drop_last_elem {Q₀ : ℕ} (φ₀ : G.edgeSet → Fin Q₀) (a : Fin Q₀) :
    ∀ (xs : List V) (u : V) (b : Bool),
      IsAltOldChain G φ₀ a b (xs ++ [u]) → IsAltOldChain G φ₀ a b xs
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | x :: y :: rest, u, b, hxu => by
      cases b
      · simp only [List.cons_append, IsAltOldChain] at hxu ⊢
        exact ⟨hxu.1, isAltOldChain_drop_last_elem φ₀ a (y :: rest) u true hxu.2⟩
      · simp only [List.cons_append, IsAltOldChain] at hxu ⊢
        exact ⟨hxu.1, isAltOldChain_drop_last_elem φ₀ a (y :: rest) u false hxu.2⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma isAltOldChain_dropLast {Q₀ : ℕ} (φ₀ : G.edgeSet → Fin Q₀) (a : Fin Q₀) :
    ∀ (xs : List V) (b : Bool),
      IsAltOldChain G φ₀ a b xs → IsAltOldChain G φ₀ a b xs.dropLast
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | [_, _], _, _ => trivial
  | x :: y :: z :: rest, b, hxs => by
      have hne : y :: z :: rest ≠ [] := List.cons_ne_nil _ _
      have hne2 : z :: rest ≠ [] := List.cons_ne_nil _ _
      rw [List.dropLast_cons_of_ne_nil hne]
      cases b
      · simp only [IsAltOldChain] at hxs ⊢
        refine ⟨hxs.1, ?_⟩
        have ih := isAltOldChain_dropLast φ₀ a (y :: z :: rest) true hxs.2
        rwa [List.dropLast_cons_of_ne_nil hne2] at ih
      · simp only [IsAltOldChain] at hxs ⊢
        refine ⟨hxs.1, ?_⟩
        have ih := isAltOldChain_dropLast φ₀ a (y :: z :: rest) false hxs.2
        rwa [List.dropLast_cons_of_ne_nil hne2] at ih

lemma card_mixedEvenCycles_le {Q₀ D : ℕ} (φ₀ : G.edgeSet → Fin Q₀)
    (hprop : SpecGate.IsProperEdgeColoring G Q₀ φ₀) (hdeg : G.maxDegree ≤ D)
    (e : G.edgeSet) {h : ℕ} (hh : 2 ≤ h) :
    (mixedEvenCycles G φ₀ e h).card ≤ D ^ (h - 1) := by
  classical
  let f : { l : List V // l.Nodup } → { l : List V // l.Nodup } := fun l => ⟨l.1.tail, l.2.tail⟩
  have hinj : Set.InjOn f (mixedEvenCycles G φ₀ e h) := by
    intro l₁ hl₁ l₂ hl₂ hfeq
    rw [Finset.mem_coe, mixedEvenCycles, Finset.mem_filter] at hl₁ hl₂
    rcases hl₁.2 with ⟨hc₁, _, _⟩
    rcases hl₂.2 with ⟨hc₂, _, _⟩
    rcases hc₁.2.2.2.1 with ⟨r₁, hr₁⟩
    rcases hc₂.2.2.2.1 with ⟨r₂, hr₂⟩
    have htail : l₁.1.tail = l₂.1.tail := congrArg Subtype.val hfeq
    apply Subtype.ext
    rw [hr₁, hr₂]
    have hr_eq : (dirEdge G e).2 :: r₁ = (dirEdge G e).2 :: r₂ := by
      simpa [hr₁, hr₂] using htail
    simp [hr_eq]
  have hmaps : Set.MapsTo f (mixedEvenCycles G φ₀ e h)
      (altChains G φ₀ (φ₀ e) false (dirEdge G e).2 (2 * (h - 1))) := by
    intro l hl
    rw [Finset.mem_coe, mixedEvenCycles, Finset.mem_filter] at hl
    rcases hl.2 with ⟨hc, hlen, heven_col⟩
    rcases hc.2.2.2.1 with ⟨rest, hr⟩
    have halt_all : IsAltOldChain G φ₀ (φ₀ e) true (l.1 ++ [(dirEdge G e).1]) :=
      isAltOldChain_even_of_mixedEven G φ₀ (φ₀ e) hc.closed_chain
        (by simpa [canonCycleEdges] using heven_col)
    have halt_tail : IsAltOldChain G φ₀ (φ₀ e) false (l.1.tail ++ [(dirEdge G e).1]) := by
      have : l.1 ++ [(dirEdge G e).1] =
          (dirEdge G e).1 :: ((dirEdge G e).2 :: (rest ++ [(dirEdge G e).1])) := by
        rw [hr]; simp
      rw [this] at halt_all
      simpa [hr] using halt_all.2
    have halt_l_tail := isAltOldChain_drop_last_elem G φ₀ (φ₀ e) l.1.tail (dirEdge G e).1 false halt_tail
    have hlen_tail : l.1.tail.length = 2 * (h - 1) + 1 := by
      rw [hr] at hlen ⊢
      simp only [List.length_cons, List.tail_cons] at hlen ⊢
      omega
    rw [Finset.mem_coe, altChains, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp [f, hr], by simpa [f] using hlen_tail,
      by simpa [f] using halt_l_tail⟩
  calc
    (mixedEvenCycles G φ₀ e h).card
      ≤ (altChains G φ₀ (φ₀ e) false (dirEdge G e).2 (2 * (h - 1))).card :=
        Finset.card_le_card_of_injOn f hmaps hinj
    _ ≤ altBound D false (2 * (h - 1)) := card_altChains_le G φ₀ hprop hdeg (φ₀ e) _ false _
    _ = D ^ (h - 1) := altBound_false_two_mul D (h - 1)

/-- Odd-parity mixed canonical cycles of length `2 * h` through `e`:
all odd-indexed edges of the cycle (starting with `v₀ → x₂` and ending with `x_{2h-1} → u₀`)
share some single color `a : Fin Q₀` in `φ₀`. -/
noncomputable def mixedOddCycles {Q₀ : ℕ} (φ₀ : G.edgeSet → Fin Q₀) (e : G.edgeSet) (h : ℕ) :
    Finset { l : List V // l.Nodup } := by
  classical
  exact Finset.univ.filter fun l =>
    ∃ hl : IsCanonCycle G e l.1, l.1.length = 2 * h ∧
      ∃ a : Fin Q₀, ∀ e' ∈ oddSublist (canonCycleEdges G hl), φ₀ e' = a

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma isAltOldChain_odd_of_mixedOdd {Q₀ : ℕ} (φ₀ : G.edgeSet → Fin Q₀) (a : Fin Q₀) :
    ∀ {l : List V} (hch : l.IsChain G.Adj),
      (∀ e' ∈ oddSublist (chainEdges G l hch), φ₀ e' = a) →
      IsAltOldChain G φ₀ a false l
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | [x, y], hch, _ => ⟨(List.isChain_cons_cons.mp hch).1, trivial⟩
  | x :: y :: z :: rest, hch, ho => by
      have hxy : G.Adj x y := (List.isChain_cons_cons.mp hch).1
      have hrest1 : (y :: z :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
      have hyz : G.Adj y z := (List.isChain_cons_cons.mp hrest1).1
      have hrest2 : (z :: rest).IsChain G.Adj := (List.isChain_cons_cons.mp hrest1).2
      have ho_head : φ₀ ⟨s(y, z), G.mem_edgeSet.2 hyz⟩ = a :=
        ho _ (by simp [chainEdges, oddSublist])
      have ho_tail : ∀ e' ∈ oddSublist (chainEdges G (z :: rest) hrest2), φ₀ e' = a := fun e' he' =>
        ho e' (by simp [chainEdges, oddSublist, he'])
      exact ⟨hxy, ⟨⟨hyz, ho_head⟩, isAltOldChain_odd_of_mixedOdd φ₀ a hrest2 ho_tail⟩⟩

lemma card_mixedOddCycles_le {Q₀ D : ℕ} (φ₀ : G.edgeSet → Fin Q₀)
    (hprop : SpecGate.IsProperEdgeColoring G Q₀ φ₀) (hdeg : G.maxDegree ≤ D)
    (e : G.edgeSet) {h : ℕ} (hh : 2 ≤ h) :
    (mixedOddCycles G φ₀ e h).card ≤ D ^ (h - 1) := by
  classical
  let u₀ := (dirEdge G e).1
  let v₀ := (dirEdge G e).2
  let pack : { l : List V // l.Nodup } → (_ : V) × { l : List V // l.Nodup } := fun l =>
    ⟨l.1.tail.tail.headD v₀,
      ⟨l.1.tail.tail.dropLast, List.Nodup.sublist (List.dropLast_sublist _) l.2.tail.tail⟩⟩
  let targetFinset : Finset ((_ : V) × { l : List V // l.Nodup }) :=
    (G.neighborFinset v₀).sigma fun y =>
      if hy : G.Adj v₀ y then
        altChains G φ₀ (φ₀ ⟨s(v₀, y), G.mem_edgeSet.2 hy⟩) false y (2 * (h - 2))
      else ∅
  have hinj : Set.InjOn pack (mixedOddCycles G φ₀ e h) := by
    intro l₁ hl₁ l₂ hl₂ hpeq
    rw [Finset.mem_coe, mixedOddCycles, Finset.mem_filter] at hl₁ hl₂
    rcases hl₁.2 with ⟨hc₁, hlen₁, a₁, ha₁⟩
    rcases hl₂.2 with ⟨hc₂, hlen₂, a₂, ha₂⟩
    rcases hc₁.2.2.2.1 with ⟨r₁, hr₁⟩
    rcases hc₂.2.2.2.1 with ⟨r₂, hr₂⟩
    have hr₁_ne : r₁ ≠ [] := by
      intro hnil; subst hnil; rw [hr₁] at hlen₁; simp at hlen₁; omega
    have hr₂_ne : r₂ ≠ [] := by
      intro hnil; subst hnil; rw [hr₂] at hlen₂; simp at hlen₂; omega
    rcases List.exists_cons_of_ne_nil hr₁_ne with ⟨y₁, t₁, rfl⟩
    rcases List.exists_cons_of_ne_nil hr₂_ne with ⟨y₂, t₂, rfl⟩
    have hy_eq : y₁ = y₂ := by
      have h1 := congrArg Sigma.fst hpeq
      simpa [pack, hr₁, hr₂] using h1
    subst hy_eq
    have hdrop_eq : (y₁ :: t₁).dropLast = (y₁ :: t₂).dropLast := by
      have h2 := congrArg (fun p => p.2.1) hpeq
      simpa [pack, hr₁, hr₂] using h2
    have ht₁_ne : y₁ :: t₁ ≠ [] := List.cons_ne_nil _ _
    have ht₂_ne : y₁ :: t₂ ≠ [] := List.cons_ne_nil _ _
    rcases hc₁.2.2.2.2 with ⟨hne₁, hadj₁⟩
    rcases hc₂.2.2.2.2 with ⟨hne₂, hadj₂⟩
    have hadj_v0y : G.Adj v₀ y₁ := by
      have hc := hc₁.2.2.1; rw [hr₁] at hc
      exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
    have h1_lt₁ : 1 < (canonCycleEdges G hc₁).length := by
      rw [length_canonCycleEdges]; omega
    have h1_lt₂ : 1 < (canonCycleEdges G hc₂).length := by
      rw [length_canonCycleEdges]; omega
    have ha₁_eq : a₁ = φ₀ ⟨s(v₀, y₁), G.mem_edgeSet.2 hadj_v0y⟩ := by
      have hm := (getElem_mem_even_or_odd h1_lt₁).2 rfl
      have hcol := ha₁ _ hm
      have hval := getElem_one_canonCycleEdges G hc₁ y₁ t₁ hr₁ h1_lt₁
      have he_eq : (canonCycleEdges G hc₁)[1]'h1_lt₁ = ⟨s(v₀, y₁), G.mem_edgeSet.2 hadj_v0y⟩ :=
        Subtype.ext hval
      exact (he_eq ▸ hcol).symm
    have ha₂_eq : a₂ = φ₀ ⟨s(v₀, y₁), G.mem_edgeSet.2 hadj_v0y⟩ := by
      have hm := (getElem_mem_even_or_odd h1_lt₂).2 rfl
      have hcol := ha₂ _ hm
      have hval := getElem_one_canonCycleEdges G hc₂ y₁ t₂ hr₂ h1_lt₂
      have he_eq : (canonCycleEdges G hc₂)[1]'h1_lt₂ = ⟨s(v₀, y₁), G.mem_edgeSet.2 hadj_v0y⟩ :=
        Subtype.ext hval
      exact (he_eq ▸ hcol).symm
    have ha_eq : a₁ = a₂ := ha₁_eq.trans ha₂_eq.symm
    have hne_es₁ : canonCycleEdges G hc₁ ≠ [] :=
      List.ne_nil_of_length_pos (by rw [length_canonCycleEdges]; omega)
    have hne_es₂ : canonCycleEdges G hc₂ ≠ [] :=
      List.ne_nil_of_length_pos (by rw [length_canonCycleEdges]; omega)
    have hev_es₁ : (canonCycleEdges G hc₁).length % 2 = 0 := by
      rw [length_canonCycleEdges, hlen₁]; omega
    have hev_es₂ : (canonCycleEdges G hc₂).length % 2 = 0 := by
      rw [length_canonCycleEdges, hlen₂]; omega
    have hlast_in_odd₁ : ⟨s(l₁.1.getLast hne₁, u₀), G.mem_edgeSet.2 hadj₁⟩ ∈
        oddSublist (canonCycleEdges G hc₁) := by
      have hm := getLast_mem_oddSublist_of_even hne_es₁ hev_es₁
      have he_eq : (canonCycleEdges G hc₁).getLast hne_es₁ =
          ⟨s(l₁.1.getLast hne₁, u₀), G.mem_edgeSet.2 hadj₁⟩ :=
        Subtype.ext (getLast_canonCycleEdges_eq G hc₁ hne_es₁)
      exact he_eq ▸ hm
    have hlast_in_odd₂ : ⟨s(l₂.1.getLast hne₂, u₀), G.mem_edgeSet.2 hadj₂⟩ ∈
        oddSublist (canonCycleEdges G hc₂) := by
      have hm := getLast_mem_oddSublist_of_even hne_es₂ hev_es₂
      have he_eq : (canonCycleEdges G hc₂).getLast hne_es₂ =
          ⟨s(l₂.1.getLast hne₂, u₀), G.mem_edgeSet.2 hadj₂⟩ :=
        Subtype.ext (getLast_canonCycleEdges_eq G hc₂ hne_es₂)
      exact he_eq ▸ hm
    have hlast_col₁ := ha₁ _ hlast_in_odd₁
    have hlast_col₂ := ha₂ _ hlast_in_odd₂
    have hlast_vert_eq : l₁.1.getLast hne₁ = l₂.1.getLast hne₂ := by
      by_contra hne_v
      let e₁ : G.edgeSet := ⟨s(l₁.1.getLast hne₁, u₀), G.mem_edgeSet.2 hadj₁⟩
      let e₂ : G.edgeSet := ⟨s(l₂.1.getLast hne₂, u₀), G.mem_edgeSet.2 hadj₂⟩
      have he_ne : e₁ ≠ e₂ := by
        intro heq
        have hsym := congrArg Subtype.val heq
        rw [Sym2.eq_iff] at hsym
        rcases hsym with ⟨h, _⟩ | ⟨h, _⟩
        · exact hne_v h
        · exact hadj₁.ne h
      exact hprop e₁ e₂ he_ne ⟨u₀, by simp [e₁], by simp [e₂]⟩
        (hlast_col₁.trans (ha_eq.trans hlast_col₂.symm))
    have h_l_drop₁ : (y₁ :: t₁) = (y₁ :: t₁).dropLast ++ [l₁.1.getLast hne₁] := by
      have hg : l₁.1.getLast hne₁ = (y₁ :: t₁).getLast ht₁_ne := by
        have hgl_congr : ∀ {as bs : List V} (h : as = bs) (ha : as ≠ []) (hb : bs ≠ []),
            as.getLast ha = bs.getLast hb := fun h ha hb => by subst h; rfl
        have h1 : ((dirEdge G e).2 :: y₁ :: t₁) ≠ [] := List.cons_ne_nil _ _
        calc l₁.1.getLast hne₁
            = ((dirEdge G e).1 :: (dirEdge G e).2 :: y₁ :: t₁).getLast (List.cons_ne_nil _ _) :=
                hgl_congr hr₁ hne₁ (List.cons_ne_nil _ _)
          _ = ((dirEdge G e).2 :: y₁ :: t₁).getLast h1 := List.getLast_cons h1
          _ = (y₁ :: t₁).getLast ht₁_ne := List.getLast_cons ht₁_ne
      rw [hg]
      exact (List.dropLast_append_getLast ht₁_ne).symm
    have h_l_drop₂ : (y₁ :: t₂) = (y₁ :: t₂).dropLast ++ [l₂.1.getLast hne₂] := by
      have hg : l₂.1.getLast hne₂ = (y₁ :: t₂).getLast ht₂_ne := by
        have hgl_congr : ∀ {as bs : List V} (h : as = bs) (ha : as ≠ []) (hb : bs ≠ []),
            as.getLast ha = bs.getLast hb := fun h ha hb => by subst h; rfl
        have h2 : ((dirEdge G e).2 :: y₁ :: t₂) ≠ [] := List.cons_ne_nil _ _
        calc l₂.1.getLast hne₂
            = ((dirEdge G e).1 :: (dirEdge G e).2 :: y₁ :: t₂).getLast (List.cons_ne_nil _ _) :=
                hgl_congr hr₂ hne₂ (List.cons_ne_nil _ _)
          _ = ((dirEdge G e).2 :: y₁ :: t₂).getLast h2 := List.getLast_cons h2
          _ = (y₁ :: t₂).getLast ht₂_ne := List.getLast_cons ht₂_ne
      rw [hg]
      exact (List.dropLast_append_getLast ht₂_ne).symm
    apply Subtype.ext
    rw [hr₁, hr₂, h_l_drop₁, h_l_drop₂, hdrop_eq, hlast_vert_eq]
  have hmaps : Set.MapsTo pack (mixedOddCycles G φ₀ e h) targetFinset := by
    intro l hl
    rw [Finset.mem_coe, mixedOddCycles, Finset.mem_filter] at hl
    rcases hl.2 with ⟨hc, hlen, a, ha⟩
    rcases hc.2.2.2.1 with ⟨rest, hr⟩
    have hrest_ne : rest ≠ [] := by
      intro hnil; subst hnil; rw [hr] at hlen; simp at hlen; omega
    rcases List.exists_cons_of_ne_nil hrest_ne with ⟨y, t, rfl⟩
    have hch := hc.2.2.1
    rw [hr] at hch
    have hadj_v₀y : G.Adj v₀ y := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
    have h1_lt : 1 < (canonCycleEdges G hc).length := by
      rw [length_canonCycleEdges]; omega
    have ha_eq : a = φ₀ ⟨s(v₀, y), G.mem_edgeSet.2 hadj_v₀y⟩ := by
      have hm := (getElem_mem_even_or_odd h1_lt).2 rfl
      have hcol := ha _ hm
      have hval := getElem_one_canonCycleEdges G hc y t hr h1_lt
      have he_eq : (canonCycleEdges G hc)[1]'h1_lt = ⟨s(v₀, y), G.mem_edgeSet.2 hadj_v₀y⟩ :=
        Subtype.ext hval
      exact (he_eq ▸ hcol).symm
    have halt_all : IsAltOldChain G φ₀ a false (l.1 ++ [u₀]) :=
      isAltOldChain_odd_of_mixedOdd G φ₀ a hc.closed_chain (by simpa [canonCycleEdges] using ha)
    have halt_mid : IsAltOldChain G φ₀ a false ((y :: t).dropLast) := by
      have h2 : l.1 ++ [u₀] = u₀ :: v₀ :: (y :: t ++ [u₀]) := by rw [hr]; simp [u₀, v₀]
      rw [h2] at halt_all
      have halt_yt_u : IsAltOldChain G φ₀ a false (y :: t ++ [u₀]) := halt_all.2.2
      have halt_yt := isAltOldChain_drop_last_elem G φ₀ a (y :: t) u₀ false halt_yt_u
      exact isAltOldChain_dropLast G φ₀ a (y :: t) false halt_yt
    have hpack_fst : (pack l).1 = y := by dsimp only [pack]; rw [hr]; rfl
    have hpack_snd_val : (pack l).2.1 = (y :: t).dropLast := by dsimp only [pack]; rw [hr]; rfl
    have hyt_len : (y :: t).length = 2 * h - 2 := by
      have hlen' : l.1.length = 2 * h := hlen
      rw [hr] at hlen'
      simp only [List.length_cons] at hlen' ⊢
      omega
    have hhd_drop : (y :: t).dropLast.head? = some y := by
      cases t with
      | nil => simp at hyt_len; omega
      | cons w t' => simp
    have hlen_drop : (y :: t).dropLast.length = 2 * (h - 2) + 1 := by
      rw [List.length_dropLast, hyt_len]
      omega
    rw [Finset.mem_coe]
    dsimp only [targetFinset]
    rw [Finset.mem_sigma]
    rw [hpack_fst]
    refine ⟨(G.mem_neighborFinset v₀ y).2 hadj_v₀y, ?_⟩
    have hdite :
        (if hy : G.Adj v₀ y then
          altChains G φ₀ (φ₀ ⟨s(v₀, y), G.mem_edgeSet.2 hy⟩) false y (2 * (h - 2))
        else ∅) =
          altChains G φ₀ (φ₀ ⟨s(v₀, y), G.mem_edgeSet.2 hadj_v₀y⟩) false y (2 * (h - 2)) := by
      simp [hadj_v₀y]
    rw [hdite, altChains, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by rw [hpack_snd_val]; exact hhd_drop,
      by rw [hpack_snd_val]; exact hlen_drop, ?_⟩
    rw [hpack_snd_val, ← ha_eq]
    exact halt_mid
  have hdeg_v0 : (G.neighborFinset v₀).card ≤ D := by
    rw [G.card_neighborFinset_eq_degree]
    exact le_trans (G.degree_le_maxDegree v₀) hdeg
  calc
    (mixedOddCycles G φ₀ e h).card ≤ targetFinset.card :=
      Finset.card_le_card_of_injOn pack hmaps hinj
    _ = ∑ y ∈ G.neighborFinset v₀,
          (if hy : G.Adj v₀ y then
            (altChains G φ₀ (φ₀ ⟨s(v₀, y), G.mem_edgeSet.2 hy⟩) false y (2 * (h - 2))).card
          else 0) := by
        dsimp only [targetFinset]
        rw [Finset.card_sigma]
        refine Finset.sum_congr rfl fun y _ => ?_
        split_ifs <;> simp
    _ ≤ ∑ _y ∈ G.neighborFinset v₀, altBound D false (2 * (h - 2)) := by
        refine Finset.sum_le_sum fun y _ => ?_
        split_ifs with hy
        · exact card_altChains_le G φ₀ hprop hdeg _ (2 * (h - 2)) false y
        · exact Nat.zero_le _
    _ = (G.neighborFinset v₀).card * D ^ (h - 2) := by
        rw [Finset.sum_const, smul_eq_mul, altBound_false_two_mul]
    _ ≤ D * D ^ (h - 2) := Nat.mul_le_mul_right _ hdeg_v0
    _ = D ^ (h - 1) := by
        have hexp : h - 1 = (h - 2) + 1 := by omega
        rw [hexp, pow_succ']

/-- Unified per-parity bound for mixed canonical cycles of length `2 * h` (`h ≥ 2`). -/
lemma card_mixedCanonCycles_le {Q₀ D : ℕ} (φ₀ : G.edgeSet → Fin Q₀)
    (hprop : SpecGate.IsProperEdgeColoring G Q₀ φ₀) (hdeg : G.maxDegree ≤ D)
    (e : G.edgeSet) {h : ℕ} (hh : 2 ≤ h) :
    (mixedEvenCycles G φ₀ e h).card ≤ D ^ (h - 1) ∧
    (mixedOddCycles G φ₀ e h).card ≤ D ^ (h - 1) :=
  ⟨card_mixedEvenCycles_le G φ₀ hprop hdeg e hh, card_mixedOddCycles_le G φ₀ hprop hdeg e hh⟩

/-- `φ₀`-bichromatic canonical cycles through `e` of length at least `L`. -/
noncomputable def oldBichromaticCycles {Q₀ : ℕ} (φ₀ : G.edgeSet → Fin Q₀) (e : G.edgeSet) (L : ℕ) :
    Finset { l : List V // l.Nodup } := by
  classical
  exact Finset.univ.filter fun l =>
    ∃ hl : IsCanonCycle G e l.1, L ≤ l.1.length ∧
      ∃ a₁ a₂ : Fin Q₀, ∀ e' ∈ canonCycleEdgeFinset G hl, φ₀ e' = a₁ ∨ φ₀ e' = a₂

lemma card_bichromaticCanonCycles_le {Q₀ D : ℕ} (φ₀ : G.edgeSet → Fin Q₀)
    (hprop : SpecGate.IsProperEdgeColoring G Q₀ φ₀) (hdeg : G.maxDegree ≤ D)
    (e : G.edgeSet) (L : ℕ) :
    (oldBichromaticCycles G φ₀ e L).card ≤ D := by
  classical
  let v₀ := (dirEdge G e).2
  let thirdVert : { l : List V // l.Nodup } → V := fun l => l.1.tail.tail.headD v₀
  have hmaps : Set.MapsTo thirdVert (oldBichromaticCycles G φ₀ e L) (G.neighborFinset v₀) := by
    intro l hl
    rw [Finset.mem_coe, oldBichromaticCycles, Finset.mem_filter] at hl
    rcases hl.2 with ⟨hc, _, _⟩
    rcases hc.2.2.2.1 with ⟨rest, hr⟩
    have hrest_ne : rest ≠ [] := by
      have hlen3 := hc.2.1
      rw [hr] at hlen3
      intro hnil; subst hnil; simp at hlen3
    rcases List.exists_cons_of_ne_nil hrest_ne with ⟨x₂, _, rfl⟩
    have hch := hc.2.2.1
    rw [hr] at hch
    have hadj : G.Adj v₀ x₂ := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hch).2).1
    rw [Finset.mem_coe, G.mem_neighborFinset]
    simpa [thirdVert, hr] using hadj
  have hinj : Set.InjOn thirdVert (oldBichromaticCycles G φ₀ e L) := by
    intro l₁ hl₁ l₂ hl₂ h3eq
    rw [Finset.mem_coe, oldBichromaticCycles, Finset.mem_filter] at hl₁ hl₂
    rcases hl₁.2 with ⟨hc₁, _, a₁, a₂, ha₁⟩
    rcases hl₂.2 with ⟨hc₂, _, b₁, b₂, hb₂⟩
    have hprop₁ : ∀ e₁ ∈ canonCycleEdgeFinset G hc₁, ∀ e₂ ∈ canonCycleEdgeFinset G hc₁,
        e₁ ≠ e₂ → (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → φ₀ e₁ ≠ φ₀ e₂ :=
      fun e₁ _ e₂ _ hne hv => hprop e₁ e₂ hne hv
    have hprop₂ : ∀ e₁ ∈ canonCycleEdgeFinset G hc₂, ∀ e₂ ∈ canonCycleEdgeFinset G hc₂,
        e₁ ≠ e₂ → (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → φ₀ e₁ ≠ φ₀ e₂ :=
      fun e₁ _ e₂ _ hne hv => hprop e₁ e₂ hne hv
    obtain ⟨h₁, hh₁, hlen₁, halt₁⟩ := canonCycle_bichromatic_even_alternating G hc₁ φ₀ hprop₁ a₁ a₂ ha₁
    obtain ⟨h₂, hh₂, hlen₂, halt₂⟩ := canonCycle_bichromatic_even_alternating G hc₂ φ₀ hprop₂ b₁ b₂ hb₂
    rcases hc₁.2.2.2.1 with ⟨r₁, hr₁⟩
    rcases hc₂.2.2.2.1 with ⟨r₂, hr₂⟩
    have hr₁_ne : r₁ ≠ [] := by intro h; subst h; rw [hr₁] at hlen₁; simp at hlen₁; omega
    have hr₂_ne : r₂ ≠ [] := by intro h; subst h; rw [hr₂] at hlen₂; simp at hlen₂; omega
    rcases List.exists_cons_of_ne_nil hr₁_ne with ⟨x₂, t₁, rfl⟩
    rcases List.exists_cons_of_ne_nil hr₂_ne with ⟨y₂, t₂, rfl⟩
    have hx₂_eq : x₂ = y₂ := by
      have := h3eq
      dsimp only [thirdVert] at this
      rw [hr₁, hr₂] at this
      simpa using this
    subst hx₂_eq
    have hadj_v0x : G.Adj v₀ x₂ := by
      have hc := hc₁.2.2.1; rw [hr₁] at hc
      exact (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hc).2).1
    let c₀ := φ₀ e
    let e_mid : G.edgeSet := ⟨s(v₀, x₂), G.mem_edgeSet.2 hadj_v0x⟩
    let c₁ := φ₀ e_mid
    have h1_lt₁ : 1 < (canonCycleEdges G hc₁).length := by rw [length_canonCycleEdges]; omega
    have h1_lt₂ : 1 < (canonCycleEdges G hc₂).length := by rw [length_canonCycleEdges]; omega
    have h_es₁_1 : (canonCycleEdges G hc₁)[1]'h1_lt₁ = e_mid :=
      Subtype.ext (getElem_one_canonCycleEdges G hc₁ x₂ t₁ hr₁ h1_lt₁)
    have h_es₂_1 : (canonCycleEdges G hc₂)[1]'h1_lt₂ = e_mid :=
      Subtype.ext (getElem_one_canonCycleEdges G hc₂ x₂ t₂ hr₂ h1_lt₂)
    have h0_lt₁ : 0 < (canonCycleEdges G hc₁).length := by omega
    have h0_lt₂ : 0 < (canonCycleEdges G hc₂).length := by omega
    have h0e₁ : e ∈ evenSublist (canonCycleEdges G hc₁) := by
      have h0eq := getElem_zero_canonCycleEdges G hc₁ h0_lt₁
      have hm := (getElem_mem_even_or_odd h0_lt₁).1 rfl
      rwa [h0eq] at hm
    have h1e₁ : e_mid ∈ oddSublist (canonCycleEdges G hc₁) := by
      rw [← h_es₁_1]
      exact (getElem_mem_even_or_odd h1_lt₁).2 rfl
    have h0e₂ : e ∈ evenSublist (canonCycleEdges G hc₂) := by
      have h0eq := getElem_zero_canonCycleEdges G hc₂ h0_lt₂
      have hm := (getElem_mem_even_or_odd h0_lt₂).1 rfl
      rwa [h0eq] at hm
    have h1e₂ : e_mid ∈ oddSublist (canonCycleEdges G hc₂) := by
      rw [← h_es₂_1]
      exact (getElem_mem_even_or_odd h1_lt₂).2 rfl
    have heven₁ : ∀ e' ∈ evenSublist (canonCycleEdges G hc₁), φ₀ e' = c₀ := by
      rcases halt₁ with ⟨hA, _⟩ | ⟨hA, _⟩
      · have heq := hA e h0e₁; exact fun x hx => (hA x hx).trans heq.symm
      · have heq := hA e h0e₁; exact fun x hx => (hA x hx).trans heq.symm
    have hodd₁ : ∀ e' ∈ oddSublist (canonCycleEdges G hc₁), φ₀ e' = c₁ := by
      rcases halt₁ with ⟨_, hB⟩ | ⟨_, hB⟩
      · have heq := hB e_mid h1e₁; exact fun x hx => (hB x hx).trans heq.symm
      · have heq := hB e_mid h1e₁; exact fun x hx => (hB x hx).trans heq.symm
    have heven₂ : ∀ e' ∈ evenSublist (canonCycleEdges G hc₂), φ₀ e' = c₀ := by
      rcases halt₂ with ⟨hA, _⟩ | ⟨hA, _⟩
      · have heq := hA e h0e₂; exact fun x hx => (hA x hx).trans heq.symm
      · have heq := hA e h0e₂; exact fun x hx => (hA x hx).trans heq.symm
    have hodd₂ : ∀ e' ∈ oddSublist (canonCycleEdges G hc₂), φ₀ e' = c₁ := by
      rcases halt₂ with ⟨_, hB⟩ | ⟨_, hB⟩
      · have heq := hB e_mid h1e₂; exact fun x hx => (hB x hx).trans heq.symm
      · have heq := hB e_mid h1e₂; exact fun x hx => (hB x hx).trans heq.symm
    have h_elem : ∀ i : ℕ, l₁.1[i]? = l₂.1[i]? := by
      intro i
      induction i using Nat.strong_induction_on with
      | _ i ih =>
          rcases lt_trichotomy i 2 with hi2 | rfl | hi2
          · interval_cases i
            · simp [hr₁, hr₂]
            · simp [hr₁, hr₂]
          · simp [hr₁, hr₂]
          · let k := i - 1
            have hk_lt : k < i := by omega
            have hkeq := ih k hk_lt
            have hik : i = k + 1 := by omega
            by_cases hk₁ : k < l₁.1.length
            · have hk₂ : k < l₂.1.length := by
                have hs : l₁.1[k]? = some (l₁.1[k]'hk₁) := List.getElem?_eq_getElem hk₁
                rw [hs] at hkeq
                exact (List.getElem?_eq_some_iff.1 hkeq.symm).1
              have hvk : l₁.1[k]'hk₁ = l₂.1[k]'hk₂ := by
                have hs1 : l₁.1[k]? = some (l₁.1[k]'hk₁) := List.getElem?_eq_getElem hk₁
                have hs2 : l₂.1[k]? = some (l₂.1[k]'hk₂) := List.getElem?_eq_getElem hk₂
                rw [hs1, hs2] at hkeq
                exact Option.some.inj hkeq
              rw [hik]
              let u₀ := (dirEdge G e).1
              have h_step_edge : ∀ {l : List V} (hc : IsCanonCycle G e l)
                  (heven_c : ∀ x ∈ evenSublist (canonCycleEdges G hc), φ₀ x = c₀)
                  (hodd_c : ∀ x ∈ oddSublist (canonCycleEdges G hc), φ₀ x = c₁)
                  {k : ℕ} (hk : k < l.length)
                  (hadj_next : G.Adj (l[k]'hk) ((l ++ [u₀])[k + 1]'(by simp; omega))),
                  φ₀ ⟨s(l[k]'hk, (l ++ [u₀])[k + 1]'(by simp; omega)), G.mem_edgeSet.2 hadj_next⟩ =
                    if k % 2 = 0 then c₀ else c₁ := by
                intro l hc heven_c hodd_c k hk hadj_next
                have hk_es : k < (canonCycleEdges G hc).length := by
                  rw [length_canonCycleEdges]; exact hk
                have he_eq_k : ⟨s(l[k]'hk, (l ++ [u₀])[k + 1]'(by simp; omega)), G.mem_edgeSet.2 hadj_next⟩ =
                    (canonCycleEdges G hc)[k]'hk_es := by
                  apply Subtype.ext
                  have h1 := chainEdges_getElem G hc.closed_chain (j := k) (by simp; omega)
                  have hk_left : (l ++ [u₀])[k]'(by simp; omega) = l[k]'hk :=
                    List.getElem_append_left hk
                  simpa [canonCycleEdges, u₀, hk_left] using h1.symm
                rw [he_eq_k]
                obtain ⟨hE, hO⟩ := getElem_mem_even_or_odd hk_es
                split_ifs with hmod
                · exact heven_c _ (hE hmod)
                · exact hodd_c _ (hO (by omega))
              have hadj₁ : G.Adj (l₁.1[k]'hk₁) ((l₁.1 ++ [u₀])[k + 1]'(by simp; omega)) := by
                have hch := hc₁.closed_chain
                rw [List.isChain_iff_getElem] at hch
                have hk_l : (l₁.1 ++ [u₀])[k]'(by simp; omega) = l₁.1[k]'hk₁ := List.getElem_append_left hk₁
                rw [← hk_l]
                exact hch k (by simp; omega)
              have hadj₂ : G.Adj (l₂.1[k]'hk₂) ((l₂.1 ++ [u₀])[k + 1]'(by simp; omega)) := by
                have hch := hc₂.closed_chain
                rw [List.isChain_iff_getElem] at hch
                have hk_l : (l₂.1 ++ [u₀])[k]'(by simp; omega) = l₂.1[k]'hk₂ := List.getElem_append_left hk₂
                rw [← hk_l]
                exact hch k (by simp; omega)
              have hcol_k₁ := h_step_edge hc₁ heven₁ hodd₁ hk₁ hadj₁
              have hcol_k₂ := h_step_edge hc₂ heven₂ hodd₂ hk₂ hadj₂
              let w₁ := (l₁.1 ++ [u₀])[k + 1]'(by simp; omega)
              let w₂ := (l₂.1 ++ [u₀])[k + 1]'(by simp; omega)
              have hw_eq : w₁ = w₂ := by
                by_contra hne_w
                let e₁ : G.edgeSet := ⟨s(l₁.1[k]'hk₁, w₁), G.mem_edgeSet.2 hadj₁⟩
                let e₂ : G.edgeSet := ⟨s(l₂.1[k]'hk₂, w₂), G.mem_edgeSet.2 hadj₂⟩
                have he_ne : e₁ ≠ e₂ := by
                  intro heq
                  have hsym := congrArg Subtype.val heq
                  dsimp only [e₁, e₂] at hsym
                  rw [hvk, Sym2.eq_iff] at hsym
                  rcases hsym with ⟨_, h⟩ | ⟨h, _⟩
                  · exact hne_w h
                  · exact hadj₂.ne h
                exact hprop e₁ e₂ he_ne ⟨l₁.1[k]'hk₁, by simp [e₁], by rw [hvk]; simp [e₂]⟩
                  (hcol_k₁.trans hcol_k₂.symm)
              by_cases hnext₁ : k + 1 < l₁.1.length <;> by_cases hnext₂ : k + 1 < l₂.1.length
              · have h1 : l₁.1[k + 1]? = some (l₁.1[k + 1]'hnext₁) := List.getElem?_eq_getElem hnext₁
                have h2 : l₂.1[k + 1]? = some (l₂.1[k + 1]'hnext₂) := List.getElem?_eq_getElem hnext₂
                have hw₁_eq : w₁ = l₁.1[k + 1]'hnext₁ := List.getElem_append_left hnext₁
                have hw₂_eq : w₂ = l₂.1[k + 1]'hnext₂ := List.getElem_append_left hnext₂
                rw [h1, h2, ← hw₁_eq, ← hw₂_eq, hw_eq]
              · exfalso
                have hk2_eq : k + 1 = l₂.1.length := by omega
                have hw₁_eq : w₁ = l₁.1[k + 1]'hnext₁ := List.getElem_append_left hnext₁
                have hw₂_eq : w₂ = u₀ := by
                  simp [w₂, hk2_eq]
                have hl₁_u₀ : l₁.1[k + 1]'hnext₁ = u₀ := hw₁_eq.symm.trans (hw_eq.trans hw₂_eq)
                have hl₁_0 : l₁.1[0]'(by omega) = u₀ := by simp [hr₁, u₀]
                have h0_fin : (⟨0, by omega⟩ : Fin l₁.1.length) = ⟨k + 1, hnext₁⟩ :=
                  List.nodup_iff_injective_getElem.1 l₁.2 (hl₁_0.trans hl₁_u₀.symm)
                have h0_eq : (0 : ℕ) = k + 1 := congrArg Fin.val h0_fin
                omega
              · exfalso
                have hk1_eq : k + 1 = l₁.1.length := by omega
                have hw₂_eq : w₂ = l₂.1[k + 1]'hnext₂ := List.getElem_append_left hnext₂
                have hw₁_eq : w₁ = u₀ := by
                  simp [w₁, hk1_eq]
                have hl₂_u₀ : l₂.1[k + 1]'hnext₂ = u₀ := hw₂_eq.symm.trans (hw_eq.symm.trans hw₁_eq)
                have hl₂_0 : l₂.1[0]'(by omega) = u₀ := by simp [hr₂, u₀]
                have h0_fin : (⟨0, by omega⟩ : Fin l₂.1.length) = ⟨k + 1, hnext₂⟩ :=
                  List.nodup_iff_injective_getElem.1 l₂.2 (hl₂_0.trans hl₂_u₀.symm)
                have h0_eq : (0 : ℕ) = k + 1 := congrArg Fin.val h0_fin
                omega
              · have hn1 : l₁.1[k + 1]? = none := List.getElem?_eq_none (by omega)
                have hn2 : l₂.1[k + 1]? = none := List.getElem?_eq_none (by omega)
                rw [hn1, hn2]
            · have hk₂ : ¬ k < l₂.1.length := by
                intro hlt2
                have hn1 : l₁.1[k]? = none := List.getElem?_eq_none (by omega)
                have hs2 : l₂.1[k]? = some (l₂.1[k]'hlt2) := List.getElem?_eq_getElem hlt2
                rw [hn1, hs2] at hkeq
                cases hkeq
              have hn1 : l₁.1[k + 1]? = none := List.getElem?_eq_none (by omega)
              have hn2 : l₂.1[k + 1]? = none := List.getElem?_eq_none (by omega)
              rw [hik, hn1, hn2]
    exact Subtype.ext (List.ext_getElem? h_elem)
  have hdeg_v0 : (G.neighborFinset v₀).card ≤ D := by
    rw [G.card_neighborFinset_eq_degree]
    exact le_trans (G.degree_le_maxDegree v₀) hdeg
  exact (Finset.card_le_card_of_injOn thirdVert hmaps hinj).trans hdeg_v0

end Counting

end CanonCycles

end AECC.LocalCut
