import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Chain
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Bernshteyn's Local Cut Lemma (2017, Theorem 2.5 & Theorem 3.1)

Self-contained finite-probability formalization of Bernshteyn's Local Cut Lemma
(A. Bernshteyn, *The Local Cut Lemma*, European J. Combin. 63 (2017), 95–114,
Theorem 2.5, Corollary 2.6, and the subset/hypercube specialization Theorem 3.1).

No continuous measure theory is needed: all probability spaces are finite (`Fintype`),
and the inductive convergence proof uses only elementary finite sums and monotone
bounded sequences of reals.
-/

namespace AECC.LocalCut

open scoped BigOperators

section FinProb

/-- A finite probability space on a `Fintype`. -/
structure FinProbSpace (Ω : Type*) [Fintype Ω] where
  prob : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ prob ω
  sum_one : ∑ ω, prob ω = 1

variable {Ω : Type*} [Fintype Ω]

/-- Probability of an event `P : Ω → Prop`. -/
noncomputable def probEvent (μ : FinProbSpace Ω) (P : Ω → Prop) : ℝ :=
  by
    classical
    exact ∑ ω : Ω, if P ω then μ.prob ω else 0

lemma probEvent_nonneg (μ : FinProbSpace Ω) (P : Ω → Prop) : 0 ≤ probEvent μ P := by
  classical
  unfold probEvent
  refine Finset.sum_nonneg fun ω _ => ?_
  split_ifs
  · exact μ.nonneg ω
  · exact le_rfl

lemma probEvent_le_one (μ : FinProbSpace Ω) (P : Ω → Prop) : probEvent μ P ≤ 1 := by
  classical
  unfold probEvent
  calc
    ∑ ω : Ω, (if P ω then μ.prob ω else 0)
      ≤ ∑ ω : Ω, μ.prob ω := by
          refine Finset.sum_le_sum fun ω _ => ?_
          split_ifs
          · exact le_rfl
          · exact μ.nonneg ω
    _ = 1 := μ.sum_one

lemma probEvent_mono (μ : FinProbSpace Ω) {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    probEvent μ P ≤ probEvent μ Q := by
  classical
  unfold probEvent
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hP : P ω
  · have hQ : Q ω := h ω hP
    simp [hP, hQ]
  · simp only [hP, ↓reduceIte]
    split_ifs
    · exact μ.nonneg ω
    · exact le_rfl

lemma probEvent_split (μ : FinProbSpace Ω) {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) :
    probEvent μ Q = probEvent μ P + probEvent μ (fun ω => ¬ P ω ∧ Q ω) := by
  classical
  unfold probEvent
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hP : P ω
  · have hQ : Q ω := h ω hP
    simp [hP, hQ]
  · by_cases hQ : Q ω <;> simp [hP, hQ]

lemma probEvent_union_le {α : Type*} (μ : FinProbSpace Ω) (S : Finset α)
    (P : Ω → Prop) (Q : α → Ω → Prop)
    (h : ∀ ω, P ω → ∃ a ∈ S, Q a ω) :
    probEvent μ P ≤ ∑ a ∈ S, probEvent μ (Q a) := by
  classical
  unfold probEvent
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun ω _ => ?_
  by_cases hP : P ω
  · obtain ⟨a, haS, haQ⟩ := h ω hP
    simp only [hP, ↓reduceIte]
    calc
      μ.prob ω = if Q a ω then μ.prob ω else 0 := by simp [haQ]
      _ ≤ ∑ x ∈ S, (if Q x ω then μ.prob ω else 0) := by
          refine Finset.single_le_sum (f := fun x => if Q x ω then μ.prob ω else 0)
            (fun x _ => ?_) haS
          split_ifs
          · exact μ.nonneg ω
          · exact le_rfl
  · simp only [hP, ↓reduceIte]
    refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact μ.nonneg ω
    · exact le_rfl

lemma forall_pos_of_probEvent_eq_one (μ : FinProbSpace Ω) {P : Ω → Prop}
    (h : probEvent μ P = 1) : ∀ ω, 0 < μ.prob ω → P ω := by
  classical
  intro ω hpos
  by_contra hnot
  have hle : probEvent μ P ≤ 1 - μ.prob ω := by
    unfold probEvent
    have hsum :
        (∑ x : Ω, if P x then μ.prob x else 0) + μ.prob ω ≤ ∑ x : Ω, μ.prob x := by
      have hsub :
          ∀ x ∈ (Finset.univ : Finset Ω),
            (if P x then μ.prob x else 0) + (if x = ω then μ.prob x else 0) ≤ μ.prob x := by
        intro x _
        by_cases hx : x = ω
        · subst hx
          simp [hnot]
        · simp only [hx, ↓reduceIte, add_zero]
          split_ifs
          · exact le_rfl
          · exact μ.nonneg x
      calc
        (∑ x : Ω, if P x then μ.prob x else 0) + μ.prob ω
          = ∑ x : Ω, ((if P x then μ.prob x else 0) + (if x = ω then μ.prob x else 0)) := by
              rw [Finset.sum_add_distrib]
              congr 1
              simp
        _ ≤ ∑ x : Ω, μ.prob x := Finset.sum_le_sum hsub
    linarith [μ.sum_one]
  linarith

/-- Conditional probability with Bernshteyn's convention: `0` when `Pr(Q) = 0`. -/
noncomputable def condProb (μ : FinProbSpace Ω) (P Q : Ω → Prop) : ℝ :=
  if probEvent μ Q = 0 then 0 else probEvent μ (fun ω => P ω ∧ Q ω) / probEvent μ Q

lemma condProb_nonneg (μ : FinProbSpace Ω) (P Q : Ω → Prop) : 0 ≤ condProb μ P Q := by
  unfold condProb
  split_ifs
  · exact le_rfl
  · exact div_nonneg (probEvent_nonneg μ _) (probEvent_nonneg μ _)

lemma condProb_mul_probEvent (μ : FinProbSpace Ω) (P Q : Ω → Prop) :
    condProb μ P Q * probEvent μ Q = probEvent μ (fun ω => P ω ∧ Q ω) := by
  unfold condProb
  split_ifs with hQ
  · have hPQ_nonneg : 0 ≤ probEvent μ (fun ω => P ω ∧ Q ω) := probEvent_nonneg μ _
    have hPQ_le : probEvent μ (fun ω => P ω ∧ Q ω) ≤ probEvent μ Q :=
      probEvent_mono μ fun _ h => h.2
    linarith
  · rw [div_mul_cancel₀ _ hQ]

lemma condProb_le_of_mul (μ : FinProbSpace Ω) {P Q : Ω → Prop} {b : ℝ}
    (hb : 0 ≤ b) (h : probEvent μ (fun ω => P ω ∧ Q ω) ≤ b * probEvent μ Q) :
    condProb μ P Q ≤ b := by
  unfold condProb
  split_ifs with hQ
  · exact hb
  · have hpos : 0 < probEvent μ Q :=
      lt_of_le_of_ne (probEvent_nonneg μ Q) (Ne.symm hQ)
    exact (div_le_iff₀ hpos).2 h

end FinProb

section Digraph

/-- A finite directed multigraph with vertex set `V` and arc set `E`. -/
structure FinDigraph (V E : Type*) where
  tail : E → V
  head : E → V

variable {V E : Type*}

/-- Underlying simple digraph adjacency: there is at least one arc from `x` to `y`. -/
def FinDigraph.Adj (D : FinDigraph V E) (x y : V) : Prop :=
  ∃ e : E, D.tail e = x ∧ D.head e = y

/-- Finset of all arcs from `x` to `y`. -/
noncomputable def FinDigraph.edgesBetween [Fintype E] (D : FinDigraph V E) (x y : V) : Finset E :=
  by
    classical
    exact Finset.univ.filter (fun e => D.tail e = x ∧ D.head e = y)

lemma FinDigraph.mem_edgesBetween [Fintype E] {D : FinDigraph V E} {x y : V} {e : E} :
    e ∈ D.edgesBetween x y ↔ D.tail e = x ∧ D.head e = y := by
  classical
  simp [FinDigraph.edgesBetween]

/-- Reachability in `D` (`z ∈ R_D(x)`). -/
def FinDigraph.Reachable (D : FinDigraph V E) (x z : V) : Prop :=
  Relation.ReflTransGen D.Adj x z

lemma FinDigraph.reachable_refl (D : FinDigraph V E) (x : V) : D.Reachable x x :=
  Relation.ReflTransGen.refl

lemma FinDigraph.reachable_of_adj {D : FinDigraph V E} {x y : V} (h : D.Adj x y) :
    D.Reachable x y :=
  Relation.ReflTransGen.single h

lemma FinDigraph.reachable_trans {D : FinDigraph V E} {x y z : V}
    (h1 : D.Reachable x y) (h2 : D.Reachable y z) : D.Reachable x z :=
  Relation.ReflTransGen.trans h1 h2

/-- Finite set of all vertices reachable from `x`. -/
noncomputable def FinDigraph.reachableFinset [Fintype V] (D : FinDigraph V E) (x : V) : Finset V :=
  by
    classical
    exact Finset.univ.filter (fun z => D.Reachable x z)

lemma FinDigraph.mem_reachableFinset [Fintype V] {D : FinDigraph V E} {x z : V} :
    z ∈ D.reachableFinset x ↔ D.Reachable x z := by
  classical
  simp [FinDigraph.reachableFinset]

lemma FinDigraph.reachableFinset_nonempty [Fintype V] (D : FinDigraph V E) (x : V) :
    (D.reachableFinset x).Nonempty :=
  ⟨x, D.mem_reachableFinset.2 (D.reachable_refl x)⟩

/-- A vertex subset `S` is out-closed if every arc leaving a vertex of `S` lands in `S`. -/
def IsOutClosed (D : FinDigraph V E) (S : Finset V) : Prop :=
  ∀ ⦃x y : V⦄, D.Adj x y → x ∈ S → y ∈ S

lemma IsOutClosed.reachable {D : FinDigraph V E} {S : Finset V} (hS : IsOutClosed D S)
    {x z : V} (hr : D.Reachable x z) (hx : x ∈ S) : z ∈ S := by
  induction hr with
  | refl => exact hx
  | tail _ hstep ih => exact hS hstep ih

/-- An arc subset `F` is an `S`-cut if every pair `x ∉ S`, `y ∈ S` with `D.Adj x y` has an arc in `F`. -/
def IsCut (D : FinDigraph V E) (S : Finset V) (F : Finset E) : Prop :=
  ∀ ⦃x y : V⦄, D.Adj x y → x ∉ S → y ∈ S → ∃ e ∈ F, D.tail e = x ∧ D.head e = y

/-- A simple directed `xz`-path in `D^s`, represented as a vertex-`Nodup` chain. -/
def IsSimplePath (D : FinDigraph V E) (x z : V) (l : List V) : Prop :=
  l.head? = some x ∧ l.getLast? = some z ∧ l.IsChain D.Adj ∧ l.Nodup

/-- Finset of all simple directed `xz`-paths in `D^s`. -/
noncomputable def simplePaths [Fintype V] (D : FinDigraph V E) (x z : V) :
    Finset { l : List V // l.Nodup } :=
  by
    classical
    exact Finset.univ.filter fun l =>
      l.1.head? = some x ∧ l.1.getLast? = some z ∧ l.1.IsChain D.Adj

lemma mem_simplePaths [Fintype V] {D : FinDigraph V E} {x z : V} {l : { l : List V // l.Nodup }} :
    l ∈ simplePaths D x z ↔ IsSimplePath D x z l.1 := by
  classical
  simp [simplePaths, IsSimplePath, l.2]

lemma exists_isSimplePath_of_reachable {D : FinDigraph V E} {x z : V}
    (hr : D.Reachable x z) : ∃ l : List V, IsSimplePath D x z l := by
  classical
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
      refine ⟨[z], rfl, rfl, List.isChain_singleton z, by simp⟩
  | @head a b h_adj _ ih =>
      rcases ih with ⟨l, hhead, hlast, hchain, hnodup⟩
      by_cases ha : a ∈ l
      · rcases List.mem_iff_append.mp ha with ⟨l₁, l₂, rfl⟩
        have hne : a :: l₂ ≠ [] := List.cons_ne_nil a l₂
        refine ⟨a :: l₂, rfl, ?_, ?_, ?_⟩
        · rw [List.getLast?_append_of_ne_nil l₁ hne] at hlast
          exact hlast
        · exact (List.isChain_split.mp hchain).2
        · exact (List.nodup_append.mp hnodup).2.1
      · cases l with
        | nil => simp at hhead
        | cons b' rest =>
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            refine ⟨a :: b' :: rest, rfl, ?_, ?_, ?_⟩
            · simpa using hlast
            · exact List.isChain_cons_cons.mpr ⟨h_adj, hchain⟩
            · exact List.nodup_cons.mpr ⟨ha, hnodup⟩

lemma simplePaths_nonempty_of_reachable [Fintype V] {D : FinDigraph V E} {x z : V}
    (hr : D.Reachable x z) : (simplePaths D x z).Nonempty := by
  obtain ⟨l, hl⟩ := exists_isSimplePath_of_reachable hr
  exact ⟨⟨l, hl.2.2.2⟩, mem_simplePaths.mpr hl⟩

/-- Product of edge weights along a vertex list. -/
def listProd (υ : V → V → ℝ) : List V → ℝ
  | [] => 1
  | [_] => 1
  | x :: y :: rest => υ x y * listProd υ (y :: rest)

lemma listProd_nonneg {D : FinDigraph V E} {υ : V → V → ℝ}
    (hυ : ∀ a b, D.Adj a b → 0 ≤ υ a b) :
    ∀ {l : List V}, l.IsChain D.Adj → 0 ≤ listProd υ l
  | [], _ => by simp [listProd]
  | [_], _ => by simp [listProd]
  | a :: b :: rest, h => by
      have hab : D.Adj a b := (List.isChain_cons_cons.mp h).1
      have hrest : (b :: rest).IsChain D.Adj := (List.isChain_cons_cons.mp h).2
      simpa [listProd] using mul_nonneg (hυ a b hab) (listProd_nonneg hυ hrest)

lemma listProd_ge_one {D : FinDigraph V E} {υ : V → V → ℝ}
    (hυ : ∀ a b, D.Adj a b → 1 ≤ υ a b) :
    ∀ {l : List V}, l.IsChain D.Adj → 1 ≤ listProd υ l
  | [], _ => by simp [listProd]
  | [_], _ => by simp [listProd]
  | a :: b :: rest, h => by
      have hab : D.Adj a b := (List.isChain_cons_cons.mp h).1
      have hrest : (b :: rest).IsChain D.Adj := (List.isChain_cons_cons.mp h).2
      simpa [listProd] using
        one_le_mul_of_one_le_of_one_le (hυ a b hab) (listProd_ge_one hυ hrest)

lemma listProd_mono {D : FinDigraph V E} {υ₁ υ₂ : V → V → ℝ}
    (hnonneg : ∀ a b, D.Adj a b → 0 ≤ υ₁ a b)
    (hle : ∀ a b, D.Adj a b → υ₁ a b ≤ υ₂ a b) :
    ∀ {l : List V}, l.IsChain D.Adj → listProd υ₁ l ≤ listProd υ₂ l
  | [], _ => by simp [listProd]
  | [_], _ => by simp [listProd]
  | a :: b :: rest, h => by
      have hab : D.Adj a b := (List.isChain_cons_cons.mp h).1
      have hrest : (b :: rest).IsChain D.Adj := (List.isChain_cons_cons.mp h).2
      simp only [listProd]
      exact mul_le_mul (hle a b hab) (listProd_mono hnonneg hle hrest)
        (listProd_nonneg hnonneg hrest)
        (le_trans (hnonneg a b hab) (hle a b hab))

lemma listProd_split (υ : V → V → ℝ) (l₁ : List V) (v : V) (l₂ : List V) :
    listProd υ (l₁ ++ v :: l₂) = listProd υ (l₁ ++ [v]) * listProd υ (v :: l₂) := by
  induction l₁ with
  | nil => simp [listProd]
  | cons a t ih =>
      cases t with
      | nil => simp [listProd]
      | cons b t' =>
          change υ a b * listProd υ (b :: t' ++ v :: l₂) =
            υ a b * listProd υ (b :: t' ++ [v]) * listProd υ (v :: l₂)
          rw [ih, mul_assoc]

/-- Minimum path product `underline υ x z` over simple directed `xz`-paths. -/
noncomputable def underline [Fintype V] (D : FinDigraph V E) (υ : V → V → ℝ) (x z : V) : ℝ :=
  by
    classical
    exact if h : (simplePaths D x z).Nonempty
      then ((simplePaths D x z).image (fun l => listProd υ l.1)).min' (h.image _)
      else 0

lemma underline_le_of_isSimplePath [Fintype V] {D : FinDigraph V E} (υ : V → V → ℝ)
    {x z : V} {l : List V} (hl : IsSimplePath D x z l) :
    underline D υ x z ≤ listProd υ l := by
  classical
  have hmem : (⟨l, hl.2.2.2⟩ : { l : List V // l.Nodup }) ∈ simplePaths D x z :=
    mem_simplePaths.mpr hl
  have hne : (simplePaths D x z).Nonempty := ⟨_, hmem⟩
  unfold underline
  split_ifs
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨_, hmem, rfl⟩)

lemma exists_isSimplePath_eq_underline [Fintype V] {D : FinDigraph V E} (υ : V → V → ℝ)
    {x z : V} (hr : D.Reachable x z) :
    ∃ l : List V, IsSimplePath D x z l ∧ listProd υ l = underline D υ x z := by
  classical
  have hne : (simplePaths D x z).Nonempty := simplePaths_nonempty_of_reachable hr
  have himg : ((simplePaths D x z).image (fun l => listProd υ l.1)).Nonempty := hne.image _
  have hmin := Finset.min'_mem ((simplePaths D x z).image (fun l => listProd υ l.1)) himg
  rcases Finset.mem_image.mp hmin with ⟨⟨l, _⟩, hlmem, hleq⟩
  refine ⟨l, mem_simplePaths.mp hlmem, ?_⟩
  unfold underline
  split_ifs
  exact hleq

lemma underline_nonneg [Fintype V] {D : FinDigraph V E} {υ : V → V → ℝ}
    (hυ : ∀ a b, D.Adj a b → 0 ≤ υ a b) (x z : V) :
    0 ≤ underline D υ x z := by
  classical
  unfold underline
  split_ifs with hne
  · refine Finset.le_min' _ _ _ ?_
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨⟨l, _⟩, hlmem, rfl⟩
    exact listProd_nonneg hυ (mem_simplePaths.mp hlmem).2.2.1
  · exact le_rfl

lemma underline_mono [Fintype V] {D : FinDigraph V E} {υ₁ υ₂ : V → V → ℝ}
    (hnonneg : ∀ a b, D.Adj a b → 0 ≤ υ₁ a b)
    (hle : ∀ a b, D.Adj a b → υ₁ a b ≤ υ₂ a b)
    {x z : V} (hr : D.Reachable x z) :
    underline D υ₁ x z ≤ underline D υ₂ x z := by
  obtain ⟨l, hl, hleq⟩ := exists_isSimplePath_eq_underline υ₂ hr
  calc
    underline D υ₁ x z ≤ listProd υ₁ l := underline_le_of_isSimplePath υ₁ hl
    _ ≤ listProd υ₂ l := listProd_mono hnonneg hle hl.2.2.1
    _ = underline D υ₂ x z := hleq

/-- For weights `υ ≥ 1`, any directed walk (even non-simple) bounds `underline υ x z` above. -/
lemma underline_le_of_isChain [Fintype V] {D : FinDigraph V E} {υ : V → V → ℝ}
    (hυ : ∀ a b, D.Adj a b → 1 ≤ υ a b) :
    ∀ {n : ℕ} {l : List V} {x z : V},
      l.length = n → l.head? = some x → l.getLast? = some z → l.IsChain D.Adj →
      underline D υ x z ≤ listProd υ l
  | n, l, x, z, hlen, hhead, hlast, hchain => by
      classical
      by_cases hnodup : l.Nodup
      · exact underline_le_of_isSimplePath υ ⟨hhead, hlast, hchain, hnodup⟩
      · have hnot : ∃ v : V, ∃ l₁ l₂ l₃ : List V, l = l₁ ++ v :: l₂ ++ v :: l₃ := by
          clear hlen hhead hlast hchain
          induction l with
          | nil => simp at hnodup
          | cons a t ih =>
              rw [List.nodup_cons] at hnodup
              by_cases ha : a ∈ t
              · rcases List.mem_iff_append.mp ha with ⟨l₂, l₃, rfl⟩
                exact ⟨a, [], l₂, l₃, by simp⟩
              · have htnodup : ¬ t.Nodup := fun ht => hnodup ⟨ha, ht⟩
                rcases ih htnodup with ⟨v, l₁, l₂, l₃, rfl⟩
                exact ⟨v, a :: l₁, l₂, l₃, by simp⟩
        rcases hnot with ⟨v, l₁, l₂, l₃, rfl⟩
        let l' := l₁ ++ v :: l₃
        have hlt : l'.length < (l₁ ++ v :: l₂ ++ v :: l₃).length := by
          simp [l', List.length_append]
        have hhead' : l'.head? = some x := by
          cases l₁ with
          | nil => simpa [l'] using hhead
          | cons a t => simpa [l'] using hhead
        have hlast' : l'.getLast? = some z := by
          have hne₃ : v :: l₃ ≠ [] := List.cons_ne_nil v l₃
          have h1 : l₁ ++ v :: l₂ ++ v :: l₃ = (l₁ ++ v :: l₂) ++ v :: l₃ := by
            simp [List.append_assoc]
          rw [h1, List.getLast?_append_of_ne_nil (l₁ ++ v :: l₂) hne₃] at hlast
          simpa [l', List.getLast?_append_of_ne_nil l₁ hne₃] using hlast
        have hchain_split1 : ((l₁ ++ v :: l₂) ++ [v]).IsChain D.Adj ∧ (v :: l₃).IsChain D.Adj := by
          have h' : ((l₁ ++ v :: l₂) ++ v :: l₃).IsChain D.Adj := by
            simpa [List.append_assoc] using hchain
          exact List.isChain_split.mp h'
        have hchain_split2 : (l₁ ++ [v]).IsChain D.Adj ∧ (v :: l₂ ++ [v]).IsChain D.Adj := by
          have h'' : (l₁ ++ v :: (l₂ ++ [v])).IsChain D.Adj := by
            simpa [List.append_assoc] using hchain_split1.1
          exact List.isChain_split.mp h''
        have hchain' : l'.IsChain D.Adj :=
          List.isChain_split.mpr ⟨hchain_split2.1, hchain_split1.2⟩
        have hrec := underline_le_of_isChain hυ (n := l'.length) (l := l') (x := x) (z := z)
          rfl hhead' hlast' hchain'
        have hprod_eq :
            listProd υ (l₁ ++ v :: l₂ ++ v :: l₃) =
              listProd υ (l₁ ++ [v]) * (listProd υ (v :: l₂ ++ [v]) * listProd υ (v :: l₃)) := by
          have h1 : l₁ ++ v :: l₂ ++ v :: l₃ = (l₁ ++ v :: l₂) ++ v :: l₃ := by
            simp [List.append_assoc]
          rw [h1, listProd_split υ (l₁ ++ v :: l₂) v l₃]
          have h2 : (l₁ ++ v :: l₂) ++ [v] = l₁ ++ v :: (l₂ ++ [v]) := by
            simp [List.append_assoc]
          rw [h2, listProd_split υ l₁ v (l₂ ++ [v]), mul_assoc]
          rfl
        have hprod'_eq : listProd υ l' = listProd υ (l₁ ++ [v]) * listProd υ (v :: l₃) :=
          listProd_split υ l₁ v l₃
        have hnonneg_a : ∀ a b, D.Adj a b → 0 ≤ υ a b := fun a b hab => le_trans zero_le_one (hυ a b hab)
        have p1_nonneg : 0 ≤ listProd υ (l₁ ++ [v]) := listProd_nonneg hnonneg_a hchain_split2.1
        have p2_ge_one : 1 ≤ listProd υ (v :: l₂ ++ [v]) := listProd_ge_one hυ hchain_split2.2
        have p3_nonneg : 0 ≤ listProd υ (v :: l₃) := listProd_nonneg hnonneg_a hchain_split1.2
        have hprod_le : listProd υ l' ≤ listProd υ (l₁ ++ v :: l₂ ++ v :: l₃) := by
          rw [hprod'_eq, hprod_eq]
          have hmid : listProd υ (v :: l₃) ≤ listProd υ (v :: l₂ ++ [v]) * listProd υ (v :: l₃) :=
            le_mul_of_one_le_left p3_nonneg p2_ge_one
          exact mul_le_mul_of_nonneg_left hmid p1_nonneg
        exact le_trans hrec hprod_le
termination_by n => n
decreasing_by
  subst hlen
  exact hlt

end Digraph

section LCL

variable {V E Ω : Type*}

/-- Local risk contribution at `(e, z)` for `z ∈ R_D(head e)`. -/
noncomputable def riskPt [Fintype V] [Fintype Ω] (D : FinDigraph V E) (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E) (υ : V → V → ℝ) (e : E) (z : V) : ℝ :=
  condProb μ (fun ω => e ∈ F ω) (fun ω => z ∈ A ω) * underline D υ (D.tail e) z

/-- Risk `ρ^{A, F}_ω(e)` of arc `e`. -/
noncomputable def risk [Fintype V] [Fintype Ω] (D : FinDigraph V E) (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E) (υ : V → V → ℝ) (e : E) : ℝ :=
  ((D.reachableFinset (D.head e)).image (riskPt D μ A F υ e)).min'
    ((D.reachableFinset_nonempty (D.head e)).image _)

lemma risk_le_riskPt [Fintype V] [Fintype Ω] {D : FinDigraph V E} (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E) (υ : V → V → ℝ)
    {e : E} {z : V} (hz : D.Reachable (D.head e) z) :
    risk D μ A F υ e ≤ riskPt D μ A F υ e z := by
  refine Finset.min'_le _ _ (Finset.mem_image.mpr ⟨z, D.mem_reachableFinset.2 hz, rfl⟩)

lemma exists_reachable_eq_risk [Fintype V] [Fintype Ω] {D : FinDigraph V E} (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E) (υ : V → V → ℝ) (e : E) :
    ∃ z : V, D.Reachable (D.head e) z ∧ riskPt D μ A F υ e z = risk D μ A F υ e := by
  have himg : ((D.reachableFinset (D.head e)).image (riskPt D μ A F υ e)).Nonempty :=
    (D.reachableFinset_nonempty (D.head e)).image _
  have hmem := Finset.min'_mem _ himg
  rcases Finset.mem_image.mp hmem with ⟨z, hz, hzeq⟩
  exact ⟨z, D.mem_reachableFinset.1 hz, hzeq⟩

lemma risk_nonneg [Fintype V] [Fintype Ω] {D : FinDigraph V E} (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E) {υ : V → V → ℝ}
    (hυ : ∀ a b, D.Adj a b → 0 ≤ υ a b) (e : E) :
    0 ≤ risk D μ A F υ e := by
  obtain ⟨z, _, hzeq⟩ := exists_reachable_eq_risk μ A F υ e
  rw [← hzeq]
  exact mul_nonneg (condProb_nonneg μ _ _) (underline_nonneg hυ _ _)

lemma risk_mono [Fintype V] [Fintype Ω] {D : FinDigraph V E} (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E) {υ₁ υ₂ : V → V → ℝ}
    (hnonneg : ∀ a b, D.Adj a b → 0 ≤ υ₁ a b)
    (hle : ∀ a b, D.Adj a b → υ₁ a b ≤ υ₂ a b) (e : E) :
    risk D μ A F υ₁ e ≤ risk D μ A F υ₂ e := by
  obtain ⟨z, hz, hzeq⟩ := exists_reachable_eq_risk μ A F υ₂ e
  have hreach : D.Reachable (D.tail e) z :=
    D.reachable_trans (D.reachable_of_adj ⟨e, rfl, rfl⟩) hz
  calc
    risk D μ A F υ₁ e ≤ riskPt D μ A F υ₁ e z := risk_le_riskPt μ A F υ₁ hz
    _ ≤ riskPt D μ A F υ₂ e z := by
        unfold riskPt
        exact mul_le_mul_of_nonneg_left (underline_mono hnonneg hle hreach) (condProb_nonneg μ _ _)
    _ = risk D μ A F υ₂ e := hzeq

private noncomputable def iterWeight [Fintype V] [Fintype E] [Fintype Ω]
    (D : FinDigraph V E) (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E) : ℕ → V → V → ℝ
  | 0, _, _ => 0
  | n + 1, x, y => 1 + ∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F n) e

private lemma iterWeight_nonneg [Fintype V] [Fintype E] [Fintype Ω]
    (D : FinDigraph V E) (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E) :
    ∀ n x y, D.Adj x y → 0 ≤ iterWeight D μ A F n x y
  | 0, _, _, _ => le_rfl
  | n + 1, x, y, _ => by
      simp only [iterWeight]
      have hr : ∀ e ∈ D.edgesBetween x y, 0 ≤ risk D μ A F (iterWeight D μ A F n) e :=
        fun e _ => risk_nonneg μ A F (iterWeight_nonneg D μ A F n) e
      linarith [Finset.sum_nonneg hr]

private lemma iterWeight_one_le_succ [Fintype V] [Fintype E] [Fintype Ω]
    (D : FinDigraph V E) (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E) (n : ℕ) (x y : V) :
    1 ≤ iterWeight D μ A F (n + 1) x y := by
  simp only [iterWeight]
  have hr : ∀ e ∈ D.edgesBetween x y, 0 ≤ risk D μ A F (iterWeight D μ A F n) e :=
    fun e _ => risk_nonneg μ A F (iterWeight_nonneg D μ A F n) e
  linarith [Finset.sum_nonneg hr]

private lemma iterWeight_mono_step [Fintype V] [Fintype E] [Fintype Ω]
    (D : FinDigraph V E) (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E) :
    ∀ n x y, D.Adj x y → iterWeight D μ A F n x y ≤ iterWeight D μ A F (n + 1) x y
  | 0, x, y, _ => le_trans zero_le_one (iterWeight_one_le_succ D μ A F 0 x y)
  | n + 1, x, y, _ => by
      simp only [iterWeight]
      refine add_le_add_right (Finset.sum_le_sum fun e _ => ?_) 1
      exact risk_mono μ A F (iterWeight_nonneg D μ A F n) (iterWeight_mono_step D μ A F n) e

private lemma iterWeight_le_omega [Fintype V] [Fintype E] [Fintype Ω]
    (D : FinDigraph V E) (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E) (ω : V → V → ℝ)
    (hω_nonneg : ∀ x y, D.Adj x y → 0 ≤ ω x y)
    (hω_cond : ∀ x y, D.Adj x y → 1 + ∑ e ∈ D.edgesBetween x y, risk D μ A F ω e ≤ ω x y) :
    ∀ n x y, D.Adj x y → iterWeight D μ A F n x y ≤ ω x y
  | 0, x, y, h => hω_nonneg x y h
  | n + 1, x, y, h => by
      simp only [iterWeight]
      have hsum :
          ∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F n) e ≤
            ∑ e ∈ D.edgesBetween x y, risk D μ A F ω e := by
        refine Finset.sum_le_sum fun e _ => ?_
        exact risk_mono μ A F (iterWeight_nonneg D μ A F n) (iterWeight_le_omega D μ A F ω hω_nonneg hω_cond n) e
      linarith [hω_cond x y h]

private lemma path_telescope_bound [DecidableEq V] [Fintype Ω]
    (D : FinDigraph V E) (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (a b : V → V → ℝ)
    (ha : ∀ u v, D.Adj u v → 0 ≤ a u v)
    (hle : ∀ u v, D.Adj u v → a u v ≤ b u v)
    (hb : ∀ u v, D.Adj u v → 1 ≤ b u v)
    (hedge : ∀ u v, D.Adj u v →
      probEvent μ (fun ω => v ∈ A ω) ≤
        probEvent μ (fun ω => u ∈ A ω) * a u v + b u v - a u v) :
    ∀ {l : List V} {x z : V},
      l.head? = some x → l.getLast? = some z → l.IsChain D.Adj →
      probEvent μ (fun ω => z ∈ A ω) ≤
        probEvent μ (fun ω => x ∈ A ω) * listProd a l + listProd b l - listProd a l
  | [], _, _, hhead, _, _ => by simp at hhead
  | [u], x, z, hhead, hlast, _ => by
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
      subst hhead; subst hlast
      simp [listProd]
  | u :: v :: rest, x, z, hhead, hlast, hchain => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have huv : D.Adj u v := (List.isChain_cons_cons.mp hchain).1
      have hrest : (v :: rest).IsChain D.Adj := (List.isChain_cons_cons.mp hchain).2
      have hlast' : (v :: rest).getLast? = some z := by simpa using hlast
      have ih := path_telescope_bound D μ A a b ha hle hb hedge (l := v :: rest) rfl hlast' hrest
      have hv := hedge u v huv
      have hPa_nonneg : 0 ≤ listProd a (v :: rest) := listProd_nonneg ha hrest
      have hPa_le_Pb : listProd a (v :: rest) ≤ listProd b (v :: rest) :=
        listProd_mono ha hle hrest
      have hb_ge_one : 1 ≤ b u v := hb u v huv
      have hdiff_nonneg : 0 ≤ (b u v - 1) * (listProd b (v :: rest) - listProd a (v :: rest)) :=
        mul_nonneg (sub_nonneg.mpr hb_ge_one) (sub_nonneg.mpr hPa_le_Pb)
      have hmul :
          probEvent μ (fun ω => v ∈ A ω) * listProd a (v :: rest) ≤
            (probEvent μ (fun ω => u ∈ A ω) * a u v + b u v - a u v) * listProd a (v :: rest) :=
        mul_le_mul_of_nonneg_right hv hPa_nonneg
      simp only [listProd]
      linarith

private lemma claim_generalizedn [Fintype V] [DecidableEq V] [Fintype E] [Fintype Ω]
    (D : FinDigraph V E) (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E) (n : ℕ)
    (hn : ∀ x y, D.Adj x y →
      probEvent μ (fun ω => y ∈ A ω) ≤
        probEvent μ (fun ω => x ∈ A ω) * iterWeight D μ A F n x y +
          iterWeight D μ A F (n + 1) x y - iterWeight D μ A F n x y) :
    ∀ x z, D.Reachable x z →
      probEvent μ (fun ω => z ∈ A ω) ≤
        probEvent μ (fun ω => x ∈ A ω) * underline D (iterWeight D μ A F n) x z +
          underline D (iterWeight D μ A F (n + 1)) x z -
          underline D (iterWeight D μ A F n) x z := by
  intro x z hreach
  obtain ⟨l, hl, hleq⟩ := exists_isSimplePath_eq_underline (iterWeight D μ A F (n + 1)) hreach
  have hpath := path_telescope_bound D μ A
    (iterWeight D μ A F n) (iterWeight D μ A F (n + 1))
    (iterWeight_nonneg D μ A F n) (iterWeight_mono_step D μ A F n)
    (fun u v _ => iterWeight_one_le_succ D μ A F n u v) hn hl.1 hl.2.1 hl.2.2.1
  have hPx_le_one : probEvent μ (fun ω => x ∈ A ω) ≤ 1 := probEvent_le_one μ _
  have hunder_le : underline D (iterWeight D μ A F n) x z ≤ listProd (iterWeight D μ A F n) l :=
    underline_le_of_isSimplePath (iterWeight D μ A F n) hl
  have hswap :
      (probEvent μ (fun ω => x ∈ A ω) - 1) * listProd (iterWeight D μ A F n) l ≤
        (probEvent μ (fun ω => x ∈ A ω) - 1) * underline D (iterWeight D μ A F n) x z :=
    mul_le_mul_of_nonpos_left hunder_le (sub_nonpos.mpr hPx_le_one)
  rw [hleq] at hpath
  linarith

private lemma lemma_n [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Ω]
    (D : FinDigraph V E) (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E)
    (hOut : probEvent μ (fun ω => IsOutClosed D (A ω)) = 1)
    (hCut : probEvent μ (fun ω => IsCut D (A ω) (F ω)) = 1) :
    ∀ n x y, D.Adj x y →
      probEvent μ (fun ω => y ∈ A ω) ≤
        probEvent μ (fun ω => x ∈ A ω) * iterWeight D μ A F n x y +
          iterWeight D μ A F (n + 1) x y - iterWeight D μ A F n x y
  | 0, x, y, _ => by
      have hy_le : probEvent μ (fun ω => y ∈ A ω) ≤ 1 := probEvent_le_one μ _
      have hr : ∀ e ∈ D.edgesBetween x y, 0 ≤ risk D μ A F (iterWeight D μ A F 0) e :=
        fun e _ => risk_nonneg μ A F (iterWeight_nonneg D μ A F 0) e
      have hsum : 0 ≤ ∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F 0) e := Finset.sum_nonneg hr
      change probEvent μ (fun ω => y ∈ A ω) ≤
        probEvent μ (fun ω => x ∈ A ω) * 0 + (1 + ∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F 0) e) - 0
      linarith
  | n + 1, x, y, hxy => by
      have hOut_pos := forall_pos_of_probEvent_eq_one μ hOut
      have hCut_pos := forall_pos_of_probEvent_eq_one μ hCut
      have h_out_xy : ∀ ω, (0 < μ.prob ω → x ∈ A ω → y ∈ A ω) := fun ω hpos hx =>
        hOut_pos ω hpos hxy hx
      have h_split_eq :
          probEvent μ (fun ω => y ∈ A ω) =
            probEvent μ (fun ω => x ∈ A ω) + probEvent μ (fun ω => x ∉ A ω ∧ y ∈ A ω) := by
        classical
        have hpos_split :
            probEvent μ (fun ω => y ∈ A ω) =
              probEvent μ (fun ω => 0 < μ.prob ω ∧ y ∈ A ω) := by
          unfold probEvent
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h0 : 0 < μ.prob ω
          · simp [h0]
          · have h0' : μ.prob ω = 0 := le_antisymm (not_lt.mp h0) (μ.nonneg ω)
            simp [h0']
        have hpos_x :
            probEvent μ (fun ω => x ∈ A ω) =
              probEvent μ (fun ω => 0 < μ.prob ω ∧ x ∈ A ω) := by
          unfold probEvent
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h0 : 0 < μ.prob ω
          · simp [h0]
          · have h0' : μ.prob ω = 0 := le_antisymm (not_lt.mp h0) (μ.nonneg ω)
            simp [h0']
        have hpos_diff :
            probEvent μ (fun ω => x ∉ A ω ∧ y ∈ A ω) =
              probEvent μ (fun ω => ¬ (0 < μ.prob ω ∧ x ∈ A ω) ∧ (0 < μ.prob ω ∧ y ∈ A ω)) := by
          unfold probEvent
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h0 : 0 < μ.prob ω
          · simp [h0]
          · have h0' : μ.prob ω = 0 := le_antisymm (not_lt.mp h0) (μ.nonneg ω)
            simp [h0']
        rw [hpos_split, hpos_x, hpos_diff]
        exact probEvent_split μ fun ω ⟨h0, hx⟩ => ⟨h0, h_out_xy ω h0 hx⟩
      have h_cut_union :
          probEvent μ (fun ω => x ∉ A ω ∧ y ∈ A ω) ≤
            ∑ e ∈ D.edgesBetween x y, probEvent μ (fun ω => e ∈ F ω ∧ y ∈ A ω) := by
        have hpos_cut :
            probEvent μ (fun ω => x ∉ A ω ∧ y ∈ A ω) =
              probEvent μ (fun ω => 0 < μ.prob ω ∧ x ∉ A ω ∧ y ∈ A ω) := by
          classical
          unfold probEvent
          refine Finset.sum_congr rfl fun ω _ => ?_
          by_cases h0 : 0 < μ.prob ω
          · simp [h0]
          · have h0' : μ.prob ω = 0 := le_antisymm (not_lt.mp h0) (μ.nonneg ω)
            simp [h0']
        rw [hpos_cut]
        refine probEvent_union_le μ (D.edgesBetween x y) _ _ ?_
        intro ω ⟨hpos, hxnot, hy⟩
        obtain ⟨e, heF, htail, hhead⟩ := hCut_pos ω hpos hxy hxnot hy
        exact ⟨e, D.mem_edgesBetween.mpr ⟨htail, hhead⟩, heF, hy⟩
      have ih := lemma_n D μ A F hOut hCut n
      have hgen := claim_generalizedn D μ A F n ih
      have h_each : ∀ e ∈ D.edgesBetween x y,
          probEvent μ (fun ω => e ∈ F ω ∧ y ∈ A ω) ≤
            probEvent μ (fun ω => x ∈ A ω) * risk D μ A F (iterWeight D μ A F n) e +
              risk D μ A F (iterWeight D μ A F (n + 1)) e -
              risk D μ A F (iterWeight D μ A F n) e := by
        intro e he
        obtain ⟨htail, hhead⟩ := D.mem_edgesBetween.mp he
        obtain ⟨z, hzreach, hzmin⟩ := exists_reachable_eq_risk μ A F (iterWeight D μ A F (n + 1)) e
        have hzreach_y : D.Reachable y z := hhead ▸ hzreach
        have hzreach_x : D.Reachable x z :=
          D.reachable_trans (D.reachable_of_adj hxy) hzreach_y
        have h_yz :
            probEvent μ (fun ω => e ∈ F ω ∧ y ∈ A ω) ≤
              probEvent μ (fun ω => e ∈ F ω ∧ z ∈ A ω) := by
          have hpos_e :
              probEvent μ (fun ω => e ∈ F ω ∧ y ∈ A ω) =
                probEvent μ (fun ω => 0 < μ.prob ω ∧ e ∈ F ω ∧ y ∈ A ω) := by
            classical
            unfold probEvent
            refine Finset.sum_congr rfl fun ω _ => ?_
            by_cases h0 : 0 < μ.prob ω
            · simp [h0]
            · have h0' : μ.prob ω = 0 := le_antisymm (not_lt.mp h0) (μ.nonneg ω)
              simp [h0']
          rw [hpos_e]
          refine probEvent_mono μ fun ω ⟨h0, heF, hy⟩ => ?_
          exact ⟨heF, (hOut_pos ω h0).reachable hzreach_y hy⟩
        have h_cond :
            probEvent μ (fun ω => e ∈ F ω ∧ z ∈ A ω) =
              condProb μ (fun ω => e ∈ F ω) (fun ω => z ∈ A ω) *
                probEvent μ (fun ω => z ∈ A ω) :=
          (condProb_mul_probEvent μ _ _).symm
        have hz_bound := hgen x z hzreach_x
        have hcp_nonneg : 0 ≤ condProb μ (fun ω => e ∈ F ω) (fun ω => z ∈ A ω) :=
          condProb_nonneg μ _ _
        have hmul_bound :
            probEvent μ (fun ω => e ∈ F ω ∧ y ∈ A ω) ≤
              probEvent μ (fun ω => x ∈ A ω) *
                  riskPt D μ A F (iterWeight D μ A F n) e z +
                riskPt D μ A F (iterWeight D μ A F (n + 1)) e z -
                riskPt D μ A F (iterWeight D μ A F n) e z := by
          have h1 :
              condProb μ (fun ω => e ∈ F ω) (fun ω => z ∈ A ω) *
                  probEvent μ (fun ω => z ∈ A ω) ≤
                condProb μ (fun ω => e ∈ F ω) (fun ω => z ∈ A ω) *
                  (probEvent μ (fun ω => x ∈ A ω) * underline D (iterWeight D μ A F n) x z +
                    underline D (iterWeight D μ A F (n + 1)) x z -
                    underline D (iterWeight D μ A F n) x z) :=
            mul_le_mul_of_nonneg_left hz_bound hcp_nonneg
          have h2 : probEvent μ (fun ω => e ∈ F ω ∧ y ∈ A ω) ≤
              condProb μ (fun ω => e ∈ F ω) (fun ω => z ∈ A ω) *
                (probEvent μ (fun ω => x ∈ A ω) * underline D (iterWeight D μ A F n) x z +
                  underline D (iterWeight D μ A F (n + 1)) x z -
                  underline D (iterWeight D μ A F n) x z) :=
            le_trans (le_trans h_yz (le_of_eq h_cond)) h1
          unfold riskPt
          rw [htail]
          linarith [h2]
        have hrisk_le :
            risk D μ A F (iterWeight D μ A F n) e ≤
              riskPt D μ A F (iterWeight D μ A F n) e z :=
          risk_le_riskPt μ A F (iterWeight D μ A F n) hzreach
        have hPx_le_one : probEvent μ (fun ω => x ∈ A ω) ≤ 1 := probEvent_le_one μ _
        have hswap :
            (probEvent μ (fun ω => x ∈ A ω) - 1) * riskPt D μ A F (iterWeight D μ A F n) e z ≤
              (probEvent μ (fun ω => x ∈ A ω) - 1) * risk D μ A F (iterWeight D μ A F n) e :=
          mul_le_mul_of_nonpos_left hrisk_le (sub_nonpos.mpr hPx_le_one)
        rw [hzmin] at hmul_bound
        linarith
      have h_sum_each :
          ∑ e ∈ D.edgesBetween x y, probEvent μ (fun ω => e ∈ F ω ∧ y ∈ A ω) ≤
            probEvent μ (fun ω => x ∈ A ω) *
                (∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F n) e) +
              (∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F (n + 1)) e) -
              (∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F n) e) := by
        calc
          ∑ e ∈ D.edgesBetween x y, probEvent μ (fun ω => e ∈ F ω ∧ y ∈ A ω)
            ≤ ∑ e ∈ D.edgesBetween x y,
                (probEvent μ (fun ω => x ∈ A ω) * risk D μ A F (iterWeight D μ A F n) e +
                  risk D μ A F (iterWeight D μ A F (n + 1)) e -
                  risk D μ A F (iterWeight D μ A F n) e) :=
                Finset.sum_le_sum h_each
          _ = probEvent μ (fun ω => x ∈ A ω) *
                (∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F n) e) +
              (∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F (n + 1)) e) -
              (∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F n) e) := by
                simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
                  ← Finset.mul_sum]
      have hw1 : iterWeight D μ A F (n + 1) x y =
          1 + ∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F n) e := rfl
      have hw2 : iterWeight D μ A F (n + 2) x y =
          1 + ∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F (n + 1)) e := rfl
      have hmain :
          probEvent μ (fun ω => y ∈ A ω) ≤
            probEvent μ (fun ω => x ∈ A ω) *
                (1 + ∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F n) e) +
              (1 + ∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F (n + 1)) e) -
              (1 + ∑ e ∈ D.edgesBetween x y, risk D μ A F (iterWeight D μ A F n) e) := by
        linarith
      change probEvent μ (fun ω => y ∈ A ω) ≤
        probEvent μ (fun ω => x ∈ A ω) * iterWeight D μ A F (n + 1) x y +
          iterWeight D μ A F (n + 2) x y - iterWeight D μ A F (n + 1) x y
      rw [hw1, hw2]
      exact hmain

/-- **Bernshteyn's Local Cut Lemma (2017, Theorem 2.5)**:
If `A` is out-closed with probability 1, `F` is an `A`-cut with probability 1,
and `ω : V → V → ℝ` satisfies `ω(x, y) ≥ 1 + ∑_{e ∈ E(x, y)} ρ^{A,F}_ω(e)`
for every simple arc `x → y`, then `Pr(y ∈ A) ≤ Pr(x ∈ A) · ω(x, y)`. -/
theorem local_cut_lemma [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Ω]
    (D : FinDigraph V E) (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E)
    (hOut : probEvent μ (fun ω => IsOutClosed D (A ω)) = 1)
    (hCut : probEvent μ (fun ω => IsCut D (A ω) (F ω)) = 1)
    (ω : V → V → ℝ)
    (hω_one : ∀ x y, D.Adj x y → 1 ≤ ω x y)
    (hω_cond : ∀ x y, D.Adj x y → 1 + ∑ e ∈ D.edgesBetween x y, risk D μ A F ω e ≤ ω x y) :
    ∀ x y, D.Adj x y →
      probEvent μ (fun ω => y ∈ A ω) ≤ probEvent μ (fun ω => x ∈ A ω) * ω x y := by
  intro x y hxy
  have hω_nonneg : ∀ a b, D.Adj a b → 0 ≤ ω a b :=
    fun a b hab => le_trans zero_le_one (hω_one a b hab)
  have hmono : Monotone (fun n => iterWeight D μ A F n x y) :=
    monotone_nat_of_le_succ fun n => iterWeight_mono_step D μ A F n x y hxy
  have hbdd : BddAbove (Set.range (fun n => iterWeight D μ A F n x y)) := by
    refine ⟨ω x y, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact iterWeight_le_omega D μ A F ω hω_nonneg hω_cond n x y hxy
  let ω_inf : ℝ := ⨆ n, iterWeight D μ A F n x y
  have htend : Filter.Tendsto (fun n => iterWeight D μ A F n x y) Filter.atTop (nhds ω_inf) :=
    tendsto_atTop_ciSup hmono hbdd
  have htend_succ :
      Filter.Tendsto (fun n => iterWeight D μ A F (n + 1) x y) Filter.atTop (nhds ω_inf) :=
    htend.comp (Filter.tendsto_add_atTop_nat 1)
  have hrhs_tend :
      Filter.Tendsto
        (fun n =>
          probEvent μ (fun ω => x ∈ A ω) * iterWeight D μ A F n x y +
            iterWeight D μ A F (n + 1) x y - iterWeight D μ A F n x y)
        Filter.atTop (nhds (probEvent μ (fun ω => x ∈ A ω) * ω_inf + ω_inf - ω_inf)) :=
    ((tendsto_const_nhds.mul htend).add htend_succ).sub htend
  have h_le_all : ∀ n,
      probEvent μ (fun ω => y ∈ A ω) ≤
        probEvent μ (fun ω => x ∈ A ω) * iterWeight D μ A F n x y +
          iterWeight D μ A F (n + 1) x y - iterWeight D μ A F n x y :=
    fun n => lemma_n D μ A F hOut hCut n x y hxy
  have h_lim : probEvent μ (fun ω => y ∈ A ω) ≤ probEvent μ (fun ω => x ∈ A ω) * ω_inf := by
    have h0 := ge_of_tendsto hrhs_tend (Filter.Eventually.of_forall h_le_all)
    linarith
  have hω_inf_le : ω_inf ≤ ω x y :=
    ciSup_le fun n => iterWeight_le_omega D μ A F ω hω_nonneg hω_cond n x y hxy
  exact le_trans h_lim (mul_le_mul_of_nonneg_left hω_inf_le (probEvent_nonneg μ _))

/-- **Bernshteyn (2017, Corollary 2.6)**:
Along any directed path from `x` to `z`, `Pr(z ∈ A) ≤ Pr(x ∈ A) · underline ω x z`. -/
theorem local_cut_lemma_reachable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype Ω]
    (D : FinDigraph V E) (μ : FinProbSpace Ω)
    (A : Ω → Finset V) (F : Ω → Finset E)
    (hOut : probEvent μ (fun ω => IsOutClosed D (A ω)) = 1)
    (hCut : probEvent μ (fun ω => IsCut D (A ω) (F ω)) = 1)
    (ω : V → V → ℝ)
    (hω_one : ∀ x y, D.Adj x y → 1 ≤ ω x y)
    (hω_cond : ∀ x y, D.Adj x y → 1 + ∑ e ∈ D.edgesBetween x y, risk D μ A F ω e ≤ ω x y)
    {x z : V} (hr : D.Reachable x z) :
    probEvent μ (fun ω => z ∈ A ω) ≤ probEvent μ (fun ω => x ∈ A ω) * underline D ω x z := by
  obtain ⟨l, hl, hleq⟩ := exists_isSimplePath_eq_underline ω hr
  rw [← hleq]
  have h_edge : ∀ u v, D.Adj u v →
      probEvent μ (fun ω => v ∈ A ω) ≤ probEvent μ (fun ω => u ∈ A ω) * ω u v :=
    local_cut_lemma D μ A F hOut hCut ω hω_one hω_cond
  have hpath := path_telescope_bound D μ A ω ω
    (fun u v huv => le_trans zero_le_one (hω_one u v huv))
    (fun _ _ _ => le_rfl) hω_one
    (fun u v huv => by simpa using h_edge u v huv)
    hl.1 hl.2.1 hl.2.2.1
  simpa using hpath

end LCL

section HypercubeLCL

variable {I B Ω : Type*} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype Ω]

/-- **Bernshteyn (2017, Theorem 3.1 — Hypercube / Subset Local Cut Lemma)**:
For a random downwards-closed family `A ω : Finset I → Prop` with `∅ ∈ A` a.s. and
covering bad events `badAt i : Finset B` at the boundary `∂A`, if each bad event `b ∈ badAt i`
has a witness set `supp i b ∋ i` and bound `bound i b ≥ 0` satisfying
`Pr(holds b ∧ ¬ A (Z ∪ supp i b) | Z ∈ A) · ∏_{j ∈ supp i b} τ j ≤ bound i b`
for all `Z` disjoint from `supp i b`, and `1 + ∑_{b ∈ badAt i} bound i b ≤ τ i` for all `i`,
then `1 / ∏_{i} τ i ≤ Pr(univ ∈ A)`. -/
theorem hypercube_local_cut
    (μ : FinProbSpace Ω)
    (A : Ω → Finset I → Prop)
    (hEmpty : probEvent μ (fun ω => A ω ∅) = 1)
    (hDown : probEvent μ (fun ω => ∀ S T : Finset I, T ⊆ S → A ω S → A ω T) = 1)
    (badAt : I → Finset B)
    (holds : B → Ω → Prop)
    (hCover : probEvent μ (fun ω =>
      ∀ (i : I) (S : Finset I), i ∉ S → A ω S → ¬ A ω (insert i S) →
        ∃ b ∈ badAt i, holds b ω) = 1)
    (supp : I → B → Finset I)
    (hsupp_mem : ∀ i b, b ∈ badAt i → i ∈ supp i b)
    (τ : I → ℝ)
    (hτ_one : ∀ i, 1 ≤ τ i)
    (bound : I → B → ℝ)
    (hbound_risk : ∀ i b, b ∈ badAt i → ∀ Z : Finset I, Disjoint Z (supp i b) →
      condProb μ (fun ω => holds b ω ∧ ¬ A ω (Z ∪ supp i b)) (fun ω => A ω Z) *
        (∏ j ∈ supp i b, τ j) ≤ bound i b)
    (hτ_cond : ∀ i, 1 + ∑ b ∈ badAt i, bound i b ≤ τ i) :
    (1 : ℝ) / (∏ i : I, τ i) ≤ probEvent μ (fun ω => A ω Finset.univ) := by
  classical
  let E := { x : I × Finset I × Option B //
    x.1 ∉ x.2.1 ∧ match x.2.2 with | none => True | some b => b ∈ badAt x.1 }
  let D : FinDigraph (Finset I) E :=
    { tail := fun e => insert e.1.1 e.1.2.1
      head := fun e => e.1.2.1 }
  let holdsOpt : Option B → Ω → Prop
    | none => fun _ => False
    | some b => holds b
  let A_set : Ω → Finset (Finset I) := fun ω => Finset.univ.filter (fun S => A ω S)
  let F_set : Ω → Finset E := fun ω =>
    Finset.univ.filter fun e => holdsOpt e.1.2.2 ω ∧ ¬ A ω (insert e.1.1 e.1.2.1)
  have hOut : probEvent μ (fun ω => IsOutClosed D (A_set ω)) = 1 := by
    have hmono :
        probEvent μ (fun ω => ∀ S T : Finset I, T ⊆ S → A ω S → A ω T) ≤
          probEvent μ (fun ω => IsOutClosed D (A_set ω)) := by
      refine probEvent_mono μ fun ω hdown S T hAdj hS => ?_
      rcases hAdj with ⟨e, htail, hhead⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A_set] at hS ⊢
      refine hdown S T ?_ hS
      rw [← htail, ← hhead]
      exact Finset.subset_insert _ _
    exact le_antisymm (probEvent_le_one μ _) (hDown ▸ hmono)
  have hCut : probEvent μ (fun ω => IsCut D (A_set ω) (F_set ω)) = 1 := by
    have hmono :
        probEvent μ (fun ω =>
          ∀ (i : I) (S : Finset I), i ∉ S → A ω S → ¬ A ω (insert i S) →
            ∃ b ∈ badAt i, holds b ω) ≤
          probEvent μ (fun ω => IsCut D (A_set ω) (F_set ω)) := by
      refine probEvent_mono μ fun ω hcov S' S hAdj hS'not hS => ?_
      rcases hAdj with ⟨e0, htail0, hhead0⟩
      have hS_eq : e0.1.2.1 = S := hhead0
      have hi : e0.1.1 ∉ S := hS_eq ▸ e0.2.1
      have hS'_eq : S' = insert e0.1.1 S := by
        calc
          S' = D.tail e0 := htail0.symm
          _ = insert e0.1.1 e0.1.2.1 := rfl
          _ = insert e0.1.1 S := by rw [hS_eq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, A_set] at hS'not hS
      rw [hS'_eq] at hS'not
      obtain ⟨b, hb_mem, hb_holds⟩ := hcov e0.1.1 S hi hS hS'not
      let e : E := ⟨(e0.1.1, S, some b), ⟨hi, hb_mem⟩⟩
      refine ⟨e, ?_, ?_, ?_⟩
      · simpa [F_set, holdsOpt, e] using ⟨hb_holds, hS'not⟩
      · simp [D, e, hS'_eq]
      · simp [D, e]
    exact le_antisymm (probEvent_le_one μ _) (hCover ▸ hmono)
  let ω_fn : Finset I → Finset I → ℝ := fun S' S => ∏ j ∈ S' \ S, τ j
  have h_finset_one_le_prod : ∀ (s : Finset I), 1 ≤ ∏ j ∈ s, τ j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        exact one_le_mul_of_one_le_of_one_le (hτ_one a) ih
  have h_finset_prod_le : ∀ {s t : Finset I}, s ⊆ t → ∏ j ∈ s, τ j ≤ ∏ j ∈ t, τ j := by
    intro s t hst
    rw [← Finset.prod_sdiff hst]
    exact le_mul_of_one_le_left (le_trans zero_le_one (h_finset_one_le_prod s))
      (h_finset_one_le_prod (t \ s))
  have hω_one : ∀ S' S, D.Adj S' S → 1 ≤ ω_fn S' S := by
    intro S' S _
    exact h_finset_one_le_prod (S' \ S)
  have h_edge_unique : ∀ (i : I) (S : Finset I) (hi : i ∉ S) (e : E),
      e ∈ D.edgesBetween (insert i S) S → e.1.1 = i ∧ e.1.2.1 = S := by
    intro i S hi e he
    obtain ⟨htail, hhead⟩ := D.mem_edgesBetween.mp he
    have hS_eq : e.1.2.1 = S := hhead
    have htail_eq : insert e.1.1 S = insert i S := by simpa [D, hS_eq] using htail
    have hei : e.1.1 ∈ insert i S := htail_eq ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hei with h | h
    · exact ⟨h, hS_eq⟩
    · exfalso
      have he_not : e.1.1 ∉ S := hS_eq ▸ e.2.1
      exact he_not h
  have hreach_of_subset : ∀ {S Z : Finset I}, Z ⊆ S →
      D.Reachable S Z ∧ underline D ω_fn S Z ≤ ∏ j ∈ S \ Z, τ j := by
    intro S Z hZS
    have hcard : ∀ n (S : Finset I), (S \ Z).card = n → Z ⊆ S →
        D.Reachable S Z ∧ underline D ω_fn S Z ≤ ∏ j ∈ S \ Z, τ j := by
      intro n
      induction n with
      | zero =>
          intro S hcard hZS
          have hsdiff : S \ Z = ∅ := Finset.card_eq_zero.mp hcard
          have hSZ : S = Z := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hsdiff) hZS
          subst hSZ
          refine ⟨D.reachable_refl S, ?_⟩
          have hsp : IsSimplePath D S S [S] := ⟨rfl, rfl, List.isChain_singleton S, by simp⟩
          calc
            underline D ω_fn S S ≤ listProd ω_fn [S] := underline_le_of_isSimplePath ω_fn hsp
            _ = 1 := rfl
            _ = ∏ j ∈ S \ S, τ j := by simp
      | succ n ih =>
          intro S hcard hZS
          have hne : (S \ Z).Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨i, hi_mem⟩ := hne
          have hiS : i ∈ S := (Finset.mem_sdiff.mp hi_mem).1
          have hiZ : i ∉ Z := (Finset.mem_sdiff.mp hi_mem).2
          let S' := S.erase i
          have hZS' : Z ⊆ S' := Finset.subset_erase.mpr ⟨hZS, hiZ⟩
          have hsdiff' : S' \ Z = (S \ Z).erase i := by
            ext j
            simp [S', Finset.mem_sdiff, Finset.mem_erase]
            tauto
          have hcard' : (S' \ Z).card = n := by
            rw [hsdiff', Finset.card_erase_of_mem hi_mem, hcard]
            omega
          obtain ⟨hr', hu'⟩ := ih S' hcard' hZS'
          have hiS' : i ∉ S' := Finset.notMem_erase i S
          have hinsert : insert i S' = S := Finset.insert_erase hiS
          have hadj : D.Adj S S' :=
            ⟨⟨(i, S', none), ⟨hiS', trivial⟩⟩, by simp [D, hinsert], rfl⟩
          have hr : D.Reachable S Z := D.reachable_trans (D.reachable_of_adj hadj) hr'
          obtain ⟨l', hl', hl'eq⟩ := exists_isSimplePath_eq_underline ω_fn hr'
          have hS_notin : S ∉ l' := by
            intro hmem
            have hsub_chain : ∀ {l : List (Finset I)} {T : Finset I},
                l.IsChain D.Adj → l.head? = some T → ∀ W ∈ l, W ⊆ T := by
              intro l
              induction l with
              | nil => intro _ _ h; simp at h
              | cons a rest ihr =>
                  intro T hch hhd W hW
                  simp only [List.head?_cons, Option.some.injEq] at hhd
                  subst hhd
                  rcases List.mem_cons.mp hW with rfl | hWrest
                  · exact Finset.Subset.rfl
                  · cases rest with
                    | nil => simp at hWrest
                    | cons b rest' =>
                        have hab : D.Adj a b := (List.isChain_cons_cons.mp hch).1
                        have hrest_ch : (b :: rest').IsChain D.Adj := (List.isChain_cons_cons.mp hch).2
                        rcases hab with ⟨e, htail_e, hhead_e⟩
                        have hba : b ⊆ a := by
                          rw [← htail_e, ← hhead_e]
                          exact Finset.subset_insert _ _
                        exact Finset.Subset.trans (ihr hrest_ch rfl W hWrest) hba
            have hSS' : S ⊆ S' := hsub_chain hl'.2.2.1 hl'.1 S hmem
            exact hiS' (hSS' hiS)
          have hl_chain : (S :: l').IsChain D.Adj := by
            cases l' with
            | nil => simp [IsSimplePath] at hl'
            | cons a rest =>
                have ha : a = S' := by simpa [IsSimplePath] using hl'.1
                subst ha
                exact List.isChain_cons_cons.mpr ⟨hadj, hl'.2.2.1⟩
          have hl_last : (S :: l').getLast? = some Z := by
            cases l' with
            | nil => simp [IsSimplePath] at hl'
            | cons a rest => simpa using hl'.2.1
          have hsp : IsSimplePath D S Z (S :: l') :=
            ⟨rfl, hl_last, hl_chain, List.nodup_cons.mpr ⟨hS_notin, hl'.2.2.2⟩⟩
          have hprod_S : listProd ω_fn (S :: l') = ω_fn S S' * listProd ω_fn l' := by
            cases l' with
            | nil => simp [IsSimplePath] at hl'
            | cons a rest =>
                have ha : a = S' := by simpa [IsSimplePath] using hl'.1
                subst ha
                rfl
          have hω_SS' : ω_fn S S' = τ i := by
            have hs : S \ S' = {i} := by
              ext j
              simp only [S', Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
              constructor
              · intro ⟨hjS, hjn⟩
                by_contra hji
                exact hjn ⟨hji, hjS⟩
              · intro hji
                subst hji
                exact ⟨hiS, fun h => h.1 rfl⟩
            simp [ω_fn, hs]
          have hprod_bound : ∏ j ∈ S \ Z, τ j = τ i * ∏ j ∈ S' \ Z, τ j := by
            rw [hsdiff', ← Finset.mul_prod_erase (S \ Z) τ hi_mem]
          refine ⟨hr, ?_⟩
          calc
            underline D ω_fn S Z ≤ listProd ω_fn (S :: l') := underline_le_of_isSimplePath ω_fn hsp
            _ = τ i * underline D ω_fn S' Z := by rw [hprod_S, hω_SS', hl'eq]
            _ ≤ τ i * ∏ j ∈ S' \ Z, τ j :=
                mul_le_mul_of_nonneg_left hu' (le_trans zero_le_one (hτ_one i))
            _ = ∏ j ∈ S \ Z, τ j := hprod_bound.symm
    exact hcard (S \ Z).card S rfl hZS
  have hω_cond : ∀ S' S, D.Adj S' S → 1 + ∑ e ∈ D.edgesBetween S' S, risk D μ A_set F_set ω_fn e ≤ ω_fn S' S := by
    intro S' S hAdj
    rcases hAdj with ⟨e0, htail0, hhead0⟩
    have hS_eq : e0.1.2.1 = S := hhead0
    have hS'_eq : S' = insert e0.1.1 S := by
      calc
        S' = D.tail e0 := htail0.symm
        _ = insert e0.1.1 e0.1.2.1 := rfl
        _ = insert e0.1.1 S := by rw [hS_eq]
    let i := e0.1.1
    have hiS : i ∉ S := hS_eq ▸ e0.2.1
    have hω_eq : ω_fn S' S = τ i := by
      have hs : S' \ S = {i} := by
        rw [hS'_eq]
        exact Finset.insert_sdiff_cancel hiS
      simp [ω_fn, hs]
    rw [hω_eq]
    have hsum_le :
        ∑ e ∈ D.edgesBetween S' S, risk D μ A_set F_set ω_fn e ≤
          ∑ b ∈ badAt i, bound i b := by
      let f : E → Option B := fun e => e.1.2.2
      have h_zero_none : ∀ e ∈ D.edgesBetween S' S, f e = none →
          risk D μ A_set F_set ω_fn e = 0 := by
        intro e _ hnone
        have hle_pt := risk_le_riskPt μ A_set F_set ω_fn (D.reachable_refl (D.head e))
        have hpt0 : riskPt D μ A_set F_set ω_fn e (D.head e) = 0 := by
          have hprob0 : probEvent μ (fun ω => e ∈ F_set ω ∧ (D.head e) ∈ A_set ω) = 0 := by
            unfold probEvent
            refine Finset.sum_eq_zero fun ω _ => ?_
            have hnot : ¬ (e ∈ F_set ω ∧ (D.head e) ∈ A_set ω) := by
              intro ⟨heF, _⟩
              simp [F_set, f, hnone, holdsOpt] at heF
            simp [hnot]
          have hcp0 : condProb μ (fun ω => e ∈ F_set ω) (fun ω => (D.head e) ∈ A_set ω) = 0 := by
            unfold condProb
            split_ifs
            · rfl
            · simp [hprob0]
          simp [riskPt, hcp0]
        have hnonneg := risk_nonneg μ A_set F_set
          (fun a b hab => le_trans zero_le_one (hω_one a b hab)) e
        linarith
      have h_some_le : ∀ b ∈ badAt i,
          ∑ e ∈ (D.edgesBetween S' S).filter (fun e => f e = some b),
            risk D μ A_set F_set ω_fn e ≤ bound i b := by
        intro b hb
        have hsub : (D.edgesBetween S' S).filter (fun e => f e = some b) ⊆
            {⟨(i, S, some b), ⟨hiS, hb⟩⟩} := by
          intro e he
          rw [Finset.mem_filter] at he
          obtain ⟨hei, heS⟩ := h_edge_unique i S hiS e (hS'_eq ▸ he.1)
          have hfb : e.1.2.2 = some b := he.2
          rw [Finset.mem_singleton]
          ext <;> simp [hei, heS, hfb]
        have hnonneg_risk : ∀ e ∈ (D.edgesBetween S' S).filter (fun e => f e = some b),
            0 ≤ risk D μ A_set F_set ω_fn e := fun e _ =>
          risk_nonneg μ A_set F_set (fun a b hab => le_trans zero_le_one (hω_one a b hab)) e
        calc
          ∑ e ∈ (D.edgesBetween S' S).filter (fun e => f e = some b),
              risk D μ A_set F_set ω_fn e
            ≤ ∑ e ∈ ({⟨(i, S, some b), ⟨hiS, hb⟩⟩} : Finset E),
                risk D μ A_set F_set ω_fn e := by
                refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
                intro e _ _
                exact risk_nonneg μ A_set F_set (fun a b hab => le_trans zero_le_one (hω_one a b hab)) e
          _ = risk D μ A_set F_set ω_fn ⟨(i, S, some b), ⟨hiS, hb⟩⟩ := by simp
          _ ≤ bound i b := by
              let e : E := ⟨(i, S, some b), ⟨hiS, hb⟩⟩
              let X := supp i b
              let Z := S \ X
              have hZ_sub_S : Z ⊆ S := Finset.sdiff_subset
              have hZ_disj : Disjoint Z X := disjoint_sdiff_self_left
              obtain ⟨hreach_Z, hunder_Z⟩ := hreach_of_subset hZ_sub_S
              have h_le_pt : risk D μ A_set F_set ω_fn e ≤ riskPt D μ A_set F_set ω_fn e Z :=
                risk_le_riskPt μ A_set F_set ω_fn (by simpa [D, e] using hreach_Z)
              have h_reach_tail :
                  underline D ω_fn (insert i S) Z ≤ ∏ j ∈ X, τ j := by
                have h_sub_ins : Z ⊆ insert i S := Finset.Subset.trans hZ_sub_S (Finset.subset_insert _ _)
                have h_ins_sdiff : (insert i S) \ Z ⊆ X := by
                  intro j hj
                  simp only [Z, Finset.mem_sdiff, Finset.mem_insert] at hj
                  rcases hj with ⟨rfl | hjS, hjn⟩
                  · exact hsupp_mem i b hb
                  · by_contra hjX
                    exact hjn ⟨hjS, hjX⟩
                have h_prod_le : ∏ j ∈ (insert i S) \ Z, τ j ≤ ∏ j ∈ X, τ j :=
                  h_finset_prod_le h_ins_sdiff
                exact le_trans (hreach_of_subset h_sub_ins).2 h_prod_le
              have h_cond_le :
                  condProb μ (fun ω => e ∈ F_set ω) (fun ω => Z ∈ A_set ω) ≤
                    condProb μ (fun ω => holds b ω ∧ ¬ A ω (Z ∪ X)) (fun ω => A ω Z) := by
                have h_eq_rhs :
                    condProb μ (fun ω => holds b ω ∧ ¬ A ω (Z ∪ X)) (fun ω => A ω Z) =
                      condProb μ (fun ω => holds b ω ∧ ¬ A ω (Z ∪ X)) (fun ω => Z ∈ A_set ω) := by
                  simp [A_set]
                rw [h_eq_rhs]
                have hprob_le :
                    probEvent μ (fun ω => e ∈ F_set ω ∧ Z ∈ A_set ω) ≤
                      probEvent μ (fun ω => (holds b ω ∧ ¬ A ω (Z ∪ X)) ∧ Z ∈ A_set ω) := by
                  have h_pos_lhs :
                      probEvent μ (fun ω => e ∈ F_set ω ∧ Z ∈ A_set ω) =
                        probEvent μ (fun ω => 0 < μ.prob ω ∧ e ∈ F_set ω ∧ Z ∈ A_set ω) := by
                    unfold probEvent
                    refine Finset.sum_congr rfl fun ω _ => ?_
                    by_cases h0 : 0 < μ.prob ω
                    · simp [h0]
                    · have h0' : μ.prob ω = 0 := le_antisymm (not_lt.mp h0) (μ.nonneg ω)
                      simp [h0']
                  rw [h_pos_lhs]
                  refine probEvent_mono μ fun ω ⟨h0, heF, hZA⟩ => ?_
                  have hdown_ω := forall_pos_of_probEvent_eq_one μ hDown ω h0
                  simp only [F_set, holdsOpt, Finset.mem_filter, Finset.mem_univ, true_and, e] at heF
                  have h_ins_sub : insert i S ⊆ Z ∪ X := by
                    intro j hj
                    rcases Finset.mem_insert.mp hj with rfl | hjS
                    · exact Finset.mem_union_right _ (hsupp_mem i b hb)
                    · by_cases hjX : j ∈ X
                      · exact Finset.mem_union_right _ hjX
                      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hjS, hjX⟩)
                  have hnot_ZX : ¬ A ω (Z ∪ X) := fun hZX =>
                    heF.2 (hdown_ω (Z ∪ X) (insert i S) h_ins_sub hZX)
                  exact ⟨⟨heF.1, hnot_ZX⟩, hZA⟩
                unfold condProb
                split_ifs with hZ0
                · exact le_rfl
                · have hZpos : 0 < probEvent μ (fun ω => Z ∈ A_set ω) :=
                    lt_of_le_of_ne (probEvent_nonneg μ _) (Ne.symm hZ0)
                  exact div_le_div_of_nonneg_right hprob_le (le_of_lt hZpos)
              have hriskPt_le :
                  riskPt D μ A_set F_set ω_fn e Z ≤
                    condProb μ (fun ω => holds b ω ∧ ¬ A ω (Z ∪ X)) (fun ω => A ω Z) *
                      (∏ j ∈ X, τ j) := by
                unfold riskPt
                have hd : D.tail e = insert i S := rfl
                rw [hd]
                exact mul_le_mul h_cond_le h_reach_tail
                  (underline_nonneg (fun a b hab => le_trans zero_le_one (hω_one a b hab)) _ _)
                  (condProb_nonneg μ _ _)
              exact le_trans h_le_pt (le_trans hriskPt_le (hbound_risk i b hb Z hZ_disj))
      have h_part :
          ∑ e ∈ D.edgesBetween S' S, risk D μ A_set F_set ω_fn e =
            ∑ y ∈ (badAt i).image some ∪ {none},
              ∑ e ∈ (D.edgesBetween S' S).filter (fun e => f e = y),
                risk D μ A_set F_set ω_fn e := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := D.edgesBetween S' S)
          (t := (badAt i).image some ∪ {none}) (g := f)]
        intro e he
        obtain ⟨_, _⟩ := h_edge_unique i S hiS e (hS'_eq ▸ he)
        cases hf : e.1.2.2 with
        | none => simp [f, hf]
        | some b =>
            have hb : b ∈ badAt i := by
              have he2 := e.2.2
              have hei := (h_edge_unique i S hiS e (hS'_eq ▸ he)).1
              rw [hf, hei] at he2
              exact he2
            simp [f, hf, hb]
      rw [h_part]
      have h_none_not_mem : none ∉ (badAt i).image some := by simp
      rw [Finset.sum_union (Finset.disjoint_singleton_right.mpr h_none_not_mem),
        Finset.sum_singleton]
      have h_none_zero :
          ∑ e ∈ (D.edgesBetween S' S).filter (fun e => f e = none),
            risk D μ A_set F_set ω_fn e = 0 := by
        refine Finset.sum_eq_zero fun e he => ?_
        rw [Finset.mem_filter] at he
        exact h_zero_none e he.1 he.2
      rw [h_none_zero, add_zero, Finset.sum_image (fun a _ b _ h => Option.some.inj h)]
      exact Finset.sum_le_sum h_some_le
    linarith [hτ_cond i]
  obtain ⟨hreach_univ, hunder_univ⟩ := hreach_of_subset (Finset.empty_subset (Finset.univ : Finset I))
  have hlcl := local_cut_lemma_reachable D μ A_set F_set hOut hCut ω_fn hω_one hω_cond hreach_univ
  have hempty_eq : probEvent μ (fun ω => (∅ : Finset I) ∈ A_set ω) = 1 := by
    simpa [A_set] using hEmpty
  have huniv_eq : probEvent μ (fun ω => (Finset.univ : Finset I) ∈ A_set ω) =
      probEvent μ (fun ω => A ω Finset.univ) := by
    simp [A_set]
  rw [hempty_eq, huniv_eq] at hlcl
  have hprod_le : ∏ j ∈ (Finset.univ : Finset I) \ ∅, τ j = ∏ j : I, τ j := by simp
  have hprod_pos : 0 < ∏ j : I, τ j :=
    Finset.prod_pos fun j _ => lt_of_lt_of_le zero_lt_one (hτ_one j)
  have h1 : 1 ≤ probEvent μ (fun ω => A ω Finset.univ) * ∏ j : I, τ j := by
    calc
      1 ≤ probEvent μ (fun ω => A ω Finset.univ) * underline D ω_fn Finset.univ ∅ := hlcl
      _ ≤ probEvent μ (fun ω => A ω Finset.univ) * ∏ j ∈ Finset.univ \ ∅, τ j :=
          mul_le_mul_of_nonneg_left hunder_univ (probEvent_nonneg μ _)
      _ = probEvent μ (fun ω => A ω Finset.univ) * ∏ j : I, τ j := by rw [hprod_le]
  exact (div_le_iff₀ hprod_pos).2 h1

end HypercubeLCL

end AECC.LocalCut
