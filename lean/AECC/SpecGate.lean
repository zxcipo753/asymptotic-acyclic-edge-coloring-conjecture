import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Basic.Real.Basic

/-!
# Spec-Gate for the Asymptotic Acyclic Edge Coloring Conjecture

This module states Theorem 1 (`AsymptoticAcyclicEdgeColoringStmt`) directly on
Mathlib's `SimpleGraph V` (`G.edgeSet`, `Sym2 V`, `SimpleGraph.Walk.IsCycle`,
and `SimpleGraph.maxDegree`), with zero internal proof dependencies.
-/

namespace AECC.SpecGate

universe u v

/-- A proper edge coloring `c : G.edgeSet → Fin Q`: any two distinct edges
sharing a vertex receive distinct colors. -/
def IsProperEdgeColoring {V : Type u} (G : SimpleGraph V) (Q : ℕ)
    (c : G.edgeSet → Fin Q) : Prop :=
  ∀ e₁ e₂ : G.edgeSet, e₁ ≠ e₂ →
    (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) → c e₁ ≠ c e₂

/-- An acyclic edge coloring `c : G.edgeSet → Fin Q`: `c` is proper and no
simple cycle in `G` has all of its edges covered by two colors. -/
def IsAcyclicEdgeColoring {V : Type u} (G : SimpleGraph V) (Q : ℕ)
    (c : G.edgeSet → Fin Q) : Prop :=
  IsProperEdgeColoring G Q c ∧
    ∀ {w : V} (p : G.Walk w w), p.IsCycle →
      ∀ c₁ c₂ : Fin Q, ∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧ c e ≠ c₁ ∧ c e ≠ c₂

/-- **Theorem 1** (Asymptotic Acyclic Edge Coloring Conjecture):
For every `E > 0`, there is `D₀ : ℕ` such that for every `D ≥ D₀`, every finite
simple graph `G` with `G.maxDegree ≤ D` admits an acyclic edge coloring using
`Q ≤ (1 + E) * D` colors. -/
def AsymptoticAcyclicEdgeColoringStmt : Prop :=
  ∀ E : ℝ, 0 < E →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.maxDegree ≤ D →
        ∃ Q : ℕ, (Q : ℝ) ≤ (1 + E) * (D : ℝ) ∧
          ∃ c : G.edgeSet → Fin Q, IsAcyclicEdgeColoring G Q c

/-- Specialization of Theorem 1 to finite graphs on `Fin n`. -/
def AsymptoticAcyclicEdgeColoringFinStmt : Prop :=
  ∀ E : ℝ, 0 < E →
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.maxDegree ≤ D →
        ∃ Q : ℕ, (Q : ℝ) ≤ (1 + E) * (D : ℝ) ∧
          ∃ c : G.edgeSet → Fin Q, IsAcyclicEdgeColoring G Q c

/-- Any graph isomorphism preserves acyclic edge colorings. -/
theorem IsAcyclicEdgeColoring.comap_iso {V : Type u} {W : Type v}
    {G : SimpleGraph V} {G' : SimpleGraph W} (iso : G ≃g G')
    {Q : ℕ} {c' : G'.edgeSet → Fin Q} (hc' : IsAcyclicEdgeColoring G' Q c') :
    IsAcyclicEdgeColoring G Q (fun e => c' (iso.mapEdgeSet e)) := by
  refine ⟨?_, ?_⟩
  · intro e₁ e₂ hne ⟨x, hx₁, hx₂⟩
    apply hc'.1 (iso.mapEdgeSet e₁) (iso.mapEdgeSet e₂)
    · exact fun h => hne (iso.mapEdgeSet.injective h)
    · refine ⟨iso x, ?_, ?_⟩
      · exact Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩
      · exact Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩
  · intro w p hp c₁ c₂
    have hp' : (p.map iso.toHom).IsCycle := hp.map iso.injective
    obtain ⟨e', he'_mem, hc₁, hc₂⟩ := hc'.2 (p.map iso.toHom) hp' c₁ c₂
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at he'_mem
    rcases he'_mem with ⟨e₀, he₀_mem, he₀_eq⟩
    have he₀_edge : e₀ ∈ G.edgeSet := p.edges_subset_edgeSet he₀_mem
    refine ⟨⟨e₀, he₀_edge⟩, he₀_mem, ?_⟩
    have hmap : iso.mapEdgeSet ⟨e₀, he₀_edge⟩ = e' := Subtype.ext he₀_eq
    simpa [hmap] using And.intro hc₁ hc₂

/-- Theorem 1 for arbitrary `Fintype V` (`Type u`) follows directly from the
`Fin n` formulation via `SimpleGraph.overFinIso`. -/
theorem lift_fin_to_type :
    AsymptoticAcyclicEdgeColoringFinStmt → AsymptoticAcyclicEdgeColoringStmt.{u} := by
  intro hfin E hE
  obtain ⟨D₀, hD₀⟩ := hfin E hE
  refine ⟨D₀, fun D hD {V} _ G _ hdeg => ?_⟩
  classical
  let n := Fintype.card V
  let G' := G.overFin (rfl : Fintype.card V = n)
  let iso := G.overFinIso (rfl : Fintype.card V = n)
  have hdeg' : G'.maxDegree ≤ D := by
    rw [← iso.maxDegree_eq]
    exact hdeg
  obtain ⟨Q, hQ, c', hc'⟩ := hD₀ D hD n G' hdeg'
  exact ⟨Q, hQ, fun e => c' (iso.mapEdgeSet e), hc'.comap_iso iso⟩

end AECC.SpecGate
