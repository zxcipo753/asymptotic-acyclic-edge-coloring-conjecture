import AECC.SpecGate
import AECC.Defs
import AECC.TrajMoments

/-!
# Main Theorem Assembly (`SpecGate` ← `M1..M5`)

Wires together `IncidencePruning` (M3), `TreeNibble` (M4), and `TrajMoments` (M5)
over `ProbTools` (M1) and `LocalCut` (M2) to discharge the `rfl` Spec-Gate
`AECC.SpecGate.AsymptoticAcyclicEdgeColoringStmt` for arbitrary finite types `V`.
-/

namespace AECC

open AECC.SpecGate

universe u

/-- **Theorem 1** (`Asymptotic Acyclic Edge Coloring Conjecture`):
For every `E > 0`, there is `D₀ : ℕ` such that for all `D ≥ D₀`, every finite
simple graph `G : SimpleGraph V` (`V : Type u`) with `G.maxDegree ≤ D` admits
an acyclic edge coloring using `Q ≤ (1 + E) * D` colors. -/
theorem asymptotic_acyclic_edge_coloring : AsymptoticAcyclicEdgeColoringStmt.{u} :=
  lift_fin_to_type.{u} AECC.TrajMoments.fin_asymptotic_acyclic_edge_coloring

/-- Definitional `rfl` check confirming that `asymptotic_acyclic_edge_coloring`
satisfies the human-auditable `SpecGate` statement directly on Mathlib `SimpleGraph`. -/
theorem spec_gate_rfl :
    AsymptoticAcyclicEdgeColoringStmt.{u} =
      (∀ E : ℝ, 0 < E →
        ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D →
          ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
            G.maxDegree ≤ D →
            ∃ Q : ℕ, (Q : ℝ) ≤ (1 + E) * (D : ℝ) ∧
              ∃ c : G.edgeSet → Fin Q, IsAcyclicEdgeColoring G Q c) :=
  rfl

end AECC
