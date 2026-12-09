import AECC.IncidencePruning
import AECC.TreeNibble
import AECC.TrajMoments.LegalColors
import AECC.TrajMoments.Moments
import AECC.TrajMoments.CompletionBlank
import AECC.TrajMoments.Completion
import AECC.TrajMoments.Pipeline
import AECC.TrajMoments.M4Bridge

/-!
# AECC Trajectory Concentration, High Moments, and Color Completion

Wires `AECC.IncidencePruning` (M3), `AECC.TreeNibble` (M4), `LegalColors` (Lemma 6),
`Moments` (Section 5 high moments and LLL partial coloring `Φ₁`), `CompletionBlank`
(Section 6.1 Variable LLL completion), and `Completion` (Section 6.2 `LocalCut`
acyclic completion) to export Theorem 2 (`exists_hostData`) and
`fin_asymptotic_acyclic_edge_coloring : AECC.SpecGate.AsymptoticAcyclicEdgeColoringFinStmt`.
-/

namespace AECC.TrajMoments

open AECC.SpecGate

noncomputable section

/-- **Theorem 2 (`thm:distribution`)** in `HostData` form for `p : Params`. -/
theorem exists_hostData (p : Params) : Nonempty (HostData p) := by
  obtain ⟨κ₁, hκ₁, D₁, hlists⟩ := AECC.IncidencePruning.goodListsInBall_compl_prob_le p
  refine mkHost_of_goodLists_bound p κ₁ hκ₁ D₁ ?_
  intro D hD hD1 n G _ hdeg u ℓ hℓ
  have hsample :
      (AECC.TreeNibble.sampleDist G p hD1).probOf {s | ¬ GoodListsInBall G p D u ℓ s} =
        (AECC.IncidencePruning.sampleDist G p hD1).probOf {s | ¬ GoodListsInBall G p D u ℓ s} := by
    rw [AECC.IncidencePruning.sampleDist_probOf_preimage, AECC.TreeNibble.sampleDist,
      AECC.ProbTools.FinDist.mapEquiv_probOf]
  rw [hsample]
  exact hlists D hD hD1 n G hdeg u ℓ hℓ

/-- Finitary `Fin n` version of **Theorem 1** (`AsymptoticAcyclicEdgeColoringFinStmt`),
consumed by `AECC/MainTheorem.lean`. -/
theorem fin_asymptotic_acyclic_edge_coloring : AsymptoticAcyclicEdgeColoringFinStmt :=
  fin_asymptotic_acyclic_edge_coloring_of_hostData fun b =>
    Classical.choice (exists_hostData b.toParams)

end

end AECC.TrajMoments
