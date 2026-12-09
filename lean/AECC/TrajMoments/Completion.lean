import AECC.Defs
import AECC.LocalCut
import AECC.TrajMoments.CompletionBlank

/-!
# Section 6.2 Completion: Eliminating Long Bichromatic Cycles

Combines `color_blanks_via_variable_lll` (Section 6.1) with
`AECC.LocalCut.eliminate_long_bichromatic_cycles_sqlog` (Section 6.2) to extend a
good partial coloring `Φ₁` (no bichromatic cycle of length `≤ BudgetParams.L D`,
bounded blank max degree and blank-edge `W0Count`) to a complete proper acyclic
edge coloring of `G` using at most `(1 + b.E) * D` colors.
-/

namespace AECC.TrajMoments

open AECC.SpecGate AECC.LocalCut

noncomputable section

/-- Section 6 palette bound: for `b : BudgetParams` and sufficiently large `D`,
`Q + q + cD ≤ (1 + b.E) * D` whenever `r ≤ (b.γ + b.δ) * D`, `s ≤ b.δ * D`,
and `(q : ℝ) ≤ 32 * max (max (r : ℝ) s) (Real.sqrt (D * r)) + 1`. -/
lemma palette_total_le (b : BudgetParams) {D q r s : ℕ}
    (_hD_pos : 1 ≤ D)
    (hD_budget : Nat.ceil (8 / b.E₀) ≤ D)
    (hr : (r : ℝ) ≤ (b.γ + b.δ) * (D : ℝ))
    (hs : (s : ℝ) ≤ b.δ * (D : ℝ))
    (hq : (q : ℝ) ≤ 32 * max (max (r : ℝ) (s : ℝ)) (Real.sqrt ((D : ℝ) * (r : ℝ))) + 1) :
    ((b.toParams.Q D + q + Nat.ceil (b.c₀ * (D : ℝ)) : ℕ) : ℝ) ≤ (1 + b.E) * (D : ℝ) := by
  have hE₀_pos : 0 < b.E₀ := b.E₀_pos
  have hE₀_half : b.E₀ ≤ 1 / 2 := b.E₀_le_half
  have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hγ_coef : b.γ + b.δ ≤ b.E₀ / 256 := by
    unfold BudgetParams.δ BudgetParams.γ
    nlinarith [hE₀_pos, hE₀_half]
  have hδ_coef : b.δ ≤ b.E₀ / 256 := by
    unfold BudgetParams.δ BudgetParams.γ
    nlinarith [hE₀_pos, hE₀_half]
  have hr_le : (r : ℝ) ≤ (b.E₀ / 256) * (D : ℝ) :=
    hr.trans (mul_le_mul_of_nonneg_right hγ_coef hD_nonneg)
  have hs_le : (s : ℝ) ≤ (b.E₀ / 256) * (D : ℝ) :=
    hs.trans (mul_le_mul_of_nonneg_right hδ_coef hD_nonneg)
  have hsqrt_le : Real.sqrt ((D : ℝ) * (r : ℝ)) ≤ (b.E₀ / 256) * (D : ℝ) := by
    have hγ_sq : b.γ + b.δ ≤ (b.E₀ / 256) ^ 2 := by
      unfold BudgetParams.δ BudgetParams.γ
      nlinarith [hE₀_pos]
    have hDr_le : (D : ℝ) * (r : ℝ) ≤ ((b.E₀ / 256) * (D : ℝ)) ^ 2 := by
      calc
        (D : ℝ) * (r : ℝ)
            ≤ (D : ℝ) * ((b.γ + b.δ) * (D : ℝ)) := mul_le_mul_of_nonneg_left hr hD_nonneg
        _ = (b.γ + b.δ) * (D : ℝ) ^ 2 := by ring
        _ ≤ (b.E₀ / 256) ^ 2 * (D : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right hγ_sq (sq_nonneg (D : ℝ))
        _ = ((b.E₀ / 256) * (D : ℝ)) ^ 2 := by ring
    have htarget_nonneg : 0 ≤ (b.E₀ / 256) * (D : ℝ) :=
      mul_nonneg (by positivity) hD_nonneg
    exact (Real.sqrt_le_sqrt hDr_le).trans (by rw [Real.sqrt_sq htarget_nonneg])
  have hM_le : max (max (r : ℝ) (s : ℝ)) (Real.sqrt ((D : ℝ) * (r : ℝ))) ≤
      (b.E₀ / 256) * (D : ℝ) :=
    max_le (max_le hr_le hs_le) hsqrt_le
  have hq_bound : (q : ℝ) ≤ (b.E₀ / 8) * (D : ℝ) + 1 := by
    linarith [hq, hM_le]
  have hQ_bound : (b.toParams.Q D : ℝ) ≤ (1 + b.E₀ / 4) * (D : ℝ) + 1 := by
    have hQ_nonneg : 0 ≤ b.toParams.α * (D : ℝ) :=
      mul_nonneg (le_of_lt b.toParams.α_pos) hD_nonneg
    have hceil : (Nat.ceil (b.toParams.α * (D : ℝ)) : ℝ) < b.toParams.α * (D : ℝ) + 1 :=
      Nat.ceil_lt_add_one hQ_nonneg
    change (Nat.ceil (b.toParams.α * (D : ℝ)) : ℝ) ≤ (1 + b.E₀ / 4) * (D : ℝ) + 1
    have hα_eq : b.toParams.α = 1 + b.E₀ / 4 := rfl
    rw [hα_eq] at hceil
    exact le_of_lt hceil
  have hc₀_pos : 0 < b.c₀ := lt_min (div_pos hE₀_pos (by norm_num)) (by norm_num)
  have hc₀_le : b.c₀ ≤ b.E₀ / 16 := min_le_left _ _
  have hc_bound : (Nat.ceil (b.c₀ * (D : ℝ)) : ℝ) ≤ (b.E₀ / 16) * (D : ℝ) + 1 := by
    have hc_nonneg : 0 ≤ b.c₀ * (D : ℝ) := mul_nonneg (le_of_lt hc₀_pos) hD_nonneg
    have hceil : (Nat.ceil (b.c₀ * (D : ℝ)) : ℝ) < b.c₀ * (D : ℝ) + 1 :=
      Nat.ceil_lt_add_one hc_nonneg
    have hmul : b.c₀ * (D : ℝ) ≤ (b.E₀ / 16) * (D : ℝ) :=
      mul_le_mul_of_nonneg_right hc₀_le hD_nonneg
    linarith
  have hE₀D_ge : 8 ≤ b.E₀ * (D : ℝ) := by
    have hceil : 8 / b.E₀ ≤ (Nat.ceil (8 / b.E₀) : ℝ) := Nat.le_ceil _
    have hD_ge : (Nat.ceil (8 / b.E₀) : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_budget
    have hdiv : 8 / b.E₀ ≤ (D : ℝ) := hceil.trans hD_ge
    have hmul := mul_le_mul_of_nonneg_left hdiv (le_of_lt hE₀_pos)
    have hne : b.E₀ ≠ 0 := ne_of_gt hE₀_pos
    calc
      8 = b.E₀ * (8 / b.E₀) := by field_simp [hne]
      _ ≤ b.E₀ * (D : ℝ) := hmul
  have hE₀_to_E : (1 + b.E₀) * (D : ℝ) ≤ (1 + b.E) * (D : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith [b.E₀_le_E]) hD_nonneg
  push_cast
  linarith

/-- Full Section 6 completion: given a partial coloring `Φ₁` with no bichromatic cycle of
length `≤ BudgetParams.L D`, blank max degree at most `r`, and `W0Count ≤ s` on blank edges
(where `r ≤ (b.γ + b.δ) * D` and `s ≤ b.δ * D`), completes `Φ₁` to a proper acyclic edge
coloring using at most `(1 + b.E) * D` colors, for all `D ≥ D₀`. -/
theorem complete_acyclic_coloring_from_partial (b : BudgetParams) :
    ∃ D₀ : ℕ, ∀ (D : ℕ), D₀ ≤ D →
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        G.maxDegree ≤ D →
        ∀ (r s : ℕ),
          (r : ℝ) ≤ (b.γ + b.δ) * (D : ℝ) →
          (s : ℝ) ≤ b.δ * (D : ℝ) →
          ∀ Φ₁ : G.edgeSet → Option (Fin (b.toParams.Q D)),
            IsProperPartialColoring G Φ₁ →
            NoShortBichromaticCycle G (BudgetParams.L D + 1) Φ₁ →
            (∀ v : Fin n, blankDegreeOf G Φ₁ v ≤ r) →
            (∀ e : G.edgeSet, Φ₁ e = none →
              ∀ u v : Fin n, (e : Sym2 (Fin n)) = s(u, v) → W0Count G Φ₁ u v ≤ s) →
            ∃ Q_tot : ℕ, (Q_tot : ℝ) ≤ (1 + b.E) * (D : ℝ) ∧
              ∃ ψ : G.edgeSet → Fin Q_tot, IsAcyclicEdgeColoring G Q_tot ψ := by
  have hc₀_pos : 0 < b.c₀ := lt_min (div_pos b.E₀_pos (by norm_num)) (by norm_num)
  obtain ⟨D_cut, hcut⟩ := eliminate_long_bichromatic_cycles_sqlog b.c₀ hc₀_pos
  refine ⟨max (max D_cut 1) (Nat.ceil (8 / b.E₀)), ?_⟩
  intro D hD n G _ hdeg r s hr hs Φ₁ hprop hnoshort hblank hsq
  have hD_cut : D_cut ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hD
  have hD_one : 1 ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hD
  have hD_budget : Nat.ceil (8 / b.E₀) ≤ D := le_trans (le_max_right _ _) hD
  obtain ⟨ψ₀, hψ₀_prop, hψ₀_noshort, hq_le⟩ :=
    color_blanks_via_variable_lll G Φ₁ hD_one hdeg hprop hnoshort hblank hsq
  have hno_short_cycle :
      ∀ {w : Fin n} (p : G.Walk w w), p.IsCycle →
        ∀ a₁ a₂ : Fin _,
          (∃ e : G.edgeSet, (e : Sym2 (Fin n)) ∈ p.edges ∧ ψ₀ e ≠ a₁ ∧ ψ₀ e ≠ a₂) ∨
            Nat.ceil ((Real.log (D : ℝ)) ^ 2) < p.length := by
    intro w p hp a₁ a₂
    by_cases hlen : Nat.ceil ((Real.log (D : ℝ)) ^ 2) < p.length
    · exact Or.inr hlen
    · left
      have hlt : p.length < BudgetParams.L D + 1 := by
        unfold BudgetParams.L
        omega
      obtain ⟨e, he_mem, hne₁, hne₂⟩ := hψ₀_noshort p hp hlt a₁ a₂
      refine ⟨e, he_mem, ?_, ?_⟩
      · intro h
        apply hne₁
        simp [h]
      · intro h
        apply hne₂
        simp [h]
  obtain ⟨ψ, hψ⟩ := hcut G hD_cut hdeg ψ₀ hψ₀_prop hno_short_cycle
  exact ⟨_, palette_total_le b hD_one hD_budget hr hs hq_le, ψ, hψ⟩

end

end AECC.TrajMoments
