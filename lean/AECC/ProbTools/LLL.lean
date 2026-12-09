import AECC.ProbTools.Basic
import AECC.ProbTools.Inequalities
import Mathlib.Analysis.Complex.Exponential

/-!
# Lovász Local Lemma (Asymmetric, Symmetric, and 4-Line Variable-LLL Completion)

Provides finite-space Lovász Local Lemma results:
- `asymmetric_lll`: general finite asymmetric LLL (`∏ i, (1 - x i) ≤ Pr(⋂ ¬B i)` and `> 0`).
- `symmetric_lll_exp`: symmetric LLL under `e * p * (d + 1) ≤ 1` (Section 6.3).
- `symmetric_lll_four` / `symmetric_lll_four_add_one`: symmetric LLL under `4 * p * d ≤ 1` (`d ≥ 1`)
  or `4 * p * (d + 1) ≤ 1`.
- `prodDist_symmetric_lll_exp` / `prodDist_symmetric_lll_four`: product-space wrappers using
  support overlaps.
- `variable_lll_completion`: the exact 4-line Moser-Tardos-style variable LLL completion lemma
  from Section 7.1 (`∑_{B ∋ e} 2^{|supp B|} Pr(B) ≤ 1` implies `P(S) ≥ P(S \ {e}) / 2` and
  `Pr(⋂ ¬B) ≥ 2^{-|vars|} > 0`).
-/

namespace AECC.ProbTools

open scoped BigOperators

section AsymmetricLLL

private lemma prod_le_prod_of_subset_unit {ι : Type*} [DecidableEq ι]
    {s t : Finset ι} {f : ι → ℝ} (hst : s ⊆ t)
    (hf0 : ∀ i ∈ t, 0 ≤ f i) (hf1 : ∀ i ∈ t, f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i := by
  have hsplit : ∏ i ∈ t, f i = (∏ i ∈ s, f i) * ∏ i ∈ t \ s, f i := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff), Finset.union_sdiff_of_subset hst]
  rw [hsplit]
  have hs_nonneg : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi => hf0 i (hst hi)
  have hdiff_le : ∏ i ∈ t \ s, f i ≤ 1 :=
    Finset.prod_le_one₀ (fun i hi => hf0 i (Finset.sdiff_subset hi))
      (fun i hi => hf1 i (Finset.sdiff_subset hi))
  simpa using mul_le_mul_of_nonneg_left hdiff_le hs_nonneg

private lemma asymmetric_lll_ind {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (μ : FinDist Ω) (B : ι → Set Ω) (Γ : ι → Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hcond : ∀ (i : ι) (S : Finset ι),
      Disjoint S (insert i (Γ i)) →
      0 < μ.probOf (⋂ j ∈ S, (B j)ᶜ) →
      μ.probOf (B i ∩ ⋂ j ∈ S, (B j)ᶜ) ≤
        x i * (∏ j ∈ Γ i, (1 - x j)) * μ.probOf (⋂ j ∈ S, (B j)ᶜ)) :
    ∀ n : ℕ, ∀ S : Finset ι, S.card ≤ n →
      (0 < μ.probOf (⋂ j ∈ S, (B j)ᶜ) ∧
        ∏ j ∈ S, (1 - x j) ≤ μ.probOf (⋂ j ∈ S, (B j)ᶜ)) ∧
      (∀ i ∉ S, μ.probOf (B i ∩ ⋂ j ∈ S, (B j)ᶜ) ≤ x i * μ.probOf (⋂ j ∈ S, (B j)ᶜ)) := by
  let Avoid : Finset ι → Set Ω := fun S => ⋂ j ∈ S, (B j)ᶜ
  have hpos_step :
      ∀ {S : Finset ι} {e : ι}, e ∈ S →
        0 < μ.probOf (Avoid (S.erase e)) →
        ∏ j ∈ S.erase e, (1 - x j) ≤ μ.probOf (Avoid (S.erase e)) →
        μ.probOf (B e ∩ Avoid (S.erase e)) ≤ x e * μ.probOf (Avoid (S.erase e)) →
        0 < μ.probOf (Avoid S) ∧ ∏ j ∈ S, (1 - x j) ≤ μ.probOf (Avoid S) := by
    intro S e he hpos_T hprod_T hle_T
    have hAvoid_eq : Avoid S = Avoid (S.erase e) \ B e := by
      ext ω
      simp only [Avoid, Set.mem_iInter, Set.mem_compl_iff, Set.mem_sdiff]
      constructor
      · intro h
        exact ⟨fun j hj => h j (Finset.mem_of_mem_erase hj), h e he⟩
      · rintro ⟨hT, hne⟩ j hj
        by_cases hje : j = e
        · subst hje; exact hne
        · exact hT j (Finset.mem_erase.2 ⟨hje, hj⟩)
    have hdiff :
        μ.probOf (Avoid S) = μ.probOf (Avoid (S.erase e)) - μ.probOf (B e ∩ Avoid (S.erase e)) := by
      rw [hAvoid_eq, μ.probOf_sdiff, Set.inter_comm]
    have hge : (1 - x e) * μ.probOf (Avoid (S.erase e)) ≤ μ.probOf (Avoid S) := by
      linarith
    have h1x_pos : 0 < 1 - x e := sub_pos.2 (hx1 e)
    refine ⟨lt_of_lt_of_le (mul_pos h1x_pos hpos_T) hge, ?_⟩
    rw [← Finset.mul_prod_erase S (fun j => 1 - x j) he]
    exact (mul_le_mul_of_nonneg_left hprod_T h1x_pos.le).trans hge
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hcard
    have hpos_S : 0 < μ.probOf (Avoid S) ∧ ∏ j ∈ S, (1 - x j) ≤ μ.probOf (Avoid S) := by
      rcases S.eq_empty_or_nonempty with rfl | hSne
      · have hAvoid_empty : Avoid ∅ = Set.univ := by ext ω; simp [Avoid]
        simp [hAvoid_empty]
      · obtain ⟨e, he⟩ := hSne
        have hTcard : (S.erase e).card < n :=
          lt_of_lt_of_le (Finset.card_erase_lt_of_mem he) hcard
        obtain ⟨⟨hpos_T, hprod_T⟩, hcond_T⟩ := ih _ hTcard (S.erase e) le_rfl
        exact hpos_step he hpos_T hprod_T (hcond_T e (Finset.notMem_erase e S))
    refine ⟨hpos_S, ?_⟩
    intro i hiS
    let S₁ : Finset ι := S ∩ Γ i
    let S₂ : Finset ι := S \ Γ i
    have hS_union : S₁ ∪ S₂ = S := by
      ext a
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
      tauto
    have hdisj_S2 : Disjoint S₂ (insert i (Γ i)) := by
      rw [Finset.disjoint_insert_right]
      refine ⟨fun h => hiS (Finset.sdiff_subset h), ?_⟩
      exact disjoint_sdiff_self_left
    rcases S₁.eq_empty_or_nonempty with hS1_empty | hS1_ne
    · have hS_eq : S = S₂ := by rw [← hS_union, hS1_empty, Finset.empty_union]
      have hdisj_S : Disjoint S (insert i (Γ i)) := hS_eq ▸ hdisj_S2
      have hraw := hcond i S hdisj_S hpos_S.1
      have hprod_le : ∏ j ∈ Γ i, (1 - x j) ≤ 1 :=
        Finset.prod_le_one₀ (fun j _ => sub_nonneg.2 (hx1 j).le)
          (fun j _ => by linarith [hx0 j])
      calc
        μ.probOf (B i ∩ Avoid S) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * μ.probOf (Avoid S) := hraw
        _ ≤ x i * 1 * μ.probOf (Avoid S) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hprod_le (hx0 i)) (μ.probOf_nonneg _)
        _ = x i * μ.probOf (Avoid S) := by ring
    · obtain ⟨e₀, he₀⟩ := hS1_ne
      have he₀_S : e₀ ∈ S := Finset.inter_subset_left he₀
      have he₀_not_S2 : e₀ ∉ S₂ := fun h => (Finset.mem_sdiff.1 h).2 (Finset.inter_subset_right he₀)
      have hS2_ssub : S₂ ⊂ S := by
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        exact ⟨e₀, he₀_S, he₀_not_S2⟩
      have hS2_lt : S₂.card < n := lt_of_lt_of_le (Finset.card_lt_card hS2_ssub) hcard
      obtain ⟨⟨hpos_S2, _⟩, _⟩ := ih _ hS2_lt S₂ le_rfl
      have hAvoid_sub : Avoid S ⊆ Avoid S₂ := by
        intro ω hω
        simp only [Avoid, Set.mem_iInter] at hω ⊢
        exact fun j hj => hω j (Finset.sdiff_subset hj)
      have hnum : μ.probOf (B i ∩ Avoid S) ≤
          x i * (∏ j ∈ Γ i, (1 - x j)) * μ.probOf (Avoid S₂) :=
        (μ.probOf_mono (Set.inter_subset_inter_right (B i) hAvoid_sub)).trans
          (hcond i S₂ hdisj_S2 hpos_S2)
      have hsub_prod :
          ∀ R : Finset ι, R ⊆ S₁ →
            (∏ j ∈ R, (1 - x j)) * μ.probOf (Avoid S₂) ≤ μ.probOf (Avoid (S₂ ∪ R)) := by
        intro R hRS1
        induction R using Finset.induction with
        | empty => simp
        | @insert j R hjR ihR =>
          have hRS1' : R ⊆ S₁ := (Finset.subset_insert j R).trans hRS1
          have hjS1 : j ∈ S₁ := hRS1 (Finset.mem_insert_self j R)
          have hj_not_S2 : j ∉ S₂ := fun h =>
            (Finset.mem_sdiff.1 h).2 (Finset.inter_subset_right hjS1)
          have hj_not_union : j ∉ S₂ ∪ R := by simp [hj_not_S2, hjR]
          have hunion_sub : S₂ ∪ R ⊂ S := by
            have hsub' : S₂ ∪ R ⊆ S := Finset.union_subset Finset.sdiff_subset
              (hRS1'.trans Finset.inter_subset_left)
            rw [Finset.ssubset_iff_of_subset hsub']
            exact ⟨j, Finset.inter_subset_left hjS1, hj_not_union⟩
          have hcard_lt : (S₂ ∪ R).card < n :=
            lt_of_lt_of_le (Finset.card_lt_card hunion_sub) hcard
          obtain ⟨⟨_hpos_U, _⟩, hcond_U⟩ := ih _ hcard_lt (S₂ ∪ R) le_rfl
          have hAvoid_U_eq : Avoid (S₂ ∪ insert j R) = Avoid (insert j (S₂ ∪ R)) := by
            have hset : S₂ ∪ insert j R = insert j (S₂ ∪ R) := by ext a; simp
            rw [hset]
          have hAvoid_split :
              (1 - x j) * μ.probOf (Avoid (S₂ ∪ R)) ≤ μ.probOf (Avoid (S₂ ∪ insert j R)) := by
            rw [hAvoid_U_eq]
            have hAvoid_eq2 : Avoid (insert j (S₂ ∪ R)) = Avoid (S₂ ∪ R) \ B j := by
              ext ω
              simp only [Avoid, Set.mem_iInter, Set.mem_compl_iff, Set.mem_sdiff]
              constructor
              · intro h
                exact ⟨fun a ha => h a (Finset.mem_insert_of_mem ha),
                  h j (Finset.mem_insert_self j _)⟩
              · rintro ⟨hU, hnj⟩ a ha
                rcases Finset.mem_insert.1 ha with rfl | ha'
                · exact hnj
                · exact hU a ha'
            rw [hAvoid_eq2, μ.probOf_sdiff, Set.inter_comm]
            linarith [hcond_U j hj_not_union]
          rw [Finset.prod_insert hjR, mul_assoc]
          exact (mul_le_mul_of_nonneg_left (ihR hRS1') (sub_nonneg.2 (hx1 j).le)).trans
            hAvoid_split
      have hdenom : (∏ j ∈ S₁, (1 - x j)) * μ.probOf (Avoid S₂) ≤ μ.probOf (Avoid S) := by
        have h := hsub_prod S₁ Finset.Subset.rfl
        have hSU : S₂ ∪ S₁ = S := by rw [Finset.union_comm, hS_union]
        rwa [hSU] at h
      have hprod_S1 : ∏ j ∈ Γ i, (1 - x j) ≤ ∏ j ∈ S₁, (1 - x j) :=
        prod_le_prod_of_subset_unit Finset.inter_subset_right
          (fun j _ => sub_nonneg.2 (hx1 j).le) (fun j _ => by linarith [hx0 j])
      calc
        μ.probOf (B i ∩ Avoid S) ≤ x i * (∏ j ∈ Γ i, (1 - x j)) * μ.probOf (Avoid S₂) := hnum
        _ = x i * ((∏ j ∈ Γ i, (1 - x j)) * μ.probOf (Avoid S₂)) := by ring
        _ ≤ x i * ((∏ j ∈ S₁, (1 - x j)) * μ.probOf (Avoid S₂)) := by
          refine mul_le_mul_of_nonneg_left ?_ (hx0 i)
          exact mul_le_mul_of_nonneg_right hprod_S1 (μ.probOf_nonneg _)
        _ ≤ x i * μ.probOf (Avoid S) := mul_le_mul_of_nonneg_left hdenom (hx0 i)

/-- **Asymmetric Lovász Local Lemma** on a finite probability space. -/
theorem asymmetric_lll {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (μ : FinDist Ω) (B : ι → Set Ω) (Γ : ι → Finset ι) (x : ι → ℝ)
    (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (hcond : ∀ (i : ι) (S : Finset ι),
      Disjoint S (insert i (Γ i)) →
      0 < μ.probOf (⋂ j ∈ S, (B j)ᶜ) →
      μ.probOf (B i ∩ ⋂ j ∈ S, (B j)ᶜ) ≤
        x i * (∏ j ∈ Γ i, (1 - x j)) * μ.probOf (⋂ j ∈ S, (B j)ᶜ)) :
    (∏ i : ι, (1 - x i) ≤ μ.probOf (⋂ i : ι, (B i)ᶜ)) ∧
      (0 < μ.probOf (⋂ i : ι, (B i)ᶜ)) ∧ (∃ ω : Ω, ∀ i : ι, ω ∉ B i) := by
  have hmain := asymmetric_lll_ind μ B Γ x hx0 hx1 hcond (Fintype.card ι) Finset.univ le_rfl
  have hEq : (⋂ j ∈ (Finset.univ : Finset ι), (B j)ᶜ) = ⋂ i : ι, (B i)ᶜ := by
    ext ω; simp
  rcases hmain with ⟨⟨hpos, hprod⟩, _⟩
  rw [hEq] at hpos hprod
  refine ⟨hprod, hpos, ?_⟩
  obtain ⟨ω, hω⟩ := μ.exists_of_probOf_pos hpos
  exact ⟨ω, by simpa using hω⟩

end AsymmetricLLL

section SymmetricLLL

/-- **Symmetric Lovász Local Lemma (`e * p * (d + 1) ≤ 1`)** on a finite probability space
(Section 6.3). -/
theorem symmetric_lll_exp {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (μ : FinDist Ω) (B : ι → Set Ω) (Γ : ι → Finset ι)
    {p : ℝ} {d : ℕ} (_hp0 : 0 ≤ p)
    (hdeg : ∀ i, (Γ i).card ≤ d)
    (hlll : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1)
    (hcond : ∀ (i : ι) (S : Finset ι),
      Disjoint S (insert i (Γ i)) →
      0 < μ.probOf (⋂ j ∈ S, (B j)ᶜ) →
      μ.probOf (B i ∩ ⋂ j ∈ S, (B j)ᶜ) ≤ p * μ.probOf (⋂ j ∈ S, (B j)ᶜ)) :
    (0 < μ.probOf (⋂ i : ι, (B i)ᶜ)) ∧ (∃ ω : Ω, ∀ i : ι, ω ∉ B i) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · let x : ι → ℝ := fun _ => (Real.exp 1)⁻¹
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.2 zero_lt_one
    have hx0 : ∀ i, 0 ≤ x i := fun _ => (inv_pos.2 (Real.exp_pos 1)).le
    have hx1 : ∀ i, x i < 1 := fun _ => inv_lt_one_of_one_lt₀ he1
    have hasym := asymmetric_lll μ B Γ x hx0 hx1 fun i S hdisj hpos => by
      have hGi : Γ i = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 (hdeg i))
      have hp_le : p ≤ x i * ∏ j ∈ Γ i, (1 - x j) := by
        rw [hGi, Finset.prod_empty, mul_one]
        dsimp [x]
        rw [← one_div, le_div_iff₀ (Real.exp_pos 1)]
        simp only [Nat.cast_zero, zero_add, mul_one] at hlll
        linarith
      exact (hcond i S hdisj hpos).trans
        (mul_le_mul_of_nonneg_right hp_le (μ.probOf_nonneg _))
    exact ⟨hasym.2.1, hasym.2.2⟩
  · let x : ι → ℝ := fun _ => ((d : ℝ) + 1)⁻¹
    have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd_pos
    have hd1_gt : (1 : ℝ) < (d : ℝ) + 1 := by linarith
    have hx0 : ∀ i, 0 ≤ x i := fun _ => by positivity
    have hx1 : ∀ i, x i < 1 := fun _ => inv_lt_one_of_one_lt₀ hd1_gt
    have hasym := asymmetric_lll μ B Γ x hx0 hx1 fun i S hdisj hpos => by
      have hpow_ge : (Real.exp 1)⁻¹ ≤ (1 - ((d : ℝ) + 1)⁻¹) ^ d := by
        have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
        have h1d_ne : 1 + (d : ℝ)⁻¹ ≠ 0 := by positivity
        have h1inv : 1 - ((d : ℝ) + 1)⁻¹ = (1 + (d : ℝ)⁻¹)⁻¹ := by
          field_simp [hd_pos_r.ne', hd1_ne, h1d_ne]
          ring
        rw [h1inv, inv_pow]
        exact inv_anti₀ (pow_pos (by positivity) d) Real.one_add_inv_pow_le_exp
      have hprod_ge : (1 - ((d : ℝ) + 1)⁻¹) ^ d ≤ ∏ _j ∈ Γ i, (1 - ((d : ℝ) + 1)⁻¹) := by
        rw [Finset.prod_const]
        have hbase_nn : 0 ≤ 1 - ((d : ℝ) + 1)⁻¹ := sub_nonneg.2 (hx1 i).le
        have hbase_le : 1 - ((d : ℝ) + 1)⁻¹ ≤ 1 := by linarith [hx0 i]
        exact pow_le_pow_of_le_one hbase_nn hbase_le (hdeg i)
      have hp_le : p ≤ x i * ∏ j ∈ Γ i, (1 - x j) := by
        have hinv : (Real.exp 1 * ((d : ℝ) + 1))⁻¹ ≤ x i * ∏ j ∈ Γ i, (1 - x j) := by
          dsimp [x]
          rw [mul_inv, mul_comm (Real.exp 1)⁻¹]
          exact mul_le_mul_of_nonneg_left (hpow_ge.trans hprod_ge) (by positivity)
        have hp_inv : p ≤ (Real.exp 1 * ((d : ℝ) + 1))⁻¹ := by
          rw [← one_div, le_div_iff₀ (mul_pos (Real.exp_pos 1) (by positivity))]
          linarith
        exact hp_inv.trans hinv
      exact (hcond i S hdisj hpos).trans
        (mul_le_mul_of_nonneg_right hp_le (μ.probOf_nonneg _))
    exact ⟨hasym.2.1, hasym.2.2⟩

/-- **Symmetric Lovász Local Lemma (`4 * p * d ≤ 1`, `d ≥ 1`)** on a finite probability space. -/
theorem symmetric_lll_four {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (μ : FinDist Ω) (B : ι → Set Ω) (Γ : ι → Finset ι)
    {p : ℝ} {d : ℕ} (_hp0 : 0 ≤ p) (hd : 1 ≤ d)
    (hdeg : ∀ i, (Γ i).card ≤ d)
    (hlll : 4 * p * (d : ℝ) ≤ 1)
    (hcond : ∀ (i : ι) (S : Finset ι),
      Disjoint S (insert i (Γ i)) →
      0 < μ.probOf (⋂ j ∈ S, (B j)ᶜ) →
      μ.probOf (B i ∩ ⋂ j ∈ S, (B j)ᶜ) ≤ p * μ.probOf (⋂ j ∈ S, (B j)ᶜ)) :
    (0 < μ.probOf (⋂ i : ι, (B i)ᶜ)) ∧ (∃ ω : Ω, ∀ i : ι, ω ∉ B i) := by
  let x : ι → ℝ := fun _ => (2 * (d : ℝ))⁻¹
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h2d_gt : (1 : ℝ) < 2 * (d : ℝ) := by linarith
  have hx0 : ∀ i, 0 ≤ x i := fun _ => by positivity
  have hx1 : ∀ i, x i < 1 := fun _ => inv_lt_one_of_one_lt₀ h2d_gt
  have hasym := asymmetric_lll μ B Γ x hx0 hx1 fun i S hdisj hpos => by
    have hbern : (1 / 2 : ℝ) ≤ (1 - (2 * (d : ℝ))⁻¹) ^ d := by
      have hb := one_sub_mul_le_pow (hx0 i) (hx1 i).le d
      have hcalc : (d : ℝ) * (2 * (d : ℝ))⁻¹ = 1 / 2 := by
        field_simp [(by linarith : (d : ℝ) ≠ 0)]
      linarith
    have hprod_ge : (1 - (2 * (d : ℝ))⁻¹) ^ d ≤ ∏ _j ∈ Γ i, (1 - (2 * (d : ℝ))⁻¹) := by
      rw [Finset.prod_const]
      exact pow_le_pow_of_le_one (sub_nonneg.2 (hx1 i).le) (by linarith [hx0 i]) (hdeg i)
    have hp_le : p ≤ x i * ∏ j ∈ Γ i, (1 - x j) := by
      have h14 : (4 * (d : ℝ))⁻¹ ≤ x i * ∏ j ∈ Γ i, (1 - x j) := by
        have hhalf : (4 * (d : ℝ))⁻¹ = (2 * (d : ℝ))⁻¹ * (1 / 2 : ℝ) := by ring
        rw [hhalf]
        exact mul_le_mul_of_nonneg_left (hbern.trans hprod_ge) (hx0 i)
      have hp_inv : p ≤ (4 * (d : ℝ))⁻¹ := by
        rw [← one_div, le_div_iff₀ (by positivity)]
        linarith
      exact hp_inv.trans h14
    exact (hcond i S hdisj hpos).trans
      (mul_le_mul_of_nonneg_right hp_le (μ.probOf_nonneg _))
  exact ⟨hasym.2.1, hasym.2.2⟩

/-- **Symmetric Lovász Local Lemma (`4 * p * (d + 1) ≤ 1`, all `d : ℕ`)**. -/
theorem symmetric_lll_four_add_one {Ω ι : Type*} [Fintype Ω] [Fintype ι] [DecidableEq ι]
    (μ : FinDist Ω) (B : ι → Set Ω) (Γ : ι → Finset ι)
    {p : ℝ} {d : ℕ} (hp0 : 0 ≤ p)
    (hdeg : ∀ i, (Γ i).card ≤ d)
    (hlll : 4 * p * ((d : ℝ) + 1) ≤ 1)
    (hcond : ∀ (i : ι) (S : Finset ι),
      Disjoint S (insert i (Γ i)) →
      0 < μ.probOf (⋂ j ∈ S, (B j)ᶜ) →
      μ.probOf (B i ∩ ⋂ j ∈ S, (B j)ᶜ) ≤ p * μ.probOf (⋂ j ∈ S, (B j)ᶜ)) :
    (0 < μ.probOf (⋂ i : ι, (B i)ᶜ)) ∧ (∃ ω : Ω, ∀ i : ι, ω ∉ B i) := by
  refine symmetric_lll_four μ B Γ hp0 (Nat.succ_le_succ (Nat.zero_le d))
    (fun i => (hdeg i).trans (Nat.le_succ d)) ?_ hcond
  simpa [Nat.cast_add, Nat.cast_one] using hlll

/-- Product-space specialization of Symmetric LLL (`e * p * (d + 1) ≤ 1`) using event supports. -/
theorem prodDist_symmetric_lll_exp
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α : κ → Type*} [∀ k, Fintype (α k)]
    (w : ∀ k, FinDist (α k)) (B : ι → Set (∀ k, α k)) (supp : ι → Finset κ)
    {p : ℝ} {d : ℕ}
    (hdep : ∀ i, EventDependsOn (B i) (supp i))
    (hprob : ∀ i, (prodDist w).probOf (B i) ≤ p)
    (hdeg : ∀ i, (Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (supp i) (supp j))).card ≤ d)
    (hlll : Real.exp 1 * p * ((d : ℝ) + 1) ≤ 1) :
    (0 < (prodDist w).probOf (⋂ i : ι, (B i)ᶜ)) ∧ (∃ z : ∀ k, α k, ∀ i : ι, z ∉ B i) := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hp0 : 0 ≤ p := ((prodDist w).probOf_nonneg (B i₀)).trans (hprob i₀)
    let Γ : ι → Finset ι := fun i =>
      Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (supp i) (supp j))
    refine symmetric_lll_exp (prodDist w) B Γ hp0 hdeg hlll fun i S hdisj _ => ?_
    have hdisj_supp : Disjoint (supp i) (S.biUnion supp) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      by_contra hnot
      have hne_ji : j ≠ i := fun hEq =>
        (Finset.disjoint_insert_right.1 hdisj).1 (hEq ▸ hj)
      have hjΓ : j ∈ Γ i := Finset.mem_filter.2 ⟨Finset.mem_univ j, hne_ji, hnot⟩
      exact Finset.disjoint_right.1 (Finset.disjoint_insert_right.1 hdisj).2 hjΓ hj
    have hAvoid_dep : EventDependsOn (⋂ j ∈ S, (B j)ᶜ) (S.biUnion supp) :=
      eventDependsOn_biInter S (fun j => (B j)ᶜ) supp (fun j _ => eventDependsOn_compl (hdep j))
    rw [prodDist_probOf_inter_eq_mul_of_disjoint w (hdep i) hAvoid_dep hdisj_supp]
    exact mul_le_mul_of_nonneg_right (hprob i) ((prodDist w).probOf_nonneg _)
  · have : IsEmpty ι := not_nonempty_iff.1 hne
    have hEq : (⋂ i : ι, (B i)ᶜ) = Set.univ := by ext z; simp
    rw [hEq, (prodDist w).probOf_univ]
    let z₀ : ∀ k, α k := fun k => Classical.choice (FinDist.nonempty (w k))
    exact ⟨zero_lt_one, z₀, fun i => IsEmpty.elim this i⟩

/-- Product-space specialization of Symmetric LLL (`4 * p * d ≤ 1`, `d ≥ 1`) using supports. -/
theorem prodDist_symmetric_lll_four
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α : κ → Type*} [∀ k, Fintype (α k)]
    (w : ∀ k, FinDist (α k)) (B : ι → Set (∀ k, α k)) (supp : ι → Finset κ)
    {p : ℝ} {d : ℕ}
    (hdep : ∀ i, EventDependsOn (B i) (supp i))
    (hprob : ∀ i, (prodDist w).probOf (B i) ≤ p)
    (hd : 1 ≤ d)
    (hdeg : ∀ i, (Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (supp i) (supp j))).card ≤ d)
    (hlll : 4 * p * (d : ℝ) ≤ 1) :
    (0 < (prodDist w).probOf (⋂ i : ι, (B i)ᶜ)) ∧ (∃ z : ∀ k, α k, ∀ i : ι, z ∉ B i) := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀⟩ := hne
    have hp0 : 0 ≤ p := ((prodDist w).probOf_nonneg (B i₀)).trans (hprob i₀)
    let Γ : ι → Finset ι := fun i =>
      Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (supp i) (supp j))
    refine symmetric_lll_four (prodDist w) B Γ hp0 hd hdeg hlll fun i S hdisj _ => ?_
    have hdisj_supp : Disjoint (supp i) (S.biUnion supp) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      by_contra hnot
      have hne_ji : j ≠ i := fun hEq =>
        (Finset.disjoint_insert_right.1 hdisj).1 (hEq ▸ hj)
      have hjΓ : j ∈ Γ i := Finset.mem_filter.2 ⟨Finset.mem_univ j, hne_ji, hnot⟩
      exact Finset.disjoint_right.1 (Finset.disjoint_insert_right.1 hdisj).2 hjΓ hj
    have hAvoid_dep : EventDependsOn (⋂ j ∈ S, (B j)ᶜ) (S.biUnion supp) :=
      eventDependsOn_biInter S (fun j => (B j)ᶜ) supp (fun j _ => eventDependsOn_compl (hdep j))
    rw [prodDist_probOf_inter_eq_mul_of_disjoint w (hdep i) hAvoid_dep hdisj_supp]
    exact mul_le_mul_of_nonneg_right (hprob i) ((prodDist w).probOf_nonneg _)
  · have : IsEmpty ι := not_nonempty_iff.1 hne
    have hEq : (⋂ i : ι, (B i)ᶜ) = Set.univ := by ext z; simp
    rw [hEq, (prodDist w).probOf_univ]
    let z₀ : ∀ k, α k := fun k => Classical.choice (FinDist.nonempty (w k))
    exact ⟨zero_lt_one, z₀, fun i => IsEmpty.elim this i⟩

/-- Product-space specialization of Symmetric LLL (`4 * p * (d + 1) ≤ 1`, all `d : ℕ`). -/
theorem prodDist_symmetric_lll_four_add_one
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α : κ → Type*} [∀ k, Fintype (α k)]
    (w : ∀ k, FinDist (α k)) (B : ι → Set (∀ k, α k)) (supp : ι → Finset κ)
    {p : ℝ} {d : ℕ}
    (hdep : ∀ i, EventDependsOn (B i) (supp i))
    (hprob : ∀ i, (prodDist w).probOf (B i) ≤ p)
    (hdeg : ∀ i, (Finset.univ.filter (fun j => j ≠ i ∧ ¬ Disjoint (supp i) (supp j))).card ≤ d)
    (hlll : 4 * p * ((d : ℝ) + 1) ≤ 1) :
    (0 < (prodDist w).probOf (⋂ i : ι, (B i)ᶜ)) ∧ (∃ z : ∀ k, α k, ∀ i : ι, z ∉ B i) :=
  prodDist_symmetric_lll_four w B supp hdep hprob (Nat.succ_le_succ (Nat.zero_le d))
    (fun i => (hdeg i).trans (Nat.le_succ d)) (by simpa [Nat.cast_add, Nat.cast_one] using hlll)

end SymmetricLLL

section VariableLLL

/-- **4-Line Variable-LLL Completion Lemma (Section 7.1)**:
For an independent product distribution `prodDist w` over variables `k : κ` and bad events
`B b` (`b : ι`) with nonempty supports `supp b : Finset κ`, if every variable `k` satisfies
`∑_{b : k ∈ supp b} 2^{|supp b|} Pr(B b) ≤ 1`, then:
1. For every `S : Finset κ` and `e ∈ S`, `P(S) ≥ P(S \ {e}) / 2`, where `P(S)` is the
   probability of avoiding all bad events supported inside `S`.
2. `(2 : ℝ)⁻¹ ^ Fintype.card κ ≤ Pr(⋂ b, ¬ B b)` and hence `0 < Pr(⋂ b, ¬ B b)` and
   `∃ z, ∀ b, z ∉ B b`. -/
theorem variable_lll_completion
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {α : κ → Type*} [∀ k, Fintype (α k)]
    (w : ∀ k, FinDist (α k)) (B : ι → Set (∀ k, α k)) (supp : ι → Finset κ)
    (hdep : ∀ b, EventDependsOn (B b) (supp b))
    (hsupp : ∀ b, (supp b).Nonempty)
    (hcharge : ∀ k : κ,
      ∑ b ∈ Finset.univ.filter (fun b => k ∈ supp b),
        (2 : ℝ) ^ (supp b).card * (prodDist w).probOf (B b) ≤ 1) :
    ((2 : ℝ)⁻¹ ^ Fintype.card κ ≤ (prodDist w).probOf (⋂ b : ι, (B b)ᶜ)) ∧
      (0 < (prodDist w).probOf (⋂ b : ι, (B b)ᶜ)) ∧
      (∃ z : ∀ k, α k, ∀ b : ι, z ∉ B b) := by
  let P : Finset κ → ℝ := fun S =>
    (prodDist w).probOf (⋂ b ∈ Finset.univ.filter (fun b => supp b ⊆ S), (B b)ᶜ)
  have hP_nonneg : ∀ S, 0 ≤ P S := fun S => (prodDist w).probOf_nonneg _
  have hP_empty : P ∅ = 1 := by
    have hempty : Finset.univ.filter (fun b : ι => supp b ⊆ (∅ : Finset κ)) = ∅ := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_empty,
        Finset.notMem_empty, iff_false]
      exact (hsupp b).ne_empty
    dsimp [P]
    rw [hempty]
    have hEq : (⋂ b ∈ (∅ : Finset ι), (B b)ᶜ) = Set.univ := by ext z; simp
    rw [hEq, (prodDist w).probOf_univ]
  have hP_ind :
      ∀ n : ℕ, ∀ S : Finset κ, S.card ≤ n →
        ∀ U : Finset κ, U ⊆ S → P U ≤ (2 : ℝ) ^ (S \ U).card * P S := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hcard
      have hstep : ∀ e ∈ S, P (S.erase e) ≤ 2 * P S := by
        intro e heS
        let T : Finset κ := S.erase e
        let F_S := Finset.univ.filter (fun b : ι => supp b ⊆ S)
        let F_T := Finset.univ.filter (fun b : ι => supp b ⊆ T)
        let F_e := Finset.univ.filter (fun b : ι => supp b ⊆ S ∧ e ∈ supp b)
        let AvoidT : Set (∀ k, α k) := ⋂ b ∈ F_T, (B b)ᶜ
        let AvoidS : Set (∀ k, α k) := ⋂ b ∈ F_S, (B b)ᶜ
        have hdiff_sub :
            AvoidT \ AvoidS ⊆
              ⋃ b ∈ F_e, (B b ∩ ⋂ b' ∈ Finset.univ.filter (fun b' => supp b' ⊆ S \ supp b), (B b')ᶜ) := by
          intro z hz
          rcases hz with ⟨hzT, hz_notS⟩
          simp only [AvoidS, Set.mem_iInter, Set.mem_compl_iff, not_forall,
            Classical.not_not] at hz_notS
          rcases hz_notS with ⟨b, hbS, hzB⟩
          have hb_sub_S : supp b ⊆ S := (Finset.mem_filter.1 hbS).2
          have he_in_b : e ∈ supp b := by
            by_contra he_not
            have hb_sub_T : supp b ⊆ T := Finset.subset_erase.2 ⟨hb_sub_S, he_not⟩
            have hz_notB : z ∉ B b :=
              Set.mem_iInter₂.1 hzT b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb_sub_T⟩)
            exact hz_notB hzB
          refine Set.mem_biUnion (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb_sub_S, he_in_b⟩) ?_
          refine ⟨hzB, ?_⟩
          simp only [Set.mem_iInter, Set.mem_compl_iff]
          intro b' hb'
          have hb'_sub : supp b' ⊆ S \ supp b := (Finset.mem_filter.1 hb').2
          have hb'_sub_T : supp b' ⊆ T := by
            intro k hk
            have hk_sdiff := hb'_sub hk
            rw [Finset.mem_sdiff] at hk_sdiff
            exact Finset.mem_erase.2 ⟨fun hEq => hk_sdiff.2 (hEq ▸ he_in_b), hk_sdiff.1⟩
          exact Set.mem_iInter₂.1 hzT b' (Finset.mem_filter.2 ⟨Finset.mem_univ b', hb'_sub_T⟩)
        have hS_sub_T : AvoidS ⊆ AvoidT := by
          intro z hz
          simp only [AvoidT, F_T, Set.mem_iInter]
          intro b hb
          have hb_sub_S : supp b ⊆ S := ((Finset.mem_filter.1 hb).2).trans (Finset.erase_subset e S)
          exact (Set.mem_iInter₂.1 hz) b (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb_sub_S⟩)
        have hprob_diff : P T - P S = (prodDist w).probOf (AvoidT \ AvoidS) := by
          dsimp [P]
          change (prodDist w).probOf AvoidT - (prodDist w).probOf AvoidS =
            (prodDist w).probOf (AvoidT \ AvoidS)
          rw [(prodDist w).probOf_sdiff, Set.inter_eq_self_of_subset_right hS_sub_T]
        have hsum_bound :
            P T - P S ≤
              ∑ b ∈ F_e, (prodDist w).probOf (B b) * P (S \ supp b) := by
          rw [hprob_diff]
          refine ((prodDist w).probOf_mono hdiff_sub).trans ?_
          refine ((prodDist w).probOf_biUnion_le F_e _).trans ?_
          refine Finset.sum_le_sum fun b hb => ?_
          have hdisj : Disjoint (supp b)
              ((Finset.univ.filter (fun b' => supp b' ⊆ S \ supp b)).biUnion supp) := by
            rw [Finset.disjoint_biUnion_right]
            intro b' hb'
            have hb'_sub : supp b' ⊆ S \ supp b := (Finset.mem_filter.1 hb').2
            exact (disjoint_sdiff_self_right : Disjoint (supp b) (S \ supp b)).mono_right hb'_sub
          have hAvoid_dep :
              EventDependsOn
                (⋂ b' ∈ Finset.univ.filter (fun b' => supp b' ⊆ S \ supp b), (B b')ᶜ)
                ((Finset.univ.filter (fun b' => supp b' ⊆ S \ supp b)).biUnion supp) :=
            eventDependsOn_biInter _ (fun b' => (B b')ᶜ) supp
              (fun b' _ => eventDependsOn_compl (hdep b'))
          rw [prodDist_probOf_inter_eq_mul_of_disjoint w (hdep b) hAvoid_dep hdisj]
        have hTcard_lt : T.card < n :=
          lt_of_lt_of_le (Finset.card_erase_lt_of_mem heS) hcard
        have hPT_terms :
            ∀ b ∈ F_e, P (S \ supp b) ≤ (2 : ℝ) ^ ((supp b).card - 1) * P T := by
          intro b hb
          have hb_sub_S : supp b ⊆ S := (Finset.mem_filter.1 hb).2.1
          have he_in_b : e ∈ supp b := (Finset.mem_filter.1 hb).2.2
          have hsub_T : S \ supp b ⊆ T := by
            intro k hk
            rw [Finset.mem_sdiff] at hk
            exact Finset.mem_erase.2 ⟨fun hEq => hk.2 (hEq ▸ he_in_b), hk.1⟩
          have hih := ih T.card hTcard_lt T le_rfl (S \ supp b) hsub_T
          have hcard_eq : (T \ (S \ supp b)).card = (supp b).card - 1 := by
            have hset_eq : T \ (S \ supp b) = (supp b).erase e := by
              ext k
              simp only [T, Finset.mem_sdiff, Finset.mem_erase]
              constructor
              · rintro ⟨⟨hne, hkS⟩, hk_not⟩
                refine ⟨hne, ?_⟩
                by_contra hkb
                exact hk_not ⟨hkS, hkb⟩
              · rintro ⟨hne, hkb⟩
                exact ⟨⟨hne, hb_sub_S hkb⟩, fun h => h.2 hkb⟩
            rw [hset_eq, Finset.card_erase_of_mem he_in_b]
          rwa [hcard_eq] at hih
        have h2_bound :
            ∑ b ∈ F_e, (prodDist w).probOf (B b) * P (S \ supp b) ≤ P T / 2 := by
          calc
            ∑ b ∈ F_e, (prodDist w).probOf (B b) * P (S \ supp b) ≤
                ∑ b ∈ F_e, (prodDist w).probOf (B b) * ((2 : ℝ) ^ ((supp b).card - 1) * P T) := by
              refine Finset.sum_le_sum fun b hb => ?_
              exact mul_le_mul_of_nonneg_left (hPT_terms b hb) ((prodDist w).probOf_nonneg _)
            _ = (∑ b ∈ F_e, (2 : ℝ) ^ ((supp b).card - 1) * (prodDist w).probOf (B b)) * P T := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ => by ring
            _ = (∑ b ∈ F_e, (2 : ℝ) ^ (supp b).card * (prodDist w).probOf (B b)) * (P T / 2) := by
              have hhalf :
                  ∑ b ∈ F_e, (2 : ℝ) ^ ((supp b).card - 1) * (prodDist w).probOf (B b) =
                    (∑ b ∈ F_e, (2 : ℝ) ^ (supp b).card * (prodDist w).probOf (B b)) / 2 := by
                rw [div_eq_mul_inv, Finset.sum_mul]
                refine Finset.sum_congr rfl fun b hb => ?_
                have hpos_b : 1 ≤ (supp b).card :=
                  Finset.card_pos.2 ⟨e, (Finset.mem_filter.1 hb).2.2⟩
                have hpow : (2 : ℝ) ^ (supp b).card = 2 * (2 : ℝ) ^ ((supp b).card - 1) := by
                  rw [← pow_succ', Nat.sub_add_cancel hpos_b]
                rw [hpow]
                ring
              rw [hhalf]
              ring
            _ ≤ 1 * (P T / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (hP_nonneg T) (by norm_num))
              have hFe_sub : F_e ⊆ Finset.univ.filter (fun b => e ∈ supp b) := by
                intro b hb
                exact Finset.mem_filter.2 ⟨Finset.mem_univ b, (Finset.mem_filter.1 hb).2.2⟩
              exact (Finset.sum_le_sum_of_subset_of_nonneg hFe_sub
                (fun b _ _ => mul_nonneg (pow_nonneg (by norm_num) _)
                  ((prodDist w).probOf_nonneg _))).trans (hcharge e)
            _ = P T / 2 := one_mul _
        linarith
      intro U hUS
      have hdiff_eq_or_pos := (S \ U).eq_empty_or_nonempty
      rcases hdiff_eq_or_pos with h_empty | h_ne
      · have hSU : S = U := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.1 h_empty) hUS
        subst hSU
        simp
      · obtain ⟨e, he_diff⟩ := h_ne
        have heS : e ∈ S := (Finset.mem_sdiff.1 he_diff).1
        have heU : e ∉ U := (Finset.mem_sdiff.1 he_diff).2
        have hU_sub_T : U ⊆ S.erase e := Finset.subset_erase.2 ⟨hUS, heU⟩
        have hTcard_lt : (S.erase e).card < n :=
          lt_of_lt_of_le (Finset.card_erase_lt_of_mem heS) hcard
        have hih := ih (S.erase e).card hTcard_lt (S.erase e) le_rfl U hU_sub_T
        have hcard_split : (S \ U).card = (S.erase e \ U).card + 1 := by
          have hset : S.erase e \ U = (S \ U).erase e := by
            ext k
            simp only [Finset.mem_sdiff, Finset.mem_erase]
            tauto
          rw [hset, Finset.card_erase_add_one he_diff]
        rw [hcard_split, pow_succ]
        have hstep_e := hstep e heS
        calc
          P U ≤ (2 : ℝ) ^ (S.erase e \ U).card * P (S.erase e) := hih
          _ ≤ (2 : ℝ) ^ (S.erase e \ U).card * (2 * P S) := by
            exact mul_le_mul_of_nonneg_left hstep_e (by positivity)
          _ = (2 : ℝ) ^ (S.erase e \ U).card * 2 * P S := by ring
  have hmain := hP_ind (Fintype.card κ) Finset.univ le_rfl ∅ (Finset.empty_subset _)
  rw [hP_empty, Finset.sdiff_empty, Finset.card_univ] at hmain
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card κ := by positivity
  have hEq : (⋂ b ∈ Finset.univ.filter (fun b : ι => supp b ⊆ Finset.univ), (B b)ᶜ) =
      ⋂ b : ι, (B b)ᶜ := by
    ext z; simp
  have hP_univ_eq : P Finset.univ = (prodDist w).probOf (⋂ b : ι, (B b)ᶜ) := by
    dsimp [P]; rw [hEq]
  rw [hP_univ_eq] at hmain
  have hlow : (2 : ℝ)⁻¹ ^ Fintype.card κ ≤ (prodDist w).probOf (⋂ b : ι, (B b)ᶜ) := by
    rw [inv_pow]
    exact (inv_le_iff_one_le_mul₀' hpow_pos).2 hmain
  have hpos : 0 < (prodDist w).probOf (⋂ b : ι, (B b)ᶜ) :=
    lt_of_lt_of_le (by positivity) hlow
  refine ⟨hlow, hpos, ?_⟩
  obtain ⟨z, hz⟩ := (prodDist w).exists_of_probOf_pos hpos
  exact ⟨z, by simpa using hz⟩

end VariableLLL

end AECC.ProbTools
