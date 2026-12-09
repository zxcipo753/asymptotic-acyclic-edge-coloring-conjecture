import AECC.ProbTools.Basic
import AECC.ProbTools.Inequalities
import AECC.LocalCut.Bernshteyn
import AECC.LocalCut.CycleCanon
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Section 7.2: Elimination of Long Bichromatic Cycles via Local Cut Lemma

Formalizes Section 7.2 of the paper unconditionally from `hypercube_local_cut` (`Bernshteyn.lean`)
and the deterministic canonical cycle counting bounds (`CycleCanon.lean`).

Given a finite simple graph `G` with `G.maxDegree ≤ D` and a proper `Q₀`-edge-coloring `φ₀`
having no bichromatic simple cycle of length `≤ L` (with `L` above the `O(log D)` threshold),
randomly recoloring each edge independently with probability `u` into a palette of
`K ≤ ⌈c * D⌉` fresh colors yields a complete acyclic proper edge coloring using at most
`Q₀ + ⌈c * D⌉` colors.
-/

namespace AECC.LocalCut

open scoped BigOperators

section Bridges

/-- View an `AECC.ProbTools.FinDist Ω` as an `AECC.LocalCut.FinProbSpace Ω`. -/
noncomputable def toFinProbSpace {Ω : Type*} [Fintype Ω] (μ : AECC.ProbTools.FinDist Ω) :
    FinProbSpace Ω :=
  ⟨μ.prob, μ.nonneg, μ.sum_eq_one⟩

lemma probEvent_toFinProbSpace_eq_probOf {Ω : Type*} [Fintype Ω]
    (μ : AECC.ProbTools.FinDist Ω) (P : Ω → Prop) :
    probEvent (toFinProbSpace μ) P = μ.probOf {ω | P ω} := by
  classical
  simp only [probEvent, AECC.ProbTools.FinDist.probOf, toFinProbSpace, Set.mem_ofPred_eq]

lemma condProb_toFinProbSpace {Ω : Type*} [Fintype Ω]
    (μ : AECC.ProbTools.FinDist Ω) (P Q : Ω → Prop) :
    condProb (toFinProbSpace μ) P Q =
      if μ.probOf {ω | Q ω} = 0 then 0
      else μ.probOf {ω | P ω ∧ Q ω} / μ.probOf {ω | Q ω} := by
  simp only [condProb, probEvent_toFinProbSpace_eq_probOf]

lemma probEvent_exists_finset_le {Ω ι : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) (T : Finset ι) (P : ι → Ω → Prop) :
    probEvent μ (fun ω => ∃ b ∈ T, P b ω) ≤ ∑ b ∈ T, probEvent μ (P b) := by
  classical
  simp only [probEvent]
  refine (Finset.sum_le_sum fun ω _ => ?_).trans_eq Finset.sum_comm
  split_ifs with hex
  · rcases hex with ⟨b₀, hb₀, hP⟩
    have hnonneg : ∀ b ∈ T, (0 : ℝ) ≤ if P b ω then μ.prob ω else 0 := fun b _ => by
      split_ifs <;> [exact μ.nonneg ω; exact le_rfl]
    have hle := Finset.single_le_sum hnonneg hb₀
    simpa [hP] using hle
  · exact Finset.sum_nonneg fun b _ => by split_ifs <;> [exact μ.nonneg ω; exact le_rfl]

private lemma probEvent_eq_one_of_forall {Ω : Type*} [Fintype Ω]
    (μ : FinProbSpace Ω) {P : Ω → Prop} (h : ∀ ω, P ω) :
    probEvent μ P = 1 := by
  classical
  simp only [probEvent]
  calc
    ∑ ω : Ω, (if P ω then μ.prob ω else 0)
      = ∑ ω : Ω, μ.prob ω := Finset.sum_congr rfl fun ω _ => by simp [h ω]
    _ = 1 := μ.sum_one

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α]
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (S T : Finset α) :
    ∑ x ∈ S ∪ T, f x ≤ (∑ x ∈ S, f x) + (∑ x ∈ T, f x) := by
  have hinter : 0 ≤ ∑ x ∈ S ∩ T, f x := Finset.sum_nonneg fun x _ => hf x
  linarith [Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := f)]

private lemma sum_biUnion_le_of_nonneg {ι α : Type*} [DecidableEq α]
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) (I : Finset ι) (g : ι → Finset α) :
    ∑ x ∈ I.biUnion g, f x ≤ ∑ i ∈ I, ∑ x ∈ g i, f x := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hi]
      have h1 := sum_union_le_of_nonneg f hf (g i) (s.biUnion g)
      linarith

lemma isAcyclicEdgeColoring_castLE {V : Type*} {G : SimpleGraph V} {Q₁ Q₂ : ℕ}
    (hQ : Q₁ ≤ Q₂) (ψ : G.edgeSet → Fin Q₁) (hψ : SpecGate.IsAcyclicEdgeColoring G Q₁ ψ) :
    SpecGate.IsAcyclicEdgeColoring G Q₂ (fun e => Fin.castLE hQ (ψ e)) := by
  refine ⟨?_, ?_⟩
  · intro e₁ e₂ he_ne hshare heq
    exact hψ.1 e₁ e₂ he_ne hshare (Fin.castLE_injective hQ heq)
  · intro w p hp c₁ c₂
    by_cases hpos : 0 < Q₁
    · let proj : Fin Q₂ → Fin Q₁ := fun c => if hc : c.val < Q₁ then ⟨c.val, hc⟩ else ⟨0, hpos⟩
      obtain ⟨e, he_mem, hne₁, hne₂⟩ := hψ.2 p hp (proj c₁) (proj c₂)
      refine ⟨e, he_mem, ?_, ?_⟩
      · intro heq
        have hv : (ψ e).val = c₁.val := by
          simpa [Fin.val_castLE] using congrArg Fin.val heq
        have hc1_lt : c₁.val < Q₁ := hv ▸ (ψ e).isLt
        have hproj : proj c₁ = ψ e := by
          apply Fin.ext
          simp [proj, hc1_lt, hv]
        exact hne₁ hproj.symm
      · intro heq
        have hv : (ψ e).val = c₂.val := by
          simpa [Fin.val_castLE] using congrArg Fin.val heq
        have hc2_lt : c₂.val < Q₁ := hv ▸ (ψ e).isLt
        have hproj : proj c₂ = ψ e := by
          apply Fin.ext
          simp [proj, hc2_lt, hv]
        exact hne₂ hproj.symm
    · exfalso
      have hne : p.edges ≠ [] := by
        intro hnil
        have hlen := p.length_edges
        rw [hnil, List.length_nil] at hlen
        have := hp.three_le_length
        omega
      obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil p.edges hne
      have he_mem : s ∈ G.edgeSet := p.edges_subset_edgeSet hs
      have hlt := (ψ ⟨s, he_mem⟩).isLt
      omega

end Bridges

section SublistParity

private lemma length_evenSublist_oddSublist_of_even {α : Type*} :
    ∀ {xs : List α}, xs.length % 2 = 0 →
      (evenSublist xs).length = xs.length / 2 ∧
      (oddSublist xs).length = xs.length / 2
  | [], _ => by simp [evenSublist, oddSublist]
  | [_], h => by simp at h
  | _ :: _ :: rest, h => by
      have hrest : rest.length % 2 = 0 := by simp at h; omega
      obtain ⟨he, ho⟩ := length_evenSublist_oddSublist_of_even hrest
      simp only [evenSublist, oddSublist, List.length_cons] at he ho ⊢
      omega

private lemma disjoint_toFinset_evenSublist_oddSublist {α : Type*} [DecidableEq α] :
    ∀ {xs : List α}, xs.Nodup →
      Disjoint (evenSublist xs).toFinset (oddSublist xs).toFinset
  | [], _ => by simp [evenSublist, oddSublist]
  | [a], _ => by simp [evenSublist, oddSublist]
  | a :: b :: rest, hnd => by
      have hnd1 := List.nodup_cons.mp hnd
      have ha_not : a ∉ b :: rest := hnd1.1
      have hnd2 := List.nodup_cons.mp hnd1.2
      have hb_not : b ∉ rest := hnd2.1
      have ha_rest : a ∉ rest := fun h => ha_not (List.mem_cons_of_mem _ h)
      have hab : a ≠ b := fun h => ha_not (h ▸ List.mem_cons_self)
      have hdisj_rest := disjoint_toFinset_evenSublist_oddSublist hnd2.2
      rw [Finset.disjoint_left]
      intro x hx_e hx_o
      simp only [evenSublist, oddSublist, List.toFinset_cons, Finset.mem_insert,
        List.mem_toFinset] at hx_e hx_o
      rcases hx_e with rfl | hx_e'
      · rcases hx_o with hxb | hx_o'
        · exact hab hxb
        · exact ha_rest ((oddSublist_sublist rest).subset hx_o')
      · rcases hx_o with rfl | hx_o'
        · exact hb_not ((evenSublist_sublist rest).subset hx_e')
        · exact (Finset.disjoint_left.1 hdisj_rest)
            (List.mem_toFinset.2 hx_e') (List.mem_toFinset.2 hx_o')

private noncomputable def canonEvenFinset {V : Type*} (G : SimpleGraph V)
    {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) : Finset G.edgeSet := by
  classical
  exact (evenSublist (canonCycleEdges G hl)).toFinset

private noncomputable def canonOddFinset {V : Type*} (G : SimpleGraph V)
    {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) : Finset G.edgeSet := by
  classical
  exact (oddSublist (canonCycleEdges G hl)).toFinset

private lemma mem_canonEvenFinset_iff {V : Type*} (G : SimpleGraph V)
    {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) (x : G.edgeSet) :
    x ∈ canonEvenFinset G hl ↔ x ∈ evenSublist (canonCycleEdges G hl) := by
  classical
  simp [canonEvenFinset]

private lemma mem_canonOddFinset_iff {V : Type*} (G : SimpleGraph V)
    {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) (x : G.edgeSet) :
    x ∈ canonOddFinset G hl ↔ x ∈ oddSublist (canonCycleEdges G hl) := by
  classical
  simp [canonOddFinset]

private lemma mem_canonCycleEdgeFinset_edges_iff {V : Type*} (G : SimpleGraph V)
    {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) (x : G.edgeSet) :
    x ∈ canonCycleEdgeFinset G hl ↔ x ∈ canonCycleEdges G hl := by
  classical
  unfold canonCycleEdgeFinset
  exact List.mem_toFinset

private lemma disjoint_canonEvenFinset_canonOddFinset {V : Type*} (G : SimpleGraph V)
    {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) :
    Disjoint (canonEvenFinset G hl) (canonOddFinset G hl) := by
  classical
  simpa [canonEvenFinset, canonOddFinset] using
    disjoint_toFinset_evenSublist_oddSublist (nodup_canonCycleEdges G hl)

private lemma card_canonEvenFinset_of_len {V : Type*} (G : SimpleGraph V)
    {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) {h : ℕ} (hlen : l.length = 2 * h) :
    (canonEvenFinset G hl).card = h := by
  classical
  have hnd : (evenSublist (canonCycleEdges G hl)).Nodup :=
    List.Nodup.sublist (evenSublist_sublist _) (nodup_canonCycleEdges G hl)
  have hmod : (canonCycleEdges G hl).length % 2 = 0 := by
    rw [length_canonCycleEdges, hlen]; omega
  have hlen_e := (length_evenSublist_oddSublist_of_even hmod).1
  rw [canonEvenFinset]
  convert List.toFinset_card_of_nodup hnd
  exact (by rw [hlen_e, length_canonCycleEdges, hlen]; omega :
    (evenSublist (canonCycleEdges G hl)).length = h).symm

private lemma card_canonOddFinset_of_len {V : Type*} (G : SimpleGraph V)
    {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) {h : ℕ} (hlen : l.length = 2 * h) :
    (canonOddFinset G hl).card = h := by
  classical
  have hnd : (oddSublist (canonCycleEdges G hl)).Nodup :=
    List.Nodup.sublist (oddSublist_sublist _) (nodup_canonCycleEdges G hl)
  have hmod : (canonCycleEdges G hl).length % 2 = 0 := by
    rw [length_canonCycleEdges, hlen]; omega
  have hlen_o := (length_evenSublist_oddSublist_of_even hmod).2
  rw [canonOddFinset]
  convert List.toFinset_card_of_nodup hnd
  exact (by rw [hlen_o, length_canonCycleEdges, hlen]; omega :
    (oddSublist (canonCycleEdges G hl)).length = h).symm

private lemma canonEvenFinset_subset_canon {V : Type*} (G : SimpleGraph V)
    {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) :
    canonEvenFinset G hl ⊆ canonCycleEdgeFinset G hl := by
  intro x hx
  rw [mem_canonEvenFinset_iff] at hx
  rw [mem_canonCycleEdgeFinset_edges_iff]
  exact (evenSublist_sublist _).subset hx

private lemma canonOddFinset_subset_canon {V : Type*} (G : SimpleGraph V)
    {e : G.edgeSet} {l : List V} (hl : IsCanonCycle G e l) :
    canonOddFinset G hl ⊆ canonCycleEdgeFinset G hl := by
  intro x hx
  rw [mem_canonOddFinset_iff] at hx
  rw [mem_canonCycleEdgeFinset_edges_iff]
  exact (oddSublist_sublist _).subset hx

private lemma mem_oldBichromaticCycles_iff {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q₀ : ℕ} (φ₀ : G.edgeSet → Fin Q₀) (e : G.edgeSet) (L : ℕ) (l : { l : List V // l.Nodup }) :
    l ∈ oldBichromaticCycles G φ₀ e L ↔
      ∃ hl : IsCanonCycle G e l.1, L ≤ l.1.length ∧
        ∃ a₁ a₂ : Fin Q₀, ∀ e' ∈ canonCycleEdgeFinset G hl, φ₀ e' = a₁ ∨ φ₀ e' = a₂ := by
  classical
  unfold oldBichromaticCycles
  simp

private lemma mem_canonCyclesOfLen_iff {V : Type*} (G : SimpleGraph V) [Fintype V]
    (e : G.edgeSet) (k : ℕ) (l : { l : List V // l.Nodup }) :
    l ∈ canonCyclesOfLen G e k ↔ IsCanonCycle G e l.1 ∧ l.1.length = k := by
  classical
  unfold canonCyclesOfLen
  simp

private lemma mem_mixedEvenCycles_iff {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q₀ : ℕ} (φ₀ : G.edgeSet → Fin Q₀) (e : G.edgeSet) (h : ℕ) (l : { l : List V // l.Nodup }) :
    l ∈ mixedEvenCycles G φ₀ e h ↔
      ∃ hl : IsCanonCycle G e l.1, l.1.length = 2 * h ∧
        ∀ e' ∈ evenSublist (canonCycleEdges G hl), φ₀ e' = φ₀ e := by
  classical
  unfold mixedEvenCycles
  simp

private lemma mem_mixedOddCycles_iff {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q₀ : ℕ} (φ₀ : G.edgeSet → Fin Q₀) (e : G.edgeSet) (h : ℕ) (l : { l : List V // l.Nodup }) :
    l ∈ mixedOddCycles G φ₀ e h ↔
      ∃ hl : IsCanonCycle G e l.1, l.1.length = 2 * h ∧
        ∃ a : Fin Q₀, ∀ e' ∈ oddSublist (canonCycleEdges G hl), φ₀ e' = a := by
  classical
  unfold mixedOddCycles
  simp

end SublistParity

section ProductDist

private noncomputable def edgeProb (K : ℕ) (u : ℝ) : Option (Fin K) → ℝ
  | none => 1 - u
  | some _ => u / (K : ℝ)

private lemma edgeProb_nonneg {K : ℕ} (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (x : Option (Fin K)) :
    0 ≤ edgeProb K u x := by
  cases x with
  | none => simpa [edgeProb] using sub_nonneg.mpr hu1
  | some _ => exact div_nonneg hu0 (Nat.cast_nonneg K)

private noncomputable def edgeDist (K : ℕ) (hK : 1 ≤ K) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    AECC.ProbTools.FinDist (Option (Fin K)) where
  prob := edgeProb K u
  nonneg := edgeProb_nonneg u hu0 hu1
  sum_eq_one := by
    rw [Fintype.sum_option]
    simp only [edgeProb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hK_ne]
    ring

private lemma eventDependsOn_forall_const {ι α : Type*} (S : Finset ι) (v₀ : α) :
    AECC.ProbTools.EventDependsOn {ω : ι → α | ∀ x ∈ S, ω x = v₀} S := by
  intro z₁ z₂ hagree
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h x hx => (hagree x hx).symm.trans (h x hx),
    fun h x hx => (hagree x hx).trans (h x hx)⟩

private lemma prodDist_probOf_forall_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (hK : 1 ≤ K) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (S : Finset ι) (v₀ : Option (Fin K)) :
    (AECC.ProbTools.prodDist (fun _ : ι => edgeDist K hK u hu0 hu1)).probOf
        {ω | ∀ x ∈ S, ω x = v₀} =
      (edgeProb K u v₀) ^ S.card := by
  induction S using Finset.induction_on with
  | empty =>
      simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.card_empty, pow_zero]
      have hset : ({ω : ι → Option (Fin K) | True} : Set (ι → Option (Fin K))) = Set.univ := rfl
      rw [hset]
      exact (AECC.ProbTools.prodDist (fun _ : ι => edgeDist K hK u hu0 hu1)).probOf_univ
  | @insert a s ha ih =>
      have hinter :
          ({ω : ι → Option (Fin K) | ∀ x ∈ insert a s, ω x = v₀} : Set (ι → Option (Fin K))) =
            {ω | ω a ∈ ({v₀} : Set (Option (Fin K)))} ∩ {ω | ∀ x ∈ s, ω x = v₀} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.mem_insert]
        constructor
        · intro h
          exact ⟨h a (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩
        · rintro ⟨ha_eq, hs⟩ x (rfl | hx)
          · exact ha_eq
          · exact hs x hx
      have hdep_a :
          AECC.ProbTools.EventDependsOn
            ({ω : ι → Option (Fin K) | ω a ∈ ({v₀} : Set (Option (Fin K)))}) {a} := by
        intro z₁ z₂ hagree
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        rw [hagree a (Finset.mem_singleton_self a)]
      have hdisj : Disjoint ({a} : Finset ι) s := Finset.disjoint_singleton_left.mpr ha
      rw [hinter, AECC.ProbTools.prodDist_probOf_inter_eq_mul_of_disjoint
        (fun _ : ι => edgeDist K hK u hu0 hu1) hdep_a (eventDependsOn_forall_const s v₀) hdisj]
      rw [AECC.ProbTools.prodDist_probOf_coord, ih, Finset.card_insert_of_notMem ha, pow_succ']
      have hsingle : (edgeDist K hK u hu0 hu1).probOf ({v₀} : Set (Option (Fin K))) =
          edgeProb K u v₀ := by
        simp [AECC.ProbTools.FinDist.probOf, edgeDist]
      rw [hsingle]

private lemma prodDist_probOf_disjoint_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ℕ) (hK : 1 ≤ K) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (S₁ S₂ : Finset ι) (hdisj : Disjoint S₁ S₂) (v₁ v₂ : Option (Fin K)) :
    (AECC.ProbTools.prodDist (fun _ : ι => edgeDist K hK u hu0 hu1)).probOf
        {ω | (∀ x ∈ S₁, ω x = v₁) ∧ (∀ x ∈ S₂, ω x = v₂)} =
      (edgeProb K u v₁) ^ S₁.card * (edgeProb K u v₂) ^ S₂.card := by
  have hinter :
      ({ω : ι → Option (Fin K) | (∀ x ∈ S₁, ω x = v₁) ∧ (∀ x ∈ S₂, ω x = v₂)} :
          Set (ι → Option (Fin K))) =
        {ω | ∀ x ∈ S₁, ω x = v₁} ∩ {ω | ∀ x ∈ S₂, ω x = v₂} := rfl
  rw [hinter, AECC.ProbTools.prodDist_probOf_inter_eq_mul_of_disjoint
    (fun _ : ι => edgeDist K hK u hu0 hu1)
    (eventDependsOn_forall_const S₁ v₁) (eventDependsOn_forall_const S₂ v₂) hdisj,
    prodDist_probOf_forall_const, prodDist_probOf_forall_const]

end ProductDist

section CoreElimination

private lemma geom_sum_Ico_two_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ N : ℕ, ∑ h ∈ Finset.Ico 2 N, r ^ h ≤ r ^ 2 / (1 - r) := by
  intro N
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hmul : (1 - r) * (∑ h ∈ Finset.Ico 2 N, r ^ h) ≤ r ^ 2 := by
    induction N with
    | zero => simp [sq_nonneg r]
    | succ N _ =>
        by_cases h2N : 2 ≤ N
        · rw [Finset.sum_Ico_succ_top h2N]
          have hid :
              ∀ M : ℕ, 2 ≤ M → (1 - r) * (∑ h ∈ Finset.Ico 2 M, r ^ h) = r ^ 2 - r ^ M := by
            intro M hM
            induction M, hM using Nat.le_induction with
            | base => simp
            | succ M hM ihM =>
                rw [Finset.sum_Ico_succ_top hM, mul_add, ihM]
                ring
          have hstep := hid N h2N
          have hrN1 : 0 ≤ r ^ (N + 1) := pow_nonneg hr0 _
          have hexp :
              (1 - r) * ((∑ h ∈ Finset.Ico 2 N, r ^ h) + r ^ N) = r ^ 2 - r ^ (N + 1) := by
            calc
              (1 - r) * ((∑ h ∈ Finset.Ico 2 N, r ^ h) + r ^ N)
                = (1 - r) * (∑ h ∈ Finset.Ico 2 N, r ^ h) + (1 - r) * r ^ N := by ring
              _ = (r ^ 2 - r ^ N) + (1 - r) * r ^ N := by rw [hstep]
              _ = r ^ 2 - r ^ (N + 1) := by ring
          linarith
        · have hIco : Finset.Ico 2 (N + 1) = ∅ := Finset.Ico_eq_empty_of_le (by omega)
          rw [hIco]
          simp [sq_nonneg r]
  exact (le_div_iff₀ h1r_pos).mpr (by linarith)

private lemma local_cut_numeric_check {c : ℝ} (hc0 : 0 < c) (hc_le : c ≤ 1 / 32) :
    2 * c ^ 3 + c ^ 2 / 4 + c ^ 6 / (1 - c ^ 2) + c ^ 3 / (1 - c) + c ^ 3 / (1 - c) ≤
      c ^ 2 / 2 := by
  have hc2_lt1 : c ^ 2 < 1 := by nlinarith
  have h1mc2_pos : 0 < 1 - c ^ 2 := sub_pos.mpr hc2_lt1
  have h1mc_pos : 0 < 1 - c := sub_pos.mpr (by linarith)
  have ht1 : 2 * c ^ 3 ≤ c ^ 2 * (1 / 16) := by nlinarith
  have ht3 : c ^ 6 / (1 - c ^ 2) ≤ c ^ 2 * (1 / 1000) := by
    rw [div_le_iff₀ h1mc2_pos]
    have hsub1 : (1 - c ^ 2) ≥ 1 - (1 / 32 : ℝ) ^ 2 := by nlinarith
    have hpow4 : c ^ 4 ≤ (1 / 32 : ℝ) ^ 4 := by
      have h2 : c ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by nlinarith
      nlinarith
    nlinarith
  have ht4 : c ^ 3 / (1 - c) ≤ c ^ 2 * (1 / 31) := by
    rw [div_le_iff₀ h1mc_pos]
    nlinarith
  have hc2_nn : 0 ≤ c ^ 2 := sq_nonneg c
  linarith

private noncomputable def recolor {V : Type*} {G : SimpleGraph V} {Q₀ K : ℕ}
    (φ₀ : G.edgeSet → Fin Q₀) (ω : G.edgeSet → Option (Fin K)) :
    G.edgeSet → Fin (Q₀ + K) := fun e =>
  match ω e with
  | none => Fin.castAdd K (φ₀ e)
  | some k => Fin.natAdd Q₀ k

private lemma recolor_eq_castAdd_iff {V : Type*} {G : SimpleGraph V} {Q₀ K : ℕ}
    (φ₀ : G.edgeSet → Fin Q₀) (ω : G.edgeSet → Option (Fin K)) (e : G.edgeSet) (a : Fin Q₀) :
    recolor φ₀ ω e = Fin.castAdd K a ↔ ω e = none ∧ φ₀ e = a := by
  cases h : ω e with
  | none =>
      simp only [recolor, h, true_and]
      exact ⟨fun heq => Fin.castAdd_injective Q₀ K heq, fun heq => by rw [heq]⟩
  | some k =>
      simp only [recolor, h, reduceCtorEq, false_and, iff_false]
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
      omega

private lemma recolor_eq_natAdd_iff {V : Type*} {G : SimpleGraph V} {Q₀ K : ℕ}
    (φ₀ : G.edgeSet → Fin Q₀) (ω : G.edgeSet → Option (Fin K)) (e : G.edgeSet) (b : Fin K) :
    recolor φ₀ ω e = Fin.natAdd Q₀ b ↔ ω e = some b := by
  cases h : ω e with
  | none =>
      simp only [recolor, h, reduceCtorEq, iff_false]
      intro heq
      have hv := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
      omega
  | some k =>
      simp only [recolor, h, Option.some.injEq]
      exact ⟨fun heq => Fin.ext (by
        have := congrArg Fin.val heq
        simp only [Fin.val_natAdd] at this
        omega), fun heq => by rw [heq]⟩

private lemma recolor_trichotomy {Q₀ K : ℕ} (c : Fin (Q₀ + K)) :
    (∃ a : Fin Q₀, c = Fin.castAdd K a) ∨ (∃ b : Fin K, c = Fin.natAdd Q₀ b) := by
  by_cases hc : c.val < Q₀
  · left
    exact ⟨⟨c.val, hc⟩, Fin.ext rfl⟩
  · right
    refine ⟨⟨c.val - Q₀, by omega⟩, Fin.ext ?_⟩
    simp only [Fin.val_natAdd]
    omega

private lemma adj_recolor_eq_forces_some {V : Type*} {G : SimpleGraph V} {Q₀ K : ℕ}
    (φ₀ : G.edgeSet → Fin Q₀) (hprop : SpecGate.IsProperEdgeColoring G Q₀ φ₀)
    (ω : G.edgeSet → Option (Fin K)) {e₁ e₂ : G.edgeSet}
    (hne : e₁ ≠ e₂) (hshare : ∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V))
    (heq : recolor φ₀ ω e₁ = recolor φ₀ ω e₂) :
    ∃ k : Fin K, ω e₁ = some k ∧ ω e₂ = some k := by
  cases h1 : ω e₁ with
  | none =>
      cases h2 : ω e₂ with
      | none =>
          simp only [recolor, h1, h2] at heq
          exact absurd (Fin.castAdd_injective Q₀ K heq) (hprop e₁ e₂ hne hshare)
      | some k₂ =>
          simp only [recolor, h1, h2] at heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
          omega
  | some k₁ =>
      cases h2 : ω e₂ with
      | none =>
          simp only [recolor, h1, h2] at heq
          have hv := congrArg Fin.val heq
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
      | some k₂ =>
          simp only [recolor, h1, h2] at heq
          have hk : k₁ = k₂ := Fin.ext (by
            have := congrArg Fin.val heq
            simp only [Fin.val_natAdd] at this
            omega)
          exact ⟨k₁, rfl, hk ▸ rfl⟩

private def IsGoodAt {V : Type*} (G : SimpleGraph V) (Q₀ K : ℕ)
    (φ₀ : G.edgeSet → Fin Q₀) (ω : G.edgeSet → Option (Fin K)) (S : Finset G.edgeSet) : Prop :=
  (∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁ ≠ e₂ →
    (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) →
    recolor φ₀ ω e₁ ≠ recolor φ₀ ω e₂) ∧
  (∀ {w : V} (p : G.Walk w w), p.IsCycle →
    (∀ e' : G.edgeSet, (e' : Sym2 V) ∈ p.edges → e' ∈ S) →
    ∀ c₁ c₂ : Fin (Q₀ + K),
      ∃ e' : G.edgeSet, (e' : Sym2 V) ∈ p.edges ∧
        recolor φ₀ ω e' ≠ c₁ ∧ recolor φ₀ ω e' ≠ c₂)

private lemma isGoodAt_univ_iff_acyclic {V : Type*} (G : SimpleGraph V) [Fintype G.edgeSet]
    (Q₀ K : ℕ) (φ₀ : G.edgeSet → Fin Q₀) (ω : G.edgeSet → Option (Fin K)) :
    IsGoodAt G Q₀ K φ₀ ω Finset.univ →
      SpecGate.IsAcyclicEdgeColoring G (Q₀ + K) (recolor φ₀ ω) := by
  intro ⟨hproper, hacyc⟩
  refine ⟨?_, ?_⟩
  · intro e₁ e₂ hne hshare
    exact hproper e₁ (Finset.mem_univ _) e₂ (Finset.mem_univ _) hne hshare
  · intro w p hp c₁ c₂
    exact hacyc p hp (fun _ _ => Finset.mem_univ _) c₁ c₂

private lemma isGoodAt_empty {V : Type*} (G : SimpleGraph V) (Q₀ K : ℕ)
    (φ₀ : G.edgeSet → Fin Q₀) (ω : G.edgeSet → Option (Fin K)) :
    IsGoodAt G Q₀ K φ₀ ω ∅ := by
  refine ⟨?_, ?_⟩
  · intro e₁ he₁
    simp at he₁
  · intro w p hp hsub _ _
    exfalso
    have hne : p.edges ≠ [] := by
      intro hnil
      have hlen := p.length_edges
      rw [hnil, List.length_nil] at hlen
      have := hp.three_le_length
      omega
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil p.edges hne
    have hmem : (⟨s, p.edges_subset_edgeSet hs⟩ : G.edgeSet) ∈ (∅ : Finset G.edgeSet) :=
      hsub ⟨s, p.edges_subset_edgeSet hs⟩ hs
    simp at hmem

private lemma isGoodAt_down {V : Type*} (G : SimpleGraph V) (Q₀ K : ℕ)
    (φ₀ : G.edgeSet → Fin Q₀) (ω : G.edgeSet → Option (Fin K))
    {S T : Finset G.edgeSet} (hTS : T ⊆ S) (hS : IsGoodAt G Q₀ K φ₀ ω S) :
    IsGoodAt G Q₀ K φ₀ ω T :=
  ⟨fun e₁ he₁ e₂ he₂ => hS.1 e₁ (hTS he₁) e₂ (hTS he₂),
    fun p hp hsub => hS.2 p hp fun e' he' => hTS (hsub e' he')⟩

private lemma eventDependsOn_isGoodAt {V : Type*} (G : SimpleGraph V) (Q₀ K : ℕ)
    (φ₀ : G.edgeSet → Fin Q₀) (S : Finset G.edgeSet) :
    AECC.ProbTools.EventDependsOn {ω | IsGoodAt G Q₀ K φ₀ ω S} S := by
  intro ω₁ ω₂ hagree
  have hrec : ∀ e ∈ S, recolor φ₀ ω₁ e = recolor φ₀ ω₂ e := by
    intro e he
    simp [recolor, hagree e he]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro e₁ he₁ e₂ he₂ hne hsh
      rw [← hrec e₁ he₁, ← hrec e₂ he₂]
      exact h1 e₁ he₁ e₂ he₂ hne hsh
    · intro w p hp hsub c₁ c₂
      obtain ⟨e', he', hc1, hc2⟩ := h2 p hp hsub c₁ c₂
      have heS : e' ∈ S := hsub e' he'
      exact ⟨e', he', by rw [← hrec e' heS]; exact hc1, by rw [← hrec e' heS]; exact hc2⟩
  · intro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · intro e₁ he₁ e₂ he₂ hne hsh
      rw [hrec e₁ he₁, hrec e₂ he₂]
      exact h1 e₁ he₁ e₂ he₂ hne hsh
    · intro w p hp hsub c₁ c₂
      obtain ⟨e', he', hc1, hc2⟩ := h2 p hp hsub c₁ c₂
      have heS : e' ∈ S := hsub e' he'
      exact ⟨e', he', by rw [hrec e' heS]; exact hc1, by rw [hrec e' heS]; exact hc2⟩

/-- Tagged bad events (`inl e'` = adjacent collision, `inr ((fe, fo), l)` = cycle where `false`/`true`
denotes old/new colors on even/odd positions). -/
private abbrev BadEvent {V : Type*} (G : SimpleGraph V) :=
  G.edgeSet × (G.edgeSet ⊕ ((Bool × Bool) × { l : List V // l.Nodup }))

private noncomputable def badEventsAt {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q₀ : ℕ} (φ₀ : G.edgeSet → Fin Q₀) (L : ℕ) (e : G.edgeSet) : Finset (BadEvent G) :=
  ((incidentEdges G e).image fun e' => (e, Sum.inl e')) ∪
  ((oldBichromaticCycles G φ₀ e L).image fun l => (e, Sum.inr ((false, false), l))) ∪
  (((Finset.Ico 2 (Fintype.card V + 1)).biUnion fun h => canonCyclesOfLen G e (2 * h)).image
    fun l => (e, Sum.inr ((true, true), l))) ∪
  (((Finset.Ico 2 (Fintype.card V + 1)).biUnion fun h => mixedEvenCycles G φ₀ e h).image
    fun l => (e, Sum.inr ((false, true), l))) ∪
  (((Finset.Ico 2 (Fintype.card V + 1)).biUnion fun h => mixedOddCycles G φ₀ e h).image
    fun l => (e, Sum.inr ((true, false), l)))

private noncomputable def cycleSupp {V : Type*} (G : SimpleGraph V)
    (e : G.edgeSet) (l : { l : List V // l.Nodup }) : Finset G.edgeSet := by
  classical
  exact if hl : IsCanonCycle G e l.1 then canonCycleEdgeFinset G hl else {e}

private lemma mem_cycleSupp_self {V : Type*} (G : SimpleGraph V)
    (e : G.edgeSet) (l : { l : List V // l.Nodup }) : e ∈ cycleSupp G e l := by
  classical
  unfold cycleSupp
  split_ifs with hl
  · rw [mem_canonCycleEdgeFinset_edges_iff]
    exact mem_canonCycleEdges_head G hl
  · exact Finset.mem_singleton_self e

private lemma cycleSupp_eq_of_isCanon {V : Type*} (G : SimpleGraph V)
    {e : G.edgeSet} {l : { l : List V // l.Nodup }} (hl : IsCanonCycle G e l.1) :
    cycleSupp G e l = canonCycleEdgeFinset G hl := by
  classical
  unfold cycleSupp
  simp [hl]

private noncomputable def badSupp {V : Type*} (G : SimpleGraph V) [DecidableEq G.edgeSet]
    (e : G.edgeSet) (b : BadEvent G) : Finset G.edgeSet :=
  insert e <|
    match b.2 with
    | Sum.inl e' => {b.1, e'}
    | Sum.inr (_, l) => cycleSupp G b.1 l

private lemma badSupp_eq_of_root {V : Type*} (G : SimpleGraph V) [DecidableEq G.edgeSet]
    {e : G.edgeSet} {b : BadEvent G} (hroot : b.1 = e) :
    badSupp G e b =
      match b.2 with
      | Sum.inl e' => {e, e'}
      | Sum.inr (_, l) => cycleSupp G e l := by
  rcases b with ⟨r, body⟩
  dsimp only at hroot
  subst hroot
  cases body with
  | inl e' =>
      dsimp only [badSupp]
      exact Finset.insert_eq_of_mem (Finset.mem_insert_self r {e'})
  | inr p =>
      dsimp only [badSupp]
      exact Finset.insert_eq_of_mem (mem_cycleSupp_self G r p.2)

private def badHolds {V : Type*} (G : SimpleGraph V) (K : ℕ)
    (b : BadEvent G) (ω : G.edgeSet → Option (Fin K)) : Prop :=
  match b.2 with
  | Sum.inl e' => ∃ k : Fin K, ω b.1 = some k ∧ ω e' = some k
  | Sum.inr ((false, false), l) =>
      ∃ hl : IsCanonCycle G b.1 l.1,
        ∀ x ∈ canonCycleEdgeFinset G hl, ω x = none
  | Sum.inr ((true, true), l) =>
      ∃ hl : IsCanonCycle G b.1 l.1,
        ∃ b₁ b₂ : Fin K,
          (∀ x ∈ canonEvenFinset G hl, ω x = some b₁) ∧
          (∀ x ∈ canonOddFinset G hl, ω x = some b₂)
  | Sum.inr ((false, true), l) =>
      ∃ hl : IsCanonCycle G b.1 l.1,
        (∀ x ∈ canonEvenFinset G hl, ω x = none) ∧
        (∃ b₁ : Fin K, ∀ x ∈ canonOddFinset G hl, ω x = some b₁)
  | Sum.inr ((true, false), l) =>
      ∃ hl : IsCanonCycle G b.1 l.1,
        (∃ b₁ : Fin K, ∀ x ∈ canonEvenFinset G hl, ω x = some b₁) ∧
        (∀ x ∈ canonOddFinset G hl, ω x = none)

private lemma eventDependsOn_badHolds {V : Type*} (G : SimpleGraph V) [DecidableEq G.edgeSet]
    (K : ℕ) (e : G.edgeSet) (b : BadEvent G) (hroot : b.1 = e) :
    AECC.ProbTools.EventDependsOn {ω | badHolds G K b ω} (badSupp G e b) := by
  rw [badSupp_eq_of_root G hroot]
  rcases b with ⟨r, body⟩
  dsimp only at hroot
  subst hroot
  intro ω₁ ω₂ hagree
  simp only [Set.mem_ofPred_eq, badHolds]
  cases body with
  | inl e' =>
      have h1 := hagree r (Finset.mem_insert_self r _)
      have h2 := hagree e' (Finset.mem_insert_of_mem (Finset.mem_singleton_self e'))
      simp [h1, h2]
  | inr p =>
      rcases p with ⟨⟨fe, fo⟩, l⟩
      dsimp only at hagree
      by_cases hl : IsCanonCycle G r l.1
      · have hagree_c : ∀ x ∈ canonCycleEdgeFinset G hl, ω₁ x = ω₂ x := by
          intro x hx
          exact hagree x ((cycleSupp_eq_of_isCanon G hl).symm ▸ hx)
        cases fe <;> cases fo <;> dsimp only
        · constructor
          · rintro ⟨_, hx⟩
            exact ⟨hl, fun x hx' => (hagree_c x hx').symm.trans (hx x hx')⟩
          · rintro ⟨_, hx⟩
            exact ⟨hl, fun x hx' => (hagree_c x hx').trans (hx x hx')⟩
        · constructor
          · rintro ⟨_, hev, b₁, hod⟩
            exact ⟨hl,
              fun x hx => (hagree_c x (canonEvenFinset_subset_canon G hl hx)).symm.trans (hev x hx),
              b₁,
              fun x hx => (hagree_c x (canonOddFinset_subset_canon G hl hx)).symm.trans (hod x hx)⟩
          · rintro ⟨_, hev, b₁, hod⟩
            exact ⟨hl,
              fun x hx => (hagree_c x (canonEvenFinset_subset_canon G hl hx)).trans (hev x hx),
              b₁,
              fun x hx => (hagree_c x (canonOddFinset_subset_canon G hl hx)).trans (hod x hx)⟩
        · constructor
          · rintro ⟨_, ⟨b₁, hev⟩, hod⟩
            exact ⟨hl,
              ⟨b₁, fun x hx => (hagree_c x (canonEvenFinset_subset_canon G hl hx)).symm.trans (hev x hx)⟩,
              fun x hx => (hagree_c x (canonOddFinset_subset_canon G hl hx)).symm.trans (hod x hx)⟩
          · rintro ⟨_, ⟨b₁, hev⟩, hod⟩
            exact ⟨hl,
              ⟨b₁, fun x hx => (hagree_c x (canonEvenFinset_subset_canon G hl hx)).trans (hev x hx)⟩,
              fun x hx => (hagree_c x (canonOddFinset_subset_canon G hl hx)).trans (hod x hx)⟩
        · constructor
          · rintro ⟨_, b₁, b₂, hev, hod⟩
            exact ⟨hl, b₁, b₂,
              fun x hx => (hagree_c x (canonEvenFinset_subset_canon G hl hx)).symm.trans (hev x hx),
              fun x hx => (hagree_c x (canonOddFinset_subset_canon G hl hx)).symm.trans (hod x hx)⟩
          · rintro ⟨_, b₁, b₂, hev, hod⟩
            exact ⟨hl, b₁, b₂,
              fun x hx => (hagree_c x (canonEvenFinset_subset_canon G hl hx)).trans (hev x hx),
              fun x hx => (hagree_c x (canonOddFinset_subset_canon G hl hx)).trans (hod x hx)⟩
      · cases fe <;> cases fo <;> simp [hl]

private lemma cover_badEventsAt {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {Q₀ K : ℕ} (φ₀ : G.edgeSet → Fin Q₀) (hprop : SpecGate.IsProperEdgeColoring G Q₀ φ₀)
    (L : ℕ)
    (hno_short : ∀ {w : V} (p : G.Walk w w), p.IsCycle →
      ∀ a₁ a₂ : Fin Q₀,
        (∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧ φ₀ e ≠ a₁ ∧ φ₀ e ≠ a₂) ∨ L ≤ p.length)
    (ω : G.edgeSet → Option (Fin K))
    (e : G.edgeSet) (S : Finset G.edgeSet) (_heS : e ∉ S)
    (hAS : IsGoodAt G Q₀ K φ₀ ω S) (hnA : ¬ IsGoodAt G Q₀ K φ₀ ω (insert e S)) :
    ∃ b ∈ badEventsAt G φ₀ L e, badHolds G K b ω := by
  by_cases hprop_ins : ∀ e₁ ∈ insert e S, ∀ e₂ ∈ insert e S, e₁ ≠ e₂ →
      (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) →
      recolor φ₀ ω e₁ ≠ recolor φ₀ ω e₂
  · have hcyc_ex : ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧
        (∀ e' : G.edgeSet, (e' : Sym2 V) ∈ p.edges → e' ∈ insert e S) ∧
        ∃ c₁ c₂ : Fin (Q₀ + K),
          ∀ e' : G.edgeSet, (e' : Sym2 V) ∈ p.edges →
            recolor φ₀ ω e' = c₁ ∨ recolor φ₀ ω e' = c₂ := by
      by_contra hno
      push Not at hno
      apply hnA
      refine ⟨hprop_ins, fun {w} p hp hsub c₁ c₂ => ?_⟩
      obtain ⟨e', he', hc_ne⟩ := hno w p hp hsub c₁ c₂
      exact ⟨e', he', hc_ne.1, hc_ne.2⟩
    rcases hcyc_ex with ⟨w, p, hp, hsub_ins, c₁, c₂, hbich⟩
    have he_p : (e : Sym2 V) ∈ p.edges := by
      by_contra hnot
      have hsub_S : ∀ e' : G.edgeSet, (e' : Sym2 V) ∈ p.edges → e' ∈ S := by
        intro e' he'
        have hins := hsub_ins e' he'
        rw [Finset.mem_insert] at hins
        rcases hins with rfl | he'S
        · exact absurd he' hnot
        · exact he'S
      obtain ⟨e', he', hc1, hc2⟩ := hAS.2 p hp hsub_S c₁ c₂
      exact (hbich e' he').elim hc1 hc2
    obtain ⟨l, hc, hlen_p, hmem_iff⟩ := exists_canonCycle_of_isCycle G p hp e he_p
    have hl_nd : l.Nodup := hc.1
    have hc_prop : ∀ e₁ ∈ canonCycleEdgeFinset G hc, ∀ e₂ ∈ canonCycleEdgeFinset G hc,
        e₁ ≠ e₂ → (∃ v : V, v ∈ (e₁ : Sym2 V) ∧ v ∈ (e₂ : Sym2 V)) →
        recolor φ₀ ω e₁ ≠ recolor φ₀ ω e₂ := by
      intro e₁ he₁ e₂ he₂ hne hsh
      have h1 := hsub_ins e₁ ((hmem_iff e₁).1 he₁)
      have h2 := hsub_ins e₂ ((hmem_iff e₂).1 he₂)
      exact hprop_ins e₁ h1 e₂ h2 hne hsh
    have hc_bich : ∀ e' ∈ canonCycleEdgeFinset G hc,
        recolor φ₀ ω e' = c₁ ∨ recolor φ₀ ω e' = c₂ :=
      fun e' he' => hbich e' ((hmem_iff e').1 he')
    obtain ⟨h, hh2, hlen_2h, halt⟩ :=
      canonCycle_bichromatic_even_alternating G hc (recolor φ₀ ω) hc_prop c₁ c₂ hc_bich
    have hh_mem_Ico : h ∈ Finset.Ico 2 (Fintype.card V + 1) := by
      have hnd_len : l.length ≤ Fintype.card V := hl_nd.length_le_card
      rw [Finset.mem_Ico]
      omega
    have halt' : ∃ col_even col_odd : Fin (Q₀ + K),
        (∀ x ∈ evenSublist (canonCycleEdges G hc), recolor φ₀ ω x = col_even) ∧
        (∀ x ∈ oddSublist (canonCycleEdges G hc), recolor φ₀ ω x = col_odd) := by
      rcases halt with ⟨he, ho⟩ | ⟨he, ho⟩
      · exact ⟨c₁, c₂, he, ho⟩
      · exact ⟨c₂, c₁, he, ho⟩
    rcases halt' with ⟨ce, co, hce_fn, hco_fn⟩
    let lsub : { l : List V // l.Nodup } := ⟨l, hl_nd⟩
    rcases recolor_trichotomy ce with ⟨ae, rfl⟩ | ⟨be, rfl⟩ <;>
    rcases recolor_trichotomy co with ⟨ao, rfl⟩ | ⟨bo, rfl⟩
    · -- Case 2a: both old colors
      have hall_none : ∀ x ∈ canonCycleEdgeFinset G hc, ω x = none := by
        intro x hx
        rw [mem_canonCycleEdgeFinset_edges_iff] at hx
        rcases mem_evenSublist_or_oddSublist hx with hxe | hxo
        · exact ((recolor_eq_castAdd_iff φ₀ ω x ae).1 (hce_fn x hxe)).1
        · exact ((recolor_eq_castAdd_iff φ₀ ω x ao).1 (hco_fn x hxo)).1
      have hphi_bich : ∀ x ∈ canonCycleEdgeFinset G hc, φ₀ x = ae ∨ φ₀ x = ao := by
        intro x hx
        rw [mem_canonCycleEdgeFinset_edges_iff] at hx
        rcases mem_evenSublist_or_oddSublist hx with hxe | hxo
        · exact Or.inl ((recolor_eq_castAdd_iff φ₀ ω x ae).1 (hce_fn x hxe)).2
        · exact Or.inr ((recolor_eq_castAdd_iff φ₀ ω x ao).1 (hco_fn x hxo)).2
      have hL_le : L ≤ l.length := by
        rw [hlen_p]
        rcases hno_short p hp ae ao with ⟨x, hx_p, hne1, hne2⟩ | hLp
        · exfalso
          have hx_c : x ∈ canonCycleEdgeFinset G hc := (hmem_iff x).2 hx_p
          exact (hphi_bich x hx_c).elim hne1 hne2
        · exact hLp
      have hl_mem : lsub ∈ oldBichromaticCycles G φ₀ e L :=
        (mem_oldBichromaticCycles_iff G φ₀ e L lsub).mpr ⟨hc, hL_le, ae, ao, hphi_bich⟩
      refine ⟨(e, Sum.inr ((false, false), lsub)), ?_, hc, hall_none⟩
      simp only [badEventsAt, Finset.mem_union]
      left; left; left; right
      exact Finset.mem_image.2 ⟨lsub, hl_mem, rfl⟩
    · -- Case 2c (even old, odd new): mixedEvenCycles
      have hev_none : ∀ x ∈ canonEvenFinset G hc, ω x = none := by
        intro x hx
        rw [mem_canonEvenFinset_iff] at hx
        exact ((recolor_eq_castAdd_iff φ₀ ω x ae).1 (hce_fn x hx)).1
      have hev_phi : ∀ x ∈ evenSublist (canonCycleEdges G hc), φ₀ x = ae :=
        fun x hx => ((recolor_eq_castAdd_iff φ₀ ω x ae).1 (hce_fn x hx)).2
      have h0_lt : 0 < (canonCycleEdges G hc).length := by
        rw [length_canonCycleEdges]; omega
      have he_ev : e ∈ evenSublist (canonCycleEdges G hc) := by
        have h0eq := getElem_zero_canonCycleEdges G hc h0_lt
        have hm := (getElem_mem_even_or_odd h0_lt).1 rfl
        rwa [h0eq] at hm
      have hae_eq : ae = φ₀ e := (hev_phi e he_ev).symm
      have hod_some : ∀ x ∈ canonOddFinset G hc, ω x = some bo := by
        intro x hx
        rw [mem_canonOddFinset_iff] at hx
        exact (recolor_eq_natAdd_iff φ₀ ω x bo).1 (hco_fn x hx)
      have hl_mem : lsub ∈ mixedEvenCycles G φ₀ e h :=
        (mem_mixedEvenCycles_iff G φ₀ e h lsub).mpr
          ⟨hc, hlen_2h, fun x hx => (hev_phi x hx).trans hae_eq⟩
      refine ⟨(e, Sum.inr ((false, true), lsub)), ?_, hc, hev_none, bo, hod_some⟩
      simp only [badEventsAt, Finset.mem_union]
      left; right
      exact Finset.mem_image.2 ⟨lsub, Finset.mem_biUnion.2 ⟨h, hh_mem_Ico, hl_mem⟩, rfl⟩
    · -- Case 2c (even new, odd old): mixedOddCycles
      have hev_some : ∀ x ∈ canonEvenFinset G hc, ω x = some be := by
        intro x hx
        rw [mem_canonEvenFinset_iff] at hx
        exact (recolor_eq_natAdd_iff φ₀ ω x be).1 (hce_fn x hx)
      have hod_none : ∀ x ∈ canonOddFinset G hc, ω x = none := by
        intro x hx
        rw [mem_canonOddFinset_iff] at hx
        exact ((recolor_eq_castAdd_iff φ₀ ω x ao).1 (hco_fn x hx)).1
      have hod_phi : ∀ x ∈ oddSublist (canonCycleEdges G hc), φ₀ x = ao :=
        fun x hx => ((recolor_eq_castAdd_iff φ₀ ω x ao).1 (hco_fn x hx)).2
      have hl_mem : lsub ∈ mixedOddCycles G φ₀ e h :=
        (mem_mixedOddCycles_iff G φ₀ e h lsub).mpr ⟨hc, hlen_2h, ao, hod_phi⟩
      refine ⟨(e, Sum.inr ((true, false), lsub)), ?_, hc, ⟨be, hev_some⟩, hod_none⟩
      simp only [badEventsAt, Finset.mem_union]
      right
      exact Finset.mem_image.2 ⟨lsub, Finset.mem_biUnion.2 ⟨h, hh_mem_Ico, hl_mem⟩, rfl⟩
    · -- Case 2b: both new colors
      have hev_some : ∀ x ∈ canonEvenFinset G hc, ω x = some be := by
        intro x hx
        rw [mem_canonEvenFinset_iff] at hx
        exact (recolor_eq_natAdd_iff φ₀ ω x be).1 (hce_fn x hx)
      have hod_some : ∀ x ∈ canonOddFinset G hc, ω x = some bo := by
        intro x hx
        rw [mem_canonOddFinset_iff] at hx
        exact (recolor_eq_natAdd_iff φ₀ ω x bo).1 (hco_fn x hx)
      have hl_mem : lsub ∈ canonCyclesOfLen G e (2 * h) :=
        (mem_canonCyclesOfLen_iff G e (2 * h) lsub).mpr ⟨hc, hlen_2h⟩
      refine ⟨(e, Sum.inr ((true, true), lsub)), ?_, hc, be, bo, hev_some, hod_some⟩
      simp only [badEventsAt, Finset.mem_union]
      left; left; right
      exact Finset.mem_image.2 ⟨lsub, Finset.mem_biUnion.2 ⟨h, hh_mem_Ico, hl_mem⟩, rfl⟩
  · -- Case 1: Properness fails on `insert e S`
    push Not at hprop_ins
    rcases hprop_ins with ⟨e₁, he₁, e₂, he₂, hne, hshare, heq⟩
    rw [Finset.mem_insert] at he₁ he₂
    have hex_inc : ∃ e' ∈ incidentEdges G e, ∃ k : Fin K, ω e = some k ∧ ω e' = some k := by
      rcases he₁ with rfl | he₁S
      · rcases he₂ with rfl | _
        · exact absurd rfl hne
        · obtain ⟨k, hk1, hk2⟩ := adj_recolor_eq_forces_some φ₀ hprop ω hne hshare heq
          exact ⟨e₂, (by rw [incidentEdges, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hne.symm, hshare⟩),
            k, hk1, hk2⟩
      · rcases he₂ with rfl | he₂S
        · obtain ⟨k, hk1, hk2⟩ := adj_recolor_eq_forces_some φ₀ hprop ω hne hshare heq
          rcases hshare with ⟨v, hv1, hv2⟩
          exact ⟨e₁, (by rw [incidentEdges, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hne, ⟨v, hv2, hv1⟩⟩),
            k, hk2, hk1⟩
        · exact absurd heq (hAS.1 e₁ he₁S e₂ he₂S hne hshare)
    rcases hex_inc with ⟨e', he'_inc, k, hk1, hk2⟩
    refine ⟨(e, Sum.inl e'), ?_, k, hk1, hk2⟩
    simp only [badEventsAt, Finset.mem_union]
    left; left; left; left
    exact Finset.mem_image.2 ⟨e', he'_inc, rfl⟩

/-- Exact quantitative Section 7.2 long-cycle elimination theorem via `hypercube_local_cut`. -/
theorem eliminate_long_bichromatic_cycles_core {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {D Q₀ K L : ℕ} (hD : 1 ≤ D) (hK : 1 ≤ K) (hdeg : G.maxDegree ≤ D)
    (φ₀ : G.edgeSet → Fin Q₀) (hprop : SpecGate.IsProperEdgeColoring G Q₀ φ₀)
    (hno_short : ∀ {w : V} (p : G.Walk w w), p.IsCycle →
      ∀ a₁ a₂ : Fin Q₀,
        (∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧ φ₀ e ≠ a₁ ∧ φ₀ e ≠ a₂) ∨ L ≤ p.length)
    (hsmall : (K : ℝ) / (D : ℝ) ≤ 1 / 32)
    (hcut : (D : ℝ) * (1 - ((K : ℝ) / (D : ℝ)) ^ 2 / 2) ^ L ≤ ((K : ℝ) / (D : ℝ)) ^ 2 / 4) :
    ∃ ψ : G.edgeSet → Fin (Q₀ + K), SpecGate.IsAcyclicEdgeColoring G (Q₀ + K) ψ := by
  let c : ℝ := (K : ℝ) / (D : ℝ)
  let ω_wt : ℝ := 1 + c ^ 2 / 2
  let u : ℝ := c ^ 2 / ω_wt
  let z : ℝ := (1 - u) * ω_wt
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hc_pos : 0 < c := div_pos hK_pos hD_pos
  have hc_le : c ≤ 1 / 32 := hsmall
  have hω_ge1 : 1 ≤ ω_wt := by
    dsimp only [ω_wt]
    have : 0 ≤ c ^ 2 / 2 := by positivity
    linarith
  have hω_pos : 0 < ω_wt := by linarith
  have hu0 : 0 ≤ u := by positivity
  have hu_lt_c2 : u ≤ c ^ 2 := div_le_self (sq_nonneg c) hω_ge1
  have hu1 : u ≤ 1 := by
    have : c ^ 2 ≤ (1 / 32 : ℝ) ^ 2 := by nlinarith
    linarith
  have hz_eq : z = 1 - c ^ 2 / 2 := by
    dsimp only [z, u, ω_wt]
    have hω_ne : 1 + c ^ 2 / 2 ≠ 0 := ne_of_gt hω_pos
    field_simp [hω_ne]
    ring
  have hz0 : 0 ≤ z := by
    rw [hz_eq]
    have : c ^ 2 / 2 ≤ (1 / 32 : ℝ) ^ 2 / 2 := by nlinarith
    linarith
  have hz1 : z ≤ 1 := by
    rw [hz_eq]
    have : 0 ≤ c ^ 2 / 2 := by positivity
    linarith
  have huω_eq : u * ω_wt = c ^ 2 := by
    dsimp only [u]
    exact div_mul_cancel₀ _ (ne_of_gt hω_pos)
  have huωK_eq : (u / (K : ℝ)) * ω_wt = c / (D : ℝ) := by
    have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
    have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
    calc
      (u / (K : ℝ)) * ω_wt = (u * ω_wt) / (K : ℝ) := by ring
      _ = c ^ 2 / (K : ℝ) := by rw [huω_eq]
      _ = c / (D : ℝ) := by dsimp only [c]; field_simp [hK_ne, hD_ne]
  let d : AECC.ProbTools.FinDist (G.edgeSet → Option (Fin K)) :=
    AECC.ProbTools.prodDist (fun _ : G.edgeSet => edgeDist K hK u hu0 hu1)
  let μ : FinProbSpace (G.edgeSet → Option (Fin K)) := toFinProbSpace d
  let bound : G.edgeSet → BadEvent G → ℝ := fun _ b =>
    match b.2 with
    | Sum.inl _ => (u ^ 2 / (K : ℝ)) * ω_wt ^ 2
    | Sum.inr ((false, false), _) => z ^ L
    | Sum.inr ((true, true), l) => (K : ℝ) ^ 2 * ((u / (K : ℝ)) * ω_wt) ^ l.1.length
    | Sum.inr ((false, true), l) => (K : ℝ) * ((u / (K : ℝ)) * ω_wt) ^ (l.1.length / 2)
    | Sum.inr ((true, false), l) => (K : ℝ) * ((u / (K : ℝ)) * ω_wt) ^ (l.1.length / 2)
  have hbound_nonneg : ∀ e b, 0 ≤ bound e b := by
    intro e b
    dsimp only [bound]
    rcases b.2 with _ | ⟨⟨fe, fo⟩, l⟩
    · positivity
    · cases fe <;> cases fo <;> positivity
  have hEmpty : probEvent μ (fun ω => IsGoodAt G Q₀ K φ₀ ω ∅) = 1 :=
    probEvent_eq_one_of_forall μ (isGoodAt_empty G Q₀ K φ₀)
  have hDown :
      probEvent μ (fun ω => ∀ S T : Finset G.edgeSet, T ⊆ S →
        IsGoodAt G Q₀ K φ₀ ω S → IsGoodAt G Q₀ K φ₀ ω T) = 1 :=
    probEvent_eq_one_of_forall μ fun ω _ _ hTS hS => isGoodAt_down G Q₀ K φ₀ ω hTS hS
  have hCover :
      probEvent μ (fun ω =>
        ∀ (i : G.edgeSet) (S : Finset G.edgeSet), i ∉ S →
          IsGoodAt G Q₀ K φ₀ ω S → ¬ IsGoodAt G Q₀ K φ₀ ω (insert i S) →
          ∃ b ∈ badEventsAt G φ₀ L i, badHolds G K b ω) = 1 :=
    probEvent_eq_one_of_forall μ fun ω i S hiS hS hnS =>
      cover_badEventsAt G φ₀ hprop L hno_short ω i S hiS hS hnS
  have hsupp_mem : ∀ i b, b ∈ badEventsAt G φ₀ L i → i ∈ badSupp G i b := by
    intro i b _
    exact Finset.mem_insert_self i _
  have hbound_risk : ∀ i b, b ∈ badEventsAt G φ₀ L i →
      ∀ Z : Finset G.edgeSet, Disjoint Z (badSupp G i b) →
      condProb μ (fun ω => badHolds G K b ω ∧ ¬ IsGoodAt G Q₀ K φ₀ ω (Z ∪ badSupp G i b))
          (fun ω => IsGoodAt G Q₀ K φ₀ ω Z) *
        (∏ _j ∈ badSupp G i b, ω_wt) ≤ bound i b := by
    intro i b hb Z hdisj
    have hmem_parts :
        (∃ e' ∈ incidentEdges G i, b = (i, Sum.inl e')) ∨
        (∃ l ∈ oldBichromaticCycles G φ₀ i L, b = (i, Sum.inr ((false, false), l))) ∨
        (∃ h ∈ Finset.Ico 2 (Fintype.card V + 1),
          ∃ l ∈ canonCyclesOfLen G i (2 * h), b = (i, Sum.inr ((true, true), l))) ∨
        (∃ h ∈ Finset.Ico 2 (Fintype.card V + 1),
          ∃ l ∈ mixedEvenCycles G φ₀ i h, b = (i, Sum.inr ((false, true), l))) ∨
        (∃ h ∈ Finset.Ico 2 (Fintype.card V + 1),
          ∃ l ∈ mixedOddCycles G φ₀ i h, b = (i, Sum.inr ((true, false), l))) := by
      simp only [badEventsAt, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion] at hb
      rcases hb with (((⟨e', he', rfl⟩ | ⟨l, hl, rfl⟩) | ⟨l, ⟨h, hh, hl⟩, rfl⟩) |
          ⟨l, ⟨h, hh, hl⟩, rfl⟩) | ⟨l, ⟨h, hh, hl⟩, rfl⟩
      · exact Or.inl ⟨e', he', rfl⟩
      · exact Or.inr (Or.inl ⟨l, hl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h, hh, l, hl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, hh, l, hl, rfl⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h, hh, l, hl, rfl⟩)))
    have hroot : b.1 = i := by
      rcases hmem_parts with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
    have hcond_le :
        condProb μ (fun ω => badHolds G K b ω ∧ ¬ IsGoodAt G Q₀ K φ₀ ω (Z ∪ badSupp G i b))
          (fun ω => IsGoodAt G Q₀ K φ₀ ω Z) ≤ probEvent μ (badHolds G K b) := by
      have hprob_b0 : 0 ≤ probEvent μ (badHolds G K b) :=
        Finset.sum_nonneg fun ω _ => by split_ifs <;> [exact μ.nonneg ω; exact le_rfl]
      apply condProb_le_of_mul μ hprob_b0
      calc
        probEvent μ (fun ω =>
            (badHolds G K b ω ∧ ¬ IsGoodAt G Q₀ K φ₀ ω (Z ∪ badSupp G i b)) ∧
            IsGoodAt G Q₀ K φ₀ ω Z)
          ≤ probEvent μ (fun ω => badHolds G K b ω ∧ IsGoodAt G Q₀ K φ₀ ω Z) :=
            probEvent_mono μ fun _ ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩
        _ = d.probOf ({ω | badHolds G K b ω} ∩ {ω | IsGoodAt G Q₀ K φ₀ ω Z}) := by
            rw [probEvent_toFinProbSpace_eq_probOf]
            rfl
        _ = d.probOf {ω | badHolds G K b ω} * d.probOf {ω | IsGoodAt G Q₀ K φ₀ ω Z} :=
            AECC.ProbTools.prodDist_probOf_inter_eq_mul_of_disjoint _
              (eventDependsOn_badHolds G K i b hroot)
              (eventDependsOn_isGoodAt G Q₀ K φ₀ Z)
              hdisj.symm
        _ = probEvent μ (badHolds G K b) * probEvent μ (fun ω => IsGoodAt G Q₀ K φ₀ ω Z) := by
            rw [probEvent_toFinProbSpace_eq_probOf, probEvent_toFinProbSpace_eq_probOf]
    have hsupp_eq := badSupp_eq_of_root G hroot
    have hprod_nonneg : 0 ≤ ∏ _j ∈ badSupp G i b, ω_wt :=
      Finset.prod_nonneg fun _ _ => by linarith
    have hstep_mul := mul_le_mul_of_nonneg_right hcond_le hprod_nonneg
    refine hstep_mul.trans ?_
    rw [Finset.prod_const]
    rcases hmem_parts with ⟨e', he', rfl⟩ | ⟨l, hl, rfl⟩ | ⟨h, hh, l, hl, rfl⟩ |
        ⟨h, hh, l, hl, rfl⟩ | ⟨h, hh, l, hl, rfl⟩
    · -- Type I: adj e'
      rw [incidentEdges, Finset.mem_filter] at he'
      have hne_ei : i ≠ e' := he'.2.1.symm
      have hcard2 : (badSupp G i (i, Sum.inl e')).card = 2 := by
        dsimp only at hsupp_eq
        rw [hsupp_eq, Finset.card_pair hne_ei]
      have hprob_adj : probEvent μ (badHolds G K (i, Sum.inl e')) ≤ u ^ 2 / (K : ℝ) := by
        have heq_u :
            badHolds G K (i, Sum.inl e') =
              (fun ω => ∃ k ∈ (Finset.univ : Finset (Fin K)),
                ω i = some k ∧ ω e' = some k) := by
          funext ω; simp [badHolds]
        calc
          probEvent μ (badHolds G K (i, Sum.inl e'))
            = probEvent μ (fun ω => ∃ k ∈ (Finset.univ : Finset (Fin K)),
                ω i = some k ∧ ω e' = some k) := by rw [heq_u]
          _ ≤ ∑ k ∈ (Finset.univ : Finset (Fin K)),
                probEvent μ (fun ω => ω i = some k ∧ ω e' = some k) :=
              probEvent_exists_finset_le μ Finset.univ _
          _ = ∑ _k ∈ (Finset.univ : Finset (Fin K)), (u / (K : ℝ)) * (u / (K : ℝ)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [probEvent_toFinProbSpace_eq_probOf]
              have hdisj_ie : Disjoint ({i} : Finset G.edgeSet) ({e'} : Finset G.edgeSet) :=
                Finset.disjoint_singleton.mpr hne_ei
              have hev :
                  ({ω : G.edgeSet → Option (Fin K) | ω i = some k ∧ ω e' = some k} :
                      Set (G.edgeSet → Option (Fin K))) =
                    {ω | (∀ x ∈ ({i} : Finset G.edgeSet), ω x = some k) ∧
                      (∀ x ∈ ({e'} : Finset G.edgeSet), ω x = some k)} := by
                ext ω; simp
              rw [hev, prodDist_probOf_disjoint_const K hK u hu0 hu1 {i} {e'} hdisj_ie
                (some k) (some k)]
              simp [edgeProb]
          _ = u ^ 2 / (K : ℝ) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
              field_simp [hK_ne]
      rw [hcard2]
      calc
        probEvent μ (badHolds G K (i, Sum.inl e')) * ω_wt ^ 2
          ≤ (u ^ 2 / (K : ℝ)) * ω_wt ^ 2 :=
            mul_le_mul_of_nonneg_right hprob_adj (by positivity)
        _ = bound i (i, Sum.inl e') := rfl
    · -- Type II: oldLong l
      rcases (mem_oldBichromaticCycles_iff G φ₀ i L l).mp hl with ⟨hc, hL_le, _⟩
      have hcard_old : (badSupp G i (i, Sum.inr ((false, false), l))).card = l.1.length := by
        dsimp only at hsupp_eq
        rw [hsupp_eq, cycleSupp_eq_of_isCanon G hc, card_canonCycleEdgeFinset]
      have hprob_old :
          probEvent μ (badHolds G K (i, Sum.inr ((false, false), l))) ≤ (1 - u) ^ l.1.length := by
        have heq_set :
            {ω : G.edgeSet → Option (Fin K) | badHolds G K (i, Sum.inr ((false, false), l)) ω} =
              {ω | ∀ x ∈ canonCycleEdgeFinset G hc, ω x = none} := by
          ext ω
          simp only [Set.mem_ofPred_eq, badHolds]
          exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hc, h⟩⟩
        rw [probEvent_toFinProbSpace_eq_probOf, heq_set,
          prodDist_probOf_forall_const K hK u hu0 hu1 (canonCycleEdgeFinset G hc) none,
          card_canonCycleEdgeFinset]
        rfl
      rw [hcard_old]
      calc
        probEvent μ (badHolds G K (i, Sum.inr ((false, false), l))) * ω_wt ^ l.1.length
          ≤ (1 - u) ^ l.1.length * ω_wt ^ l.1.length :=
            mul_le_mul_of_nonneg_right hprob_old (by positivity)
        _ = ((1 - u) * ω_wt) ^ l.1.length := (mul_pow _ _ _).symm
        _ = z ^ l.1.length := rfl
        _ ≤ z ^ L := pow_le_pow_of_le_one hz0 hz1 hL_le
        _ = bound i (i, Sum.inr ((false, false), l)) := rfl
    · -- Type III: allNew l
      rw [Finset.mem_Ico] at hh
      rcases (mem_canonCyclesOfLen_iff G i (2 * h) l).mp hl with ⟨hc, hlen_l⟩
      have hcard_new : (badSupp G i (i, Sum.inr ((true, true), l))).card = l.1.length := by
        dsimp only at hsupp_eq
        rw [hsupp_eq, cycleSupp_eq_of_isCanon G hc, card_canonCycleEdgeFinset]
      have hdisj_eo := disjoint_canonEvenFinset_canonOddFinset G hc
      have hcard_ev := card_canonEvenFinset_of_len G hc hlen_l
      have hcard_od := card_canonOddFinset_of_len G hc hlen_l
      have hprob_new :
          probEvent μ (badHolds G K (i, Sum.inr ((true, true), l))) ≤
            (K : ℝ) ^ 2 * (u / (K : ℝ)) ^ l.1.length := by
        let S_e := canonEvenFinset G hc
        let S_o := canonOddFinset G hc
        have heq_p :
            badHolds G K (i, Sum.inr ((true, true), l)) =
              (fun ω => ∃ p ∈ (Finset.univ : Finset (Fin K × Fin K)),
                (∀ x ∈ S_e, ω x = some p.1) ∧ (∀ x ∈ S_o, ω x = some p.2)) := by
          funext ω
          simp only [badHolds, Finset.mem_univ, true_and, S_e, S_o, Prod.exists]
          exact propext ⟨fun ⟨_, b₁, b₂, h1, h2⟩ => ⟨b₁, b₂, h1, h2⟩,
            fun ⟨b₁, b₂, h1, h2⟩ => ⟨hc, b₁, b₂, h1, h2⟩⟩
        rw [heq_p]
        calc
          probEvent μ (fun ω => ∃ p ∈ (Finset.univ : Finset (Fin K × Fin K)),
              (∀ x ∈ S_e, ω x = some p.1) ∧ (∀ x ∈ S_o, ω x = some p.2))
            ≤ ∑ p ∈ (Finset.univ : Finset (Fin K × Fin K)),
                probEvent μ (fun ω => (∀ x ∈ S_e, ω x = some p.1) ∧ (∀ x ∈ S_o, ω x = some p.2)) :=
              probEvent_exists_finset_le μ Finset.univ _
          _ = ∑ _p ∈ (Finset.univ : Finset (Fin K × Fin K)), (u / (K : ℝ)) ^ l.1.length := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [probEvent_toFinProbSpace_eq_probOf,
                prodDist_probOf_disjoint_const K hK u hu0 hu1 S_e S_o hdisj_eo
                  (some p.1) (some p.2)]
              simp only [edgeProb, S_e, S_o, hcard_ev, hcard_od, ← pow_add]
              rw [show h + h = l.1.length by omega]
          _ = (K : ℝ) ^ 2 * (u / (K : ℝ)) ^ l.1.length := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
              ring
      rw [hcard_new]
      calc
        probEvent μ (badHolds G K (i, Sum.inr ((true, true), l))) * ω_wt ^ l.1.length
          ≤ ((K : ℝ) ^ 2 * (u / (K : ℝ)) ^ l.1.length) * ω_wt ^ l.1.length :=
            mul_le_mul_of_nonneg_right hprob_new (by positivity)
        _ = (K : ℝ) ^ 2 * ((u / (K : ℝ)) * ω_wt) ^ l.1.length := by rw [mul_assoc, ← mul_pow]
        _ = bound i (i, Sum.inr ((true, true), l)) := rfl
    · -- Type IVa: mixedEven l
      rw [Finset.mem_Ico] at hh
      rcases (mem_mixedEvenCycles_iff G φ₀ i h l).mp hl with ⟨hc, hlen_l, _⟩
      have hcard_me : (badSupp G i (i, Sum.inr ((false, true), l))).card = l.1.length := by
        dsimp only at hsupp_eq
        rw [hsupp_eq, cycleSupp_eq_of_isCanon G hc, card_canonCycleEdgeFinset]
      have hdisj_eo := disjoint_canonEvenFinset_canonOddFinset G hc
      have hcard_ev := card_canonEvenFinset_of_len G hc hlen_l
      have hcard_od := card_canonOddFinset_of_len G hc hlen_l
      have hprob_me :
          probEvent μ (badHolds G K (i, Sum.inr ((false, true), l))) ≤
            (K : ℝ) * ((1 - u) ^ h * (u / (K : ℝ)) ^ h) := by
        let S_e := canonEvenFinset G hc
        let S_o := canonOddFinset G hc
        have heq_p :
            badHolds G K (i, Sum.inr ((false, true), l)) =
              (fun ω => ∃ b₁ ∈ (Finset.univ : Finset (Fin K)),
                (∀ x ∈ S_e, ω x = none) ∧ (∀ x ∈ S_o, ω x = some b₁)) := by
          funext ω
          simp only [badHolds, Finset.mem_univ, true_and, S_e, S_o]
          exact propext ⟨fun ⟨_, h1, b₁, h2⟩ => ⟨b₁, h1, h2⟩, fun ⟨b₁, h1, h2⟩ => ⟨hc, h1, b₁, h2⟩⟩
        rw [heq_p]
        calc
          probEvent μ (fun ω => ∃ b₁ ∈ (Finset.univ : Finset (Fin K)),
              (∀ x ∈ S_e, ω x = none) ∧ (∀ x ∈ S_o, ω x = some b₁))
            ≤ ∑ b₁ ∈ (Finset.univ : Finset (Fin K)),
                probEvent μ (fun ω => (∀ x ∈ S_e, ω x = none) ∧ (∀ x ∈ S_o, ω x = some b₁)) :=
              probEvent_exists_finset_le μ Finset.univ _
          _ = ∑ _b₁ ∈ (Finset.univ : Finset (Fin K)), (1 - u) ^ h * (u / (K : ℝ)) ^ h := by
              refine Finset.sum_congr rfl fun b₁ _ => ?_
              rw [probEvent_toFinProbSpace_eq_probOf,
                prodDist_probOf_disjoint_const K hK u hu0 hu1 S_e S_o hdisj_eo
                  none (some b₁)]
              simp [edgeProb, S_e, S_o, hcard_ev, hcard_od]
          _ = (K : ℝ) * ((1 - u) ^ h * (u / (K : ℝ)) ^ h) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hdiv2 : l.1.length / 2 = h := by rw [hlen_l]; omega
      rw [hcard_me, hlen_l]
      have hz_h : z ^ h ≤ 1 := pow_le_one₀ hz0 hz1
      calc
        probEvent μ (badHolds G K (i, Sum.inr ((false, true), l))) * ω_wt ^ (2 * h)
          ≤ ((K : ℝ) * ((1 - u) ^ h * (u / (K : ℝ)) ^ h)) * (ω_wt ^ h * ω_wt ^ h) := by
            have heq_pow : ω_wt ^ (2 * h) = ω_wt ^ h * ω_wt ^ h := by rw [two_mul, pow_add]
            rw [heq_pow]
            exact mul_le_mul_of_nonneg_right hprob_me (by positivity)
        _ = (K : ℝ) * ((1 - u) ^ h * ω_wt ^ h) * ((u / (K : ℝ)) ^ h * ω_wt ^ h) := by ring
        _ = (K : ℝ) * ((1 - u) * ω_wt) ^ h * ((u / (K : ℝ)) * ω_wt) ^ h := by
            rw [← mul_pow (1 - u) ω_wt h, ← mul_pow (u / (K : ℝ)) ω_wt h]
        _ = (K : ℝ) * z ^ h * ((u / (K : ℝ)) * ω_wt) ^ h := rfl
        _ ≤ (K : ℝ) * 1 * ((u / (K : ℝ)) * ω_wt) ^ h := by gcongr
        _ = (K : ℝ) * ((u / (K : ℝ)) * ω_wt) ^ (l.1.length / 2) := by
            rw [hdiv2]; ring
        _ = bound i (i, Sum.inr ((false, true), l)) := rfl
    · -- Type IVb: mixedOdd l
      rw [Finset.mem_Ico] at hh
      rcases (mem_mixedOddCycles_iff G φ₀ i h l).mp hl with ⟨hc, hlen_l, _⟩
      have hcard_mo : (badSupp G i (i, Sum.inr ((true, false), l))).card = l.1.length := by
        dsimp only at hsupp_eq
        rw [hsupp_eq, cycleSupp_eq_of_isCanon G hc, card_canonCycleEdgeFinset]
      have hdisj_eo := disjoint_canonEvenFinset_canonOddFinset G hc
      have hcard_ev := card_canonEvenFinset_of_len G hc hlen_l
      have hcard_od := card_canonOddFinset_of_len G hc hlen_l
      have hprob_mo :
          probEvent μ (badHolds G K (i, Sum.inr ((true, false), l))) ≤
            (K : ℝ) * ((u / (K : ℝ)) ^ h * (1 - u) ^ h) := by
        let S_e := canonEvenFinset G hc
        let S_o := canonOddFinset G hc
        have heq_p :
            badHolds G K (i, Sum.inr ((true, false), l)) =
              (fun ω => ∃ b₁ ∈ (Finset.univ : Finset (Fin K)),
                (∀ x ∈ S_e, ω x = some b₁) ∧ (∀ x ∈ S_o, ω x = none)) := by
          funext ω
          simp only [badHolds, Finset.mem_univ, true_and, S_e, S_o]
          exact propext ⟨fun ⟨_, ⟨b₁, h1⟩, h2⟩ => ⟨b₁, h1, h2⟩,
            fun ⟨b₁, h1, h2⟩ => ⟨hc, ⟨b₁, h1⟩, h2⟩⟩
        rw [heq_p]
        calc
          probEvent μ (fun ω => ∃ b₁ ∈ (Finset.univ : Finset (Fin K)),
              (∀ x ∈ S_e, ω x = some b₁) ∧ (∀ x ∈ S_o, ω x = none))
            ≤ ∑ b₁ ∈ (Finset.univ : Finset (Fin K)),
                probEvent μ (fun ω => (∀ x ∈ S_e, ω x = some b₁) ∧ (∀ x ∈ S_o, ω x = none)) :=
              probEvent_exists_finset_le μ Finset.univ _
          _ = ∑ _b₁ ∈ (Finset.univ : Finset (Fin K)), (u / (K : ℝ)) ^ h * (1 - u) ^ h := by
              refine Finset.sum_congr rfl fun b₁ _ => ?_
              rw [probEvent_toFinProbSpace_eq_probOf,
                prodDist_probOf_disjoint_const K hK u hu0 hu1 S_e S_o hdisj_eo
                  (some b₁) none]
              simp [edgeProb, S_e, S_o, hcard_ev, hcard_od]
          _ = (K : ℝ) * ((u / (K : ℝ)) ^ h * (1 - u) ^ h) := by
              simp [Finset.sum_const, nsmul_eq_mul]
      have hdiv2 : l.1.length / 2 = h := by rw [hlen_l]; omega
      rw [hcard_mo, hlen_l]
      have hz_h : z ^ h ≤ 1 := pow_le_one₀ hz0 hz1
      calc
        probEvent μ (badHolds G K (i, Sum.inr ((true, false), l))) * ω_wt ^ (2 * h)
          ≤ ((K : ℝ) * ((u / (K : ℝ)) ^ h * (1 - u) ^ h)) * (ω_wt ^ h * ω_wt ^ h) := by
            have heq_pow : ω_wt ^ (2 * h) = ω_wt ^ h * ω_wt ^ h := by rw [two_mul, pow_add]
            rw [heq_pow]
            exact mul_le_mul_of_nonneg_right hprob_mo (by positivity)
        _ = (K : ℝ) * ((1 - u) ^ h * ω_wt ^ h) * ((u / (K : ℝ)) ^ h * ω_wt ^ h) := by ring
        _ = (K : ℝ) * ((1 - u) * ω_wt) ^ h * ((u / (K : ℝ)) * ω_wt) ^ h := by
            rw [← mul_pow (1 - u) ω_wt h, ← mul_pow (u / (K : ℝ)) ω_wt h]
        _ = (K : ℝ) * z ^ h * ((u / (K : ℝ)) * ω_wt) ^ h := rfl
        _ ≤ (K : ℝ) * 1 * ((u / (K : ℝ)) * ω_wt) ^ h := by gcongr
        _ = (K : ℝ) * ((u / (K : ℝ)) * ω_wt) ^ (l.1.length / 2) := by
            rw [hdiv2]; ring
        _ = bound i (i, Sum.inr ((true, false), l)) := rfl
  have hτ_cond : ∀ i, 1 + ∑ b ∈ badEventsAt G φ₀ L i, bound i b ≤ ω_wt := by
    intro i
    let B₁ : Finset (BadEvent G) := (incidentEdges G i).image fun e' => (i, Sum.inl e')
    let B₂ : Finset (BadEvent G) :=
      (oldBichromaticCycles G φ₀ i L).image fun l => (i, Sum.inr ((false, false), l))
    let B₃ : Finset (BadEvent G) :=
      ((Finset.Ico 2 (Fintype.card V + 1)).biUnion fun h => canonCyclesOfLen G i (2 * h)).image
        fun l => (i, Sum.inr ((true, true), l))
    let B₄ : Finset (BadEvent G) :=
      ((Finset.Ico 2 (Fintype.card V + 1)).biUnion fun h => mixedEvenCycles G φ₀ i h).image
        fun l => (i, Sum.inr ((false, true), l))
    let B₅ : Finset (BadEvent G) :=
      ((Finset.Ico 2 (Fintype.card V + 1)).biUnion fun h => mixedOddCycles G φ₀ i h).image
        fun l => (i, Sum.inr ((true, false), l))
    have hsplit_sum :
        ∑ b ∈ badEventsAt G φ₀ L i, bound i b ≤
          (∑ b ∈ B₁, bound i b) + (∑ b ∈ B₂, bound i b) + (∑ b ∈ B₃, bound i b) +
          (∑ b ∈ B₄, bound i b) + (∑ b ∈ B₅, bound i b) := by
      have hsub1 : ∀ S T : Finset (BadEvent G),
          ∑ b ∈ S ∪ T, bound i b ≤ (∑ b ∈ S, bound i b) + (∑ b ∈ T, bound i b) :=
        fun S T => sum_union_le_of_nonneg (bound i) (hbound_nonneg i) S T
      calc
        ∑ b ∈ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅, bound i b
          ≤ (∑ b ∈ B₁ ∪ B₂ ∪ B₃ ∪ B₄, bound i b) + (∑ b ∈ B₅, bound i b) := hsub1 _ _
        _ ≤ (∑ b ∈ B₁ ∪ B₂ ∪ B₃, bound i b) + (∑ b ∈ B₄, bound i b) + (∑ b ∈ B₅, bound i b) := by
            linarith [hsub1 (B₁ ∪ B₂ ∪ B₃) B₄]
        _ ≤ (∑ b ∈ B₁ ∪ B₂, bound i b) + (∑ b ∈ B₃, bound i b) +
            (∑ b ∈ B₄, bound i b) + (∑ b ∈ B₅, bound i b) := by
            linarith [hsub1 (B₁ ∪ B₂) B₃]
        _ ≤ (∑ b ∈ B₁, bound i b) + (∑ b ∈ B₂, bound i b) + (∑ b ∈ B₃, bound i b) +
            (∑ b ∈ B₄, bound i b) + (∑ b ∈ B₅, bound i b) := by
            linarith [hsub1 B₁ B₂]
    have hD_ne : (D : ℝ) ≠ 0 := ne_of_gt hD_pos
    have hK_ne : (K : ℝ) ≠ 0 := ne_of_gt hK_pos
    have hc_def : (K : ℝ) = c * (D : ℝ) := by dsimp only [c]; field_simp [hD_ne]
    -- Bound B1 (Type I)
    have hB1 : ∑ b ∈ B₁, bound i b ≤ 2 * c ^ 3 := by
      calc
        ∑ b ∈ B₁, bound i b
          ≤ ∑ e' ∈ incidentEdges G i, bound i (i, Sum.inl e') :=
            Finset.sum_image_le_of_nonneg fun b _ => hbound_nonneg i b
        _ = ((incidentEdges G i).card : ℝ) * ((u ^ 2 / (K : ℝ)) * ω_wt ^ 2) := by
            simp [bound, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (D : ℝ)) * ((u ^ 2 / (K : ℝ)) * ω_wt ^ 2) := by
            have hc_le_D : ((incidentEdges G i).card : ℝ) ≤ (2 * D : ℕ) :=
              Nat.cast_le.mpr (card_incidentEdges_le G i hdeg)
            push_cast at hc_le_D
            exact mul_le_mul_of_nonneg_right hc_le_D (by positivity)
        _ = 2 * c ^ 3 := by
            calc
              (2 * (D : ℝ)) * ((u ^ 2 / (K : ℝ)) * ω_wt ^ 2)
                = 2 * (D : ℝ) * (u * ω_wt) ^ 2 / (K : ℝ) := by ring
              _ = 2 * (D : ℝ) * (c ^ 2) ^ 2 / (c * (D : ℝ)) := by rw [huω_eq, hc_def]
              _ = 2 * c ^ 3 := by
                  have hc_ne : c ≠ 0 := ne_of_gt hc_pos
                  field_simp [hc_ne, hD_ne]
    -- Bound B2 (Type II)
    have hB2 : ∑ b ∈ B₂, bound i b ≤ c ^ 2 / 4 := by
      calc
        ∑ b ∈ B₂, bound i b
          ≤ ∑ l ∈ oldBichromaticCycles G φ₀ i L, bound i (i, Sum.inr ((false, false), l)) :=
            Finset.sum_image_le_of_nonneg fun b _ => hbound_nonneg i b
        _ = ((oldBichromaticCycles G φ₀ i L).card : ℝ) * z ^ L := by
            simp [bound, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * z ^ L := by
            have hc_le_D : ((oldBichromaticCycles G φ₀ i L).card : ℝ) ≤ D :=
              Nat.cast_le.mpr (card_bichromaticCanonCycles_le G φ₀ hprop hdeg i L)
            exact mul_le_mul_of_nonneg_right hc_le_D (pow_nonneg hz0 _)
        _ ≤ c ^ 2 / 4 := by
            simpa only [z, c, hz_eq] using hcut
    -- Bound B3 (Type III)
    have hc2_lt1 : c ^ 2 < 1 := by nlinarith
    have hc_lt1 : c < 1 := by linarith
    have hB3 : ∑ b ∈ B₃, bound i b ≤ c ^ 6 / (1 - c ^ 2) := by
      calc
        ∑ b ∈ B₃, bound i b
          ≤ ∑ l ∈ (Finset.Ico 2 (Fintype.card V + 1)).biUnion
                (fun h => canonCyclesOfLen G i (2 * h)),
              bound i (i, Sum.inr ((true, true), l)) :=
            Finset.sum_image_le_of_nonneg fun b _ => hbound_nonneg i b
        _ = ∑ l ∈ (Finset.Ico 2 (Fintype.card V + 1)).biUnion
                (fun h => canonCyclesOfLen G i (2 * h)),
              (K : ℝ) ^ 2 * ((u / (K : ℝ)) * ω_wt) ^ l.1.length :=
            Finset.sum_congr rfl fun _ _ => rfl
        _ ≤ ∑ h ∈ Finset.Ico 2 (Fintype.card V + 1),
              ∑ l ∈ canonCyclesOfLen G i (2 * h),
                (K : ℝ) ^ 2 * ((u / (K : ℝ)) * ω_wt) ^ l.1.length :=
            sum_biUnion_le_of_nonneg (fun l => (K : ℝ) ^ 2 * ((u / (K : ℝ)) * ω_wt) ^ l.1.length)
              (fun _ => by positivity) (Finset.Ico 2 (Fintype.card V + 1))
              (fun h => canonCyclesOfLen G i (2 * h))
        _ ≤ ∑ h ∈ Finset.Ico 2 (Fintype.card V + 1),
              c ^ 2 * (c ^ 2) ^ h := by
            refine Finset.sum_le_sum fun h hh => ?_
            rw [Finset.mem_Ico] at hh
            have hsum_h :
                ∑ l ∈ canonCyclesOfLen G i (2 * h),
                    (K : ℝ) ^ 2 * ((u / (K : ℝ)) * ω_wt) ^ l.1.length =
                  ((canonCyclesOfLen G i (2 * h)).card : ℝ) *
                    ((K : ℝ) ^ 2 * (c / (D : ℝ)) ^ (2 * h)) := by
              have hcon :
                  ∑ l ∈ canonCyclesOfLen G i (2 * h),
                      (K : ℝ) ^ 2 * ((u / (K : ℝ)) * ω_wt) ^ l.1.length =
                    ∑ _l ∈ canonCyclesOfLen G i (2 * h),
                      (K : ℝ) ^ 2 * (c / (D : ℝ)) ^ (2 * h) := by
                refine Finset.sum_congr rfl fun l hl => ?_
                rw [(mem_canonCyclesOfLen_iff G i (2 * h) l).mp hl |>.2, huωK_eq]
              rw [hcon, Finset.sum_const, nsmul_eq_mul]
            rw [hsum_h]
            have hcard_le : ((canonCyclesOfLen G i (2 * h)).card : ℝ) ≤ (D : ℝ) ^ (2 * h - 2) := by
              have hnat := card_canonCyclesOfLen_le G i (k := 2 * h) (by omega) hdeg
              simpa using (Nat.cast_le (α := ℝ)).mpr hnat
            calc
              ((canonCyclesOfLen G i (2 * h)).card : ℝ) *
                  ((K : ℝ) ^ 2 * (c / (D : ℝ)) ^ (2 * h))
                ≤ (D : ℝ) ^ (2 * h - 2) * ((K : ℝ) ^ 2 * (c / (D : ℝ)) ^ (2 * h)) :=
                  mul_le_mul_of_nonneg_right hcard_le (by positivity)
              _ = c ^ 2 * (c ^ 2) ^ h := by
                  rw [hc_def, div_pow]
                  have hexp : 2 * h = (2 * h - 2) + 2 := by omega
                  have hDpow : (D : ℝ) ^ (2 * h) = (D : ℝ) ^ (2 * h - 2) * (D : ℝ) ^ 2 := by
                    rw [← pow_add, ← hexp]
                  have hpow_ne : (D : ℝ) ^ (2 * h - 2) ≠ 0 := pow_ne_zero _ hD_ne
                  have hD2_ne : (D : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
                  rw [hDpow]
                  have hcpow : c ^ (2 * h) = (c ^ 2) ^ h := by rw [← pow_mul]
                  rw [hcpow]
                  field_simp [hpow_ne, hD2_ne]
        _ = c ^ 2 * ∑ h ∈ Finset.Ico 2 (Fintype.card V + 1), (c ^ 2) ^ h := by
            rw [Finset.mul_sum]
        _ ≤ c ^ 2 * ((c ^ 2) ^ 2 / (1 - c ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (geom_sum_Ico_two_le (sq_nonneg c) hc2_lt1 _) (sq_nonneg c)
        _ = c ^ 6 / (1 - c ^ 2) := by ring
    -- Shared helper for B4 and B5 (Type IV)
    have htype4_sum :
        ∀ (F : ℕ → Finset { l : List V // l.Nodup })
          (hF_len : ∀ h ∈ Finset.Ico 2 (Fintype.card V + 1), ∀ l ∈ F h, l.1.length = 2 * h)
          (hF_card : ∀ h ∈ Finset.Ico 2 (Fintype.card V + 1), (F h).card ≤ D ^ (h - 1))
          (mk : { l : List V // l.Nodup } → BadEvent G)
          (hbound_mk : ∀ l, bound i (mk l) = (K : ℝ) * ((u / (K : ℝ)) * ω_wt) ^ (l.1.length / 2)),
        ∑ b ∈ ((Finset.Ico 2 (Fintype.card V + 1)).biUnion F).image mk,
            bound i b ≤ c ^ 3 / (1 - c) := by
      intro F hF_len hF_card mk hbound_mk
      calc
        ∑ b ∈ ((Finset.Ico 2 (Fintype.card V + 1)).biUnion F).image mk, bound i b
          ≤ ∑ l ∈ (Finset.Ico 2 (Fintype.card V + 1)).biUnion F, bound i (mk l) :=
            Finset.sum_image_le_of_nonneg fun b _ => hbound_nonneg i b
        _ = ∑ l ∈ (Finset.Ico 2 (Fintype.card V + 1)).biUnion F,
              (K : ℝ) * ((u / (K : ℝ)) * ω_wt) ^ (l.1.length / 2) := by
            refine Finset.sum_congr rfl fun l _ => hbound_mk l
        _ ≤ ∑ h ∈ Finset.Ico 2 (Fintype.card V + 1),
              ∑ l ∈ F h, (K : ℝ) * ((u / (K : ℝ)) * ω_wt) ^ (l.1.length / 2) :=
            sum_biUnion_le_of_nonneg (fun l => (K : ℝ) * ((u / (K : ℝ)) * ω_wt) ^ (l.1.length / 2))
              (fun _ => by positivity) (Finset.Ico 2 (Fintype.card V + 1)) F
        _ ≤ ∑ h ∈ Finset.Ico 2 (Fintype.card V + 1), c * c ^ h := by
            refine Finset.sum_le_sum fun h hh => ?_
            have hhh : 2 ≤ h := (Finset.mem_Ico.mp hh).1
            have hcon :
                ∑ l ∈ F h, (K : ℝ) * ((u / (K : ℝ)) * ω_wt) ^ (l.1.length / 2) =
                  ((F h).card : ℝ) * ((K : ℝ) * (c / (D : ℝ)) ^ h) := by
              have h1 :
                  ∑ l ∈ F h, (K : ℝ) * ((u / (K : ℝ)) * ω_wt) ^ (l.1.length / 2) =
                    ∑ _l ∈ F h, (K : ℝ) * (c / (D : ℝ)) ^ h := by
                refine Finset.sum_congr rfl fun l hl => ?_
                have hlen_l := hF_len h hh l hl
                have hdiv2 : l.1.length / 2 = h := by omega
                rw [hdiv2, huωK_eq]
              rw [h1, Finset.sum_const, nsmul_eq_mul]
            rw [hcon]
            have hcard_le : ((F h).card : ℝ) ≤ (D : ℝ) ^ (h - 1) := by
              simpa using (Nat.cast_le (α := ℝ)).mpr (hF_card h hh)
            calc
              ((F h).card : ℝ) * ((K : ℝ) * (c / (D : ℝ)) ^ h)
                ≤ (D : ℝ) ^ (h - 1) * ((K : ℝ) * (c / (D : ℝ)) ^ h) :=
                  mul_le_mul_of_nonneg_right hcard_le (by positivity)
              _ = c * c ^ h := by
                  rw [hc_def, div_pow]
                  have hexp : h = (h - 1) + 1 := by omega
                  have hDpow : (D : ℝ) ^ h = (D : ℝ) ^ (h - 1) * (D : ℝ) := by
                    conv_lhs => rw [hexp, pow_add, pow_one]
                  have hpow_ne : (D : ℝ) ^ (h - 1) ≠ 0 := pow_ne_zero _ hD_ne
                  rw [hDpow]
                  field_simp [hpow_ne, hD_ne]
        _ = c * ∑ h ∈ Finset.Ico 2 (Fintype.card V + 1), c ^ h := by rw [Finset.mul_sum]
        _ ≤ c * (c ^ 2 / (1 - c)) :=
            mul_le_mul_of_nonneg_left
              (geom_sum_Ico_two_le (le_of_lt hc_pos) hc_lt1 _) (le_of_lt hc_pos)
        _ = c ^ 3 / (1 - c) := by ring
    have hB4 : ∑ b ∈ B₄, bound i b ≤ c ^ 3 / (1 - c) := by
      refine htype4_sum (fun h => mixedEvenCycles G φ₀ i h) ?_ ?_
        (fun l => (i, Sum.inr ((false, true), l))) (fun _ => rfl)
      · intro h _ l hl
        exact (mem_mixedEvenCycles_iff G φ₀ i h l).mp hl |>.2.1
      · intro h hh
        exact card_mixedEvenCycles_le G φ₀ hprop hdeg i (Finset.mem_Ico.mp hh).1
    have hB5 : ∑ b ∈ B₅, bound i b ≤ c ^ 3 / (1 - c) := by
      refine htype4_sum (fun h => mixedOddCycles G φ₀ i h) ?_ ?_
        (fun l => (i, Sum.inr ((true, false), l))) (fun _ => rfl)
      · intro h _ l hl
        exact (mem_mixedOddCycles_iff G φ₀ i h l).mp hl |>.2.1
      · intro h hh
        exact card_mixedOddCycles_le G φ₀ hprop hdeg i (Finset.mem_Ico.mp hh).1
    have hnum := local_cut_numeric_check hc_pos hc_le
    have htot : ∑ b ∈ badEventsAt G φ₀ L i, bound i b ≤ c ^ 2 / 2 := by
      linarith only [hsplit_sum, hB1, hB2, hB3, hB4, hB5, hnum]
    change 1 + ∑ b ∈ badEventsAt G φ₀ L i, bound i b ≤ 1 + c ^ 2 / 2
    linarith only [htot]
  have hpos := hypercube_local_cut μ (IsGoodAt G Q₀ K φ₀) hEmpty hDown
    (badEventsAt G φ₀ L) (badHolds G K) hCover (badSupp G) hsupp_mem
    (fun _ => ω_wt) (fun _ => hω_ge1) bound hbound_risk hτ_cond
  have hprod_pos : 0 < ∏ _i : G.edgeSet, ω_wt :=
    Finset.prod_pos fun _ _ => hω_pos
  have hμ_pos : 0 < probEvent μ (fun ω => IsGoodAt G Q₀ K φ₀ ω Finset.univ) :=
    lt_of_lt_of_le (div_pos one_pos hprod_pos) hpos
  rw [probEvent_toFinProbSpace_eq_probOf] at hμ_pos
  obtain ⟨ω, hω⟩ := d.exists_of_probOf_pos hμ_pos
  exact ⟨recolor φ₀ ω, isGoodAt_univ_iff_acyclic G Q₀ K φ₀ ω hω⟩

/-- Parametric log-threshold Section 7.2 cycle elimination: any `M ≥ 4 / (min c (1/64))^2`
and `L ≥ M * log D` works for all `D ≥ Nat.ceil (64 / min c (1/64)) + Nat.ceil (4 / (min c (1/64))^2) + 64`. -/
theorem eliminate_long_bichromatic_cycles_of_log {V : Type*} (G : SimpleGraph V)
    [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (c M : ℝ) (hc : 0 < c) (hM : 4 / (min c (1 / 64)) ^ 2 ≤ M)
    {D Q₀ L : ℕ}
    (hD : Nat.ceil (64 / min c (1 / 64)) + Nat.ceil (4 / (min c (1 / 64)) ^ 2) + 64 ≤ D)
    (hdeg : G.maxDegree ≤ D)
    (hL : M * Real.log (D : ℝ) ≤ (L : ℝ))
    (φ₀ : G.edgeSet → Fin Q₀) (hprop : SpecGate.IsProperEdgeColoring G Q₀ φ₀)
    (hno_short : ∀ {w : V} (p : G.Walk w w), p.IsCycle →
      ∀ a₁ a₂ : Fin Q₀,
        (∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧ φ₀ e ≠ a₁ ∧ φ₀ e ≠ a₂) ∨ L ≤ p.length) :
    ∃ ψ : G.edgeSet → Fin (Q₀ + Nat.ceil (c * (D : ℝ))),
      SpecGate.IsAcyclicEdgeColoring G (Q₀ + Nat.ceil (c * (D : ℝ))) ψ := by
  let c₁ : ℝ := min c (1 / 64)
  have hc₁_pos : 0 < c₁ := lt_min hc (by norm_num)
  have hc₁_le_c : c₁ ≤ c := min_le_left _ _
  have hc₁_le_64 : c₁ ≤ 1 / 64 := min_le_right _ _
  have hD_64 : 64 ≤ (D : ℝ) := by
    have : 64 ≤ D := by omega
    exact_mod_cast this
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hD_64c : 64 / c₁ ≤ (D : ℝ) := by
    have h1 : Nat.ceil (64 / c₁) ≤ D := by
      change Nat.ceil (64 / min c (1 / 64)) ≤ D
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hD_4c2 : 4 / c₁ ^ 2 ≤ (D : ℝ) := by
    have h1 : Nat.ceil (4 / c₁ ^ 2) ≤ D := by
      change Nat.ceil (4 / (min c (1 / 64)) ^ 2) ≤ D
      omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  let K : ℕ := Nat.ceil (c₁ * (D : ℝ))
  have hc₁D_ge64 : 64 ≤ c₁ * (D : ℝ) := by
    calc
      (64 : ℝ) = c₁ * (64 / c₁) := by field_simp [ne_of_gt hc₁_pos]
      _ ≤ c₁ * (D : ℝ) := mul_le_mul_of_nonneg_left hD_64c (le_of_lt hc₁_pos)
  have hK_ge1 : 1 ≤ K := by
    have h1K : (1 : ℝ) ≤ (K : ℝ) := le_trans (by linarith) (Nat.le_ceil (c₁ * (D : ℝ)))
    exact Nat.one_le_cast.mp h1K
  have hK_le : K ≤ Nat.ceil (c * (D : ℝ)) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right hc₁_le_c (le_of_lt hD_pos))
  let c' : ℝ := (K : ℝ) / (D : ℝ)
  have hc₁_le_c' : c₁ ≤ c' :=
    (le_div_iff₀ hD_pos).mpr (Nat.le_ceil (c₁ * (D : ℝ)))
  have hc'_le_small : c' ≤ 1 / 32 := by
    have hK_lt : (K : ℝ) < c₁ * (D : ℝ) + 1 := Nat.ceil_lt_add_one (by linarith)
    have hdiv : (K : ℝ) / (D : ℝ) ≤ (c₁ * (D : ℝ) + 1) / (D : ℝ) :=
      div_le_div_of_nonneg_right (le_of_lt hK_lt) (le_of_lt hD_pos)
    have h1D : 1 / (D : ℝ) ≤ 1 / 64 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hD_64
    calc
      c' ≤ (c₁ * (D : ℝ) + 1) / (D : ℝ) := hdiv
      _ = c₁ + 1 / (D : ℝ) := by field_simp [ne_of_gt hD_pos]
      _ ≤ 1 / 64 + 1 / 64 := add_le_add hc₁_le_64 h1D
      _ = 1 / 32 := by norm_num
  have hcut : (D : ℝ) * (1 - c' ^ 2 / 2) ^ L ≤ c' ^ 2 / 4 := by
    have hz_nonneg : 0 ≤ 1 - c' ^ 2 / 2 := by
      have : c' ^ 2 / 2 ≤ (1 / 32 : ℝ) ^ 2 / 2 := by
        have hc'_nonneg : 0 ≤ c' := le_trans (le_of_lt hc₁_pos) hc₁_le_c'
        nlinarith
      linarith
    have hpow_exp : (1 - c' ^ 2 / 2) ^ L ≤ Real.exp (-((c' ^ 2 / 2) * (L : ℝ))) := by
      calc
        (1 - c' ^ 2 / 2) ^ L ≤ (Real.exp (-(c' ^ 2 / 2))) ^ L :=
          pow_le_pow_left₀ hz_nonneg (AECC.ProbTools.one_sub_le_exp_neg _) L
        _ = Real.exp ((L : ℕ) * (-(c' ^ 2 / 2))) := (Real.exp_nat_mul _ L).symm
        _ = Real.exp (-((c' ^ 2 / 2) * (L : ℝ))) := by ring_nf
    have hlogD_nonneg : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by linarith)
    have hc2_ge : c₁ ^ 2 ≤ c' ^ 2 := by nlinarith
    have h4c2_pos : 0 < 4 / c₁ ^ 2 := by positivity
    have hlog_4c2 : Real.log (4 / c₁ ^ 2) ≤ Real.log (D : ℝ) :=
      Real.log_le_log h4c2_pos hD_4c2
    have hexp_bound : Real.log ((D : ℝ) * (4 / c₁ ^ 2)) ≤ (c' ^ 2 / 2) * (L : ℝ) := by
      calc
        Real.log ((D : ℝ) * (4 / c₁ ^ 2))
          = Real.log (D : ℝ) + Real.log (4 / c₁ ^ 2) :=
            Real.log_mul (ne_of_gt hD_pos) (ne_of_gt h4c2_pos)
        _ ≤ Real.log (D : ℝ) + Real.log (D : ℝ) := by linarith
        _ = (c₁ ^ 2 / 2) * ((4 / c₁ ^ 2) * Real.log (D : ℝ)) := by
            field_simp [ne_of_gt hc₁_pos]; ring
        _ ≤ (c₁ ^ 2 / 2) * (M * Real.log (D : ℝ)) := by
            gcongr
        _ ≤ (c₁ ^ 2 / 2) * (L : ℝ) := by
            exact mul_le_mul_of_nonneg_left hL (by positivity)
        _ ≤ (c' ^ 2 / 2) * (L : ℝ) := by
            exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg L)
    have hexp_le : Real.exp (-((c' ^ 2 / 2) * (L : ℝ))) ≤ c₁ ^ 2 / (4 * (D : ℝ)) := by
      calc
        Real.exp (-((c' ^ 2 / 2) * (L : ℝ)))
          ≤ Real.exp (-Real.log ((D : ℝ) * (4 / c₁ ^ 2))) :=
            Real.exp_le_exp.mpr (neg_le_neg hexp_bound)
        _ = ((D : ℝ) * (4 / c₁ ^ 2))⁻¹ := by
            rw [Real.exp_neg, Real.exp_log (mul_pos hD_pos h4c2_pos)]
        _ = c₁ ^ 2 / (4 * (D : ℝ)) := by
            field_simp [ne_of_gt hD_pos, ne_of_gt hc₁_pos]
    calc
      (D : ℝ) * (1 - c' ^ 2 / 2) ^ L
        ≤ (D : ℝ) * Real.exp (-((c' ^ 2 / 2) * (L : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_exp (le_of_lt hD_pos)
      _ ≤ (D : ℝ) * (c₁ ^ 2 / (4 * (D : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (le_of_lt hD_pos)
      _ = c₁ ^ 2 / 4 := by field_simp [ne_of_gt hD_pos]
      _ ≤ c' ^ 2 / 4 := by linarith
  obtain ⟨ψ, hψ⟩ := eliminate_long_bichromatic_cycles_core G (by omega) hK_ge1 hdeg φ₀ hprop
    hno_short hc'_le_small hcut
  exact ⟨fun e => Fin.castLE (Nat.add_le_add_left hK_le Q₀) (ψ e),
    isAcyclicEdgeColoring_castLE (Nat.add_le_add_left hK_le Q₀) ψ hψ⟩

/-- Section 7.2 Long-Cycle Elimination (`L = ⌈M * log D⌉` and bichromatic cycles have length `> L`). -/
theorem eliminate_long_bichromatic_cycles (c : ℝ) (hc : 0 < c) :
    ∃ M D₀ : ℕ, 0 < M ∧
      ∀ {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
        {D Q₀ : ℕ}, D₀ ≤ D → G.maxDegree ≤ D →
        ∀ φ₀ : G.edgeSet → Fin Q₀, SpecGate.IsProperEdgeColoring G Q₀ φ₀ →
        (∀ {w : V} (p : G.Walk w w), p.IsCycle →
          ∀ a₁ a₂ : Fin Q₀,
            (∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧ φ₀ e ≠ a₁ ∧ φ₀ e ≠ a₂) ∨
            Nat.ceil ((M : ℝ) * Real.log (D : ℝ)) < p.length) →
        ∃ ψ : G.edgeSet → Fin (Q₀ + Nat.ceil (c * (D : ℝ))),
          SpecGate.IsAcyclicEdgeColoring G (Q₀ + Nat.ceil (c * (D : ℝ))) ψ := by
  let c₁ : ℝ := min c (1 / 64)
  refine ⟨Nat.ceil (4 / c₁ ^ 2) + 1,
    Nat.ceil (64 / c₁) + Nat.ceil (4 / c₁ ^ 2) + 64,
    Nat.succ_pos _, ?_⟩
  intro V G _ _ _ D Q₀ hD hdeg φ₀ hprop hno_short
  have hM : 4 / c₁ ^ 2 ≤ ((Nat.ceil (4 / c₁ ^ 2) + 1 : ℕ) : ℝ) := by
    have hceil := Nat.le_ceil (4 / c₁ ^ 2)
    have h1 : (Nat.ceil (4 / c₁ ^ 2) : ℝ) ≤ (Nat.ceil (4 / c₁ ^ 2) + 1 : ℕ) := by norm_cast; omega
    exact hceil.trans h1
  have hL : ((Nat.ceil (4 / c₁ ^ 2) + 1 : ℕ) : ℝ) * Real.log (D : ℝ) ≤
      (Nat.ceil (((Nat.ceil (4 / c₁ ^ 2) + 1 : ℕ) : ℝ) * Real.log (D : ℝ)) : ℝ) :=
    Nat.le_ceil _
  exact eliminate_long_bichromatic_cycles_of_log G c _ hc hM hD hdeg hL φ₀ hprop
    (fun p hp a₁ a₂ => (hno_short p hp a₁ a₂).imp_right Nat.le_of_lt)

/-- `(log D)^2` threshold variant matching `BudgetParams.L D = Nat.ceil ((Real.log D)^2)`. -/
theorem eliminate_long_bichromatic_cycles_sqlog (c : ℝ) (hc : 0 < c) :
    ∃ D₀ : ℕ,
      ∀ {V : Type*} (G : SimpleGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
        {D Q₀ : ℕ}, D₀ ≤ D → G.maxDegree ≤ D →
        ∀ φ₀ : G.edgeSet → Fin Q₀, SpecGate.IsProperEdgeColoring G Q₀ φ₀ →
        (∀ {w : V} (p : G.Walk w w), p.IsCycle →
          ∀ a₁ a₂ : Fin Q₀,
            (∃ e : G.edgeSet, (e : Sym2 V) ∈ p.edges ∧ φ₀ e ≠ a₁ ∧ φ₀ e ≠ a₂) ∨
            Nat.ceil ((Real.log (D : ℝ)) ^ 2) < p.length) →
        ∃ ψ : G.edgeSet → Fin (Q₀ + Nat.ceil (c * (D : ℝ))),
          SpecGate.IsAcyclicEdgeColoring G (Q₀ + Nat.ceil (c * (D : ℝ))) ψ := by
  let c₁ : ℝ := min c (1 / 64)
  let M : ℝ := 4 / c₁ ^ 2
  refine ⟨Nat.ceil (Real.exp M) + Nat.ceil (64 / c₁) + Nat.ceil M + 64, ?_⟩
  intro V G _ _ _ D Q₀ hD hdeg φ₀ hprop hno_short
  have hD_base : Nat.ceil (64 / min c (1 / 64)) + Nat.ceil (4 / (min c (1 / 64)) ^ 2) + 64 ≤ D := by
    change Nat.ceil (64 / c₁) + Nat.ceil M + 64 ≤ D
    omega
  have hD_exp : Real.exp M ≤ (D : ℝ) := by
    have h1 : Nat.ceil (Real.exp M) ≤ D := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hlog_ge : M ≤ Real.log (D : ℝ) := by
    have hexp_pos : 0 < Real.exp M := Real.exp_pos M
    have := Real.log_le_log hexp_pos hD_exp
    rwa [Real.log_exp] at this
  have hlog_nonneg : 0 ≤ Real.log (D : ℝ) := by
    have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
    exact Real.log_nonneg hD_ge1
  have hL : M * Real.log (D : ℝ) ≤ (Nat.ceil ((Real.log (D : ℝ)) ^ 2) : ℝ) := by
    calc
      M * Real.log (D : ℝ) ≤ Real.log (D : ℝ) * Real.log (D : ℝ) :=
        mul_le_mul_of_nonneg_right hlog_ge hlog_nonneg
      _ = (Real.log (D : ℝ)) ^ 2 := (sq _).symm
      _ ≤ (Nat.ceil ((Real.log (D : ℝ)) ^ 2) : ℝ) := Nat.le_ceil _
  exact eliminate_long_bichromatic_cycles_of_log G c M hc le_rfl hD_base hdeg hL φ₀ hprop
    (fun p hp a₁ a₂ => (hno_short p hp a₁ a₂).imp_right Nat.le_of_lt)

end CoreElimination

end AECC.LocalCut
