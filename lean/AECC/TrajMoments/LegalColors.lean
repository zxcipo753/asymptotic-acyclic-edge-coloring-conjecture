import AECC.Defs
import AECC.ProbTools

/-! # Mark certificates for individually legal colors -/

namespace AECC.TrajMoments

open AECC.ProbTools
open scoped BigOperators
open Classical

abbrev MarkSpace {V : Type*} (G : SimpleGraph V) (Q : ℕ) :=
  G.edgeSet × Fin Q → Bool

def MarkCertificateOnMarks {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) (D : ℕ) (sMin : ℝ)
    (m : MarkSpace G (p.Q D)) (e : G.edgeSet) : Prop :=
  ∃ C : Finset (Fin (p.Q D)),
    sMin * (p.Q D : ℝ) ≤ (C.card : ℝ) ∧
    ∀ c ∈ C,
      (∀ e' : G.edgeSet, (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) →
        ¬ m (e', c) = true) ∧
      (∀ {u v : V}, e.1 = s(u, v) →
        ∀ (w : G.Walk u v), w.IsPath → w.length + 1 ∈ p.J →
        ∀ a : Fin (p.Q D),
          ¬ (∀ i : Fin w.edges.length,
              let ei : G.edgeSet := ⟨w.edges.get i, w.edges_subset_edgeSet (List.get_mem _ i)⟩
              m (ei, if i.1 % 2 = 0 then a else c) = true))

noncomputable def tapeMarkSpace {V : Type*} (G : SimpleGraph V) {Q R rLoc : ℕ}
    (ω : TapeSpace G Q R rLoc) : MarkSpace G Q :=
  fun ⟨e, c⟩ => decide (tapeMark G ω (e, c))

section Certificates

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (p : Params) (D : ℕ)

lemma markCertificate_iff_onMarks (sMin : ℝ) (ω : TapeSpace G (p.Q D) p.R p.rLoc)
    (e : G.edgeSet) :
    MarkCertificate G p D sMin ω e ↔ MarkCertificateOnMarks G p D sMin (tapeMarkSpace G ω) e := by
  simp only [MarkCertificate, MarkCertificateOnMarks, tapeMarkSpace, decide_eq_true_eq]

private lemma markCertificateOnMarks_transfer (sMin : ℝ) (e : G.edgeSet)
    {m₁ m₂ : MarkSpace G (p.Q D)}
    (h : ∀ f, EdgeNearEdge G e p.g f → ∀ c, m₁ (f, c) = m₂ (f, c))
    (hc : MarkCertificateOnMarks G p D sMin m₁ e) :
    MarkCertificateOnMarks G p D sMin m₂ e := by
  obtain ⟨C, hC, hgood⟩ := hc
  refine ⟨C, hC, fun c hc => ⟨?_, ?_⟩⟩
  · rintro f ⟨v, hv, hv'⟩
    rw [← h f ⟨v, hv, v, hv', inVertexBall_self _ _⟩ c]
    exact (hgood c hc).1 f ⟨v, hv, hv'⟩
  · intro u v he w hw hJ a hall
    apply (hgood c hc).2 he w hw hJ a
    intro i
    let f : G.edgeSet := ⟨w.edges.get i, w.edges_subset_edgeSet (List.get_mem _ i)⟩
    have hi : i.val < w.length := w.length_edges ▸ i.isLt
    have hlen := (Finset.mem_Icc.mp (Finset.mem_filter.mp hJ).1).2
    have hnear : EdgeNearEdge G e p.g f := by
      refine ⟨u, by simp [he], w.getVert i.val, ?_, w.take i.val, ?_⟩
      · change w.getVert i.val ∈ w.edges[i.val]
        rw [SimpleGraph.Walk.getElem_edges i.isLt]
        simp
      · rw [SimpleGraph.Walk.take_length]
        omega
    exact (h f hnear _).trans (hall i)

lemma markCertificateOnMarks_dependsOn_edges (sMin : ℝ) (e : G.edgeSet)
    (m₁ m₂ : MarkSpace G (p.Q D))
    (h : ∀ f, EdgeNearEdge G e p.g f → ∀ c, m₁ (f, c) = m₂ (f, c)) :
    MarkCertificateOnMarks G p D sMin m₁ e ↔ MarkCertificateOnMarks G p D sMin m₂ e :=
  ⟨markCertificateOnMarks_transfer G p D sMin e h,
   markCertificateOnMarks_transfer G p D sMin e (fun f hf c => (h f hf c).symm)⟩

lemma markCertificate_dependsOn_edges (sMin : ℝ) (e : G.edgeSet) :
    EventDependsOn {ω | MarkCertificate G p D sMin ω e} (edgeNearEdgeFinset G e p.g) := by
  intro ω₁ ω₂ h
  change MarkCertificate G p D sMin ω₁ e ↔ MarkCertificate G p D sMin ω₂ e
  rw [markCertificate_iff_onMarks, markCertificate_iff_onMarks]
  apply markCertificateOnMarks_dependsOn_edges
  intro f hf c
  have hω := h f (mem_edgeNearEdgeFinset.mpr hf)
  simp only [tapeMarkSpace, tapeMark]
  exact decide_eq_decide.mpr (by rw [hω])

lemma markCertificate_dependsOn_ball (sMin : ℝ) {e : G.edgeSet} {u : V} {ℓ : ℕ}
    (he : EdgeInBall G u ℓ e) :
    EventDependsOn {ω | MarkCertificate G p D sMin ω e} (edgeInBallFinset G u (ℓ + 1 + p.g)) :=
  eventDependsOn_mono (markCertificate_dependsOn_edges G p D sMin e)
    (fun _ hf => mem_edgeInBallFinset.mpr (edgeInBall_trans_near he (mem_edgeNearEdgeFinset.mp hf)))

theorem selectedBy_implies_tapeMark (ω : TapeSpace G (p.Q D) p.R p.rLoc) (k : ℕ)
    {x : Assign G (p.Q D)}
    (hx : selectedBy G p.J (tapePruned G p D ω) (tapeRaw G ω) (tapeKeep G ω) k x) :
    tapeMark G ω x := by
  obtain ⟨i, _, hs, hr, _⟩ := hx
  have hmem := prunedSet_subset_sample G p D (tapeSample G ω) hs
  refine ⟨(Finset.mem_filter.mp hmem).2, ?_⟩
  change (tapeRaw G ω x).isSome = true
  simp [hr]

theorem partialColoringAt_eq_some_implies_tapeMark (ω : TapeSpace G (p.Q D) p.R p.rLoc)
    (k : ℕ) {e : G.edgeSet} {c : Fin (p.Q D)}
    (he : partialColoringAt G p.J (tapePruned G p D ω) (tapeRaw G ω) (tapeKeep G ω) k e =
      some c) : tapeMark G ω (e, c) := by
  unfold partialColoringAt at he
  split at he
  next h =>
    exact Option.some.inj he ▸ selectedBy_implies_tapeMark G p D ω k (Classical.choose_spec h)
  next => cases he

end Certificates

section Cycles

variable {V : Type*} {G : SimpleGraph V}

private def walkEdge {u v : V} (w : G.Walk u v) (i : ℕ) (hi : i < w.edges.length) :
    G.edgeSet := ⟨w.edges[i], w.edges_subset_edgeSet (List.getElem_mem hi)⟩

private lemma walkEdge_val {u v : V} (w : G.Walk u v) (i : ℕ) (hi) :
    (walkEdge w i hi).1 = s(w.getVert i, w.getVert (i + 1)) :=
  SimpleGraph.Walk.getElem_edges hi

/-- Orient the rotated cycle so the specified edge precedes its path tail. -/
private lemma cycle_from_edge [DecidableEq V] {w u v : V} (b : G.Walk w w)
    (hb : b.IsCycle) (he : s(u, v) ∈ b.edges) :
    ∃ q : G.Walk u u, q.IsCycle ∧ q.length = b.length ∧ q.snd = v ∧
      ∀ f ∈ q.edges, f ∈ b.edges := by
  let hu := b.fst_mem_support_of_mem_edges he
  let r := b.rotate u hu
  have hr : r.IsCycle := hb.rotate hu
  have hm : ∀ f, f ∈ r.edges ↔ f ∈ b.edges := fun _ => (b.rotate_edges u hu).mem_iff
  have hl : r.length = b.length := b.length_rotate u hu
  by_cases hs : r.snd = v
  · exact ⟨r, hr, hl, hs, fun f => (hm f).mp⟩
  have hcons := r.cons_tail_eq hr.not_nil
  have hedge : r.edges = s(u, r.snd) :: r.tail.edges := by
    conv_lhs => rw [← hcons]
    rfl
  have hmem := (hm _).mpr he
  rw [hedge, List.mem_cons] at hmem
  rcases hmem with hfirst | htail
  · rcases Sym2.eq_iff.mp hfirst with ⟨_, hv⟩ | ⟨hn, _⟩
    · exact False.elim (hs hv.symm)
    · exact False.elim ((r.adj_snd hr.not_nil).ne hn)
  · have hn : ¬ r.tail.Nil := fun h => by
      rw [SimpleGraph.Walk.edges_eq_nil.mpr h] at htail
      exact List.not_mem_nil htail
    have hpen : r.penultimate = r.tail.penultimate := by
      conv_lhs => rw [← hcons]
      exact SimpleGraph.Walk.penultimate_cons_of_not_nil _ _ hn
    refine ⟨r.reverse, hr.reverse, by simpa using hl, ?_, ?_⟩
    · rw [SimpleGraph.Walk.snd_reverse, hpen]
      exact (hr.isPath_tail.eq_penultimate_of_mem_edges htail).symm
    · intro f hf
      exact (hm f).mp (by simpa using hf)

end Cycles

section Legality

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable {Q : ℕ} (Φ : G.edgeSet → Option (Fin Q))

private lemma mem_commonMissingColors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Q : ℕ} {Φ : G.edgeSet → Option (Fin Q)}
    {e : G.edgeSet} {c : Fin Q} :
    c ∈ commonMissingColors G Φ e ↔
      ∀ e' : G.edgeSet, (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (e' : Sym2 V)) → Φ e' ≠ some c := by
  classical
  simp [commonMissingColors]

/-- On the tail of a two-colored cycle the first and last edges meet the inserted edge.
Properness determines each intervening color from the preceding one. -/
private lemma tail_alternates {u v : Fin n} (t : G.Walk u v) (ht : t.IsPath)
    (hlen : 2 ≤ t.length) (e : G.edgeSet) (he : e.1 = s(u, v))
    (a c : Fin Q) (hproper : IsProperPartialColoring G Φ)
    (hmiss : c ∈ commonMissingColors G Φ e)
    (htwo : ∀ f : G.edgeSet, f.1 ∈ t.edges → Φ f = some a ∨ Φ f = some c) :
    Even (t.length + 1) ∧ ∀ i : Fin t.edges.length,
      Φ (walkEdge t i.val i.isLt) = some (if i.val % 2 = 0 then a else c) := by
  have hL := t.length_edges
  have hmissing : ∀ f : G.edgeSet,
      (∃ x, x ∈ e.1 ∧ x ∈ f.1) → Φ f ≠ some c := (mem_commonMissingColors G).mp hmiss
  have hcol (i : ℕ) (hi : i < t.edges.length) :
      Φ (walkEdge t i hi) = some a ∨ Φ (walkEdge t i hi) = some c :=
    htwo _ (List.getElem_mem hi)
  have halt (i : ℕ) (hi : i < t.edges.length) :
      Φ (walkEdge t i hi) = some (if i % 2 = 0 then a else c) := by
    induction i with
    | zero =>
      simp only [Nat.zero_mod, ↓reduceIte]
      apply (hcol 0 hi).resolve_right
      apply hmissing
      exact ⟨u, by simp [he], by simp [walkEdge_val]⟩
    | succ j ih =>
      have hj : j < t.edges.length := by omega
      have hne : walkEdge t j hj ≠ walkEdge t (j + 1) hi := by
        intro h
        have hjj := ht.isTrail.edges_nodup.getElem_inj_iff.mp (congrArg Subtype.val h)
        omega
      have hshare : ∃ x, x ∈ (walkEdge t j hj).1 ∧ x ∈ (walkEdge t (j+1) hi).1 :=
        ⟨t.getVert (j + 1), by simp [walkEdge_val], by simp [walkEdge_val]⟩
      have hprev := ih hj
      by_cases hj0 : j % 2 = 0
      · have hj1 : (j+1) % 2 ≠ 0 := by omega
        simp only [hj0, ↓reduceIte] at hprev
        simp only [hj1, ↓reduceIte]
        exact (hcol _ hi).resolve_left (fun h =>
          hproper _ _ hne a a hprev h hshare rfl)
      · have hj1 : (j+1) % 2 = 0 := by omega
        simp only [hj0, ↓reduceIte] at hprev
        simp only [hj1, ↓reduceIte]
        exact (hcol _ hi).resolve_right (fun h =>
          hproper _ _ hne c c hprev h hshare rfl)
  refine ⟨?_, fun i => halt i.val i.isLt⟩
  let j := t.length - 1
  have hj : j < t.edges.length := by dsimp [j]; omega
  have hjl : j + 1 = t.length := by dsimp [j]; omega
  have hlast := halt j hj
  have hpar : j % 2 = 0 := by
    by_contra h
    simp only [h, ↓reduceIte] at hlast
    exact hmissing _ ⟨v, by simp [he], by simp [walkEdge_val, hjl]⟩ hlast
  exact ⟨j / 2 + 1, by omega⟩

private lemma legal_of_no_marked_path (p : Params) (D : ℕ)
    (ω : TapeSpace G (p.Q D) p.R p.rLoc) (φ : G.edgeSet → Option (Fin (p.Q D)))
    (e : G.edgeSet) (c : Fin (p.Q D))
    (hmarked : ∀ {f b}, φ f = some b → tapeMark G ω (f, b))
    (hproper : IsProperPartialColoring G φ) (hshort : NoShortBichromaticCycle G p.g φ)
    (hmiss : c ∈ commonMissingColors G φ e)
    (hpath : ∀ {u v : Fin n}, e.1 = s(u, v) →
      ∀ (w : G.Walk u v), w.IsPath → w.length + 1 ∈ p.J →
      ∀ a : Fin (p.Q D), ¬ ∀ i : Fin w.edges.length,
        tapeMark G ω (walkEdge w i.val i.isLt, if i.val % 2 = 0 then a else c)) :
    IndividuallyLegal G p.g φ e c := by
  refine ⟨hmiss, ?_⟩
  intro w b hb hlen c₁ c₂
  by_contra hbad
  have htwo (f : G.edgeSet) (hf : f.1 ∈ b.edges) :
      Function.update φ e (some c) f = some c₁ ∨ Function.update φ e (some c) f = some c₂ :=
    Classical.or_iff_not_imp_left.mpr fun h₁ => by
      by_contra h₂
      exact hbad ⟨f, hf, h₁, h₂⟩
  have he : e.1 ∈ b.edges := by
    by_contra h
    obtain ⟨f, hf, h₁, h₂⟩ := hshort b hb hlen c₁ c₂
    have hfe : f ≠ e := fun hfe => h (hfe ▸ hf)
    exact ((htwo f hf).imp (by simpa [Function.update_of_ne hfe] using h₁)
      (by simpa [Function.update_of_ne hfe] using h₂)).elim id id
  obtain ⟨u, v, huv⟩ : ∃ u v, e.1 = s(u, v) := by
    induction e.1 using Sym2.ind with | _ u v => exact ⟨u, v, rfl⟩
  obtain ⟨q, hq, hql, hqs, hsub⟩ := cycle_from_edge b hb (huv ▸ he)
  let t := q.tail
  have hte : e.1 = s(q.snd, u) := huv.trans (by rw [hqs, Sym2.eq_swap])
  have hcons := q.cons_tail_eq hq.not_nil
  have hedge : q.edges = e.1 :: t.edges := by
    conv_lhs => rw [← hcons]
    simp [t, huv, hqs]
  have hnodup := hq.isTrail.edges_nodup
  rw [hedge, List.nodup_cons] at hnodup
  have htl : t.length + 1 = b.length := by
    have h3 := hq.three_le_length
    dsimp [t]
    rw [SimpleGraph.Walk.length_tail]
    omega
  have ht2 : 2 ≤ t.length := by have := hb.three_le_length; omega
  have hecol : c = c₁ ∨ c = c₂ := by simpa using htwo e he
  obtain ⟨a, hpalette⟩ : ∃ a, ∀ f : G.edgeSet, f.1 ∈ t.edges →
      φ f = some a ∨ φ f = some c := by
    have hcol (f : G.edgeSet) (hf : f.1 ∈ t.edges) : φ f = some c₁ ∨ φ f = some c₂ := by
      have hfe : f ≠ e := fun h => hnodup.1 (h ▸ hf)
      simpa [Function.update_of_ne hfe] using
        htwo f (hsub _ (hedge ▸ List.mem_cons_of_mem _ hf))
    rcases hecol with rfl | rfl
    · exact ⟨c₂, fun f hf => (hcol f hf).symm⟩
    · exact ⟨c₁, hcol⟩
  have ⟨hev, halt⟩ := tail_alternates G φ t hq.isPath_tail ht2 e hte a c hproper hmiss hpalette
  have hJ : t.length + 1 ∈ p.J := by
    obtain ⟨i, hi⟩ := hev
    obtain ⟨j, hj⟩ := p.hg_even
    have h3 := hb.three_le_length
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨i, hi⟩⟩
  exact hpath hte t hq.isPath_tail hJ a (fun i => hmarked (halt i))

theorem markCertificate_implies_individuallyLegal (p : Params) (D : ℕ) (sMin : ℝ)
    (ω : TapeSpace G (p.Q D) p.R p.rLoc) (e : G.edgeSet) (k : ℕ) :
    let φ := partialColoringAt G p.J (tapePruned G p D ω) (tapeRaw G ω) (tapeKeep G ω) k
    MarkCertificate G p D sMin ω e → IsProperPartialColoring G φ →
    NoShortBichromaticCycle G p.g φ → φ e = none →
    (∃ C : Finset (Fin (p.Q D)), sMin * (p.Q D : ℝ) ≤ (C.card : ℝ) ∧
      ∀ c ∈ C, IndividuallyLegal G p.g φ e c) ∧
    sMin * ((commonMissingColors G φ e).card : ℝ) ≤
      (((commonMissingColors G φ e).filter (IndividuallyLegal G p.g φ e)).card : ℝ) := by
  intro φ ⟨C, hsize, hc⟩ hproper hshort _
  have hmark {f b} (h : φ f = some b) := partialColoringAt_eq_some_implies_tapeMark G p D ω k h
  have hlegal (c) (hc' : c ∈ C) : IndividuallyLegal G p.g φ e c := by
    apply legal_of_no_marked_path G p D ω φ e c (fun h => hmark h) hproper hshort
    · exact (mem_commonMissingColors G).mpr (fun f hf heq => (hc c hc').1 f hf (hmark heq))
    · exact (hc c hc').2
  refine ⟨⟨C, hsize, hlegal⟩, ?_⟩
  by_cases hpos : 0 ≤ sMin
  · have hcard : (commonMissingColors G φ e).card ≤ p.Q D := by
      simpa using Finset.card_le_univ (commonMissingColors G φ e)
    have hsub : C ⊆ (commonMissingColors G φ e).filter (IndividuallyLegal G p.g φ e) :=
      fun c h => Finset.mem_filter.mpr ⟨(hlegal c h).1, hlegal c h⟩
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) hpos).trans
      (hsize.trans (by exact_mod_cast Finset.card_le_card hsub))
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hpos) (Nat.cast_nonneg _)).trans
      (Nat.cast_nonneg _)

end Legality

noncomputable section LemmaLegal

private lemma rpow_ge_two_of_pow_le {r : ℝ} (hr : 0 < r) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D → (2 : ℝ) ≤ (D : ℝ) ^ r := by
  let m : ℕ := Nat.ceil (1 / r) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_gt : 1 / r < (m : ℝ) := by
    have h1 : 1 / r ≤ (Nat.ceil (1 / r) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / r) : ℝ) < (m : ℝ) := by
      dsimp [m]
      push_cast
      linarith
    exact lt_of_le_of_lt h1 h2
  have hmr : (1 : ℝ) / (m : ℝ) ≤ r := by
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
    rw [div_le_iff₀ hm_pos_r]
    have h := (div_lt_iff₀ hr).1 hm_gt
    linarith
  refine ⟨2 ^ m, Nat.one_le_pow _ _ (by omega), fun D hD => ?_⟩
  have h2m_le : (2 : ℝ) ^ m ≤ (D : ℝ) := by exact_mod_cast hD
  have h1_le_2m : (1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.one_le_pow m 2 (by omega)
  have h1_le_D : (1 : ℝ) ≤ (D : ℝ) := le_trans h1_le_2m h2m_le
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  calc
    (2 : ℝ) = ((2 : ℝ) ^ (m : ℕ)) ^ ((m : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
        mul_inv_cancel₀ hm_ne, Real.rpow_one]
    _ ≤ (D : ℝ) ^ ((m : ℝ)⁻¹) :=
      Real.rpow_le_rpow (by positivity) h2m_le (by positivity)
    _ ≤ (D : ℝ) ^ r := by
      rw [← one_div]
      exact Real.rpow_le_rpow_of_exponent_le h1_le_D hmr

private lemma poly_mul_exp_neg_le_exp_neg (C : ℝ) (hC : 0 < C) (M : ℕ)
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      C * (D : ℝ) ^ M * Real.exp (- (D : ℝ) ^ α) ≤ Real.exp (- (D : ℝ) ^ β) := by
  have hα : 0 < α := lt_trans hβ hβα
  let m : ℕ := Nat.ceil (((M : ℝ) + 1) / α) + 1
  have hm_ge : (M : ℝ) + 1 ≤ (m : ℝ) * α := by
    have h1 : ((M : ℝ) + 1) / α ≤ (m : ℝ) := by
      exact le_trans (Nat.le_ceil _) (by dsimp [m]; push_cast; linarith)
    exact (div_le_iff₀ hα).1 h1
  obtain ⟨D₁, hD₁_pos, hD₁⟩ := rpow_ge_two_of_pow_le (sub_pos.2 hβα)
  let D₂ : ℕ := max D₁ (Nat.ceil (C * (2 : ℝ) ^ m * (m.factorial : ℝ)) + 1)
  refine ⟨D₂, le_trans hD₁_pos (le_max_left _ _), fun D hD => ?_⟩
  have hD_D₁ : D₁ ≤ D := le_trans (le_max_left _ _) hD
  have hD_pos_nat : 1 ≤ D := le_trans hD₁_pos hD_D₁
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_pos_nat
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have h2_le_diff : (2 : ℝ) ≤ (D : ℝ) ^ (α - β) := hD₁ D hD_D₁
  have hexp_half : 2 * (D : ℝ) ^ β ≤ (D : ℝ) ^ α := by
    have hmul := mul_le_mul_of_nonneg_right h2_le_diff (Real.rpow_nonneg hD_pos.le β)
    have hsum : (D : ℝ) ^ (α - β) * (D : ℝ) ^ β = (D : ℝ) ^ α := by
      rw [← Real.rpow_add hD_pos]
      simp
    linarith
  have hexp_cmp : Real.exp (- (D : ℝ) ^ α / 2) ≤ Real.exp (- (D : ℝ) ^ β) :=
    Real.exp_le_exp.2 (by linarith)
  have hseries : ((D : ℝ) ^ α / 2) ^ m / (m.factorial : ℝ) ≤ Real.exp ((D : ℝ) ^ α / 2) := by
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_self m)
    exact (Finset.single_le_sum (f := fun i => ((D : ℝ) ^ α / 2) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem).trans
      (Real.sum_le_exp_of_nonneg (by positivity) (m + 1))
  have hD_ma : (D : ℝ) ^ M * (D : ℝ) ≤ ((D : ℝ) ^ α) ^ m := by
    calc
      (D : ℝ) ^ M * (D : ℝ) = (D : ℝ) ^ ((M : ℝ) + 1) := by
        rw [Real.rpow_add_one hD_pos.ne', Real.rpow_natCast]
      _ ≤ (D : ℝ) ^ ((m : ℝ) * α) := Real.rpow_le_rpow_of_exponent_le hD_ge1 hm_ge
      _ = ((D : ℝ) ^ α) ^ m := by
        rw [mul_comm, Real.rpow_mul hD_pos.le, Real.rpow_natCast]
  have hbound_exp : Real.exp (- (D : ℝ) ^ α / 2) ≤
      (2 : ℝ) ^ m * (m.factorial : ℝ) / ((D : ℝ) ^ α) ^ m := by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos m)
    have hpow_pos : (0 : ℝ) < ((D : ℝ) ^ α) ^ m := pow_pos (Real.rpow_pos_of_pos hD_pos α) m
    have hrew : ((D : ℝ) ^ α / 2) ^ m / (m.factorial : ℝ) =
        ((D : ℝ) ^ α) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)) := by
      rw [div_pow, div_div]
    rw [hrew] at hseries
    have hinv : Real.exp (- (D : ℝ) ^ α / 2) = (Real.exp ((D : ℝ) ^ α / 2))⁻¹ := by
      rw [neg_div, Real.exp_neg]
    rw [hinv]
    calc
      (Real.exp ((D : ℝ) ^ α / 2))⁻¹ ≤
          (((D : ℝ) ^ α) ^ m / ((2 : ℝ) ^ m * (m.factorial : ℝ)))⁻¹ :=
        inv_anti₀ (div_pos hpow_pos (by positivity)) hseries
      _ = (2 : ℝ) ^ m * (m.factorial : ℝ) / ((D : ℝ) ^ α) ^ m := by
        rw [inv_div]
  have hD_ceil : C * (2 : ℝ) ^ m * (m.factorial : ℝ) ≤ (D : ℝ) := by
    have h1 : Nat.ceil (C * (2 : ℝ) ^ m * (m.factorial : ℝ)) + 1 ≤ D :=
      le_trans (le_max_right _ _) hD
    have h2 : C * (2 : ℝ) ^ m * (m.factorial : ℝ) ≤
        (Nat.ceil (C * (2 : ℝ) ^ m * (m.factorial : ℝ)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (C * (2 : ℝ) ^ m * (m.factorial : ℝ)) : ℝ) ≤ (D : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (C * (2 : ℝ) ^ m * (m.factorial : ℝ)) ≤ D)
    exact le_trans h2 h3
  have hkill : C * (D : ℝ) ^ M * Real.exp (- (D : ℝ) ^ α / 2) ≤ 1 := by
    calc
      C * (D : ℝ) ^ M * Real.exp (- (D : ℝ) ^ α / 2)
        ≤ C * (D : ℝ) ^ M * ((2 : ℝ) ^ m * (m.factorial : ℝ) / ((D : ℝ) ^ α) ^ m) :=
          mul_le_mul_of_nonneg_left hbound_exp (by positivity)
      _ = (C * (2 : ℝ) ^ m * (m.factorial : ℝ)) * ((D : ℝ) ^ M / ((D : ℝ) ^ α) ^ m) := by ring
      _ ≤ (D : ℝ) * ((D : ℝ) ^ M / ((D : ℝ) ^ α) ^ m) :=
          mul_le_mul_of_nonneg_right hD_ceil (by positivity)
      _ = ((D : ℝ) ^ M * (D : ℝ)) / ((D : ℝ) ^ α) ^ m := by ring
      _ ≤ ((D : ℝ) ^ α) ^ m / ((D : ℝ) ^ α) ^ m :=
          div_le_div_of_nonneg_right hD_ma (by positivity)
      _ = 1 := div_self (pow_pos (Real.rpow_pos_of_pos hD_pos α) m).ne'
  have hsplit : Real.exp (- (D : ℝ) ^ α) =
      Real.exp (- (D : ℝ) ^ α / 2) * Real.exp (- (D : ℝ) ^ α / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  calc
    C * (D : ℝ) ^ M * (Real.exp (- (D : ℝ) ^ α / 2) * Real.exp (- (D : ℝ) ^ α / 2))
      = (C * (D : ℝ) ^ M * Real.exp (- (D : ℝ) ^ α / 2)) * Real.exp (- (D : ℝ) ^ α / 2) := by ring
    _ ≤ 1 * Real.exp (- (D : ℝ) ^ α / 2) :=
        mul_le_mul_of_nonneg_right hkill (Real.exp_pos _).le
    _ = Real.exp (- (D : ℝ) ^ α / 2) := one_mul _
    _ ≤ Real.exp (- (D : ℝ) ^ β) := hexp_cmp

private lemma poly_mul_rpow_le_exp_neg (C : ℝ) (hC : 0 < C) (M : ℕ) (K : ℝ) (hK : 0 ≤ K)
    {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ D : ℕ, D₀ ≤ D →
      C * (D : ℝ) ^ M * (Real.exp 1 * K / (D : ℝ) ^ α) ^ ((D : ℝ) ^ α) ≤
        Real.exp (- (D : ℝ) ^ β) := by
  have hα : 0 < α := lt_trans hβ hβα
  obtain ⟨D₁, hD₁_pos, hD₁⟩ := rpow_ge_two_of_pow_le hα
  let T : ℝ := Real.exp 2 * K + 1
  have hT_pos : 0 < T := by dsimp [T]; positivity
  obtain ⟨D₂, hD₂_pos, hD₂⟩ := poly_mul_exp_neg_le_exp_neg C hC M hβ hβα
  -- Pick D₃ large enough that (D : ℝ) ^ α ≥ T
  let m : ℕ := Nat.ceil (1 / α) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_gt : 1 / α < (m : ℝ) := by
    have h1 : 1 / α ≤ (Nat.ceil (1 / α) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (1 / α) : ℝ) < (m : ℝ) := by dsimp [m]; push_cast; linarith
    exact lt_of_le_of_lt h1 h2
  have hmr : (1 : ℝ) / (m : ℝ) ≤ α := by
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm_pos
    rw [div_le_iff₀ hm_pos_r]
    linarith [(div_lt_iff₀ hα).1 hm_gt]
  let D₃ : ℕ := Nat.ceil T ^ m + 1
  refine ⟨max D₂ (max D₁ D₃), le_trans hD₂_pos (le_max_left _ _), fun D hD => ?_⟩
  have hD_D₂ : D₂ ≤ D := le_trans (le_max_left _ _) hD
  have hD_D₃ : D₃ ≤ D := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hD)
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (le_trans hD₂_pos hD_D₂)
  have hT_pow : T ^ m ≤ (D : ℝ) := by
    have h1 : (Nat.ceil T) ^ m ≤ D := by dsimp [D₃] at hD_D₃; omega
    have h2 : T ^ m ≤ ((Nat.ceil T : ℕ) : ℝ) ^ m := pow_le_pow_left₀ hT_pos.le (Nat.le_ceil T) m
    have h3 : ((Nat.ceil T : ℕ) : ℝ) ^ m ≤ (D : ℝ) := by exact_mod_cast h1
    exact le_trans h2 h3
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm_pos.ne'
  have hT_le_rpow : T ≤ (D : ℝ) ^ α := by
    calc
      T = (T ^ m) ^ ((m : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast T m, ← Real.rpow_mul hT_pos.le, mul_inv_cancel₀ hm_ne, Real.rpow_one]
      _ ≤ (D : ℝ) ^ ((m : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT_pow (by positivity)
      _ ≤ (D : ℝ) ^ α := by rw [← one_div]; exact Real.rpow_le_rpow_of_exponent_le hD_ge1 hmr
  have hDa_pos : 0 < (D : ℝ) ^ α := Real.rpow_pos_of_pos (by linarith) _
  have hbase : Real.exp 1 * K / (D : ℝ) ^ α ≤ Real.exp (-1) := by
    rw [div_le_iff₀ hDa_pos]
    calc
      Real.exp 1 * K = Real.exp (-1) * (Real.exp 2 * K) := by
        rw [← mul_assoc, ← Real.exp_add]
        norm_num
      _ ≤ Real.exp (-1) * T := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        dsimp [T]; linarith
      _ ≤ Real.exp (-1) * (D : ℝ) ^ α := mul_le_mul_of_nonneg_left hT_le_rpow (Real.exp_pos _).le
  have hrpow : (Real.exp 1 * K / (D : ℝ) ^ α) ^ ((D : ℝ) ^ α) ≤ Real.exp (- (D : ℝ) ^ α) := by
    calc
      (Real.exp 1 * K / (D : ℝ) ^ α) ^ ((D : ℝ) ^ α)
        ≤ (Real.exp (-1)) ^ ((D : ℝ) ^ α) :=
          Real.rpow_le_rpow (by positivity) hbase hDa_pos.le
      _ = Real.exp (-1 * (D : ℝ) ^ α) := by
          rw [Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]
      _ = Real.exp (- (D : ℝ) ^ α) := by ring_nf
  calc
    C * (D : ℝ) ^ M * (Real.exp 1 * K / (D : ℝ) ^ α) ^ ((D : ℝ) ^ α)
      ≤ C * (D : ℝ) ^ M * Real.exp (- (D : ℝ) ^ α) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)
    _ ≤ Real.exp (- (D : ℝ) ^ β) := hD₂ D hD_D₂

noncomputable def legalS0 (p : Params) : ℝ :=
  Real.exp (-4 * ∑ j ∈ p.J, (1 + (p.K : ℝ)) ^ (j / 2) * (p.K : ℝ) ^ (j / 2 - 1))

noncomputable def legalSMin (p : Params) : ℝ :=
  legalS0 p * Real.exp (-4 * (p.K : ℝ)) / 4

noncomputable def legalSigma (p : Params) : ℝ :=
  1 / (8 * (p.g : ℝ))

noncomputable def legalKappa (p : Params) : ℝ :=
  min (legalSigma p / 4) (1 / 4)

lemma legalS0_pos (p : Params) : 0 < legalS0 p := Real.exp_pos _

lemma legalSMin_pos (p : Params) : 0 < legalSMin p := by
  unfold legalSMin
  have h1 : 0 < legalS0 p := legalS0_pos p
  have h2 : 0 < Real.exp (-4 * (p.K : ℝ)) := Real.exp_pos _
  positivity

lemma legalSigma_pos (p : Params) : 0 < legalSigma p := by
  unfold legalSigma
  have hg : (0 : ℝ) < (p.g : ℝ) := by exact_mod_cast (by have := p.hg_ge; omega : 0 < p.g)
  positivity

lemma legalKappa_pos (p : Params) : 0 < legalKappa p := by
  unfold legalKappa
  exact lt_min (div_pos (legalSigma_pos p) (by norm_num)) (by norm_num)

private lemma exists_edge_endpoints {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) :
    ∃ u v : Fin n, e.1 = s(u, v) := by
  rcases e with ⟨z, _⟩
  induction z using Sym2.ind with
  | _ u v => exact ⟨u, v, rfl⟩

private noncomputable def dirEdge1 {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) : Fin n :=
  (exists_edge_endpoints G e).choose

private noncomputable def dirEdge2 {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) : Fin n :=
  (exists_edge_endpoints G e).choose_spec.choose

private lemma dirEdge_eq {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) :
    e.1 = s(dirEdge1 G e, dirEdge2 G e) :=
  (exists_edge_endpoints G e).choose_spec.choose_spec

private lemma dirEdge_adj {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) :
    G.Adj (dirEdge1 G e) (dirEdge2 G e) := by
  rw [← G.mem_edgeSet, ← dirEdge_eq G e]
  exact e.2

private def incidentEdgesOf {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : G.edgeSet) :
    Finset G.edgeSet :=
  Finset.univ.filter fun e' => ∃ v : Fin n, v ∈ (e : Sym2 (Fin n)) ∧ v ∈ (e' : Sym2 (Fin n))

private lemma exists_other_ep {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) (e' : G.edgeSet)
    (hu : u ∈ (e' : Sym2 (Fin n))) : ∃ w : Fin n, G.Adj u w ∧ (e' : Sym2 (Fin n)) = s(u, w) := by
  rcases e' with ⟨z, hz⟩
  induction z using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff] at hu
    rcases hu with rfl | rfl
    · exact ⟨b, G.mem_edgeSet.1 hz, rfl⟩
    · exact ⟨a, (G.mem_edgeSet.1 hz).symm, Sym2.eq_swap⟩

private lemma card_edges_at_v_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u : Fin n) {D : ℕ} (hdeg : G.maxDegree ≤ D) :
    (Finset.univ.filter fun e' : G.edgeSet => u ∈ (e' : Sym2 (Fin n))).card ≤ D := by
  let f : G.edgeSet → Fin n := fun e' =>
    if h : u ∈ (e' : Sym2 (Fin n)) then (exists_other_ep G u e' h).choose else u
  have hinj : Set.InjOn f (Finset.univ.filter fun e' : G.edgeSet => u ∈ (e' : Sym2 (Fin n))) := by
    intro e₁ he₁ e₂ he₂ hfeq
    rw [Finset.mem_coe, Finset.mem_filter] at he₁ he₂
    have h₁ : u ∈ (e₁ : Sym2 (Fin n)) := he₁.2
    have h₂ : u ∈ (e₂ : Sym2 (Fin n)) := he₂.2
    have hsp₁ := (exists_other_ep G u e₁ h₁).choose_spec.2
    have hsp₂ := (exists_other_ep G u e₂ h₂).choose_spec.2
    have hf₁ : f e₁ = (exists_other_ep G u e₁ h₁).choose := dif_pos h₁
    have hf₂ : f e₂ = (exists_other_ep G u e₂ h₂).choose := dif_pos h₂
    rw [hf₁, hf₂] at hfeq
    exact Subtype.ext (by rw [hsp₁, hsp₂, hfeq])
  have hmaps : Set.MapsTo f (Finset.univ.filter fun e' : G.edgeSet => u ∈ (e' : Sym2 (Fin n)))
      (G.neighborFinset u) := by
    intro e' he'
    rw [Finset.mem_coe, Finset.mem_filter] at he'
    have hu : u ∈ (e' : Sym2 (Fin n)) := he'.2
    have hadj := (exists_other_ep G u e' hu).choose_spec.1
    have hfeq : f e' = (exists_other_ep G u e' hu).choose := dif_pos hu
    rw [Finset.mem_coe, G.mem_neighborFinset, hfeq]
    exact hadj
  calc
    (Finset.univ.filter fun e' : G.edgeSet => u ∈ (e' : Sym2 (Fin n))).card
      ≤ (G.neighborFinset u).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = G.degree u := G.card_neighborFinset_eq_degree u
    _ ≤ D := le_trans (G.degree_le_maxDegree u) hdeg

private lemma card_incidentEdgesOf_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : G.edgeSet) {D : ℕ} (hdeg : G.maxDegree ≤ D) :
    (incidentEdgesOf G e).card ≤ 2 * D := by
  have hsub : incidentEdgesOf G e ⊆
      (Finset.univ.filter fun e' : G.edgeSet => dirEdge1 G e ∈ (e' : Sym2 (Fin n))) ∪
      (Finset.univ.filter fun e' : G.edgeSet => dirEdge2 G e ∈ (e' : Sym2 (Fin n))) := by
    intro e' he'
    rw [incidentEdgesOf, Finset.mem_filter] at he'
    rcases he'.2 with ⟨v, hve, hve'⟩
    rw [dirEdge_eq G e, Sym2.mem_iff] at hve
    rcases hve with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hve'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hve'⟩)
  calc
    (incidentEdgesOf G e).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ D + D := Nat.add_le_add (card_edges_at_v_le G _ hdeg) (card_edges_at_v_le G _ hdeg)
    _ = 2 * D := by ring

private def PathVec {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (m : ℕ) :=
  { f : Fin (m + 1) → Fin n //
    f 0 = u ∧ f ⟨m, Nat.lt_succ_self m⟩ = v ∧
    Function.Injective f ∧ ∀ i : Fin m, G.Adj (f i.castSucc) (f i.succ) }

private def pathVecEdge {n m : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (f : PathVec G u v m) (i : Fin m) : G.edgeSet :=
  ⟨s(f.1 i.castSucc, f.1 i.succ), G.mem_edgeSet.2 (f.2.2.2.2 i)⟩

private lemma pathVecEdge_inj {n m : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n}
    (f : PathVec G u v m) : Function.Injective (pathVecEdge f) := by
  intro i j hij
  have hsym := congrArg Subtype.val hij
  change s(f.1 i.castSucc, f.1 i.succ) = s(f.1 j.castSucc, f.1 j.succ) at hsym
  rw [Sym2.eq_iff] at hsym
  rcases hsym with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have := congrArg Fin.val (f.2.2.2.1 h1)
    exact Fin.ext (by simpa using this)
  · have hi := congrArg Fin.val (f.2.2.2.1 h1)
    have hj := congrArg Fin.val (f.2.2.2.1 h2)
    simp only [Fin.coe_castSucc, Fin.val_succ] at hi hj
    omega

private lemma pathVecEdge_odd_not_mem_inc {n h : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (e : G.edgeSet) (he : e.1 = s(dirEdge1 G e, dirEdge2 G e)) (hh : 2 ≤ h)
    (f : PathVec G (dirEdge1 G e) (dirEdge2 G e) (2 * h - 1))
    (i : Fin (2 * h - 1)) (hodd : i.1 % 2 = 1) :
    pathVecEdge f i ∉ incidentEdgesOf G e := by
  intro hmem
  rw [incidentEdgesOf, Finset.mem_filter] at hmem
  rcases hmem.2 with ⟨x, hx1, hx2⟩
  rw [he, Sym2.mem_iff] at hx1
  change x ∈ s(f.1 i.castSucc, f.1 i.succ) at hx2
  rw [Sym2.mem_iff] at hx2
  have hi_ge : 1 ≤ i.1 := by omega
  have hi_lt : i.1 + 1 < 2 * h - 1 := by omega
  rcases hx1 with rfl | rfl
  · rcases hx2 with hx | hx
    · have H := congrArg Fin.val (f.2.2.2.1 (f.2.1.trans hx))
      simp only [Fin.val_zero, Fin.coe_castSucc] at H
      omega
    · have H := congrArg Fin.val (f.2.2.2.1 (f.2.1.trans hx))
      simp only [Fin.val_zero, Fin.val_succ] at H
      omega
  · rcases hx2 with hx | hx
    · have H := congrArg Fin.val (f.2.2.2.1 (f.2.2.1.trans hx))
      change 2*h-1 = i.val at H
      omega
    · have H := congrArg Fin.val (f.2.2.2.1 (f.2.2.1.trans hx))
      change 2*h-1 = i.val+1 at H
      omega

private noncomputable instance {n m : ℕ} {G : SimpleGraph (Fin n)} {u v : Fin n} :
    Fintype (PathVec G u v m) := by unfold PathVec; infer_instance

private noncomputable def walk_to_pathVec {n m : ℕ} {G : SimpleGraph (Fin n)} {u v}
    (w : G.Walk u v) (hw : w.IsPath) (hl : w.length = m) : PathVec G u v m :=
  ⟨fun i => w.getVert i, by simp, by change w.getVert m = v; rw [← hl,w.getVert_length], fun i j hij =>
    Fin.ext (hw.getVert_injOn (by change i.val ≤ w.length; omega)
      (by change j.val ≤ w.length; omega) hij), fun i =>
    w.adj_getVert_succ (i := i.val) (by omega)⟩

private lemma pathVec_prefix_ball {n m : ℕ} {G : SimpleGraph (Fin n)} {u v}
    (f : PathVec G u v m) (i : ℕ) (hi : i ≤ m) :
    InVertexBall G u i (f.val ⟨i, by omega⟩) := by
  induction i with
  | zero => simpa [f.property.1] using (inVertexBall_self (G := G) u 0)
  | succ i ih =>
    obtain ⟨w, hw⟩ := ih (by omega)
    let j : Fin m := ⟨i, by omega⟩
    exact ⟨w.append (.cons (f.property.2.2.2 j) .nil), by simp; omega⟩

private def reversePathVec {n m : ℕ} {G : SimpleGraph (Fin n)} {u v}
    (f : PathVec G u v m) : PathVec G v u m :=
  ⟨fun i => f.1 i.rev, by dsimp only; rw [Fin.rev_zero]; exact f.2.2.1,
    by change f.1 (Fin.last m).rev = u; rw [Fin.rev_last]; exact f.2.1,
    f.2.2.2.1.comp Fin.rev_injective, fun i => by
      simpa only [Fin.rev_castSucc,Fin.rev_succ] using (f.2.2.2.2 i.rev).symm⟩

private lemma pathVecEdge_reverse {n m : ℕ} {G : SimpleGraph (Fin n)} {u v}
    (f : PathVec G u v m) (i : Fin m) :
    pathVecEdge (reversePathVec f) i = pathVecEdge f i.rev := by
  apply Subtype.ext
  change s(f.val i.castSucc.rev, f.val i.succ.rev) = s(f.val i.rev.castSucc, f.val i.rev.succ)
  rw [Fin.rev_castSucc, Fin.rev_succ, Sym2.eq_swap]

private abbrev EP {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) (h : ℕ) :=
  PathVec G (dirEdge1 G e) (dirEdge2 G e) (2*h-1)

private lemma certificate_of_vec {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Params) (D : ℕ) (s : ℝ) (e : G.edgeSet) (z : MarkSpace G (p.Q D))
    (C : Finset (Fin (p.Q D))) (hC : s * (p.Q D : ℝ) ≤ C.card)
    (hi : ∀ c ∈ C, ∀ f ∈ incidentEdgesOf G e, z (f,c) ≠ true)
    (hp : ∀ c ∈ C, ∀ j ∈ p.J, ∀ f : EP G e (j/2), ∀ a,
      ¬ ∀ i, z (pathVecEdge f i, if i.val % 2 = 0 then a else c) = true) :
    MarkCertificateOnMarks G p D s z e := by
  refine ⟨C,hC,fun c hc => ⟨fun f hf => hi c hc f (Finset.mem_filter.mpr ⟨by simp,hf⟩), ?_⟩⟩
  intro u v huv w hw hj a hall
  let j := w.length+1
  have hj' : j ∈ p.J := hj
  obtain ⟨jj, heven⟩ := (Finset.mem_filter.mp hj').2
  have hlen : w.length = 2*(j/2)-1 := by change w.length+1 = jj+jj at heven; dsimp [j]; omega
  let f := walk_to_pathVec w hw hlen
  have hf (i : Fin (2*(j/2)-1)) :
      z (pathVecEdge f i, if i.val % 2 = 0 then a else c) = true := by
    let t : Fin w.edges.length := ⟨i.val, by simpa only [w.length_edges, ← hlen] using i.isLt⟩
    have heq : pathVecEdge f i = walkEdge w t.val t.isLt := by
      apply Subtype.ext
      rw [walkEdge_val]
      rfl
    rw [heq]
    exact hall t
  rcases Sym2.eq_iff.mp (huv.symm.trans (dirEdge_eq G e)) with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · subst u; subst v
    exact hp c hc j hj' f a hf
  · subst u; subst v
    apply hp c hc j hj' (reversePathVec f) a
    intro i
    rw [pathVecEdge_reverse]
    have hpar : i.rev.val % 2 = i.val % 2 := by simp only [Fin.rev]; omega
    simpa only [hpar] using hf i.rev

/- The internal vertex at position i+1 is recovered from its preceding edge,
except for the last internal vertex, recovered from the terminal edge. -/
private def stepIndex {m : ℕ} (i : Fin (m-1)) : Fin m :=
  ⟨if i.val+2 = m then i.val+1 else i.val, by split <;> omega⟩

private def parentIndex {m : ℕ} (i : Fin (m-1)) : Fin (m+1) :=
  ⟨if i.val+2 = m then m else i.val, by split <;> omega⟩

private lemma stepEdge_val {n m : ℕ} {G : SimpleGraph (Fin n)} {u v}
    (f : PathVec G u v m) (i : Fin (m-1)) :
    (pathVecEdge f (stepIndex i)).1 =
      s(f.1 (parentIndex i), f.1 ⟨i.val+1, by omega⟩) := by
  by_cases h : i.val+2 = m
  · have h₁ : (stepIndex i).castSucc = (⟨i.val+1, by omega⟩ : Fin (m+1)) :=
      Fin.ext (by simp [stepIndex,h])
    have h₂ : (stepIndex i).succ = parentIndex i := Fin.ext (by simp [stepIndex,parentIndex,h])
    simp only [pathVecEdge, h₁, h₂, Sym2.eq_swap]
  · have h₁ : (stepIndex i).castSucc = parentIndex i :=
      Fin.ext (by simp [stepIndex,parentIndex,h])
    have h₂ : (stepIndex i).succ = (⟨i.val+1, by omega⟩ : Fin (m+1)) :=
      Fin.ext (by simp [stepIndex,h])
    simp only [pathVecEdge,h₁,h₂]

private noncomputable def edgeRank {E : Type*} (S : Finset E) (x : E) (hx : x ∈ S) : ℕ :=
  (Fintype.equivFin S ⟨x,hx⟩).val

private lemma edgeRank_lt {E : Type*} (S : Finset E) (x : E) (hx : x ∈ S) :
    edgeRank S x hx < S.card := by
  simpa only [edgeRank, Fintype.card_coe] using (Fintype.equivFin S ⟨x,hx⟩).isLt

private lemma edgeRank_inj {E : Type*} {S T : Finset E} {x y : E} {hx : x ∈ S} {hy : y ∈ T}
    (hst : S = T) (hr : edgeRank S x hx = edgeRank T y hy) : x = y := by
  subst T
  have he : (⟨x,hx⟩ : S) = ⟨y,hy⟩ := (Fintype.equivFin S).injective (Fin.ext hr)
  exact congrArg Subtype.val he

private lemma card_pathVec_choices {n m : ℕ} {G : SimpleGraph (Fin n)} {u v}
    (S : Finset (PathVec G u v m)) (choices : Fin (m-1) → Fin n → Finset G.edgeSet)
    (cap : Fin (m-1) → ℕ)
    (hmem : ∀ f ∈ S, ∀ i, pathVecEdge f (stepIndex i) ∈ choices i (f.1 (parentIndex i)))
    (hcap : ∀ f ∈ S, ∀ i, (choices i (f.1 (parentIndex i))).card ≤ cap i) :
    S.card ≤ ∏ i, cap i := by
  let code (f : S) (i : Fin (m-1)) : Fin (cap i) :=
    ⟨edgeRank _ _ (hmem f.val f.property i), lt_of_lt_of_le
      (edgeRank_lt _ _ (hmem f.val f.property i))
      (hcap f.val f.property i)⟩
  suffices Function.Injective code by
    simpa using Fintype.card_le_of_injective code this
  intro f g hfg
  have hv : ∀ t (ht : t ≤ m), f.val.val ⟨t,by omega⟩ = g.val.val ⟨t,by omega⟩ := by
    intro t ht
    induction t with
    | zero => exact f.val.property.1.trans g.val.property.1.symm
    | succ t ih =>
      by_cases he : t+1 = m
      · subst m
        exact f.val.property.2.1.trans g.val.property.2.1.symm
      let i : Fin (m-1) := ⟨t,by omega⟩
      have hp : f.val.val (parentIndex i) = g.val.val (parentIndex i) := by
        by_cases h : t+2 = m
        · simpa [parentIndex,i,h] using f.val.property.2.1.trans g.val.property.2.1.symm
        · simpa [parentIndex,i,h] using ih (by omega)
      have hr := congrArg Fin.val (congrFun hfg i)
      have hed : pathVecEdge f.val (stepIndex i) = pathVecEdge g.val (stepIndex i) :=
        edgeRank_inj (hx := hmem f.val f.property i) (hy := hmem g.val g.property i)
          (congrArg (choices i) hp) hr
      have hvv := congrArg Subtype.val hed
      simp only [stepEdge_val, hp] at hvv
      rcases Sym2.eq_iff.mp hvv with ⟨_,h⟩ | ⟨h₁,h₂⟩
      · exact h
      · exact h₂.trans h₁
  exact Subtype.ext (Subtype.ext (funext fun i => hv i.val (by omega)))

private def atVertex {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) : Finset G.edgeSet :=
  Finset.univ.filter (fun f => x ∈ f.val)

private lemma stepEdge_mem {n m : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {u v}
    (f : PathVec G u v m) (i : Fin (m-1)) :
    pathVecEdge f (stepIndex i) ∈ atVertex G (f.val (parentIndex i)) := by
  simp [atVertex,stepEdge_val]

private lemma card_pathVec_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D m : ℕ} (hdeg : G.maxDegree ≤ D) (u v : Fin n) (_hm : 1 ≤ m) :
    Fintype.card (PathVec G u v m) ≤ D^(m-1) := by
  simpa using card_pathVec_choices (Finset.univ : Finset (PathVec G u v m))
    (fun _ => atVertex G) (fun _ => D) (fun f _ => stepEdge_mem f)
    (fun f _ i => card_edges_at_v_le G _ hdeg)

private def colorEdge {E : Type*} {Q : ℕ} (a : Fin Q) : E ↪ E × Fin Q :=
  ⟨fun f => (f,a), fun _ _ h => congrArg Prod.fst h⟩

private def evenStep {h : ℕ} (i : Fin h) : Fin (2*h-1) := ⟨2*i.val, by omega⟩
private def oddStep {h : ℕ} (i : Fin (h-1)) : Fin (2*h-1) := ⟨2*i.val+1, by omega⟩

private noncomputable def pins {n m k Q : ℕ} {G : SimpleGraph (Fin n)} {u v}
    (f : PathVec G u v m) (a : Fin Q) (i : Fin k → Fin m) : Finset (Assign G Q) :=
  Finset.univ.image (fun j => (pathVecEdge f (i j),a))

private lemma pins_card {n m k Q : ℕ} {G : SimpleGraph (Fin n)} {u v}
    (f : PathVec G u v m) (a : Fin Q) {i : Fin k → Fin m} (hi : Function.Injective i) :
    (pins f a i).card = k := by
  have hf : Function.Injective (fun j : Fin k => (pathVecEdge f (i j),a)) :=
    fun _ _ h => hi (pathVecEdge_inj f (congrArg Prod.fst h))
  simp only [pins,Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]

private lemma evenStep_inj {h : ℕ} : Function.Injective (@evenStep h) := by
  intro i j hij
  have hh := congrArg Fin.val hij
  exact Fin.ext (by dsimp [evenStep] at hh; omega)

private lemma oddStep_inj {h : ℕ} : Function.Injective (@oddStep h) := by
  intro i j hij
  have hh := congrArg Fin.val hij
  exact Fin.ext (by dsimp [oddStep] at hh; omega)

private noncomputable def oddPaths {n Q : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet)
    (h : ℕ) (a : Fin Q) (z : MarkSpace G Q) : Finset (EP G e h) :=
  Finset.univ.filter fun f => ∀ i : Fin h, z (pathVecEdge f (evenStep i),a) = true

private lemma mem_oddPaths {n Q h : ℕ} {G : SimpleGraph (Fin n)} {e : G.edgeSet}
    {a : Fin Q} {z : MarkSpace G Q} {f : EP G e h} :
    f ∈ oddPaths G e h a z ↔ ∀ i : Fin h, z (pathVecEdge f (evenStep i),a) = true := by
  simp only [oddPaths, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma oddPaths_congr {n Q h : ℕ} {G : SimpleGraph (Fin n)} {e : G.edgeSet}
    {a : Fin Q} {x y : MarkSpace G Q} (heq : ∀ f, x (f,a) = y (f,a)) :
    oddPaths G e h a x = oddPaths G e h a y := by
  ext f
  simp only [mem_oddPaths,heq]

private lemma all_bits_prob {I : Type*} [Fintype I] [DecidableEq I] (S : Finset I)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (b : Bool) :
    (constBernoulliProd q hq hq').probOf {z | ∀ i ∈ S, z i = b} =
      ((FinDist.bernoulli q hq hq').prob b)^S.card := by
  let d := fun _ : I => FinDist.bernoulli q hq hq'
  have hE : {z : I → Bool | ∀ i ∈ S, z i = b} =
      ⋂ i ∈ S, {z : I → Bool | z i ∈ ({b} : Set Bool)} := by ext z; simp
  rw [hE]
  change (prodDist d).probOf _ = _
  rw [prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint d S
    (fun i => {z : I → Bool | z i ∈ ({b} : Set Bool)}) (fun i => {i})
    (fun i _ x y h => by
      change x i ∈ ({b} : Set Bool) ↔ y i ∈ ({b} : Set Bool)
      rw [h i (by simp)])
    (fun i _ j _ hij => Finset.disjoint_singleton.mpr hij)]
  simp only [prodDist_probOf_coord]
  cases b <;> simp [d]

private lemma expect_card_filter {Ω A : Type*} [Fintype Ω] (μ : FinDist Ω)
    (S : Finset A) (E : A → Set Ω) :
    μ.expect (fun z => ((S.filter fun a => z ∈ E a).card : ℝ)) =
    ∑ a ∈ S, μ.probOf (E a) := by
  have h (z : Ω) : ((S.filter fun a => z ∈ E a).card : ℝ) =
      ∑ a ∈ S, FinDist.ind (E a) z := by simp [FinDist.ind,Finset.sum_boole]
  simp_rw [h]
  rw [μ.expect_sum]
  simp only [μ.expect_ind]

private lemma D_mul_markRate_le (p : Params) {D : ℕ} (hD : 1 ≤ D) :
    (D : ℝ) * ((p.K : ℝ)/(p.Q D : ℝ)) ≤ p.K := by
  have hQ := (Nat.cast_pos (α := ℝ)).mpr (p.Q_pos (by omega : 0 < D))
  calc
    _ ≤ (p.Q D : ℝ) * ((p.K : ℝ)/(p.Q D : ℝ)) :=
      mul_le_mul_of_nonneg_right (p.D_le_Q D) (by positivity)
    _ = _ := by field_simp

private lemma expect_oddPaths_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : G.edgeSet) (p : Params) {D h : ℕ} (hD : 1 ≤ D) (hd : G.maxDegree ≤ D)
    (hh : 2 ≤ h) (a : Fin (p.Q D)) (hq : 0 ≤ (p.K : ℝ)/(p.Q D : ℝ)) (hq' : (p.K : ℝ)/(p.Q D : ℝ) ≤ 1) :
    (constBernoulliProd _ hq hq').expect (fun z => ((oddPaths G e h a z).card : ℝ)) ≤
      (D : ℝ)^(h-2) * (p.K : ℝ)^h := by
  let q := (p.K : ℝ)/(p.Q D : ℝ)
  let μ : FinDist (MarkSpace G (p.Q D)) := constBernoulliProd q hq hq'
  let E (f : EP G e h) : Set (MarkSpace G (p.Q D)) :=
    {z | ∀ i : Fin h, z (pathVecEdge f (evenStep i),a) = true}
  have hp (f : EP G e h) : μ.probOf (E f) = q^h := by
    have he : E f = {z | ∀ i ∈ pins f a evenStep, z i = true} := by ext z; simp [E,pins]
    rw [he,all_bits_prob,pins_card f a evenStep_inj] <;> rfl
  change μ.expect (fun z => ((Finset.univ.filter fun f => z ∈ E f).card : ℝ)) ≤ _
  have hexp : μ.expect (fun z => ((Finset.univ.filter fun f => z ∈ E f).card : ℝ)) =
      ∑ f : EP G e h, μ.probOf (E f) := by
    convert expect_card_filter μ (Finset.univ : Finset (EP G e h)) E
  rw [hexp]
  simp only [hp,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hcard := card_pathVec_le G hd (dirEdge1 G e) (dirEdge2 G e) (m := 2*h-1) (by omega)
  have hr : (Fintype.card (EP G e h) : ℝ) ≤ (D : ℝ)^((h-2)+h) := by
    rw [show h-2+h = 2*h-1-1 by omega]; exact_mod_cast hcard
  calc
    _ ≤ (D : ℝ)^((h-2)+h)*q^h := mul_le_mul_of_nonneg_right hr (pow_nonneg hq h)
    _ = (D : ℝ)^(h-2) * ((D : ℝ)*q)^h := by rw [pow_add,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hq) (D_mul_markRate_le p hD) h) (by positivity)

private def BadDeg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : Params) (D : ℕ) (e : G.edgeSet) :
    Set (MarkSpace G (p.Q D)) :=
  {z | ∃ x ∈ inVertexBallFinset G (dirEdge1 G e) p.g, ∃ a : Fin (p.Q D),
    (D : ℝ)^legalSigma p < (((atVertex G x).filter fun f => z (f,a) = true).card : ℝ)}

private lemma degree_tail {n Q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (x : Fin n) (a : Fin Q)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (M b : ℝ)
    (hM : ((atVertex G x).card : ℝ)*q ≤ M) (hM0 : 0 ≤ M) (hb : 0 < b) :
    (constBernoulliProd q hq hq').probOf
      {z | b < (((atVertex G x).filter fun f => z (f,a) = true).card : ℝ)} ≤
      (Real.exp 1*M/b)^b := by
  let S := (atVertex G x).map (colorEdge a)
  let μ : FinDist (MarkSpace G Q) := constBernoulliProd q hq hq'
  let X (i : Assign G Q) (z : MarkSpace G Q) := cond (z i) (1 : ℝ) 0
  have hind := MutuallyIndepVars.of_coords (fun _ : Assign G Q => FinDist.bernoulli q hq hq')
    S (fun _ b => cond b (1 : ℝ) 0)
  have hX (i : Assign G Q) : μ.expect (X i) = q :=
    expect_boolIndicator_bernoulliProd (fun _ => q) (fun _ => hq) (fun _ => hq') i
  have hc (z : MarkSpace G Q) : ∑ i ∈ S, X i z =
      (((atVertex G x).filter fun f => z (f,a) = true).card : ℝ) := by
    rw [show (∑ i ∈ S, X i z) = boolCount (atVertex G x) (fun f => z (f,a)) by
      simp [S,X,colorEdge,boolCount]
      rw [Finset.filter_map, Finset.card_map]
      congr 1]
    exact boolCount_eq_card _ _
  have hm : ∑ i ∈ S, μ.expect (X i) ≤ M := by simpa only [hX,Finset.sum_const,
    nsmul_eq_mul,S,Finset.card_map] using hM
  have H := chernoff_upper_rpow_lt μ S (X := X) hind
    (fun i _ z => by dsimp [X]; cases z i <;> norm_num)
    (fun i _ z => by dsimp [X]; cases z i <;> norm_num) hm hM0 hb
  refine (μ.probOf_mono ?_).trans H
  intro z hz
  change b < ∑ i ∈ S, X i z
  rwa [hc]

private lemma prob_badDeg_le (p : Params) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ D ≥ N, ∀ {n} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ D → ∀ e : G.edgeSet, ∀ (hq : 0 ≤ (p.K : ℝ)/(p.Q D : ℝ)) (hq' : (p.K : ℝ)/(p.Q D : ℝ) ≤ 1),
      (constBernoulliProd _ hq hq').probOf (BadDeg G p D e) ≤
      Real.exp (-(D : ℝ)^(legalSigma p/2)) := by
  let C : ℝ := 3*((p.g : ℝ)+1)
  obtain ⟨N,hN,h⟩ := poly_mul_rpow_le_exp_neg C (by dsimp [C]; positivity)
    (p.g+1) p.K (Nat.cast_nonneg _) (α := legalSigma p) (β := legalSigma p/2)
    (by linarith [legalSigma_pos p]) (by linarith [legalSigma_pos p])
  refine ⟨N,hN,?_⟩
  intro D hD n G _ hd e hq hq'
  have h1 := hN.trans hD
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast h1
  have hb : 0 < (D : ℝ)^legalSigma p := Real.rpow_pos_of_pos (by linarith) _
  let μ : FinDist (MarkSpace G (p.Q D)) := constBernoulliProd _ hq hq'
  let B := inVertexBallFinset G (dirEdge1 G e) p.g
  let I := B ×ˢ (Finset.univ : Finset (Fin (p.Q D)))
  let E (i : Fin n × Fin (p.Q D)) : Set (MarkSpace G (p.Q D)) :=
    {z | (D : ℝ)^legalSigma p < (((atVertex G i.1).filter fun f => z (f,i.2) = true).card : ℝ)}
  have hsub : BadDeg G p D e ⊆ ⋃ i ∈ I, E i := by
    rintro z ⟨x,hx,a,ha⟩
    exact Set.mem_biUnion (x := (x,a)) (Finset.mem_product.mpr ⟨hx,by simp⟩) ha
  have hcount : B.card ≤ (p.g+1)*D^p.g := by
    apply (card_inVertexBall_le (G := G) (dirEdge1 G e) p.g D hd).trans
    calc
      _ ≤ ∑ _j ∈ Finset.range (p.g+1), D^p.g := Finset.sum_le_sum fun j hj =>
        Nat.pow_le_pow_right h1 (by have := Finset.mem_range.mp hj; omega)
      _ = _ := by simp
  have hI : (I.card : ℝ) ≤ C*(D : ℝ)^(p.g+1) := by
    have hc : (B.card : ℝ) ≤ ((p.g : ℝ)+1)*(D : ℝ)^p.g := by exact_mod_cast hcount
    simpa [I,C,pow_succ,mul_comm,mul_assoc,mul_left_comm] using
      mul_le_mul hc (p.Q_le_three_D h1) (Nat.cast_nonneg _) (by positivity)
  let t := (Real.exp 1 * (p.K : ℝ)/(D : ℝ)^legalSigma p)^((D : ℝ)^legalSigma p)
  have ht : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have hE (i) : μ.probOf (E i) ≤ t := by
    have hc : ((atVertex G i.1).card : ℝ) ≤ D := by
      exact_mod_cast card_edges_at_v_le G i.1 hd
    exact degree_tail G i.1 i.2 _ hq hq' _ _
      ((mul_le_mul_of_nonneg_right hc hq).trans (D_mul_markRate_le p h1)) (Nat.cast_nonneg _) hb
  calc
    _ ≤ ∑ i ∈ I, μ.probOf (E i) := (μ.probOf_mono hsub).trans (μ.probOf_biUnion_le _ _)
    _ ≤ ∑ _i ∈ I, t := Finset.sum_le_sum (fun i _ => hE i)
    _ = (I.card : ℝ)*t := by simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hI ht).trans (h D hD)

private lemma cap_product (h b d : ℕ) (hh : 2 ≤ h) :
    (∏ i : Fin (2*h-1-1), if i.val % 2 = 0 ∨ i.val+2 = 2*h-1 then b else d) =
    d^(h-2)*b^h := by
  let k := h-2
  have hk : h = k+2 := by dsimp [k]; omega
  have halt (r : ℕ) : (∏ i ∈ Finset.range (2*r), if i%2=0 then b else d) = d^r*b^r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show 2*(r+1) = 2*r+1+1 by omega, Finset.prod_range_succ, Finset.prod_range_succ, ih]
      rw [if_pos (show (2*r)%2=0 by omega),if_neg (show (2*r+1)%2≠0 by omega),pow_succ,pow_succ]
      ring
  rw [Fin.prod_univ_eq_prod_range (fun i => if i%2=0 ∨ i+2=2*h-1 then b else d)]
  rw [show 2*h-1-1 = 2*k+1+1 by omega,Finset.prod_range_succ,Finset.prod_range_succ]
  have hp : (∏ i ∈ Finset.range (2*k), if i%2=0 ∨ i+2=2*h-1 then b else d) =
      d^k*b^k := by
    rw [← halt]
    apply Finset.prod_congr rfl
    intro i hi
    have hne : i+2 ≠ 2*h-1 := by have := Finset.mem_range.mp hi; omega
    simp [hne]
  have hlast : 2*k+1+2=2*h-1 := by omega
  have heven : (2*k)%2=0 ∨ 2*k+2=2*h-1 := Or.inl (by omega)
  have hfinal : (2*k+1)%2=0 ∨ 2*k+1+2=2*h-1 := Or.inr hlast
  rw [hp,if_pos heven,if_pos hfinal]
  change d^k*b^k*b*b = d^k*b^h
  conv_rhs => rw [hk, pow_add]
  ring

private lemma card_oddPaths_le_of_not_badDeg {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (p : Params) {D h : ℕ} (hd : G.maxDegree ≤ D) (hh : 2 ≤ h)
    (hg : 2*h-1 ≤ p.g) (e : G.edgeSet) (a : Fin (p.Q D)) {z : MarkSpace G (p.Q D)}
    (hz : z ∉ BadDeg G p D e) :
    ((oddPaths G e h a z).card : ℝ) ≤ (D : ℝ)^(h-2)*((D : ℝ)^legalSigma p)^h := by
  let b := Nat.floor ((D : ℝ)^legalSigma p)
  let marked (i : Fin (2*h-1-1)) := i.val%2=0 ∨ i.val+2=2*h-1
  let choices (i : Fin (2*h-1-1)) (x : Fin n) :=
    if marked i then (atVertex G x).filter (fun f => z (f,a) = true) else atVertex G x
  have hc := card_pathVec_choices (oddPaths G e h a z) choices
    (fun i => if marked i then b else D) (by
      intro f hf i
      by_cases hm : marked i
      · simp only [choices,hm,if_true,Finset.mem_filter]
        refine ⟨stepEdge_mem f i,?_⟩
        have hpar : (stepIndex i).val%2=0 := by
          dsimp [marked] at hm
          dsimp [stepIndex]
          split <;> omega
        let j : Fin h := ⟨(stepIndex i).val/2,by have := (stepIndex i).isLt; omega⟩
        have heq : evenStep j = stepIndex i := Fin.ext (by dsimp [j,evenStep]; omega)
        exact heq ▸ mem_oddPaths.mp hf j
      · simpa [choices,hm] using stepEdge_mem f i) (by
      intro f hf i
      by_cases hm : marked i
      · simp only [choices,hm,if_true]
        apply Nat.le_floor
        apply le_of_not_gt
        intro hbad
        apply hz
        refine ⟨_, mem_inVertexBallFinset.mpr ?_, a,hbad⟩
        exact inVertexBall_mono (le_trans (Nat.le_of_lt_succ (parentIndex i).isLt) hg)
          (pathVec_prefix_ball f (parentIndex i).val (by omega))
      · simpa [choices,hm,atVertex] using card_edges_at_v_le G (f.val (parentIndex i)) hd)
  change (oddPaths G e h a z).card ≤
    ∏ i : Fin (2*h-1-1), if i.val%2=0 ∨ i.val+2=2*h-1 then b else D at hc
  rw [cap_product h b D hh] at hc
  calc
    _ ≤ (D : ℝ)^(h-2)*(b : ℝ)^h := by exact_mod_cast hc
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg b)
      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) h) (by positivity)

private noncomputable def colorLayer {E : Type*} [Fintype E] {Q : ℕ} (a : Fin Q) :=
  (Finset.univ : Finset E).map (colorEdge a)
private lemma layer_mem {E : Type*} [Fintype E] {Q : ℕ} {a : Fin Q} {i : E × Fin Q} :
    i ∈ colorLayer (E := E) a ↔ i.2 = a := by
  rcases i with ⟨e,b⟩
  simp [colorLayer,colorEdge]
  exact ⟨fun ⟨_, h⟩ => (congrArg Prod.snd h).symm, fun h => ⟨e, by subst h; rfl⟩⟩

private lemma layer_indep {E : Type*} [Fintype E] [DecidableEq E] {Q : ℕ}
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (S : Finset (Fin Q))
    (X : Fin Q → (E × Fin Q → Bool) → ℝ)
    (h : ∀ a ∈ S, ∀ x y, (∀ f, x (f,a) = y (f,a)) → X a x = X a y) :
    MutuallyIndepVars (constBernoulliProd q hq hq') S X := by
  apply MutuallyIndepVars.of_disjoint_supports _ _ _ (colorLayer (E := E))
  · exact fun a ha x y heq => h a ha x y (fun f => heq _ (layer_mem.mpr rfl))
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr (fun _ hi hj => hab ((layer_mem.mp hi).symm.trans (layer_mem.mp hj)))

private def pathBudget (p : Params) (D h : ℕ) : ℝ :=
  (p.Q D : ℝ)*(1+(p.K : ℝ))^h*(D : ℝ)^(h-2)

private def EPaths {n : ℕ} (G : SimpleGraph (Fin n)) (p : Params) (D : ℕ) (e : G.edgeSet) :
    Set (MarkSpace G (p.Q D)) :=
  {z | ∃ j ∈ p.J, 2*pathBudget p D (j/2) <
    ∑ a, ((oddPaths G e (j/2) a z).card : ℝ)}

private lemma half_bounds (p : Params) {j : ℕ} (hj : j ∈ p.J) :
    2 ≤ j/2 ∧ 2*(j/2) ≤ p.g := by
  have ⟨h₁,h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1
  have := p.hg_ge
  omega

private lemma prob_ePaths_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : G.edgeSet) (p : Params) {D : ℕ} (hD : 1 ≤ D) (hd : G.maxDegree ≤ D)
    (hq : 0 ≤ (p.K : ℝ)/(p.Q D : ℝ)) (hq' : (p.K : ℝ)/(p.Q D : ℝ) ≤ 1) :
    (constBernoulliProd _ hq hq').probOf (EPaths G p D e \ BadDeg G p D e) ≤
      p.J.card * Real.exp (-(D : ℝ)^(1/2 : ℝ)) := by
  let q := (p.K : ℝ)/(p.Q D : ℝ)
  let μ : FinDist (MarkSpace G (p.Q D)) := constBernoulliProd q hq hq'
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hDp : (0 : ℝ) < D := by linarith
  have hQ := (p.Q_pos (by omega : 0 < D))
  letI : Nonempty (Fin (p.Q D)) := ⟨⟨0,hQ⟩⟩
  have hQr := (Nat.cast_pos (α := ℝ)).mpr hQ
  let M (h : ℕ) := (D : ℝ)^(h-2)*(D : ℝ)^(1/4 : ℝ)
  let X (j : ℕ) (a : Fin (p.Q D)) (z : MarkSpace G (p.Q D)) :=
    min ((oddPaths G e (j/2) a z).card : ℝ) (M (j/2))
  let E (j : ℕ) : Set (MarkSpace G (p.Q D)) :=
    {z | 2*pathBudget p D (j/2) ≤ ∑ a, X j a z}
  have hsub : EPaths G p D e \ BadDeg G p D e ⊆ ⋃ j ∈ p.J, E j := by
    rintro z ⟨⟨j,hj,hs⟩,hb⟩
    apply Set.mem_biUnion hj
    change 2*_ ≤ ∑ a, X j a z
    apply hs.le.trans
    apply Finset.sum_le_sum
    intro a _
    apply le_min le_rfl
    have ⟨hh,hg⟩ := half_bounds p hj
    apply (card_oddPaths_le_of_not_badDeg G p hd hh (by omega) e a hb).trans
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hDp.le _)
    rw [← Real.rpow_mul_natCast hDp.le]
    apply Real.rpow_le_rpow_of_exponent_le hDr
    have hgr : (0 : ℝ) < p.g := by exact_mod_cast (by have := p.hg_ge; omega : 0 < p.g)
    have hhg : ((j/2 : ℕ) : ℝ) ≤ p.g := by exact_mod_cast (by omega : j/2 ≤ p.g)
    unfold legalSigma
    rw [one_div,inv_mul_eq_div,div_le_iff₀ (by positivity : 0 < 8*(p.g : ℝ))]
    linarith
  have htail j (hj : j ∈ p.J) : μ.probOf (E j) ≤ Real.exp (-(D : ℝ)^(1/2 : ℝ)) := by
    let h := j/2
    let s := (D : ℝ)^(h-2)
    have hs : 0 < s := pow_pos hDp _
    have hM : 0 < M h := mul_pos hs (Real.rpow_pos_of_pos hDp _)
    have hks : (1 : ℝ) ≤ (1+(p.K : ℝ))^h := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) p.K; linarith)
    have hB : (p.Q D : ℝ)*s ≤ pathBudget p D h := by
      dsimp [pathBudget,s]
      simpa using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hks hQr.le) (pow_nonneg hDp.le (h-2))
    have hB0 : 0 ≤ pathBudget p D h := (mul_nonneg hQr.le hs.le).trans hB
    have hm : ∑ a, μ.expect (X j a) ≤ pathBudget p D h := by
      calc
        _ ≤ ∑ _a : Fin (p.Q D), s*(p.K : ℝ)^h := Finset.sum_le_sum fun a _ =>
          (μ.expect_mono (fun z => min_le_left _ _)).trans
            (expect_oddPaths_le G e p hD hd (half_bounds p hj).1 a hq hq')
        _ ≤ ∑ _a : Fin (p.Q D), s*(1+(p.K : ℝ))^h := Finset.sum_le_sum fun _ _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _) hs.le
        _ = _ := by simp [pathBudget,s] <;> ring
    have H := hoeffding_upper_sum_le μ Finset.univ
      (layer_indep q hq hq' _ (X j) (fun a _ x y heq => by simp only [X,oddPaths_congr (e := e) (h := j/2) heq]))
      (M := M h) (T := 2*pathBudget p D h)
      (fun a _ z => le_min (Nat.cast_nonneg _) hM.le) (fun a _ z => min_le_right _ _)
      Finset.univ_nonempty hM hm (by linarith)
    apply H.trans
    apply Real.exp_le_exp.mpr
    simp only [Finset.card_univ,Fintype.card_fin]
    rw [div_le_iff₀ (mul_pos hQr (sq_pos_of_pos hM))]
    have hpow : (D : ℝ)^(1/2 : ℝ)*((D : ℝ)^(1/4 : ℝ))^2 = D := by
      rw [← Real.rpow_mul_natCast hDp.le, ← Real.rpow_add hDp]
      norm_num
    have hbsq := pow_le_pow_left₀ (mul_nonneg hQr.le hs.le) hB 2
    have hscale := mul_le_mul_of_nonneg_right (p.D_le_Q D)
      (mul_nonneg hQr.le (sq_nonneg s))
    change -2*(2*pathBudget p D h - pathBudget p D h)^2 ≤
      -((D : ℝ)^(1/2 : ℝ))*((p.Q D : ℝ)*(s*(D : ℝ)^(1/4 : ℝ))^2)
    have hrewrite : (D : ℝ)^(1/2 : ℝ)*((p.Q D : ℝ)*(s*(D : ℝ)^(1/4 : ℝ))^2) =
        (D : ℝ)*((p.Q D : ℝ)*s^2) := by calc
      _ = ((D : ℝ)^(1/2 : ℝ)*((D : ℝ)^(1/4 : ℝ))^2)*((p.Q D : ℝ)*s^2) := by ring
      _ = _ := by rw [hpow]
    rw [neg_mul ((D : ℝ)^(1/2 : ℝ)) _, hrewrite]
    nlinarith only [hbsq, hscale, sq_nonneg (pathBudget p D h)]
  calc
    _ ≤ ∑ j ∈ p.J, μ.probOf (E j) := (μ.probOf_mono hsub).trans (μ.probOf_biUnion_le _ _)
    _ ≤ ∑ _j ∈ p.J, Real.exp (-(D : ℝ)^(1/2 : ℝ)) := Finset.sum_le_sum htail
    _ = _ := by simp

private lemma prob_small_count {E : Type*} [Fintype E] [DecidableEq E] {Q : ℕ}
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (C : Finset (Fin Q))
    (A : Fin Q → Set (E × Fin Q → Bool)) (r : ℝ) (hr : 0 ≤ r)
    (hlayer : ∀ c ∈ C, ∀ x y : E × Fin Q → Bool,
      (∀ f, x (f,c) = y (f,c)) → (x ∈ A c ↔ y ∈ A c))
    (hprob : ∀ c ∈ C, r ≤ (constBernoulliProd q hq hq').probOf (A c)) :
    (constBernoulliProd q hq hq').probOf {z | ((C.filter fun c => z ∈ A c).card : ℝ) <
      r*C.card/2} ≤ Real.exp (-(r*C.card)/8) := by
  let μ : FinDist (E × Fin Q → Bool) := constBernoulliProd q hq hq'
  let X c := FinDist.ind (A c)
  have hind : MutuallyIndepVars μ C X := layer_indep q hq hq' C X fun c hc x y h => by
    simp only [X,FinDist.ind,hlayer c hc x y h]
  have hM : r*C.card ≤ ∑ c ∈ C, μ.expect (X c) := by
    simpa [X,μ.expect_ind,mul_comm] using
      (Finset.sum_le_sum (s := C) (f := fun _ => r) (g := fun c => μ.probOf (A c)) hprob)
  have H := chernoff_lower_le μ C hind (fun c _ => FinDist.ind_nonneg _)
    (fun c _ => FinDist.ind_le_one _) (δ := (1/2 : ℝ)) hM (by positivity) (by norm_num) (by norm_num)
  refine (μ.probOf_mono ?_).trans (H.trans_eq ?_)
  · intro z hz
    change ∑ c ∈ C, X c z ≤ (1-1/2)*(r*C.card)
    have hc : ∑ c ∈ C, X c z = ((C.filter fun c => z ∈ A c).card : ℝ) := by
      simp [X,FinDist.ind,Finset.sum_boole]
    rw [hc]
    change ((C.filter fun c => z ∈ A c).card : ℝ) < _ at hz
    linarith
  · congr 1
    ring

private noncomputable def cleanColors {n Q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (e : G.edgeSet)
    (z : MarkSpace G Q) : Finset (Fin Q) :=
  Finset.univ.filter fun a => ∀ f ∈ incidentEdgesOf G e, z (f,a) = false

private lemma mem_cleanColors {n Q : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {e : G.edgeSet}
    {z : MarkSpace G Q} {a : Fin Q} :
    a ∈ cleanColors G e z ↔ ∀ f ∈ incidentEdgesOf G e, z (f,a) = false := by simp [cleanColors]

private noncomputable def cleanRate (p : Params) := Real.exp (-4*(p.K : ℝ))
private def ESmallC {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p : Params) (D : ℕ) (e : G.edgeSet) :
    Set (MarkSpace G (p.Q D)) := {z | ((cleanColors G e z).card : ℝ) < cleanRate p * p.Q D / 2}

private lemma prob_eSmallC_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : G.edgeSet) (p : Params) {D : ℕ} (hD : 1 ≤ D) (hd : G.maxDegree ≤ D)
    (hq : 0 ≤ (p.K : ℝ)/(p.Q D : ℝ)) (hq' : (p.K : ℝ)/(p.Q D : ℝ) ≤ 1) (hq2 : (p.K : ℝ)/(p.Q D : ℝ) ≤ 1/2) :
    (constBernoulliProd _ hq hq').probOf (ESmallC G p D e) ≤
      Real.exp (-(cleanRate p * p.Q D)/8) := by
  let q := (p.K : ℝ)/(p.Q D : ℝ)
  let A (c : Fin (p.Q D)) : Set (MarkSpace G (p.Q D)) :=
    {z | ∀ f ∈ incidentEdgesOf G e, z (f,c) = false}
  have HA c : cleanRate p ≤ (constBernoulliProd q hq hq').probOf (A c) := by
    let S := (incidentEdgesOf G e).map (colorEdge c)
    have he : A c = {z | ∀ i ∈ S, z i = false} := by
      ext z
      simp only [A, S, Set.mem_setOf_eq, Finset.mem_map, Function.Embedding.coeFn_mk, colorEdge]
      constructor
      · rintro h _ ⟨f, hf, rfl⟩
        exact h f hf
      · intro h f hf
        exact h (f, c) ⟨f, hf, rfl⟩
    rw [he,all_bits_prob]
    simp only [S,Finset.card_map,FinDist.bernoulli_prob_false]
    have hc : ((incidentEdgesOf G e).card : ℝ) ≤ 2*D := by exact_mod_cast card_incidentEdgesOf_le G e hd
    have ht := mul_le_mul_of_nonneg_right hc hq
    calc
      _ ≤ Real.exp (((incidentEdgesOf G e).card : ℝ)*(-2*q)) :=
        Real.exp_le_exp.mpr (by change -4*(p.K : ℝ) ≤ _; nlinarith [D_mul_markRate_le p hD])
      _ = Real.exp (-2*q)^(incidentEdgesOf G e).card := Real.exp_nat_mul _ _
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_two_mul_le_one_sub hq hq2) _
  simpa [ESmallC,cleanColors,A] using prob_small_count q hq hq' Finset.univ A
    (cleanRate p) (Real.exp_pos _).le (fun c _ x y heq => by simp [A,heq]) (fun c _ => HA c)

private abbrev Witness {n : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet) (Q : ℕ) :=
  Σ j : ℕ, Σ _a : Fin Q, EP G e (j/2)

private noncomputable def witnesses {n Q : ℕ} (G : SimpleGraph (Fin n)) (e : G.edgeSet)
    (p : Params) (z : MarkSpace G Q) : Finset (Witness G e Q) :=
  p.J.sigma fun j => Finset.univ.sigma fun a => oddPaths G e (j/2) a z

private def survives {n Q : ℕ} {G : SimpleGraph (Fin n)} {e : G.edgeSet}
    (W : Finset (Witness G e Q)) (c : Fin Q) : Set (MarkSpace G Q) :=
  ⋂ w ∈ W, {z | ¬ ∀ i ∈ pins w.2.2 c oddStep, z i = true}

private lemma survives_layer {n Q : ℕ} {G : SimpleGraph (Fin n)} {e : G.edgeSet}
    (W : Finset (Witness G e Q)) (c : Fin Q) (x y : MarkSpace G Q)
    (heq : ∀ f, x (f,c) = y (f,c)) : x ∈ survives W c ↔ y ∈ survives W c := by
  simp [survives,pins,heq]

private lemma pathBudget_cost (p : Params) {D h : ℕ} (hD : 1 ≤ D) (hh : 2 ≤ h) :
    pathBudget p D h * ((p.K : ℝ)/(p.Q D : ℝ))^(h-1) ≤
      (1+(p.K : ℝ))^h*(p.K : ℝ)^(h-1) := by
  let q := (p.K : ℝ)/(p.Q D : ℝ)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hQ : (p.Q D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (p.Q_pos (by omega)).ne'
  have hK : (p.Q D : ℝ)*q = p.K := by dsimp [q]; field_simp
  change _ * q^(h-1) ≤ _
  simp only [show h-1=h-2+1 by omega, pow_succ q, pow_succ (p.K : ℝ)]
  calc
    _ = (1+(p.K : ℝ))^h*((D : ℝ)*q)^(h-2)*((p.Q D : ℝ)*q) := by
      dsimp [pathBudget]; rw [mul_pow]; ring
    _ ≤ _ := by
      rw [hK]
      simpa only [mul_assoc] using
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg D) hq) (D_mul_markRate_le p hD) (h-2))
          (pow_nonneg (by positivity : 0 ≤ 1+(p.K : ℝ)) h)) (Nat.cast_nonneg (α := ℝ) p.K)

private lemma survives_prob {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : G.edgeSet) (p : Params) {D : ℕ} (hD : 1 ≤ D)
    (hq : 0 ≤ (p.K : ℝ)/(p.Q D : ℝ)) (hq' : (p.K : ℝ)/(p.Q D : ℝ) ≤ 1) (hq2 : (p.K : ℝ)/(p.Q D : ℝ) ≤ 1/2)
    (x : MarkSpace G (p.Q D)) (hx : x ∉ EPaths G p D e) (c : Fin (p.Q D)) :
    legalS0 p ≤ (constBernoulliProd _ hq hq').probOf (survives (witnesses G e p x) c) := by
  let q := (p.K : ℝ)/(p.Q D : ℝ)
  let W := witnesses G e p x
  let cost (w : Witness G e (p.Q D)) := q^(w.1/2-1)
  let μ : FinDist (MarkSpace G (p.Q D)) := constBernoulliProd _ hq hq'
  let A (w : Witness G e (p.Q D)) : Set (MarkSpace G (p.Q D)) :=
    {z | ¬ ∀ i ∈ pins w.2.2 c oddStep, z i = true}
  have hcost : (∑ w ∈ W, cost w) ≤
      2*∑ j ∈ p.J, (1+(p.K : ℝ))^(j/2)*(p.K : ℝ)^(j/2-1) := by
    dsimp [W,witnesses,cost]
    rw [Finset.sum_sigma,Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    rw [Finset.sum_sigma]
    simp only [Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul]
    have hs : ∑ a, ((oddPaths G e (j/2) a x).card : ℝ) ≤ 2*pathBudget p D (j/2) :=
      le_of_not_gt (fun h => hx ⟨j,hj,h⟩)
    calc
      _ ≤ (2*pathBudget p D (j/2))*q^(j/2-1) :=
        mul_le_mul_of_nonneg_right hs (pow_nonneg hq _)
      _ = 2*(pathBudget p D (j/2)*q^(j/2-1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pathBudget_cost p hD (half_bounds p hj).1) (by norm_num)
  have hsmall w (hw : w ∈ W) : cost w ≤ 1/2 := by
    have ⟨hh,_⟩ := half_bounds p (Finset.mem_sigma.mp hw).1
    have H := pow_le_pow_of_le_one hq hq' (show 1 ≤ w.1/2-1 by omega)
    exact (by simpa only [pow_one] using H : cost w ≤ q).trans hq2
  have hprob w : μ.probOf (A w) = 1-cost w := by
    change (prodDist (fun _ : Assign G (p.Q D) => FinDist.bernoulli q hq hq')).probOf {z | ¬ ∀ i ∈ pins w.2.2 c oddStep, z i = true} = _
    rw [prodDist_probOf_not_all_true]
    simp only [FinDist.bernoulli_prob_true,Finset.prod_const,pins_card w.2.2 c oddStep_inj,cost,q]
  calc
    _ ≤ Real.exp (-2*∑ w ∈ W, cost w) := by unfold legalS0; exact Real.exp_le_exp.mpr (by linarith)
    _ ≤ ∏ w ∈ W, (1-cost w) := exp_neg_two_mul_sum_le_prod_one_sub W
      (fun w _ => pow_nonneg hq _) hsmall
    _ = ∏ w ∈ W, μ.probOf (A w) := Finset.prod_congr rfl (fun w _ => (hprob w).symm)
    _ ≤ _ := harris_decreasing_biInter _ W A (fun w _ => isDecreasing_not_all_true _)

private def splice {I : Type*} [DecidableEq I] (S : Finset I) (x y : I → Bool) (i : I) :=
  if i ∈ S then x i else y i

/-- The fresh copy may include the exposed coordinates. Its values there are discarded. -/
private lemma fubini_splice_le {I : Type*} [Fintype I] [DecidableEq I]
    (d : I → FinDist Bool) (S : Finset I) (E : Set (I → Bool)) (b : ℝ)
    (h : ∀ x, (prodDist d).probOf {y | splice S x y ∈ E} ≤ b) :
    (prodDist d).probOf E ≤ b := by
  let μ := prodDist (fun i : {i // i ∈ S} => d i.val)
  let ν := prodDist (fun i : {i // i ∉ S} => d i.val)
  have condBound (x : {i // i ∈ S} → Bool) :
      ν.probOf {y | combine S x y ∈ E} ≤ b := by
    let x' : I → Bool := combine S x (fun (_ : {i // i ∉ S}) => false)
    have H := h x'
    rw [prodDist_probOf_fubini (S := S)] at H
    have hsplice (r : {i // i ∈ S} → Bool) (s : {i // i ∉ S} → Bool) :
        splice S x' (combine S r s) = combine S x s := by
      funext i
      by_cases hi : i ∈ S <;> simp [splice,x',combine,hi]
    simp only [Set.mem_setOf_eq,hsplice] at H
    simpa only [← Finset.sum_mul,FinDist.sum_eq_one,one_mul] using H
  rw [prodDist_probOf_fubini (S := S)]
  calc
    _ ≤ ∑ x, μ.prob x*b :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (condBound x) (μ.nonneg x)
    _ = b := by rw [← Finset.sum_mul,μ.sum_eq_one,one_mul]

private lemma oddPaths_empty_of_clean {n Q h : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj] {e : G.edgeSet}
    {z : MarkSpace G Q} {a : Fin Q} (ha : a ∈ cleanColors G e z) (hh : 0 < h) :
    oddPaths G e h a z = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  let t : Fin h := ⟨0,hh⟩
  have htrue := mem_oddPaths.mp hf t
  have hinc : pathVecEdge f (evenStep t) ∈ incidentEdgesOf G e := by
    apply Finset.mem_filter.mpr
    refine ⟨by simp,dirEdge1 G e, by simp [dirEdge_eq G e],?_⟩
    have hzero : (evenStep t).castSucc = 0 := Fin.ext rfl
    change dirEdge1 G e ∈ s(f.1 (evenStep t).castSucc,f.1 (evenStep t).succ)
    rw [hzero,f.2.1]; simp
  rw [mem_cleanColors.mp ha _ hinc] at htrue
  contradiction

private lemma prob_cond_badCert_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Params) (e : G.edgeSet) {D : ℕ} (hD : 1 ≤ D)
    (hq : 0 ≤ (p.K : ℝ)/(p.Q D : ℝ)) (hq' : (p.K : ℝ)/(p.Q D : ℝ) ≤ 1) (hq2 : (p.K : ℝ)/(p.Q D : ℝ) ≤ 1/2) :
    (constBernoulliProd _ hq hq').probOf
      {z | ¬ MarkCertificateOnMarks G p D (legalSMin p) z e ∧
        z ∉ ESmallC G p D e ∧ z ∉ EPaths G p D e} ≤
      Real.exp (-(legalSMin p * p.Q D)/4) := by
  let q := (p.K : ℝ)/(p.Q D : ℝ)
  let d := fun _ : Assign G (p.Q D) => FinDist.bernoulli q hq hq'
  let μ := prodDist d
  let S : Finset (Assign G (p.Q D)) := (incidentEdgesOf G e) ×ˢ Finset.univ
  apply fubini_splice_le d S
  intro x
  let C := cleanColors G e x
  let B : Finset (Assign G (p.Q D)) := Finset.univ.filter fun i => i.2 ∉ C
  apply fubini_splice_le d B
  intro y
  let Z (t : MarkSpace G (p.Q D)) := splice S x (splice B y t)
  let z₀ := Z (fun _ => false)
  have hboundary (t : MarkSpace G (p.Q D)) (f) (hf : f ∈ incidentEdgesOf G e) c :
      Z t (f,c) = x (f,c) := by simp [Z,splice,S,hf]
  have hC (t) : cleanColors G e (Z t) = C := by
    ext c
    simp only [C,mem_cleanColors]
    exact forall_congr' fun f => forall_congr' fun hf => by rw [hboundary t f hf c]
  have hpaths (t : MarkSpace G (p.Q D)) {j : ℕ} (hj : j ∈ p.J) (a) :
      oddPaths G e (j/2) a (Z t) = oddPaths G e (j/2) a z₀ := by
    by_cases ha : a ∈ C
    · have hh := (half_bounds p hj).1
      have hempty (r : MarkSpace G (p.Q D)) : oddPaths G e (j/2) a (Z r) = ∅ :=
        oddPaths_empty_of_clean (h := j/2) (by rwa [hC r]) (by omega)
      exact (hempty t).trans (hempty _).symm
    · apply oddPaths_congr
      intro f
      by_cases hf : f ∈ incidentEdgesOf G e <;> simp [z₀,Z,splice,S,B,ha,hf]
  have hinner {j : ℕ} (hj : j ∈ p.J) (f : EP G e (j/2)) (i : Fin (j/2-1))
      {c : Fin (p.Q D)} (hc : c ∈ C) (t : MarkSpace G (p.Q D)) :
      Z t (pathVecEdge f (oddStep i),c) = t (pathVecEdge f (oddStep i),c) := by
    have hi := pathVecEdge_odd_not_mem_inc e (dirEdge_eq G e) (half_bounds p hj).1 f
      (oddStep i) (by simp [oddStep,Nat.add_mod])
    simp [Z,splice,S,B,hc,hi]
  let F : Set (MarkSpace G (p.Q D)) := {t | ¬ MarkCertificateOnMarks G p D (legalSMin p) (Z t) e ∧
    Z t ∉ ESmallC G p D e ∧ Z t ∉ EPaths G p D e}
  change μ.probOf F ≤ _
  by_cases hF : F.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.mp hF,μ.probOf_empty]
    exact (Real.exp_pos _).le
  obtain ⟨t₀,ht₀⟩ := hF
  change ¬ MarkCertificateOnMarks G p D (legalSMin p) (Z t₀) e ∧
    Z t₀ ∉ ESmallC G p D e ∧ Z t₀ ∉ EPaths G p D e at ht₀
  have ht := ht₀.2
  have hCsize : cleanRate p * p.Q D / 2 ≤ (C.card : ℝ) := by
    have h : cleanRate p * p.Q D / 2 ≤ ((cleanColors G e (Z t₀)).card : ℝ) := le_of_not_gt ht.1
    rwa [hC] at h
  have hbase : z₀ ∉ EPaths G p D e := by
    rintro ⟨j,hj,hbad⟩
    apply ht.2
    exact ⟨j,hj,by simpa only [hpaths t₀ hj] using hbad⟩
  let W := witnesses G e p z₀
  let A (c : Fin (p.Q D)) := survives W c
  have hcert (t : MarkSpace G (p.Q D)) :
      legalSMin p * p.Q D ≤ ((C.filter fun c => t ∈ A c).card : ℝ) →
        MarkCertificateOnMarks G p D (legalSMin p) (Z t) e := by
    intro hsize
    apply certificate_of_vec G p D _ e (Z t) _ hsize
    · intro c hc f hf
      rw [hboundary t f hf,mem_cleanColors.mp (Finset.mem_filter.mp hc).1 f hf]
      decide
    · intro c hc j hj f a hall
      have hc' := (Finset.mem_filter.mp hc).1
      have heven : f ∈ oddPaths G e (j/2) a (Z t) := by
        apply mem_oddPaths.mpr
        intro i
        simpa [evenStep] using hall (evenStep i)
      have hw : (⟨j,⟨a,f⟩⟩ : Witness G e (p.Q D)) ∈ W := by
        apply Finset.mem_sigma.mpr
        exact ⟨hj,Finset.mem_sigma.mpr ⟨by simp,hpaths t hj a ▸ heven⟩⟩
      have havoid := (Finset.mem_filter.mp hc).2
      change t ∈ ⋂ w ∈ W, {z | ¬ ∀ i ∈ pins w.2.2 c oddStep, z i = true} at havoid
      have hblock := Set.mem_iInter.mp (Set.mem_iInter.mp havoid ⟨j,⟨a,f⟩⟩) hw
      apply hblock
      intro i hi
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hi
      rw [← hinner hj f k hc' t]
      simpa [oddStep,Nat.add_mod] using hall (oddStep k)
  have hscale : 2*(legalSMin p * p.Q D) ≤ legalS0 p*C.card := by
    have H := mul_le_mul_of_nonneg_left hCsize (legalS0_pos p).le
    dsimp [legalSMin,cleanRate] at H ⊢
    linarith
  have hsub : F ⊆ {t | ((C.filter fun c => t ∈ A c).card : ℝ) < legalS0 p*C.card/2} := by
    intro t ht
    have hl := lt_of_not_ge (fun h => ht.1 (hcert t h))
    change _ < legalS0 p*C.card/2
    linarith
  apply (μ.probOf_mono hsub).trans
  apply (prob_small_count q hq hq' C A (legalS0 p) (legalS0_pos p).le
    (fun c _ => survives_layer W c) (fun c _ => survives_prob G e p hD hq hq' hq2 z₀ hbase c)).trans
  exact Real.exp_le_exp.mpr (by linarith)

private lemma linear_exp_tail (c : ℝ) (hc : 0 < c) :
    ∃ N : ℕ, ∀ D ≥ N, (D : ℝ)^(1/2 : ℝ) ≤ c*D := by
  refine ⟨Nat.ceil ((1/c)^2),?_⟩
  intro D hD
  have h : (1/c)^2 ≤ (D : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hD)
  have hs : ((D : ℝ)^(1/2 : ℝ))^2 = D := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    norm_num
  have hroot : 1/c ≤ (D : ℝ)^(1/2 : ℝ) := by
    exact (sq_le_sq₀ (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg D) _)).mp (h.trans_eq hs.symm)
  have hprod := (div_le_iff₀ hc).mp hroot
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.rpow_nonneg (Nat.cast_nonneg D) (1/2 : ℝ))
  nlinarith [congrArg (fun t : ℝ => c*t) hs]

/-- A single independent-mark certificate works for every blank prefix at the edge. -/
theorem lemma_legal_on_marks (p : Params) :
    ∃ sMin κ₂ : ℝ, 0 < sMin ∧ 0 < κ₂ ∧ ∃ D₅ : ℕ, ∀ D : ℕ, D₅ ≤ D →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.maxDegree ≤ D →
      ∀ e : G.edgeSet, ∀ (hq0 : 0 ≤ (p.K : ℝ)/(p.Q D : ℝ)) (hq1 : (p.K : ℝ)/(p.Q D : ℝ) ≤ 1),
      (constBernoulliProd _ hq0 hq1).probOf
        {z : MarkSpace G (p.Q D) | ¬ MarkCertificateOnMarks G p D sMin z e} ≤
        Real.exp (-(D : ℝ)^κ₂) := by
  let β := legalSigma p / 2
  have hs := legalSigma_pos p
  have hβκ : legalKappa p < β :=
    (min_le_left (legalSigma p/4) (1/4 : ℝ)).trans_lt (by dsimp [β]; linarith)
  have hβhalf : β ≤ 1/2 := by
    have hg : (1 : ℝ) ≤ p.g := by exact_mod_cast (by have := p.hg_ge; omega : 1 ≤ p.g)
    dsimp [β,legalSigma]
    have := (div_le_one (by linarith : 0 < 8*(p.g : ℝ))).mpr (by linarith : (1:ℝ) ≤ 8*p.g)
    linarith
  obtain ⟨N₁,hN₁,H₁⟩ := prob_badDeg_le p
  obtain ⟨N₂,_,H₂⟩ := poly_mul_exp_neg_le_exp_neg ((p.J.card : ℝ)+3) (by positivity)
    0 (legalKappa_pos p) hβκ
  obtain ⟨N₃,H₃⟩ := linear_exp_tail (cleanRate p/8) (div_pos (Real.exp_pos _) (by norm_num))
  obtain ⟨N₄,H₄⟩ := linear_exp_tail (legalSMin p/4) (div_pos (legalSMin_pos p) (by norm_num))
  refine ⟨legalSMin p,legalKappa p,legalSMin_pos p,legalKappa_pos p,
    max (max N₁ N₂) (max (max N₃ N₄) (2*p.K)),?_⟩
  intro D hD n G _ hd e hq hq'
  have h₁ : N₁ ≤ D := by omega
  have h1 : 1 ≤ D := hN₁.trans h₁
  have hQ : (0 : ℝ) < p.Q D := Nat.cast_pos.mpr (p.Q_pos (by omega))
  have hhalf : (p.K : ℝ)/(p.Q D : ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hQ]
    have hKD : 2*(p.K : ℝ) ≤ D := by exact_mod_cast (by omega : 2*p.K ≤ D)
    linarith [p.D_le_Q D]
  let μ : FinDist (MarkSpace G (p.Q D)) := constBernoulliProd _ hq hq'
  let B := BadDeg G p D e
  let P := EPaths G p D e
  let S := ESmallC G p D e
  let F : Set (MarkSpace G (p.Q D)) := {z | ¬ MarkCertificateOnMarks G p D (legalSMin p) z e}
  let A : Set (MarkSpace G (p.Q D)) := {z | z ∈ F ∧ z ∉ S ∧ z ∉ P}
  let t := Real.exp (-(D : ℝ)^β)
  have hsub : F ⊆ ((B ∪ (P \ B)) ∪ S) ∪ A := by
    intro z hz
    by_cases hb : z ∈ B
    · exact Or.inl (Or.inl (Or.inl hb))
    by_cases hp : z ∈ P
    · exact Or.inl (Or.inl (Or.inr ⟨hp,hb⟩))
    by_cases hs' : z ∈ S
    · exact Or.inl (Or.inr hs')
    exact Or.inr ⟨hz,hs',hp⟩
  have ht : Real.exp (-(D : ℝ)^(1/2 : ℝ)) ≤ t :=
    Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h1) hβhalf))
  have hb : μ.probOf B ≤ t := H₁ D h₁ G hd e hq hq'
  have hp : μ.probOf (P \ B) ≤ p.J.card*t := (prob_ePaths_le G e p h1 hd hq hq').trans
    (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))
  have hsmall : μ.probOf S ≤ t := by
    apply (prob_eSmallC_le G e p h1 hd hq hq' hhalf).trans
    apply le_trans _ ht
    apply Real.exp_le_exp.mpr
    have hc := mul_le_mul_of_nonneg_left (p.D_le_Q D) (show 0 ≤ cleanRate p/8 by
      exact div_nonneg (Real.exp_pos _).le (by norm_num))
    linarith [H₃ D (by omega)]
  have hcond : μ.probOf A ≤ t := by
    apply (prob_cond_badCert_le G p e h1 hq hq' hhalf).trans
    apply le_trans _ ht
    apply Real.exp_le_exp.mpr
    have hc := mul_le_mul_of_nonneg_left (p.D_le_Q D) (show 0 ≤ legalSMin p/4 by
      exact div_nonneg (legalSMin_pos p).le (by norm_num))
    linarith [H₄ D (by omega)]
  calc
    μ.probOf F ≤ ((p.J.card : ℝ)+3)*t := by
      linarith only [μ.probOf_mono hsub,μ.probOf_union_le ((B ∪ (P \ B)) ∪ S) A,
        μ.probOf_union_le (B ∪ (P \ B)) S, μ.probOf_union_le B (P \ B),hb,hp,hsmall,hcond]
    _ ≤ _ := by simpa [t] using H₂ D (by omega)

/-- Transfer the mark bound along the mark projection of a finite tape distribution. -/
theorem lemma_legal_of_markPushforward (p : Params) :
    ∃ sMin κ₂ : ℝ, 0 < sMin ∧ 0 < κ₂ ∧ ∃ D₅ : ℕ, ∀ D : ℕ, D₅ ≤ D →
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.maxDegree ≤ D →
      ∀ (e : G.edgeSet) (μ : FinDist (TapeSpace G (p.Q D) p.R p.rLoc))
        (hq0 : 0 ≤ (p.K : ℝ)/(p.Q D : ℝ)) (hq1 : (p.K : ℝ)/(p.Q D : ℝ) ≤ 1),
        μ.map (tapeMarkSpace G) = constBernoulliProd _ hq0 hq1 →
        μ.probOf {ω | ¬ MarkCertificate G p D sMin ω e} ≤ Real.exp (-(D : ℝ)^κ₂) := by
  obtain ⟨s,k,hs,hk,N,H⟩ := lemma_legal_on_marks p
  refine ⟨s,k,hs,hk,N,?_⟩
  intro D hD n G _ hd e μ hq hq' hmap
  let A : Set (MarkSpace G (p.Q D)) := {z | ¬ MarkCertificateOnMarks G p D s z e}
  calc
    _ = μ.probOf ((tapeMarkSpace G) ⁻¹' A) :=
      μ.probOf_congr fun ω => not_congr (markCertificate_iff_onMarks G p D s ω e)
    _ = (μ.map (tapeMarkSpace G)).probOf A := (μ.map_probOf _ _).symm
    _ ≤ _ := by rw [hmap]; exact H D hD n G hd e hq hq'

end LemmaLegal

end AECC.TrajMoments
