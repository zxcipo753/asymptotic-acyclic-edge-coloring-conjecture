import AECC.Defs
import AECC.ProbTools
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-! # Intermediate cycles and mixed squares

The distribution theorem is used only through its edge marginals, locality,
and estimates for prescribing a finite set of colored and blank edges.
-/

namespace AECC.TrajMoments

open Classical Filter AECC.ProbTools
open scoped BigOperators

set_option maxHeartbeats 2000000

noncomputable section

/-- The distribution theorem, with the independent coordinates indexed by graph edges. -/
structure HostData (p : Params) where
  sMin : ℝ
  hsMin_pos : 0 < sMin
  κ : ℝ
  hκ_pos : 0 < κ
  D₀ : ℕ
  hD₀_pos : 1 ≤ D₀
  hKd : ∀ {D : ℕ}, D₀ ≤ D → p.K ≤ p.d D
  C_loc : ℕ
  rPhi : ℕ
  edgeDist : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D : ℕ}, D₀ ≤ D → (e : G.edgeSet) → FinDist (EdgeTape G (p.Q D) p.R p.rLoc e)
  goodEvent_dependsOn : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (u : Fin n) (ℓ : ℕ),
    EventDependsOn (GoodEvent G p D sMin u ℓ) (edgeInBallFinset G u (ℓ + C_loc))
  goodEvent_compl_prob_le : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D : ℕ} (hD : D₀ ≤ D), G.maxDegree ≤ D → ∀ (u : Fin n) (ℓ : ℕ),
    ℓ ≤ Nat.ceil ((Real.log (D : ℝ)) ^ 2) + 4 →
    (prodDist (edgeDist G hD)).probOf (GoodEvent G p D sMin u ℓ)ᶜ ≤
      Real.exp (-((D : ℝ) ^ κ))
  tapePhi_dependsOn : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (e : G.edgeSet),
    ProbTools.DependsOn (fun ω => tapePhi G p D ω e) (edgeNearEdgeFinset G e rPhi)
  tapePhi_proper : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (ω : TapeSpace G (p.Q D) p.R p.rLoc),
    IsProperPartialColoring G (tapePhi G p D ω)
  tapePhi_no_short_cycle : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (ω : TapeSpace G (p.Q D) p.R p.rLoc),
    NoShortBichromaticCycle G p.g (tapePhi G p D ω)
  joint_prob_le : ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D : ℕ} (hD : D₀ ≤ D), G.maxDegree ≤ D → ∀ (u : Fin n) (ℓ : ℕ),
    ℓ ≤ Nat.ceil ((Real.log (D : ℝ)) ^ 2) + 4 →
    ∀ (F : Finset (Assign G (p.Q D))) (H : Finset G.edgeSet), Compatible G F →
    (∀ x ∈ F, x.1 ∉ H) → (∀ e ∈ H, EdgeInBall G u ℓ e) →
    F.card + H.card ≤ Nat.floor ((D : ℝ) ^ p.θ) →
    ∀ extra : Set (TapeSpace G (p.Q D) p.R p.rLoc), extra ⊆ GoodEvent G p D sMin u ℓ →
    (prodDist (edgeDist G hD)).probOf
      {ω | (∀ x ∈ F, tapePhi G p D ω x.1 = some x.2) ∧
        (∀ e ∈ H, tapePhi G p D ω e = none) ∧ ω ∈ extra} ≤
      (p.ρ / (D : ℝ)) ^ F.card * p.η ^ H.card

noncomputable def HostData.tapeDist {p : Params} (hd : HostData p)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {D : ℕ} (hD : hd.D₀ ≤ D) : FinDist (TapeSpace G (p.Q D) p.R p.rLoc) :=
  prodDist (hd.edgeDist G hD)

private theorem compatible_of_realized {n Q : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {Φ : G.edgeSet → Option (Fin Q)} (hp : IsProperPartialColoring G Φ)
    {F : Finset (Assign G Q)} (h : ∀ x ∈ F, Φ x.1 = some x.2) : Compatible G F := by
  intro x hx y hy hxy r hr hs
  have he : x.1 ≠ y.1 := by
    intro he
    apply hxy
    exact Prod.ext he (Option.some.inj ((h x hx).symm.trans ((congrArg Φ he).trans (h y hy))))
  rcases r with e | ⟨v, c⟩
  · exact he (hr.trans hs.symm)
  · exact hp x.1 y.1 he x.2 y.2 (h x hx) (h y hy)
      ⟨v, hr.2, hs.2⟩ (hr.1.trans hs.1.symm)

/-- A prescription inconsistent with a proper partial coloring has zero mass. -/
theorem HostData.prescription_prob_le {p : Params} (hd : HostData p)
    {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {D : ℕ}
    (hD : hd.D₀ ≤ D) (hdeg : G.maxDegree ≤ D) (u : Fin n) (ℓ : ℕ)
    (hℓ : ℓ ≤ BudgetParams.L D + 4)
    (F : Finset (Assign G (p.Q D))) (H : Finset G.edgeSet)
    (hball : ∀ e ∈ H, EdgeInBall G u ℓ e)
    (hsize : F.card + H.card ≤ Nat.floor ((D : ℝ) ^ p.θ))
    (extra : Set (TapeSpace G (p.Q D) p.R p.rLoc)) (hextra : extra ⊆ GoodEvent G p D hd.sMin u ℓ) :
    (hd.tapeDist G hD).probOf
      {ω | (∀ x ∈ F, tapePhi G p D ω x.1 = some x.2) ∧
        (∀ e ∈ H, tapePhi G p D ω e = none) ∧ ω ∈ extra} ≤
      (p.ρ / (D : ℝ)) ^ F.card * p.η ^ H.card := by
  classical
  by_cases h : ∃ ω : TapeSpace G (p.Q D) p.R p.rLoc,
      (∀ x ∈ F, tapePhi G p D ω x.1 = some x.2) ∧
      (∀ e ∈ H, tapePhi G p D ω e = none)
  · obtain ⟨ω, hf, hh⟩ := h
    refine hd.joint_prob_le G hD hdeg u ℓ hℓ F H
      (compatible_of_realized (hd.tapePhi_proper G D ω) hf) ?_ hball hsize extra hextra
    intro x hx he
    have hne := (hf x hx).symm.trans (hh _ he); simp at hne
  · have hzero : {ω | (∀ x ∈ F, tapePhi G p D ω x.1 = some x.2) ∧
          (∀ e ∈ H, tapePhi G p D ω e = none) ∧ ω ∈ extra} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro ω ⟨hf, hh, _⟩
      exact h ⟨ω, hf, hh⟩
    rw [hzero, FinDist.probOf_empty]
    exact mul_nonneg (pow_nonneg (div_nonneg p.ρ_pos.le (Nat.cast_nonneg _)) _)
      (pow_nonneg p.hη_pos.le _)

/-- Unroll a moment one witness at a time. A child is charged for its entire
prescription at depth zero. This allows witnesses at different depths to overlap. -/
private theorem extension_moment {Ω S I : Type*} [Fintype Ω] (μ : FinDist Ω)
    (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) (A : S → Set Ω) (weight : S → ℝ)
    (next : S → Finset I) (child : S → I → S) (valid : ℕ → S → Prop)
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (base : ∀ s, valid 0 s → μ.probOf (A s) ≤ weight s)
    (stay : ∀ t s, valid (t+1) s → valid t s)
    (step : ∀ t s, valid (t+1) s → ∀ i ∈ next s, valid t (child s i))
    (count : ∀ t s, valid (t+1) s → ∀ ω, X ω * FinDist.ind (A s) ω ≤
      C * FinDist.ind (A s) ω + ∑ i ∈ next s, FinDist.ind (A (child s i)) ω)
    (charge : ∀ t s, valid (t+1) s →
      ∑ i ∈ next s, weight (child s i) ≤ B * weight s)
    (k : ℕ) (s : S) (hs : valid k s) :
    μ.expect (fun ω => X ω ^ k * FinDist.ind (A s) ω) ≤ (C+B)^k * weight s := by
  induction k generalizing s with
  | zero => simpa only [pow_zero, one_mul, μ.expect_ind] using base s hs
  | succ t ih =>
    let Y := fun (s' : S) (ω : Ω) => X ω ^ t * FinDist.ind (A s') ω
    have point (ω : Ω) : X ω ^ (t+1) * FinDist.ind (A s) ω ≤
        C * Y s ω + ∑ i ∈ next s, Y (child s i) ω := by
      have h := mul_le_mul_of_nonneg_left (count t s hs ω) (pow_nonneg (hX ω) t)
      simpa only [Y, pow_succ, mul_add, Finset.mul_sum, mul_assoc, mul_left_comm,
        mul_comm] using h
    calc
      _ ≤ μ.expect (fun ω => C * Y s ω + ∑ i ∈ next s, Y (child s i) ω) :=
        μ.expect_mono point
      _ = C * μ.expect (Y s) + ∑ i ∈ next s, μ.expect (Y (child s i)) := by
        rw [μ.expect_add, μ.expect_const_mul, μ.expect_sum]
      _ ≤ C * ((C+B)^t * weight s) + ∑ i ∈ next s, (C+B)^t * weight (child s i) :=
        add_le_add (mul_le_mul_of_nonneg_left (ih s (stay t s hs)) hC)
          (Finset.sum_le_sum fun i hi => ih _ (step t s hs i hi))
      _ ≤ C * ((C+B)^t * weight s) + (C+B)^t * (B * weight s) := by
        rw [← Finset.mul_sum]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (charge t s hs)
          (pow_nonneg (add_nonneg hC hB) _))
      _ = _ := by rw [pow_succ] <;> ring

section Squares

variable {n Q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (u v : Fin n)

/-- An oriented pair of arms and a label, before testing the tape. -/
private abbrev SquareFrame (Q : ℕ) :=
  {z : Fin Q × G.neighborSet u × G.neighborSet v //
    z.2.1.val ≠ v ∧ z.2.2.val ≠ u ∧ G.Adj z.2.1.val z.2.2.val}

private abbrev leftArm (i : SquareFrame G u v Q) : G.edgeSet :=
  ⟨s(u, i.val.2.1.val), i.val.2.1.property⟩

private abbrev rightArm (i : SquareFrame G u v Q) : G.edgeSet :=
  ⟨s(v, i.val.2.2.val), i.val.2.2.property⟩

private abbrev opposite (i : SquareFrame G u v Q) : G.edgeSet :=
  ⟨s(i.val.2.1.val, i.val.2.2.val), i.property.2.2⟩

private abbrev leftAssign (i : SquareFrame G u v Q) : Assign G Q :=
  (leftArm G u v i, i.val.1)

private abbrev rightAssign (i : SquareFrame G u v Q) : Assign G Q :=
  (rightArm G u v i, i.val.1)

private theorem arms_ne (huv : G.Adj u v) (i : SquareFrame G u v Q) :
    leftAssign G u v i ≠ rightAssign G u v i := by
  intro h
  have he : s(u, i.val.2.1.val) = s(v, i.val.2.2.val) :=
    congrArg (fun a : Assign G Q => a.1.val) h
  have hm : u ∈ s(v, i.val.2.2.val) := he ▸ Sym2.mem_mk_left u _
  rcases Sym2.mem_iff.mp hm with h | h
  · exact huv.ne h
  · exact i.property.2.1 h.symm

private abbrev Prescription (Q : ℕ) := Finset (Assign G Q) × Finset G.edgeSet

private def extendSquare (s : Prescription G Q) (i : SquareFrame G u v Q) : Prescription G Q :=
  (insert (leftAssign G u v i) (insert (rightAssign G u v i) s.1), insert (opposite G u v i) s.2)

private noncomputable def freshSquares (s : Prescription G Q) : Finset (SquareFrame G u v Q) := by
  classical
  exact Finset.univ.filter fun i =>
    i.val.1 ∉ s.1.image Prod.snd ∧ opposite G u v i ∉ s.2

private theorem extend_card (huv : G.Adj u v) (s : Prescription G Q)
    {i : SquareFrame G u v Q} (hi : i ∈ freshSquares G u v s) :
    (extendSquare G u v s i).1.card = s.1.card + 2 ∧
    (extendSquare G u v s i).2.card = s.2.card + 1 := by
  classical
  obtain ⟨hc, he⟩ := (Finset.mem_filter.mp hi).2
  have hl : leftAssign G u v i ∉ s.1 := fun h => hc (Finset.mem_image_of_mem Prod.snd h)
  have hr : rightAssign G u v i ∉ s.1 := fun h => hc (Finset.mem_image_of_mem Prod.snd h)
  have hn : leftAssign G u v i ∉ insert (rightAssign G u v i) s.1 := by
    simp [arms_ne G u v huv i, hl]
  simp only [extendSquare, Finset.card_insert_of_notMem hn, Finset.card_insert_of_notMem hr,
    Finset.card_insert_of_notMem he, and_self, Nat.add_assoc]

private noncomputable def incidentColor (Φ : G.edgeSet → Option (Fin Q)) (x : Fin n) :
    Option (Fin Q) :=
  if h : G.Adj u x then Φ ⟨s(u,x), h⟩ else none

/-- Each previously prescribed opposite edge excludes at most two side
labels, one for either choice of its endpoint adjacent to the root. -/
private noncomputable def usedSquareColors (Φ : G.edgeSet → Option (Fin Q))
    (s : Prescription G Q) : Finset (Fin Q) := by
  classical
  exact s.1.image Prod.snd ∪ s.2.biUnion fun e =>
    e.val.toFinset.biUnion fun x => (incidentColor G u Φ x).toFinset

private theorem usedSquareColors_card (Φ : G.edgeSet → Option (Fin Q)) (s : Prescription G Q) :
    (usedSquareColors G u Φ s).card ≤ s.1.card + 2 * s.2.card := by
  classical
  have single (x : Fin n) : (incidentColor G u Φ x).toFinset.card ≤ 1 := by
    cases incidentColor G u Φ x <;> simp
  have two (e : G.edgeSet) :
      (e.val.toFinset.biUnion fun x => (incidentColor G u Φ x).toFinset).card ≤ 2 := by
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _x ∈ e.val.toFinset, 1 := Finset.sum_le_sum fun x _ => single x
      _ ≤ 2 := by simp only [Finset.sum_const, smul_eq_mul, mul_one, Sym2.card_toFinset]; split <;> decide
  apply (Finset.card_union_le _ _).trans
  refine Nat.add_le_add Finset.card_image_le (Finset.card_biUnion_le.trans ?_)
  simpa [Nat.mul_comm] using Finset.sum_le_sum (s := s.2) (fun e _ => two e)

private def Prescribed (Φ : G.edgeSet → Option (Fin Q)) (s : Prescription G Q) : Prop :=
  (∀ x ∈ s.1, Φ x.1 = some x.2) ∧ (∀ e ∈ s.2, Φ e = none)

/-- Pointwise expansion before taking expectations. The first term accounts
for repetitions in the ordinary power of the count. -/
private theorem square_expansion (Φ : G.edgeSet → Option (Fin Q)) (s : Prescription G Q)
    (hs : Prescribed G Φ s) :
    W0Count G Φ u v ≤ s.1.card + 2 * s.2.card +
      ((freshSquares G u v s).filter fun i => Prescribed G Φ (extendSquare G u v s i)).card := by
  classical
  let T := (freshSquares G u v s).filter fun i => Prescribed G Φ (extendSquare G u v s i)
  have hsub : (Finset.univ.filter fun a : Fin Q =>
        ∃ x y : Fin n, ∃ hxy : G.Adj x y,
          IsSquareArm G Φ u v a x y ∧ Φ ⟨s(x,y), hxy⟩ = none) ⊆
      usedSquareColors G u Φ s ∪ T.image (fun i => i.val.1) := by
    intro a ha
    obtain ⟨x,y,hxy,⟨_, huy, hvx, _, _, ⟨hux, hl⟩, ⟨hvy, hr⟩, _⟩, hb⟩ :=
      (Finset.mem_filter.mp ha).2
    let i : SquareFrame G u v Q :=
      ⟨(a, ⟨x,hux⟩, ⟨y,hvy⟩), hvx.symm, huy.symm, hxy⟩
    by_cases hc : a ∈ s.1.image Prod.snd
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hc)
    by_cases he : opposite G u v i ∈ s.2
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      refine Finset.mem_biUnion.mpr ⟨_, he, ?_⟩
      refine Finset.mem_biUnion.mpr ⟨x, Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y), ?_⟩
      simp [incidentColor, hux, hl]
    · refine Finset.mem_union_right _ ?_
      refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, he⟩
      · constructor
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hl
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hr
          · exact hs.1 z hz
        · intro e he'
          rcases Finset.mem_insert.mp he' with rfl | he'
          · exact hb
          · exact hs.2 e he'
  have hW0 : W0Count G Φ u v = (Finset.univ.filter fun a : Fin Q =>
      ∃ x y : Fin n, ∃ hxy : G.Adj x y,
        IsSquareArm G Φ u v a x y ∧ Φ ⟨s(x,y), hxy⟩ = none).card := by
    unfold W0Count
    exact congrArg Finset.card (Finset.ext fun a => by simp)
  rw [hW0]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (usedSquareColors_card G u Φ s) Finset.card_image_le))

end Squares

private theorem w0_moment {n D : ℕ} (b : BudgetParams) (hd : HostData b.toParams)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hD : hd.D₀ ≤ D)
    (hdeg : G.maxDegree ≤ D) (u v : Fin n) (huv : G.Adj u v) (k : ℕ)
    (hsize : 3*k ≤ Nat.floor ((D : ℝ) ^ b.toParams.θ)) :
    (hd.tapeDist G hD).expect (fun ω =>
      (W0Count G (tapePhi G b.toParams D ω) u v : ℝ)^k *
      FinDist.ind (GoodEvent G b.toParams D hd.sMin u (BudgetParams.L D + 4)) ω) ≤
      (4*(k : ℝ) + (b.toParams.Q D : ℝ) * (D : ℝ)^2 * (b.pStar D)^2 * b.η)^k := by
  classical
  let Q := b.toParams.Q D
  let μ := hd.tapeDist G hD
  let Φ := tapePhi G b.toParams D
  let Good := GoodEvent G b.toParams D hd.sMin u (BudgetParams.L D + 4)
  let X := fun ω => (W0Count G (Φ ω) u v : ℝ)
  let A := fun s : Prescription G Q => {ω | Prescribed G (Φ ω) s ∧ ω ∈ Good}
  let W := fun s : Prescription G Q => (b.pStar D)^s.1.card * b.η^s.2.card
  let valid := fun (t : ℕ) (s : Prescription G Q) =>
    s.1.card + 2*t ≤ 2*k ∧ s.2.card + t ≤ k ∧
    ∀ e ∈ s.2, EdgeInBall G u (BudgetParams.L D + 4) e
  have hp : 0 ≤ b.pStar D := div_nonneg b.ρ_pos.le (Nat.cast_nonneg _)
  have hw (s : Prescription G Q) : 0 ≤ W s :=
    mul_nonneg (pow_nonneg hp _) (pow_nonneg b.η_pos.le _)
  let B := (Q : ℝ) * (D : ℝ)^2 * (b.pStar D)^2 * b.η
  have hB : 0 ≤ B := by dsimp [B]; positivity [b.η_pos]
  have h := extension_moment μ X (fun ω => Nat.cast_nonneg _) A W
    (freshSquares G u v) (extendSquare G u v) valid (C := 4*(k : ℝ))
    (by positivity) hB
  have hm : μ.expect (fun ω => X ω ^ k * FinDist.ind (A (∅,∅)) ω) ≤
      (4*(k : ℝ)+B)^k * W (∅,∅) := by
    apply h
    · rintro s ⟨hf,hh,hball⟩
      have hsz : s.1.card + s.2.card ≤ Nat.floor ((D : ℝ) ^ b.toParams.θ) := by omega
      have hbase := hd.prescription_prob_le G hD hdeg u _ le_rfl s.1 s.2 hball hsz Good
        (fun _ hω => hω)
      change _ ≤ (b.ρ / (D : ℝ)) ^ s.1.card * b.η ^ s.2.card at hbase
      simpa only [A, Prescribed, and_assoc, W, BudgetParams.pStar, μ, Φ] using hbase
    · rintro t s ⟨hf,hh,hball⟩
      exact ⟨by omega, by omega, hball⟩
    · rintro t s ⟨hf,hh,hball⟩ i hi
      obtain ⟨hf',hh'⟩ := extend_card G u v huv s hi
      refine ⟨by omega, by omega, ?_⟩
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · refine ⟨i.val.2.1.val, Sym2.mem_mk_left _ _, ?_⟩
        exact ⟨SimpleGraph.Walk.cons ((G.mem_neighborSet _ _).mp i.val.2.1.property) .nil,
          by simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]; omega⟩
      · exact hball e he
    · rintro t s ⟨hf,hh,hball⟩ ω
      by_cases hω : ω ∈ A s
      · obtain ⟨hs,hgood⟩ := hω
        have he := square_expansion G u v (Φ ω) s hs
        have hc : s.1.card + 2 * s.2.card ≤ 4*k := by omega
        have hnat := he.trans (Nat.add_le_add_right hc _)
        rw [FinDist.ind_apply_mem (show ω ∈ A s from ⟨hs,hgood⟩), mul_one, mul_one]
        have hsum : (∑ i ∈ freshSquares G u v s, FinDist.ind (A (extendSquare G u v s i)) ω) =
            (((freshSquares G u v s).filter fun i => Prescribed G (Φ ω) (extendSquare G u v s i)).card : ℝ) := by
          simp only [FinDist.ind, A, Set.mem_setOf_eq, hgood, and_true, Finset.sum_boole]
          exact congrArg Nat.cast (congrArg Finset.card (Finset.ext fun _ => Iff.rfl))
        rw [hsum]
        dsimp only [X]
        exact_mod_cast hnat
      · rw [FinDist.ind_apply_notMem hω, mul_zero, mul_zero, zero_add]
        exact Finset.sum_nonneg fun i _ => FinDist.ind_nonneg _ _
    · intro t s _hs
      let T := freshSquares G u v s
      have hcard : T.card ≤ Q * D^2 := by
        calc
          _ ≤ Fintype.card (SquareFrame G u v Q) := Finset.card_le_univ _
          _ ≤ Fintype.card (Fin Q × G.neighborSet u × G.neighborSet v) :=
            Fintype.card_le_of_injective Subtype.val Subtype.val_injective
          _ = Q * (G.degree u * G.degree v) := by simp [G.card_neighborSet_eq_degree]
          _ ≤ _ := by
            rw [pow_two]
            exact Nat.mul_le_mul_left Q (Nat.mul_le_mul
              ((G.degree_le_maxDegree u).trans hdeg) ((G.degree_le_maxDegree v).trans hdeg))
      have hterm (i) (hi : i ∈ T) : W (extendSquare G u v s i) =
          (b.pStar D)^2 * b.η * W s := by
        obtain ⟨hf,hh⟩ := extend_card G u v huv s hi
        dsimp only [W]
        rw [hf,hh,pow_add,pow_succ b.η s.2.card]
        ring
      calc
        _ = ∑ _i ∈ T, (b.pStar D)^2 * b.η * W s := Finset.sum_congr rfl hterm
        _ = (T.card : ℝ) * ((b.pStar D)^2 * b.η * W s) := by simp
        _ ≤ ((Q : ℝ) * (D : ℝ)^2) * ((b.pStar D)^2 * b.η * W s) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
            (mul_nonneg (mul_nonneg (sq_nonneg _) b.η_pos.le) (hw s))
        _ = B * W s := by dsimp [B]; ring
    · simp [valid]
  have hroot : A (∅,∅) = Good := by ext ω; simp [A, Prescribed]
  simpa [hroot, W, X, μ, Φ, Good, B, Q] using hm

private lemma eventually_log_pow_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (r : ℕ) :
    ∀ᶠ D : ℕ in atTop, (Real.log (D : ℝ)) ^ r ≤ c * (D : ℝ)^a := by
  have h := (isLittleO_log_rpow_rpow_atTop (r : ℝ) ha).bound hc
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, eventually_ge_atTop 1] with D hD h1
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast h1)
  change ‖Real.log (D : ℝ) ^ (r : ℝ)‖ ≤ c * ‖(D : ℝ)^a‖ at hD
  rwa [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hD

private theorem eventually_k_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ D : ℕ in atTop, (BudgetParams.k D : ℝ) ≤ c * (D : ℝ)^a := by
  have hpow : Tendsto (fun D : ℕ => (D : ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_log_pow_le ha (half_pos hc) 3,
    hpow.eventually_ge_atTop (2/c)] with D hlog hD
  have hone := (div_le_iff₀ hc).mp hD
  have hceil := Nat.ceil_lt_add_one (pow_nonneg (Real.log_natCast_nonneg D) 3)
  change (⌈(Real.log (D : ℝ))^3⌉₊ : ℝ) ≤ _
  linarith

private theorem tail_of_moment {Ω : Type*} [Fintype Ω] (μ : FinDist Ω)
    (X : Ω → ℝ) (hn : ∀ ω, 0 ≤ X ω) (A : Set Ω) {k : ℕ} {t c : ℝ}
    (ht : 0 < t) (hc : 0 ≤ c) (hct : c ≤ t/10)
    (hm : μ.expect (fun ω => X ω ^ k * FinDist.ind A ω) ≤ c^k) :
    μ.probOf {ω | t < X ω ∧ ω ∈ A} ≤ (10 : ℝ)⁻¹ ^ k := by
  have h := markov_pow_on_event_lt μ X hn A ht k
  calc
    μ.probOf {ω | t < X ω ∧ ω ∈ A} ≤ μ.probOf (A ∩ {ω | t < X ω}) :=
      μ.probOf_mono fun _ hω => ⟨hω.2,hω.1⟩
    _ ≤ μ.expect (fun ω => X ω ^ k * FinDist.ind A ω) / t^k := h
    _ ≤ (t/10)^k / t^k := div_le_div_of_nonneg_right
      (hm.trans (pow_le_pow_left₀ hc hct k)) (pow_nonneg ht.le _)
    _ = _ := by rw [← div_pow]; congr 1 <;> field_simp [ht.ne']

/-- Tail for side colors whose opposite edge is already blank. The threshold
in the eventual quantifier is uniform over the size and choice of graph. -/
theorem w0Count_tail_le (b : BudgetParams) (hd : HostData b.toParams) :
    ∀ᶠ D : ℕ in atTop, ∀ (hD : hd.D₀ ≤ D) {n : ℕ} (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj], G.maxDegree ≤ D → ∀ u v : Fin n, G.Adj u v →
      (hd.tapeDist G hD).probOf
        {ω | b.w * (D : ℝ) < (W0Count G (tapePhi G b.toParams D ω) u v : ℝ) ∧
          ω ∈ GoodEvent G b.toParams D hd.sMin u (BudgetParams.L D + 4)} ≤
        (10 : ℝ)⁻¹ ^ BudgetParams.k D := by
  have hw : 0 < b.w := div_pos b.γ_pos (by norm_num)
  filter_upwards [eventually_k_le b.toParams.θ_pos (show (0 : ℝ) < 1/3 by norm_num),
    eventually_k_le (show (0 : ℝ) < 1 by norm_num) (show 0 < b.w/160 by positivity),
    eventually_ge_atTop 8] with D hcap hsmall h8
  intro hD n G _ hdeg u v huv
  have hdpos : 0 < (D : ℝ) := by exact_mod_cast (by omega : 0 < D)
  have hcap' : 3 * BudgetParams.k D ≤ Nat.floor ((D : ℝ)^b.toParams.θ) := by
    apply Nat.le_floor
    push_cast
    linarith
  rw [Real.rpow_one] at hsmall
  have hQ : (b.toParams.Q D : ℝ) ≤ 5/4 * (D : ℝ) := by
    have hα : b.α ≤ 9/8 := by dsimp [BudgetParams.α]; linarith [b.E₀_le_half]
    have hceil := Nat.ceil_lt_add_one (a := b.α*(D : ℝ))
      (mul_nonneg (by linarith [b.α_gt_one]) hdpos.le)
    change (⌈b.α*(D : ℝ)⌉₊ : ℝ) ≤ _
    have h8' : (8 : ℝ) ≤ D := by exact_mod_cast h8
    linarith [mul_le_mul_of_nonneg_right hα hdpos.le]
  have hρ : b.ρ^2 ≤ 1 := by nlinarith [b.ρ_pos, b.ρ_lt_one]
  have hfac : (D : ℝ)^2 * (b.pStar D)^2 = b.ρ^2 := by
    unfold BudgetParams.pStar
    field_simp [hdpos.ne']
  refine tail_of_moment _ _ (fun _ => Nat.cast_nonneg _) _ (mul_pos hw hdpos) ?_
    ?_ (w0_moment b hd G hD hdeg u v huv _ hcap')
  · positivity [b.η_pos]
  · rw [mul_assoc (b.toParams.Q D : ℝ) ((D : ℝ)^2), hfac]
    have hqρ := mul_le_of_le_one_right (Nat.cast_nonneg (b.toParams.Q D)) hρ
    have hqη := mul_le_mul_of_nonneg_right (hqρ.trans hQ) b.η_pos.le
    unfold BudgetParams.η at hqη ⊢
    linarith [mul_nonneg hw.le hdpos.le]

section Cycles

variable {n Q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def walkEdges {u v : Fin n} (w : G.Walk u v) : Finset G.edgeSet :=
  Finset.univ.filter fun e : G.edgeSet => e.val ∈ w.edges

private theorem walkEdges_card {u : Fin n} {w : G.Walk u u} (hw : w.IsCycle) :
    (walkEdges G w).card = w.length := by
  classical
  have him : (walkEdges G w).image Subtype.val = w.edges.toFinset := by
    ext x
    constructor
    · intro hx
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp he).2
    · intro hx
      have h := List.mem_toFinset.mp hx
      exact Finset.mem_image.mpr ⟨⟨x,w.edges_subset_edgeSet h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, him,
    List.toFinset_card_of_nodup hw.edges_nodup, SimpleGraph.Walk.length_edges]

private theorem on_cycle_ball {Φ : G.edgeSet → Option (Fin Q)} {E : Finset G.edgeSet}
    {a c : Fin Q} (he : IsBichromaticCycleEdges G Φ E a c)
    {x : Fin n} {e₀ e : G.edgeSet} (h₀ : e₀ ∈ E) (hx : x ∈ e₀.val) (hm : e ∈ E) :
    EdgeInBall G x E.card e := by
  classical
  obtain ⟨_,r,w,hw,rfl,_⟩ := he
  have hxw := SimpleGraph.Walk.mem_support_of_mem_edges (Finset.mem_filter.mp h₀).2 hx
  let q := w.rotate x hxw
  have heq : e.val ∈ q.edges := (w.rotate_edges x hxw).mem_iff.mpr (Finset.mem_filter.mp hm).2
  let y := e.val.out.1
  have hy : y ∈ e.val := Sym2.out_fst_mem _
  have hyq := SimpleGraph.Walk.mem_support_of_mem_edges heq hy
  refine ⟨y,hy,q.takeUntil y hyq,?_⟩
  calc
    _ ≤ q.length := q.length_takeUntil_le_length hyq
    _ = w.length := w.length_rotate _ _
    _ = _ := (walkEdges_card G hw).symm

private theorem cycle_at_iff {g L : ℕ} {Φ : G.edgeSet → Option (Fin Q)}
    {E : Finset G.edgeSet} {v : Fin n} :
    E ∈ intermedCyclesAt G g L Φ v ↔
      g ≤ E.card ∧ E.card ≤ L ∧ (∃ e ∈ E, v ∈ e.val) ∧
        ∃ a c, IsBichromaticCycleEdges G Φ E a c := by
  classical
  simp [intermedCyclesAt]

/-- Each label in a bichromatic cycle occurs on an incident cycle edge at
each vertex of the cycle. Properness then identifies the edge uniquely. -/
private theorem incident_mem_cycle {Φ : G.edgeSet → Option (Fin Q)} (hp : IsProperPartialColoring G Φ)
    {E : Finset G.edgeSet} {a c : Fin Q} (hE : IsBichromaticCycleEdges G Φ E a c)
    {x : Fin n} {f e : G.edgeSet} (hf : f ∈ E) (hxf : x ∈ f.val)
    (hxe : x ∈ e.val) (hcol : Φ e = some a ∨ Φ e = some c) : e ∈ E := by
  classical
  obtain ⟨_,r,p,hpcy,rfl,hcols⟩ := hE
  have hx := SimpleGraph.Walk.mem_support_of_mem_edges (Finset.mem_filter.mp hf).2 hxf
  obtain ⟨y,hy,z,hz,hyz⟩ := (Set.one_lt_ncard_iff_nontrivial.mp
    (show 1 < (p.toSubgraph.neighborSet x).ncard by rw [hpcy.ncard_neighborSet_toSubgraph_eq_two hx]; decide))
  let ey : G.edgeSet := ⟨s(x,y),p.toSubgraph.adj_sub hy⟩
  let ez : G.edgeSet := ⟨s(x,z),p.toSubgraph.adj_sub hz⟩
  have hy' : ey ∈ walkEdges G p :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hy⟩
  have hz' : ez ∈ walkEdges G p :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hz⟩
  have hdiff : ey ≠ ez := by
    intro h
    have heq := congrArg Subtype.val h
    change s(x,y) = s(x,z) at heq
    exact hyz (Sym2.congr_right.mp heq)
  by_contra he
  have hyne : e ≠ ey := fun h => he (h.symm ▸ hy')
  have hzne : e ≠ ez := fun h => he (h.symm ▸ hz')
  have sep {e₁ e₂ : G.edgeSet} (hne : e₁ ≠ e₂) (h₁ : x ∈ e₁.val) (h₂ : x ∈ e₂.val)
      {d : Fin Q} (h₁' : Φ e₁ = some d) (h₂' : Φ e₂ = some d) : False :=
    hp _ _ hne _ _ h₁' h₂' ⟨x,h₁,h₂⟩ rfl
  have hxy : x ∈ ey.val := Sym2.mem_mk_left _ _
  have hxz : x ∈ ez.val := Sym2.mem_mk_left _ _
  rcases hcol with h | h <;> rcases hcols ey hy' with h₁ | h₁ <;>
    rcases hcols ez hz' with h₂ | h₂ <;>
    first | exact sep hyne hxe hxy h h₁ | exact sep hzne hxe hxz h h₂ |
            exact sep hdiff hxy hxz h₁ h₂

private noncomputable def pickEdge (E : Finset G.edgeSet) : Finset G.edgeSet :=
  if h : E.Nonempty then {h.choose} else ∅

private theorem pick_subset (E : Finset G.edgeSet) : pickEdge G E ⊆ E := by
  classical
  unfold pickEdge
  split_ifs with h
  · exact Finset.singleton_subset_iff.mpr h.choose_spec
  · exact Finset.empty_subset _

private theorem pick_card (E : Finset G.edgeSet) : (pickEdge G E).card ≤ 1 := by
  classical
  unfold pickEdge
  split_ifs <;> simp

private noncomputable def cyclePalette (Φ : G.edgeSet → Option (Fin Q)) (E : Finset G.edgeSet) :
    Finset (Fin Q) :=
  if h : ∃ ac : Fin Q × Fin Q, IsBichromaticCycleEdges G Φ E ac.1 ac.2 then
    {h.choose.1,h.choose.2} else ∅

private theorem palette_card (Φ : G.edgeSet → Option (Fin Q)) (E : Finset G.edgeSet) :
    (cyclePalette G Φ E).card ≤ 2 := by
  classical
  unfold cyclePalette
  split_ifs
  · exact Finset.card_le_two
  · simp

/-- Delete the same chosen edge of an intermediate cycle at every root that
sees the cycle. The number of new blanks is charged at their own endpoints. -/
theorem delete_intermediate_cycles {g L : ℕ} (Φ : G.edgeSet → Option (Fin Q))
    (hp : IsProperPartialColoring G Φ) (hn : NoShortBichromaticCycle G g Φ) :
    ∃ Ψ : G.edgeSet → Option (Fin Q), IsProperPartialColoring G Ψ ∧
      NoShortBichromaticCycle G (L+1) Ψ ∧
      (∀ v, blankDegreeOf G Ψ v ≤ blankDegreeOf G Φ v + ZCount G g L Φ v) ∧
      ∀ u v, W0Count G Ψ u v ≤ W0Count G Φ u v + WStarCount G g L Φ u v + 2*ZCount G g L Φ u := by
  classical
  let cycles := Finset.univ.biUnion (intermedCyclesAt G g L Φ)
  let cuts := cycles.biUnion (pickEdge G)
  let Ψ := fun e : G.edgeSet => if e ∈ cuts then none else Φ e
  have old {e : G.edgeSet} {a : Fin Q} (h : Ψ e = some a) : Φ e = some a := by
    simpa [Ψ, show e ∉ cuts by intro he; simp [Ψ,he] at h] using h
  have atRoot {E : Finset G.edgeSet} (hE : E ∈ cycles) {v : Fin n}
      {e : G.edgeSet} (he : e ∈ E) (hv : v ∈ e.val) : E ∈ intermedCyclesAt G g L Φ v := by
    obtain ⟨w,_,hw⟩ := Finset.mem_biUnion.mp hE
    obtain ⟨h₁,h₂,_,hc⟩ := (cycle_at_iff G).mp hw
    exact (cycle_at_iff G).mpr ⟨h₁,h₂,⟨e,he,hv⟩,hc⟩
  refine ⟨Ψ,fun e f hef a c he hf hv => hp e f hef a c (old he) (old hf) hv,?_,?_,?_⟩
  · intro r p hpc hlen a c
    by_contra h
    have hc (e : G.edgeSet) (he : e.val ∈ p.edges) : Ψ e = some a ∨ Ψ e = some c := by
      by_contra hcol
      exact h ⟨e,he,fun ha => hcol (Or.inl ha),fun hc => hcol (Or.inr hc)⟩
    have hcol (e : G.edgeSet) (he : e.val ∈ p.edges) : Φ e = some a ∨ Φ e = some c :=
      (hc e he).imp (fun h => old h) (fun h => old h)
    by_cases hshort : p.length < g
    · obtain ⟨e,he,ha,hc'⟩ := hn p hpc hshort a c
      exact (hcol e he).elim ha hc'
    let E := walkEdges G p
    have hcard : E.card = p.length := walkEdges_card G hpc
    have hr := (SimpleGraph.Walk.mem_support_iff_exists_mem_edges_of_not_nil hpc.not_nil).mp
      p.start_mem_support
    obtain ⟨z,hz,hrz⟩ := hr
    let e : G.edgeSet := ⟨z,p.edges_subset_edgeSet hz⟩
    have he : e ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩
    have hac : a ≠ c := by
      intro hh
      subst c
      obtain ⟨y,hy,z',hz',hyz⟩ := (Set.one_lt_ncard_iff_nontrivial.mp
        (show 1 < (p.toSubgraph.neighborSet r).ncard by
          rw [hpc.ncard_neighborSet_toSubgraph_eq_two p.start_mem_support]; decide))
      let f : G.edgeSet := ⟨s(r,y),p.toSubgraph.adj_sub hy⟩
      let f' : G.edgeSet := ⟨s(r,z'),p.toSubgraph.adj_sub hz'⟩
      have hne : f ≠ f' := by
        intro hh
        have hs : s(r,y) = s(r,z') := congrArg Subtype.val hh
        exact hyz (Sym2.congr_right.mp hs)
      exact hp f f' hne a a ((hcol f (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hy)).elim id id)
        ((hcol f' (SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mp hz')).elim id id)
        ⟨r,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩ rfl
    have hm : E ∈ cycles := Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,(cycle_at_iff G).mpr
      ⟨by omega,by omega,⟨e,he,hrz⟩,a,c,hac,r,p,hpc,rfl,fun f hf => hcol f (Finset.mem_filter.mp hf).2⟩⟩
    have hne : E.Nonempty := ⟨e,he⟩
    let f := hne.choose
    have hf : f ∈ cuts := Finset.mem_biUnion.mpr ⟨E,hm,by simp [pickEdge,hne,f]⟩
    have hfe : f.val ∈ p.edges := (Finset.mem_filter.mp hne.choose_spec).2
    rcases hc f hfe with h | h <;> simp [Ψ,hf] at h
  · intro v
    let T := intermedCyclesAt G g L Φ v
    have hsub : (Finset.univ.filter fun e : G.edgeSet => v ∈ e.val ∧ Ψ e = none) ⊆
        (Finset.univ.filter fun e : G.edgeSet => v ∈ e.val ∧ Φ e = none) ∪ T.biUnion (pickEdge G) := by
      intro e he
      obtain ⟨hv,hb⟩ := (Finset.mem_filter.mp he).2
      by_cases h : e ∈ cuts
      · obtain ⟨E,hE,he'⟩ := Finset.mem_biUnion.mp h
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨E,atRoot hE (pick_subset G E he') hv,he'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,by simpa [Ψ,h] using hb⟩)
    have hcost : (T.biUnion (pickEdge G)).card ≤ T.card := by
      apply Finset.card_biUnion_le.trans
      simpa using Finset.sum_le_sum (s := T) (fun E _ => pick_card G E)
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hcost _))
  · intro u v
    let T := intermedCyclesAt G g L Φ u
    let S₀ := Finset.univ.filter fun a : Fin Q => ∃ x y : Fin n, ∃ h : G.Adj x y,
      IsSquareArm G Φ u v a x y ∧ Φ ⟨s(x,y),h⟩ = none
    let Sstar := Finset.univ.filter fun a : Fin Q => ∃ x y : Fin n, ∃ h : G.Adj x y,
      IsSquareArm G Φ u v a x y ∧ ∃ E : Finset G.edgeSet, ∃ c d : Fin Q,
      g ≤ E.card ∧ E.card ≤ L ∧ ⟨s(x,y),h⟩ ∈ E ∧ c ≠ a ∧ d ≠ a ∧ IsBichromaticCycleEdges G Φ E c d
    have hsub : (Finset.univ.filter fun a : Fin Q => ∃ x y : Fin n, ∃ h : G.Adj x y,
        IsSquareArm G Ψ u v a x y ∧ Ψ ⟨s(x,y),h⟩ = none) ⊆
        (S₀ ∪ Sstar) ∪ T.biUnion (cyclePalette G Φ) := by
      intro a ha
      obtain ⟨x,y,hxy,⟨hux,huy,hvx,hvy,hne,⟨hx,h₁⟩,⟨hy,h₂⟩,hadj⟩,hb⟩ :=
        (Finset.mem_filter.mp ha).2
      have harm : IsSquareArm G Φ u v a x y :=
        ⟨hux,huy,hvx,hvy,hne,⟨hx,old h₁⟩,⟨hy,old h₂⟩,hadj⟩
      let f : G.edgeSet := ⟨s(x,y),hxy⟩
      by_cases hcut : f ∈ cuts
      · obtain ⟨E,hE,he⟩ := Finset.mem_biUnion.mp hcut
        have hf := pick_subset G E he
        obtain ⟨hg,hL,_,hc⟩ := (cycle_at_iff G).mp (atRoot hE hf (Sym2.mem_mk_left x y))
        have hpair : ∃ cd : Fin Q × Fin Q, IsBichromaticCycleEdges G Φ E cd.1 cd.2 := by
          obtain ⟨c,d,h⟩ := hc
          exact ⟨(c,d),h⟩
        let cd := hpair.choose
        have hcd : IsBichromaticCycleEdges G Φ E cd.1 cd.2 := hpair.choose_spec
        by_cases ha' : a = cd.1 ∨ a = cd.2
        · have hside : (⟨s(u,x),hx⟩ : G.edgeSet) ∈ E := incident_mem_cycle G hp hcd hf
            (Sym2.mem_mk_left x y) (Sym2.mem_mk_right u x)
            (ha'.imp (fun h => (old h₁).trans (congrArg some h))
              (fun h => (old h₁).trans (congrArg some h)))
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨E,atRoot hE hside (Sym2.mem_mk_left u x),?_⟩)
          simpa [cyclePalette,hpair,cd] using ha'
        · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,x,y,hxy,harm,E,cd.1,cd.2,hg,hL,hf,
              fun h => ha' (Or.inl h.symm),fun h => ha' (Or.inr h.symm),hcd⟩))
      · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,x,y,hxy,harm,?_⟩))
        change Ψ f = none at hb
        simpa [Ψ,hcut,f] using hb
    have hcost : (T.biUnion (cyclePalette G Φ)).card ≤ 2*T.card := by
      apply Finset.card_biUnion_le.trans
      simpa [Nat.mul_comm] using Finset.sum_le_sum (s := T) (fun E _ => palette_card G Φ E)
    unfold W0Count WStarCount ZCount
    convert (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (Finset.card_union_le _ _) hcost))

end Cycles

section LocalEvents

variable {n Q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private theorem cycle_transport {Φ Ψ : G.edgeSet → Option (Fin Q)} {E : Finset G.edgeSet}
    {a c : Fin Q} (h : IsBichromaticCycleEdges G Φ E a c) (hEq : ∀ e ∈ E, Φ e = Ψ e) :
    IsBichromaticCycleEdges G Ψ E a c := by
  obtain ⟨hac,r,w,hw,hE,hcol⟩ := h
  exact ⟨hac,r,w,hw,hE,fun e he => hEq e he ▸ hcol e he⟩

private theorem counts_local {u v : Fin n} {g L : ℕ} (huv : G.Adj u v)
    {Φ Ψ : G.edgeSet → Option (Fin Q)}
    (agree : ∀ e, EdgeInBall G u (L+4) e → Φ e = Ψ e) :
    W0Count G Φ u v = W0Count G Ψ u v ∧ WStarCount G g L Φ u v = WStarCount G g L Ψ u v := by
  classical
  have adjBall {s t : Fin n} (h : G.Adj s t) : InVertexBall G s 1 t :=
    ⟨SimpleGraph.Walk.cons h .nil,by simp⟩
  have ballStep {s : Fin n} {e : G.edgeSet} {r : ℕ} (hs : InVertexBall G u 1 s)
      (he : EdgeInBall G s r e) (hr : 1+r ≤ L+4) : EdgeInBall G u (L+4) e := by
    obtain ⟨x,hx,hball⟩ := he
    exact ⟨x,hx,inVertexBall_mono hr (inVertexBall_trans hs hball)⟩
  have arm {x y : Fin n} {a : Fin Q} {φ ψ : G.edgeSet → Option (Fin Q)}
      (h : IsSquareArm G φ u v a x y) (eq : ∀ e, EdgeInBall G u (L+4) e → φ e = ψ e) :
      IsSquareArm G ψ u v a x y ∧ InVertexBall G u 1 x := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,⟨hx,hc⟩,⟨hy,hd⟩,hxy⟩ := h
    exact ⟨⟨h₁,h₂,h₃,h₄,h₅,⟨hx,(eq _ ⟨u,Sym2.mem_mk_left _ _,inVertexBall_self _ _⟩).symm.trans hc⟩,
      ⟨hy,(eq _ ⟨v,Sym2.mem_mk_left _ _,inVertexBall_mono (by omega) (adjBall huv)⟩).symm.trans hd⟩,hxy⟩,
      adjBall hx⟩
  have oppBall {x y : Fin n} (hxy : G.Adj x y) (hb : InVertexBall G u 1 x) :
      EdgeInBall G u (L+4) ⟨s(x,y),hxy⟩ :=
    ⟨x,Sym2.mem_mk_left _ _,inVertexBall_mono (by omega) hb⟩
  have hsym := fun e he => (agree e he).symm
  constructor
  · unfold W0Count
    apply congrArg Finset.card
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨x,y,hxy,har,hb⟩
    · obtain ⟨ha,hx⟩ := arm har agree
      exact ⟨x,y,hxy,ha,(agree _ (oppBall hxy hx)).symm.trans hb⟩
    · obtain ⟨ha,hx⟩ := arm har hsym
      exact ⟨x,y,hxy,ha,(hsym _ (oppBall hxy hx)).symm.trans hb⟩
  · unfold WStarCount
    apply congrArg Finset.card
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨x,y,hxy,har,E,c,d,hg,hL,he,hc,hd,hE⟩
    · obtain ⟨ha,hx⟩ := arm har agree
      exact ⟨x,y,hxy,ha,E,c,d,hg,hL,he,hc,hd,cycle_transport G hE fun f hf =>
        agree f (ballStep hx (on_cycle_ball G hE he (Sym2.mem_mk_left x y) hf) (by omega))⟩
    · obtain ⟨ha,hx⟩ := arm har hsym
      exact ⟨x,y,hxy,ha,E,c,d,hg,hL,he,hc,hd,cycle_transport G hE fun f hf =>
        hsym f (ballStep hx (on_cycle_ball G hE he (Sym2.mem_mk_left x y) hf) (by omega))⟩

private theorem z_local {u : Fin n} {g L : ℕ} {Φ Ψ : G.edgeSet → Option (Fin Q)}
    (agree : ∀ e, EdgeInBall G u (L+4) e → Φ e = Ψ e) : ZCount G g L Φ u = ZCount G g L Ψ u := by
  classical
  apply congrArg Finset.card
  ext E
  rw [cycle_at_iff,cycle_at_iff]
  constructor <;> rintro ⟨hg,hL,⟨f,hf,hu⟩,a,c,hE⟩
  · exact ⟨hg,hL,⟨f,hf,hu⟩,a,c,cycle_transport G hE fun e he =>
      agree e (edgeInBall_mono (by omega) (on_cycle_ball G hE hf hu he))⟩
  · exact ⟨hg,hL,⟨f,hf,hu⟩,a,c,cycle_transport G hE fun e he =>
      (agree e (edgeInBall_mono (by omega) (on_cycle_ball G hE hf hu he))).symm⟩

private def rootBad (b : BudgetParams) (hd : HostData b.toParams) (D : ℕ) (u : Fin n) :
    Set (TapeSpace G (b.toParams.Q D) b.toParams.R b.toParams.rLoc) :=
  {ω | let Φ := tapePhi G b.toParams D ω
       let L := BudgetParams.L D
       ω ∉ GoodEvent G b.toParams D hd.sMin u (L+4) ∨
       b.z₀ * (D : ℝ) < ZCount G b.g L Φ u ∨
       ∃ v ∈ G.neighborFinset u,
         b.w * (D : ℝ) < W0Count G Φ u v ∨ b.w * (D : ℝ) < WStarCount G b.g L Φ u v}

private def supportOffset {p : Params} (hd : HostData p) := 5 + max hd.rPhi hd.C_loc

private theorem rootBad_local (b : BudgetParams) (hd : HostData b.toParams) (D : ℕ) (u : Fin n) :
    EventDependsOn (rootBad G b hd D u) (edgeInBallFinset G u (BudgetParams.L D + supportOffset hd)) := by
  intro ω₁ ω₂ hω
  let L := BudgetParams.L D
  have hc := Nat.le_max_right hd.rPhi hd.C_loc
  have hr := Nat.le_max_left hd.rPhi hd.C_loc
  have heq (e) (he : EdgeInBall G u (L+4) e) :
      tapePhi G b.toParams D ω₁ e = tapePhi G b.toParams D ω₂ e :=
    hd.tapePhi_dependsOn G D e ω₁ ω₂ fun f hf => hω f (mem_edgeInBallFinset.mpr
      (edgeInBall_mono (by dsimp [supportOffset,L]; omega)
        (edgeInBall_trans_near he (mem_edgeNearEdgeFinset.mp hf))))
  have good := hd.goodEvent_dependsOn G D u (L+4) ω₁ ω₂ fun e he =>
    hω e (mem_edgeInBallFinset.mpr (edgeInBall_mono (by dsimp [supportOffset,L]; omega)
      (mem_edgeInBallFinset.mp he)))
  have hz := z_local G (g := b.g) heq
  have near (v : Fin n) (hv : v ∈ G.neighborFinset u) :=
    counts_local G (g := b.g) ((G.mem_neighborFinset u v).mp hv) heq
  simp only [rootBad, Set.mem_setOf_eq]
  rw [good, hz]
  apply or_congr_right
  apply or_congr_right
  apply exists_congr
  intro v
  by_cases hv : v ∈ G.neighborFinset u
  · simp only [hv,true_and]; rw [(near v hv).1, (near v hv).2]
  · simp [hv]

private theorem sum_powers_lt {D : ℕ} (hD : 2 ≤ D) (r : ℕ) :
    ∑ i ∈ Finset.range (r+1), D^i < D^(r+1) := by
  induction r with
  | zero => simpa only [zero_add, Finset.sum_range_one, pow_zero, pow_one] using (show 1 < D from hD)
  | succ r ih =>
    rw [Finset.sum_range_succ, pow_succ D (r+1)]
    have := Nat.mul_le_mul_left (D^(r+1)) hD
    omega

end LocalEvents

private lemma log_ten_gt_two : (2 : ℝ) < Real.log 10 := by
  apply (Real.lt_log_iff_exp_lt (by norm_num)).mpr
  rw [show (2 : ℝ) = 1+1 by norm_num,Real.exp_add]
  have h3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  nlinarith [mul_pos (sub_pos.mpr h3) (add_pos (Real.exp_pos 1) (by norm_num : (0:ℝ)<3))]

private lemma eventually_lll_numeric {p : Params} (hd : HostData p) :
    ∀ᶠ D : ℕ in atTop,
      let q := (10 : ℝ)⁻¹ ^ BudgetParams.k D
      let r := BudgetParams.L D + supportOffset hd
      Real.exp (-((D : ℝ)^hd.κ)) ≤ q ∧
      4*((2+2*(D : ℝ))*q)*((D : ℝ)^(r+r+2)+1) ≤ 1 := by
  have h10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  let c := 2*(supportOffset hd : ℝ)+9
  have ht : Tendsto (fun D : ℕ => Real.log (D : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdelta : 0 < Real.log 10 - 2 := sub_pos.mpr log_ten_gt_two
  filter_upwards [eventually_k_le hd.hκ_pos (inv_pos.mpr h10),
    ht.eventually_ge_atTop (max 1 (c/(Real.log 10-2))), eventually_ge_atTop 8]
    with D hk hlarge hD
  let k := BudgetParams.k D
  let r := BudgetParams.L D + supportOffset hd
  let x := Real.log (D : ℝ)
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hlarge
  have hx : 0 ≤ x := by linarith
  have hc : c ≤ x*(Real.log 10-2) := (div_le_iff₀ hdelta).mp ((le_max_right _ _).trans hlarge)
  have hDD : (8 : ℝ) ≤ D := by exact_mod_cast hD
  have hDpos : 0 < (D : ℝ) := by linarith
  have qeq : (10 : ℝ)⁻¹ ^ k = Real.exp (-((k : ℝ)*Real.log 10)) := by
    rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num : (0 : ℝ) < 10),inv_pow]
  constructor
  · rw [qeq,Real.exp_le_exp]
    apply neg_le_neg
    apply (le_div_iff₀ h10).mp
    simpa only [div_eq_mul_inv, mul_comm, k] using hk
  · have hL : (BudgetParams.L D : ℝ) ≤ x^2+1 := (Nat.ceil_lt_add_one (sq_nonneg x)).le
    have hk' : x^3 ≤ (k : ℝ) := Nat.le_ceil _
    have hr : ((r+r+5 : ℕ) : ℝ) ≤ 2*x^2+c := by
      dsimp [r,c]
      push_cast
      linarith
    have he : ((r+r+5 : ℕ) : ℝ)*x ≤ (k : ℝ)*Real.log 10 := by
      have hx2 : x ≤ x^2 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
      have hterm := hc.trans (mul_le_mul_of_nonneg_right hx2 hdelta.le)
      have h₁ := mul_le_mul_of_nonneg_right hr hx
      have h₂ := mul_le_mul_of_nonneg_right hterm hx
      nlinarith [mul_le_mul_of_nonneg_right hk' h10.le]
    have hpow : (D : ℝ)^(r+r+5) * (10 : ℝ)⁻¹^k ≤ 1 := by
      have h := Real.exp_le_exp.mpr he
      dsimp only [x] at h
      rw [Real.exp_nat_mul, Real.exp_log hDpos, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 10)] at h
      rw [inv_pow,← div_eq_mul_inv,div_le_one (by positivity : 0 < (10 : ℝ)^k)]
      exact h
    have hpow1 : 1 ≤ (D : ℝ)^(r+r+2) := one_le_pow₀ (by linarith)
    have hconst : 4*(2+2*(D : ℝ))*2 ≤ (D : ℝ)^3 := by
      have h1 := mul_nonneg (sub_nonneg.mpr hDD) (show 0 ≤ (D : ℝ)^2 by positivity)
      nlinarith [sq_nonneg ((D : ℝ)-4)]
    change 4*((2+2*(D : ℝ))*((10 : ℝ)⁻¹^k))*((D : ℝ)^(r+r+2)+1) ≤ 1
    have hpow' : (D : ℝ)^3 * ((D : ℝ)^(r+r+2)*(10 : ℝ)⁻¹^k) ≤ 1 := by
      have h' : (D : ℝ)^3 * (D : ℝ)^(r+r+2) * (10 : ℝ)⁻¹^k ≤ 1 := by
        rw [← pow_add, show 3 + (r + r + 2) = r + r + 5 by omega]
        exact hpow
      simpa only [mul_assoc] using h'
    apply le_trans _ hpow'
    calc
      _ ≤ 4*((2+2*(D : ℝ))*((10 : ℝ)⁻¹^k))*(2*(D : ℝ)^(r+r+2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (4*(2+2*(D : ℝ))*2)*((D : ℝ)^(r+r+2)*(10 : ℝ)⁻¹^k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hconst (by positivity)

private theorem avoid_and_delete {n D : ℕ} (b : BudgetParams) (hd : HostData b.toParams)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hD : hd.D₀ ≤ D) (hdeg : G.maxDegree ≤ D)
    (h₂ : 2 ≤ D)
    (hnum : let r := BudgetParams.L D + supportOffset hd
      4*((2+2*(D : ℝ))*((10 : ℝ)⁻¹^BudgetParams.k D))*((D : ℝ)^(r+r+2)+1) ≤ 1)
    (hgood : Real.exp (-((D : ℝ)^hd.κ)) ≤ (10 : ℝ)⁻¹^BudgetParams.k D)
    (hz : ∀ u, (hd.tapeDist G hD).probOf {ω | b.z₀*(D : ℝ) <
      ZCount G b.g (BudgetParams.L D) (tapePhi G b.toParams D ω) u ∧
      ω ∈ GoodEvent G b.toParams D hd.sMin u (BudgetParams.L D+4)} ≤ (10 : ℝ)⁻¹^BudgetParams.k D)
    (h0 : ∀ u v, G.Adj u v → (hd.tapeDist G hD).probOf {ω | b.w*(D : ℝ) <
      W0Count G (tapePhi G b.toParams D ω) u v ∧
      ω ∈ GoodEvent G b.toParams D hd.sMin u (BudgetParams.L D+4)} ≤ (10 : ℝ)⁻¹^BudgetParams.k D)
    (hs : ∀ u v, G.Adj u v → (hd.tapeDist G hD).probOf {ω | b.w*(D : ℝ) <
      WStarCount G b.g (BudgetParams.L D) (tapePhi G b.toParams D ω) u v ∧
      ω ∈ GoodEvent G b.toParams D hd.sMin u (BudgetParams.L D+4)} ≤ (10 : ℝ)⁻¹^BudgetParams.k D) :
    ∃ Ψ : G.edgeSet → Option (Fin (b.toParams.Q D)), IsProperPartialColoring G Ψ ∧
      NoShortBichromaticCycle G (BudgetParams.L D+1) Ψ ∧
      (∀ v, (blankDegreeOf G Ψ v : ℝ) ≤ (b.γ+b.z₀)*D) ∧
      ∀ u v, G.Adj u v → (W0Count G Ψ u v : ℝ) ≤ 3*b.δ*D/4 := by
  classical
  let L := BudgetParams.L D
  let r := L + supportOffset hd
  let q := (10 : ℝ)⁻¹^BudgetParams.k D
  let μ := hd.tapeDist G hD
  let Φ := tapePhi G b.toParams D
  let Good := fun u => GoodEvent G b.toParams D hd.sMin u (L+4)
  let Z := fun u => {ω | b.z₀*(D : ℝ) < ZCount G b.g L (Φ ω) u ∧ ω ∈ Good u}
  let W := fun u v => {ω | b.w*(D : ℝ) < W0Count G (Φ ω) u v ∧ ω ∈ Good u}
  let T := fun u v => {ω | b.w*(D : ℝ) < WStarCount G b.g L (Φ ω) u v ∧ ω ∈ Good u}
  have bound (u : Fin n) : μ.probOf (rootBad G b hd D u) ≤ (2+2*(D : ℝ))*q := by
    have sub : rootBad G b hd D u ⊆ (Good u)ᶜ ∪ Z u ∪
        (⋃ v ∈ G.neighborFinset u, W u v ∪ T u v) := by
      intro ω h
      by_cases hg : ω ∈ Good u
      · rcases h with h | h | ⟨v,hv,hw | hw⟩
        · exact (h hg).elim
        · exact Or.inl (Or.inr ⟨h,hg⟩)
        · exact Or.inr (Set.mem_biUnion hv (Or.inl ⟨hw,hg⟩))
        · exact Or.inr (Set.mem_biUnion hv (Or.inr ⟨hw,hg⟩))
      · exact Or.inl (Or.inl hg)
    have hgw : μ.probOf (Good u)ᶜ ≤ q :=
      (hd.goodEvent_compl_prob_le G hD hdeg u _ le_rfl).trans hgood
    have hnb : μ.probOf (⋃ v ∈ G.neighborFinset u, W u v ∪ T u v) ≤ (D : ℝ)*(q+q) := by
      apply (μ.probOf_biUnion_le _ _).trans
      calc
        _ ≤ ∑ _v ∈ G.neighborFinset u, (q+q) := Finset.sum_le_sum fun v hv =>
          (μ.probOf_union_le _ _).trans (add_le_add (h0 u v ((G.mem_neighborFinset u v).mp hv))
            (hs u v ((G.mem_neighborFinset u v).mp hv)))
        _ ≤ _ := by
          rw [Finset.sum_const,nsmul_eq_mul,G.card_neighborFinset_eq_degree]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (G.degree_le_maxDegree u).trans hdeg)
            (by dsimp [q]; positivity)
    have hzu : μ.probOf (Z u) ≤ q := hz u
    have hnb' : μ.probOf (⋃ v ∈ G.neighborFinset u, W u v ∪ T u v) ≤ 2 * (D : ℝ) * q :=
      hnb.trans_eq (by ring)
    have hrhs : q + q + 2 * (D : ℝ) * q = (2 + 2 * (D : ℝ)) * q := by ring
    exact (μ.probOf_mono sub).trans ((μ.probOf_union_le _ _).trans (by
      linarith [μ.probOf_union_le (Good u)ᶜ (Z u), hgw, hzu, hnb', hrhs]))
  have hcard (u : Fin n) : (Finset.univ.filter fun v : Fin n =>
      v ≠ u ∧ ¬Disjoint (edgeInBallFinset G u r) (edgeInBallFinset G v r)).card ≤ D^(r+r+2) := by
    have hsub : (Finset.univ.filter fun v : Fin n =>
        v ≠ u ∧ ¬Disjoint (edgeInBallFinset G u r) (edgeInBallFinset G v r)) ⊆
        inVertexBallFinset G u (r+r+1) := by
      intro v hv
      apply mem_inVertexBallFinset.mpr
      by_contra hfar
      exact (Finset.mem_filter.mp hv).2.2 (edgeInBall_disjoint_of_far hfar)
    exact (Finset.card_le_card hsub).trans ((card_inVertexBall_le u _ D hdeg).trans
      (sum_powers_lt h₂ (r+r+1)).le)
  obtain ⟨ω,hω⟩ := (prodDist_symmetric_lll_four_add_one (hd.edgeDist G hD)
    (rootBad G b hd D) (fun u => edgeInBallFinset G u r) (rootBad_local G b hd D)
    bound hcard (by exact_mod_cast hnum)).2
  have hg (u) : ω ∈ Good u := by
    by_contra h
    exact hω u (Or.inl h)
  have hZ (u) : (ZCount G b.g L (Φ ω) u : ℝ) ≤ b.z₀*D :=
    le_of_not_gt fun h => hω u (Or.inr (Or.inl h))
  have hW (u v) (ha : G.Adj u v) : (W0Count G (Φ ω) u v : ℝ) ≤ b.w*D ∧
      (WStarCount G b.g L (Φ ω) u v : ℝ) ≤ b.w*D :=
    ⟨le_of_not_gt fun h => hω u (Or.inr (Or.inr ⟨v,(G.mem_neighborFinset u v).mpr ha,Or.inl h⟩)),
     le_of_not_gt fun h => hω u (Or.inr (Or.inr ⟨v,(G.mem_neighborFinset u v).mpr ha,Or.inr h⟩))⟩
  obtain ⟨Ψ,hp,hn,hblank,hsquare⟩ := delete_intermediate_cycles G (L := L) (Φ ω)
    (hd.tapePhi_proper G D ω) (hd.tapePhi_no_short_cycle G D ω)
  refine ⟨Ψ,hp,hn,?_,?_⟩
  · intro v
    have hb : (blankDegreeOf G (Φ ω) v : ℝ) ≤ b.γ * D := (hg v).2.1 v (inVertexBall_self _ _)
    change ∀ v, blankDegreeOf G Ψ v ≤ blankDegreeOf G (Φ ω) v + ZCount G b.g L (Φ ω) v at hblank
    have h := Nat.cast_le (α := ℝ).mpr (hblank v)
    push_cast at h
    linarith [hZ v]
  · intro u v ha
    obtain ⟨h₀,hstar⟩ := hW u v ha
    change ∀ u v, W0Count G Ψ u v ≤ W0Count G (Φ ω) u v +
      WStarCount G b.g L (Φ ω) u v + 2 * ZCount G b.g L (Φ ω) u at hsquare
    have h := Nat.cast_le (α := ℝ).mpr (hsquare u v)
    push_cast at h
    have hz' := hZ u
    dsimp [BudgetParams.w,BudgetParams.z₀] at h₀ hstar hz'
    linarith

/-! ### Finite families of prescriptions

The index of a family remembers the witness even when two witnesses
prescribe the same assignments. A leaf also carries an interpretation,
used only to recover the objects counted on the given tape.
-/

private structure Family (α : Type) where
  Index : Type
  nodes : Finset Index
  value : Index → α

namespace Family

private def one {α : Type} (a : α) : Family α := ⟨Unit,{()},fun _ => a⟩
private def empty {α : Type} : Family α := ⟨Empty,∅,Empty.elim⟩
private def guard {α : Type} (P : Prop) (s : Family α) : Family α :=
  if P then s else empty
private def branch {α β : Type} (s : Finset β) (f : β → Family α) : Family α :=
  ⟨Σ i, (f i).Index, s.sigma (fun i => (f i).nodes), fun i => (f i.1).value i.2⟩
private def mapVal {α β : Type} (f : α → β) (s : Family α) : Family β :=
  ⟨s.Index,s.nodes,fun i => f (s.value i)⟩
private def append {α : Type} (s t : Family α) : Family α :=
  ⟨s.Index ⊕ t.Index,s.nodes.disjSum t.nodes,Sum.elim s.value t.value⟩
private def eval {α : Type} (s : Family α) (f : α → ℝ) : ℝ := ∑ i ∈ s.nodes, f (s.value i)
private def Has {α : Type} (s : Family α) (a : α) : Prop := ∃ i ∈ s.nodes, s.value i = a

@[simp] private theorem eval_one {α} (a : α) (f : α → ℝ) : (one a).eval f = f a := by
  simp [eval,one]
@[simp] private theorem eval_empty {α} (f : α → ℝ) : empty.eval f = 0 := by
  simp [eval,empty]
@[simp] private theorem eval_branch {α β} (s : Finset β) (t : β → Family α) (f : α → ℝ) :
    (branch s t).eval f = ∑ i ∈ s, (t i).eval f := by
  simp [eval,branch,Finset.sum_sigma]
@[simp] private theorem eval_mapVal {α β} (g : α → β) (s : Family α) (f : β → ℝ) :
    (mapVal g s).eval f = s.eval (fun a => f (g a)) := rfl
@[simp] private theorem eval_append {α} (s t : Family α) (f : α → ℝ) :
    (s.append t).eval f = s.eval f + t.eval f := by simp [eval,append,Finset.sum_disjSum]
private theorem has_one {α} (a : α) : (one a).Has a := ⟨(), Finset.mem_singleton_self (), rfl⟩
private theorem has_guard {α} {P : Prop} (h : P) {s : Family α} {a : α} (ha : s.Has a) :
    (guard P s).Has a := by simpa [guard,h] using ha
private theorem has_branch {α β} (s : Finset β) (f : β → Family α) {b} (hb : b ∈ s) {a}
    (ha : (f b).Has a) : (branch s f).Has a := by
  obtain ⟨i,hi,rfl⟩ := ha
  exact ⟨⟨b,i⟩,Finset.mem_sigma.mpr ⟨hb,hi⟩,rfl⟩
private theorem has_mapVal {α β} (g : α → β) {s : Family α} {a : α} (h : s.Has a) :
    (mapVal g s).Has (g a) := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨i,hi,rfl⟩

end Family

section AlternatingWalks

variable {n Q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private abbrev stepEdge {x y : Fin n} (h : G.Adj x y) : G.edgeSet := ⟨s(x,y),h⟩

private def trace : {x y : Fin n} → G.Walk x y → Fin Q → Fin Q → Finset (Assign G Q)
  | _, _, .nil, _, _ => ∅
  | _, _, .cons h q, a, c => insert (stepEdge G h,a) (trace q c a)

private def Spells (Φ : G.edgeSet → Option (Fin Q)) (F : Finset (Assign G Q)) : Prop :=
  ∀ z ∈ F, Φ z.1 = some z.2

private theorem trace_mem_edge {x y : Fin n} (p : G.Walk x y) (a c : Fin Q)
    {z : Assign G Q} (hz : z ∈ trace G p a c) : z.1.val ∈ p.edges := by
  induction p generalizing a c with
  | nil => simp [trace] at hz
  | cons h q ih =>
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih c a hz)

private theorem trace_card {x y : Fin n} (p : G.Walk x y) (hp : p.IsTrail) (a c : Fin Q) :
    (trace G p a c).card = p.length := by
  induction p generalizing a c with
  | nil => simp [trace]
  | cons h q ih =>
    obtain ⟨hq,he⟩ := (SimpleGraph.Walk.isTrail_cons h q).mp hp
    rw [trace,Finset.card_insert_of_notMem (fun hm => he (trace_mem_edge G q c a hm)),ih hq]
    <;> rfl

private theorem spells_cons {x y v : Fin n} {p : G.Walk y v} {h : G.Adj x y}
    {a c : Fin Q} {Φ : G.edgeSet → Option (Fin Q)} :
    Spells G Φ (trace G (.cons h p) a c) ↔
      Φ ⟨s(x,y),h⟩ = some a ∧ Spells G Φ (trace G p c a) := by simp [Spells,trace]

private theorem spells_unique {Φ : G.edgeSet → Option (Fin Q)} (hp : IsProperPartialColoring G Φ)
    {u v : Fin n} (p q : G.Walk u v) (hl : p.length = q.length) (a c : Fin Q)
    (h₁ : Spells G Φ (trace G p a c)) (h₂ : Spells G Φ (trace G q a c)) : p = q := by
  induction p generalizing a c with
  | nil =>
    cases q with
    | nil => rfl
    | cons h q => simp at hl
  | @cons u x v h p ih =>
    cases q with
    | nil => simp at hl
    | @cons _ y _ h' q =>
      obtain ⟨hx,h₁⟩ := (spells_cons G).mp h₁
      obtain ⟨hy,h₂⟩ := (spells_cons G).mp h₂
      have hxy : x = y := by
        by_contra hne
        have hdiff : (⟨s(u,x),h⟩ : G.edgeSet) ≠ ⟨s(u,y),h'⟩ := by
          intro he
          have : s(u,x) = s(u,y) := congrArg Subtype.val he
          exact hne (Sym2.congr_right.mp this)
        exact hp _ _ hdiff a a hx hy ⟨u,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩ rfl
      subst y
      apply congrArg (SimpleGraph.Walk.cons h)
      apply ih (a := c) (c := a) <;> first | assumption | simpa using hl

private theorem spells_of_previous {Φ : G.edgeSet → Option (Fin Q)} (hp : IsProperPartialColoring G Φ)
    {x y : Fin n} (p : G.Walk x y) (ht : p.IsTrail) (a c : Fin Q)
    (hc : ∀ e : G.edgeSet, e.val ∈ p.edges → Φ e = some a ∨ Φ e = some c)
    (f : G.edgeSet) (hf : x ∈ f.val) (hprev : Φ f = some c) (hout : f.val ∉ p.edges) :
    Spells G Φ (trace G p a c) := by
  induction p generalizing a c f with
  | nil => simp [Spells,trace]
  | @cons x z y h q ih =>
    let e : G.edgeSet := ⟨s(x,z),h⟩
    have he : e.val ∈ (q.cons h).edges := List.mem_cons_self
    have hne : f ≠ e := fun hh => hout (hh.symm ▸ he)
    have hcol := (hc e he).resolve_right fun hsame =>
      hp f e hne c c hprev hsame ⟨x,hf,Sym2.mem_mk_left _ _⟩ rfl
    obtain ⟨hqt,hqe⟩ := (SimpleGraph.Walk.isTrail_cons h q).mp ht
    refine (spells_cons G).mpr ⟨hcol,?_⟩
    apply ih (a := c) (c := a) (f := e)
    all_goals first | assumption | exact Sym2.mem_mk_right _ _ |
      exact fun e he => (hc e (List.mem_cons_of_mem _ he)).symm

private theorem cycle_with_first {Φ : G.edgeSet → Option (Fin Q)} (hp : IsProperPartialColoring G Φ)
    {E : Finset G.edgeSet} {a c : Fin Q} (hc : IsBichromaticCycleEdges G Φ E a c)
    {x y : Fin n} (hxy : G.Adj x y) (he : (⟨s(x,y),hxy⟩ : G.edgeSet) ∈ E) :
    ∃ (p : G.Walk y x) (first other : Fin Q),
      ((first = a ∧ other = c) ∨ (first = c ∧ other = a)) ∧
      (p.cons hxy).IsCycle ∧ E = walkEdges G (p.cons hxy) ∧
      Spells G Φ (trace G (p.cons hxy) first other) := by
  obtain ⟨_,r,w,hw,rfl,colors⟩ := hc
  have hem : s(x,y) ∈ w.edges := (Finset.mem_filter.mp he).2
  have hx := w.fst_mem_support_of_mem_edges hem
  let q := w.rotate x hx
  have hq : q.IsCycle := hw.rotate hx
  have hxyq : q.toSubgraph.Adj x y := SimpleGraph.Walk.adj_toSubgraph_iff_mem_edges.mpr
    ((w.rotate_edges x hx).mem_iff.mpr hem)
  have hy : y = q.snd ∨ y = q.penultimate := by
    have hm : y ∈ q.toSubgraph.neighborSet x := hxyq
    simpa [hq.neighborSet_toSubgraph_endpoint] using hm
  have orient : ∃ w' : G.Walk x x, w'.IsCycle ∧ w'.snd = y ∧
      ∀ z, z ∈ w'.edges ↔ z ∈ w.edges := by
    rcases hy with hy | hy
    · exact ⟨q,hq,hy.symm,fun _ => (w.rotate_edges x hx).mem_iff⟩
    · exact ⟨q.reverse,hq.reverse,q.snd_reverse.trans hy.symm,fun z => by
        simpa only [SimpleGraph.Walk.edges_reverse,List.mem_reverse] using
          (show z ∈ q.edges ↔ z ∈ w.edges from (w.rotate_edges x hx).mem_iff)⟩
  obtain ⟨w',hw',hy,hed⟩ := orient
  cases w' with
  | nil => exact (hw'.not_nil (by simp)).elim
  | @cons _ y' _ h' p =>
    rw [SimpleGraph.Walk.snd_cons] at hy
    subst y'
    have hset : walkEdges G w = walkEdges G (p.cons hxy) := by
      ext e
      simp only [walkEdges,Finset.mem_filter,Finset.mem_univ,true_and]
      exact (hed _).symm
    have hcol (e : G.edgeSet) (hm : e.val ∈ p.edges) : Φ e = some a ∨ Φ e = some c :=
      colors e (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hed _).mp (List.mem_cons_of_mem _ hm)⟩)
    obtain ⟨hpt,hout⟩ := (SimpleGraph.Walk.isTrail_cons hxy p).mp hw'.isTrail
    rcases colors _ he with h | h
    · exact ⟨p,a,c,Or.inl ⟨rfl,rfl⟩,hw',hset,(spells_cons G).mpr
        ⟨h,spells_of_previous G hp p hpt c a (fun e hm => (hcol e hm).symm)
          _ (Sym2.mem_mk_right _ _) h hout⟩⟩
    · exact ⟨p,c,a,Or.inr ⟨rfl,rfl⟩,hw',hset,(spells_cons G).mpr
        ⟨h,spells_of_previous G hp p hpt a c hcol _ (Sym2.mem_mk_right _ _) h hout⟩⟩

private theorem walks_card {D : ℕ} (hdeg : G.maxDegree ≤ D) (t : ℕ) (u v : Fin n) :
    (G.finsetWalkLength (t+1) u v).card ≤ D^t := by
  classical
  induction t generalizing u v with
  | zero =>
    rw [pow_zero,Finset.card_le_one]
    intro p hp q hq
    have hp' := SimpleGraph.mem_finsetWalkLength_iff.mp hp
    have hq' := SimpleGraph.mem_finsetWalkLength_iff.mp hq
    exact SimpleGraph.Walk.eq_of_length_le_one hp'.le hq'.le
  | succ t ih =>
    rw [SimpleGraph.finsetWalkLength]
    apply Finset.card_biUnion_le.trans
    calc
      _ ≤ ∑ _x : G.neighborSet u, D^t := Finset.sum_le_sum fun x _ => by
        simpa only [Finset.card_map] using ih x v
      _ ≤ D^(t+1) := by
        rw [Finset.sum_const,Finset.card_univ,G.card_neighborSet_eq_degree,nsmul_eq_mul,pow_succ']
        exact Nat.mul_le_mul_right _ ((G.degree_le_maxDegree u).trans hdeg)

private def pins (F : Finset (Assign G Q)) : Finset (Fin n) :=
  F.biUnion fun z => z.1.val.toFinset

private theorem pins_card (F : Finset (Assign G Q)) : (pins G F).card ≤ 2*F.card := by
  apply Finset.card_biUnion_le.trans
  have h (z : Assign G Q) : z.1.val.toFinset.card ≤ 2 := by
    rw [Sym2.card_toFinset]; split <;> decide
  simpa [Nat.mul_comm] using Finset.sum_le_sum (s := F) (fun z _ => h z)

private theorem mem_pins {F : Finset (Assign G Q)} {z : Assign G Q} (hz : z ∈ F)
    {x : Fin n} (hx : x ∈ z.1.val) : x ∈ pins G F :=
  Finset.mem_biUnion.mpr ⟨z,hz,Sym2.mem_toFinset.mpr hx⟩

/-- Stop before the first previously prescribed assignment. If none occurs,
the entire walk reaches its prescribed terminal vertex. -/
private theorem fresh_prefix {F : Finset (Assign G Q)} {x y : Fin n} (w : G.Walk x y)
    (ht : w.IsTrail) (a c : Fin Q) (hy : y ∈ pins G F) :
    ∃ v ∈ pins G F, ∃ q : G.Walk x v, q.IsTrail ∧ q.length ≤ w.length ∧
      Disjoint (trace G q a c) F ∧ trace G q a c ⊆ trace G w a c ∧
      (q.length = 0 → w.length = 0 ∨ ∃ z ∈ F, z.2 = a) := by
  induction w generalizing a c with
  | nil => exact ⟨_,hy,.nil,.nil,le_rfl,by simp [trace],fun _ h => h,fun _ => Or.inl rfl⟩
  | @cons x z y h p ih =>
    let b : Assign G Q := (⟨s(x,z),h⟩,a)
    by_cases hb : b ∈ F
    · exact ⟨x,mem_pins G hb (Sym2.mem_mk_left _ _),.nil,.nil,Nat.zero_le _,
        by simp [trace],by simp [trace],fun _ => Or.inr ⟨b,hb,rfl⟩⟩
    · obtain ⟨hpt,hout⟩ := (SimpleGraph.Walk.isTrail_cons h p).mp ht
      obtain ⟨v,hv,q,hqt,hle,hdis,hsub,_⟩ :=
        (show ∃ v ∈ pins G F, ∃ q : G.Walk z v, q.IsTrail ∧ q.length ≤ p.length ∧
          Disjoint (trace G q c a) F ∧ trace G q c a ⊆ trace G p c a ∧
          (q.length = 0 → p.length = 0 ∨ ∃ b ∈ F, b.2 = c) by
          first | exact ih hpt c a hy | exact ih hpt c a)
      have hedge : s(x,z) ∉ q.edges := by
        intro he
        have hmem : ∃ d, ((⟨s(x,z),h⟩ : G.edgeSet),d) ∈ trace G q c a := by
          have generic {u v : Fin n} (w : G.Walk u v) (c d : Fin Q)
              (e : G.edgeSet) (hm : e.val ∈ w.edges) : ∃ t, (e,t) ∈ trace G w c d := by
            induction w generalizing c d with
            | nil => simp at hm
            | cons h' w ih =>
              rcases List.mem_cons.mp hm with hh | hh
              · exact ⟨c,Finset.mem_insert.mpr (Or.inl (Prod.ext (Subtype.ext hh) rfl))⟩
              · obtain ⟨t,ht⟩ := ih d c hh
                exact ⟨t,Finset.mem_insert_of_mem ht⟩
          exact generic q c a _ he
        obtain ⟨d,hd⟩ := hmem
        exact hout (trace_mem_edge G p c a (hsub hd))
      refine ⟨v,hv,q.cons h,hqt.cons h hedge,Nat.succ_le_succ hle,?_,?_,?_⟩
      · exact Finset.disjoint_insert_left.mpr ⟨hb,hdis⟩
      · exact Finset.insert_subset_insert _ hsub
      · simp

end AlternatingWalks

section CycleFamilies

variable {n Q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private abbrev Coloring (Q : ℕ) := G.edgeSet → Option (Fin Q)
private abbrev Witness (Q : ℕ) (β : Type) := Finset (Assign G Q) × (Coloring G Q → β)

private def emit {β : Type} (F P : Finset (Assign G Q)) (len : ℕ) (read : Coloring G Q → β) :
    Family (Witness G Q β) :=
  Family.guard (Disjoint P F ∧ P.card = len) (Family.one (P,read))

private theorem emit_has {β : Type} {F P : Finset (Assign G Q)} {len : ℕ} (r : Coloring G Q → β)
    (hd : Disjoint P F) (hl : P.card = len) : (emit G F P len r).Has (P,r) :=
  Family.has_guard ⟨hd,hl⟩ (Family.has_one _)

private def recover (z : Assign G Q) (other : Fin Q) (j : ℕ) (Φ : Coloring G Q) : Finset G.edgeSet :=
  let x := z.1.val.out.1
  let y := z.1.val.out.2
  if h : ∃ p : G.Walk y x, p.length+1 = j ∧ Spells G Φ (trace G p other z.2) then
    insert z.1 (walkEdges G h.choose)
  else ∅

private def sharedFamily (F : Finset (Assign G Q)) (L : ℕ) :
    Family (Witness G Q (Finset G.edgeSet)) :=
  Family.branch F fun z =>
  Family.branch (Finset.range (L+1)) fun j =>
  Family.branch Finset.univ fun c : Fin Q =>
    let read := recover G z c j
    if c ∈ F.image Prod.snd then Family.one (∅,read) else
      Family.branch (pins G F) fun v =>
      Family.branch (Finset.range L) fun t =>
      Family.branch (G.finsetWalkLength (t+1) z.1.val.out.2 v) fun q =>
        emit G F (trace G q c z.2) (t+1) read

private def freshRootFamily (F : Finset (Assign G Q)) (u : Fin n) (g L : ℕ) :
    Family (Witness G Q (Finset G.edgeSet)) :=
  Family.branch (Finset.Icc g L) fun j =>
  Family.branch (Finset.univ : Finset (Fin Q × Fin Q)) fun ac =>
  Family.branch (G.finsetWalkLength j u u) fun q =>
    emit G F (trace G q ac.1 ac.2) j (fun _ => walkEdges G q)

private def freshArmFamily (F : Finset (Assign G Q)) (u v : Fin n) (g L : ℕ) :
    Family (Witness G Q (Fin Q)) :=
  Family.branch (Finset.univ : Finset (SquareFrame G u v Q)) fun i =>
  Family.branch (Finset.Icc g L) fun j =>
  Family.branch (Finset.univ : Finset (Fin Q × Fin Q)) fun ac =>
  Family.branch (G.finsetWalkLength (j-1) i.val.2.2.val i.val.2.1.val) fun p =>
    let cyc := trace G (p.cons i.property.2.2) ac.1 ac.2
    emit G F (insert (leftAssign G u v i) (insert (rightAssign G u v i) cyc)) (j+2)
      (fun _ => i.val.1)

private theorem realize_shared {Φ : Coloring G Q} (hp : IsProperPartialColoring G Φ)
    {F : Finset (Assign G Q)} (hF : Spells G Φ F) {E : Finset G.edgeSet} {a c : Fin Q}
    (hE : IsBichromaticCycleEdges G Φ E a c) {L : ℕ} (hlen : E.card ≤ L)
    {z : Assign G Q} (hz : z ∈ F) (he : z.1 ∈ E) :
    ∃ w, (sharedFamily G F L).Has w ∧ Spells G Φ w.1 ∧ w.2 Φ = E := by
  let x := z.1.val.out.1
  let y := z.1.val.out.2
  have hs : s(x,y) = z.1.val := Sym2.mk_fst_out_snd_out _
  have hxy : G.Adj x y := G.mem_edgeSet.mp (show s(x,y) ∈ G.edgeSet by rw [hs]; exact z.1.property)
  have hpin : (⟨s(x,y),hxy⟩ : G.edgeSet) = z.1 := Subtype.ext hs
  obtain ⟨p,a',c',_,hpc,hEq,hspell⟩ := cycle_with_first G hp hE hxy (show _ ∈ E by rw [hpin]; exact he)
  have hj : p.length + 1 = E.card := by rw [hEq,walkEdges_card G hpc] <;> rfl
  obtain ⟨hfirst,htail⟩ := (spells_cons G).mp hspell
  have ha : a' = z.2 := Option.some.inj ((hfirst.symm.trans ((congrArg Φ hpin).trans (hF z hz))))
  subst a'
  have hrec : recover G z c' E.card Φ = E := by
    have h : ∃ q : G.Walk y x, q.length+1 = E.card ∧ Spells G Φ (trace G q c' z.2) :=
      ⟨p,hj,htail⟩
    have eq := spells_unique G hp h.choose p (by have := h.choose_spec.1; omega) _ _ h.choose_spec.2 htail
    rw [recover,dif_pos h,eq,hEq]
    ext e
    simp only [Finset.mem_insert,walkEdges,Finset.mem_filter,Finset.mem_univ,true_and,
      SimpleGraph.Walk.edges_cons,List.mem_cons]
    change (e = z.1 ∨ _) ↔ (e.val = s(x,y) ∨ _)
    rw [hs,Subtype.ext_iff]
  let read := recover G z c' E.card
  have addOuter (P : Finset (Assign G Q))
      (h : (if c' ∈ F.image Prod.snd then Family.one (∅,read) else
        Family.branch (pins G F) fun v => Family.branch (Finset.range L) fun t =>
        Family.branch (G.finsetWalkLength (t+1) y v) fun q => emit G F (trace G q c' z.2) (t+1) read).Has (P,read)) : (sharedFamily G F L).Has (P,read) := by
    unfold sharedFamily
    apply Family.has_branch _ _ hz
    apply Family.has_branch _ _ (show E.card ∈ Finset.range (L+1) by simp; omega)
    apply Family.has_branch _ _ (Finset.mem_univ c')
    exact h
  by_cases hused : c' ∈ F.image Prod.snd
  · refine ⟨(∅,read),addOuter _ (by rw [if_pos hused]; exact Family.has_one _),by simp [Spells],hrec⟩
  · have hlen3 := hpc.three_le_length
    have hy' : x ∈ pins G F := mem_pins G hz (Sym2.out_fst_mem _)
    obtain ⟨v,hv,q,hqt,hle,hdis,hsub,hzero⟩ := fresh_prefix G p hpc.isTrail.of_cons c' z.2 hy'
    have hpos : 0 < q.length := by
      by_contra! h
      rcases hzero (by omega) with h | ⟨f,hf,hc⟩
      · simp at hlen3; omega
      · exact hused (Finset.mem_image.mpr ⟨f,hf,hc⟩)
    let P := trace G q c' z.2
    refine ⟨(P,read),addOuter _ ?_,fun f hf => htail f (hsub hf),hrec⟩
    rw [if_neg hused]
    apply Family.has_branch _ _ hv
    apply Family.has_branch _ _ (show q.length-1 ∈ Finset.range L by simp; omega)
    apply Family.has_branch _ _ (SimpleGraph.mem_finsetWalkLength_iff.mpr (by omega : q.length = q.length-1+1))
    exact emit_has G _ hdis ((trace_card G q hqt c' z.2).trans (by omega))

private theorem realize_root {Φ : Coloring G Q} (hp : IsProperPartialColoring G Φ)
    {F : Finset (Assign G Q)} {g L : ℕ} {u : Fin n} {E : Finset G.edgeSet}
    (h : E ∈ intermedCyclesAt G g L Φ u) (fresh : ∀ z ∈ F, z.1 ∉ E) :
    ∃ w, (freshRootFamily G F u g L).Has w ∧ Spells G Φ w.1 ∧ w.2 Φ = E := by
  obtain ⟨hg,hL,⟨e,he,y,hey⟩,a,c,hE⟩ := (cycle_at_iff G).mp h
  have hxy : G.Adj u y := G.mem_edgeSet.mp (show s(u,y) ∈ G.edgeSet by rw [← hey]; exact e.2)
  have hpin : (⟨s(u,y),hxy⟩ : G.edgeSet) = e := Subtype.ext hey.symm
  obtain ⟨p,d,f,_,hpc,hEq,hspell⟩ := cycle_with_first G hp hE hxy (show _ ∈ E by rw [hpin]; exact he)
  let q := p.cons hxy
  have hj : q.length = E.card := by rw [hEq]; exact (walkEdges_card G hpc).symm
  have hd : Disjoint (trace G q d f) F := Finset.disjoint_left.mpr fun z hz hf =>
    fresh z hf (by rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,trace_mem_edge G q d f hz⟩)
  refine ⟨(_,fun _ => walkEdges G q),?_,hspell,hEq.symm⟩
  apply Family.has_branch _ _ (Finset.mem_Icc.mpr ⟨hg,hL⟩)
  apply Family.has_branch _ _ (Finset.mem_univ (d,f))
  apply Family.has_branch _ _ (SimpleGraph.mem_finsetWalkLength_iff.mpr hj)
  exact emit_has G _ hd ((trace_card G q hpc.isTrail d f).trans hj)

private theorem realize_arms {Φ : Coloring G Q} (hp : IsProperPartialColoring G Φ)
    {F : Finset (Assign G Q)} {g L : ℕ} {u v : Fin n} (huv : G.Adj u v)
    {a c d : Fin Q} {x y : Fin n} (hxy : G.Adj x y) (ha : IsSquareArm G Φ u v a x y)
    {E : Finset G.edgeSet} (hE : IsBichromaticCycleEdges G Φ E c d)
    (hg : g ≤ E.card) (hL : E.card ≤ L) (he : (⟨s(x,y),hxy⟩ : G.edgeSet) ∈ E)
    (hc : c ≠ a) (hd : d ≠ a) (hnew : a ∉ F.image Prod.snd) (fresh : ∀ z ∈ F, z.1 ∉ E) :
    ∃ w, (freshArmFamily G F u v g L).Has w ∧ Spells G Φ w.1 ∧ w.2 Φ = a := by
  obtain ⟨_,huy,hvx,_,_,⟨hx,h₁⟩,⟨hy,h₂⟩,_⟩ := ha
  let i : SquareFrame G u v Q := ⟨(a,⟨x,hx⟩,⟨y,hy⟩),hvx.symm,huy.symm,hxy⟩
  obtain ⟨p,c',d',_,hpc,hEq,hspell⟩ := cycle_with_first G hp hE hxy he
  let P := trace G (p.cons hxy) c' d'
  let l := leftAssign G u v i
  let r := rightAssign G u v i
  have hedge {z : Assign G Q} (hz : z ∈ P) : z.1 ∈ E :=
    by rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,trace_mem_edge G _ _ _ hz⟩
  have nside {z : Assign G Q} (hz : z ∈ P) : z.2 ≠ a := by
    intro hh
    have hval := (hspell z hz).trans (congrArg some hh)
    rcases hE.2 with ⟨_,_,_,_,hcols⟩
    rcases hcols z.1 (hedge hz) with h | h
    · exact hc (Option.some.inj (h.symm.trans hval))
    · exact hd (Option.some.inj (h.symm.trans hval))
  have hl : l ∉ insert r P := by
    intro hh
    rcases Finset.mem_insert.mp hh with h | h
    · exact arms_ne G u v huv i h
    · exact nside h rfl
  have hr : r ∉ P := fun h => nside h rfl
  have hsz : P.card = E.card := (trace_card G _ hpc.isTrail c' d').trans
    ((walkEdges_card G hpc).symm.trans (congrArg Finset.card hEq.symm))
  have hlen : p.length+1 = E.card := by rw [hEq,walkEdges_card G hpc] <;> rfl
  have hdis : Disjoint (insert l (insert r P)) F := by
    rw [Finset.disjoint_insert_left,Finset.disjoint_insert_left]
    exact ⟨fun h => hnew (Finset.mem_image_of_mem Prod.snd (a := l) h),
      fun h => hnew (Finset.mem_image_of_mem Prod.snd (a := r) h),
      Finset.disjoint_left.mpr fun z hz hf => fresh z hf (hedge hz)⟩
  refine ⟨(insert l (insert r P), fun _ => a),?_,?_,rfl⟩
  · apply Family.has_branch _ _ (Finset.mem_univ i)
    apply Family.has_branch _ _ (Finset.mem_Icc.mpr ⟨hg,hL⟩)
    apply Family.has_branch _ _ (Finset.mem_univ (c',d'))
    apply Family.has_branch _ _ (SimpleGraph.mem_finsetWalkLength_iff.mpr (by omega : p.length = E.card-1))
    exact emit_has G _ hdis (by rw [Finset.card_insert_of_notMem hl,Finset.card_insert_of_notMem hr,hsz])
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h₁
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h₂
    · exact hspell z hz

private def outputs {β : Type} (s : Family (Witness G Q β)) (Φ : Coloring G Q) : Finset β :=
  (s.nodes.filter fun i => Spells G Φ (s.value i).1).image fun i => (s.value i).2 Φ

private theorem mem_outputs {β : Type} {s : Family (Witness G Q β)} {Φ : Coloring G Q}
    {a : β} (h : ∃ w, s.Has w ∧ Spells G Φ w.1 ∧ w.2 Φ = a) : a ∈ outputs G s Φ := by
  obtain ⟨w,⟨i,hi,rfl⟩,hsp,rfl⟩ := h
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,hsp⟩,rfl⟩

private def seen (Φ : Coloring G Q) (P : Finset (Assign G Q)) : ℝ :=
  if Spells G Φ P then 1 else 0

private theorem outputs_card {β : Type} (s : Family (Witness G Q β)) (Φ : Coloring G Q) :
    ((outputs G s Φ).card : ℝ) ≤ s.eval (fun w => seen G Φ w.1) := by
  simp only [Family.eval,seen,Finset.sum_boole]
  exact_mod_cast (Finset.card_image_le (s := s.nodes.filter fun i => Spells G Φ (s.value i).1)
    (f := fun i => (s.value i).2 Φ))

private def touched (F : Finset (Assign G Q)) (Φ : Coloring G Q) (g L : ℕ) :=
  Finset.univ.filter fun E : Finset G.edgeSet =>
    g ≤ E.card ∧ E.card ≤ L ∧ (∃ a c, IsBichromaticCycleEdges G Φ E a c) ∧ ∃ z ∈ F, z.1 ∈ E

private theorem touched_card {F : Finset (Assign G Q)} {Φ : Coloring G Q}
    (hp : IsProperPartialColoring G Φ) (hF : Spells G Φ F) (g L : ℕ) :
    ((touched G F Φ g L).card : ℝ) ≤ (sharedFamily G F L).eval (fun w => seen G Φ w.1) := by
  apply le_trans _ (outputs_card G _ _)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro E hE
  obtain ⟨_,hL,⟨a,c,h⟩,z,hz,he⟩ := (Finset.mem_filter.mp hE).2
  exact mem_outputs G (realize_shared G hp hF h hL hz he)

private theorem z_expansion {F : Finset (Assign G Q)} {Φ : Coloring G Q}
    (hp : IsProperPartialColoring G Φ) (hF : Spells G Φ F) (u : Fin n) (g L : ℕ) :
    (ZCount G g L Φ u : ℝ) ≤ (sharedFamily G F L).eval (fun w => seen G Φ w.1) +
      (freshRootFamily G F u g L).eval (fun w => seen G Φ w.1) := by
  have hsub : intermedCyclesAt G g L Φ u ⊆ touched G F Φ g L ∪ outputs G (freshRootFamily G F u g L) Φ := by
    intro E he
    by_cases h : ∃ z ∈ F, z.1 ∈ E
    · obtain ⟨hg,hl,_,hc⟩ := (cycle_at_iff G).mp he
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg,hl,hc,h⟩)
    · exact Finset.mem_union_right _ (mem_outputs G (realize_root G hp he fun z hz hm => h ⟨z,hz,hm⟩))
  exact (show (ZCount G g L Φ u : ℝ) ≤ _ by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (add_le_add (touched_card G hp hF g L) (outputs_card G _ _))

private def edgeSide (Φ : Coloring G Q) (u : Fin n) (e : G.edgeSet) :=
  e.val.toFinset.biUnion fun x => (incidentColor G u Φ x).toFinset

private theorem edgeSide_card (Φ : Coloring G Q) (u : Fin n) (e : G.edgeSet) :
    (edgeSide G Φ u e).card ≤ 2 := by
  apply Finset.card_biUnion_le.trans
  have single (x : Fin n) : (incidentColor G u Φ x).toFinset.card ≤ 1 := by
    cases incidentColor G u Φ x <;> simp
  have h := Finset.sum_le_sum (s := e.val.toFinset) fun x _ => single x
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Sym2.card_toFinset] at h
  split at h <;> omega

private theorem star_expansion {F : Finset (Assign G Q)} {Φ : Coloring G Q}
    (hp : IsProperPartialColoring G Φ) (hF : Spells G Φ F) (u v : Fin n) (huv : G.Adj u v) (g L : ℕ) :
    (WStarCount G g L Φ u v : ℝ) ≤ F.card +
      (2*(L : ℝ))*(sharedFamily G F L).eval (fun w => seen G Φ w.1) +
      (freshArmFamily G F u v g L).eval (fun w => seen G Φ w.1) := by
  classical
  let T := touched G F Φ g L
  let S := outputs G (freshArmFamily G F u v g L) Φ
  let side := fun E : Finset G.edgeSet => E.biUnion (edgeSide G Φ u)
  let U := Finset.univ.filter fun a : Fin Q =>
    ∃ x y : Fin n, ∃ h : G.Adj x y, IsSquareArm G Φ u v a x y ∧
      ∃ E : Finset G.edgeSet, ∃ c d : Fin Q, g ≤ E.card ∧ E.card ≤ L ∧
        ⟨s(x,y),h⟩ ∈ E ∧ c ≠ a ∧ d ≠ a ∧ IsBichromaticCycleEdges G Φ E c d
  have hsub : U ⊆ (F.image Prod.snd ∪ T.biUnion side) ∪ S := by
    intro a ha
    obtain ⟨x,y,hxy,har,E,c,d,hg,hL,he,hc,hd,hE⟩ := (Finset.mem_filter.mp ha).2
    by_cases hold : a ∈ F.image Prod.snd
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hold)
    by_cases h : ∃ z ∈ F, z.1 ∈ E
    · have hm : E ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hg,hL,⟨c,d,hE⟩,h⟩
      refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨E,hm,Finset.mem_biUnion.mpr ⟨_,he,Finset.mem_biUnion.mpr ⟨x,
          Sym2.mem_toFinset.mpr (Sym2.mem_mk_left x y),?_⟩⟩⟩))
      obtain ⟨hx,hcol⟩ := har.2.2.2.2.2.1
      simp [incidentColor,hx,hcol]
    · exact Finset.mem_union_right _ (mem_outputs G
        (realize_arms G hp huv hxy har hE hg hL he hc hd hold fun z hz hm => h ⟨z,hz,hm⟩))
  have hcost : (T.biUnion side).card ≤ 2*L*T.card := by
    apply Finset.card_biUnion_le.trans
    have heach (E) (he : E ∈ T) : (side E).card ≤ 2*L := by
      have hl := (Finset.mem_filter.mp he).2.2.1
      refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (fun e (_ : e ∈ E) => edgeSide_card G Φ u e)).trans ?_)
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left 2 hl
    simpa [Nat.mul_comm] using Finset.sum_le_sum heach
  have hnat : U.card ≤ F.card + 2*L*T.card + S.card :=
    (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le hcost)) _))
  have H := Nat.cast_le (α := ℝ).mpr hnat
  push_cast at H
  have hU : (WStarCount G g L Φ u v : ℝ) = (U.card : ℝ) := by
    unfold WStarCount
    exact congrArg Nat.cast (congrArg Finset.card (Finset.ext fun a => by simp [U]))
  rw [hU]
  exact H.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (touched_card G hp hF g L) (by positivity))) (outputs_card G _ _))

end CycleFamilies

section Charges

variable {n Q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private theorem eval_emit_le {β : Type} (F P : Finset (Assign G Q)) (j : ℕ)
    (read : Coloring G Q → β) {p : ℝ} (hp : 0 ≤ p) :
    (emit G F P j read).eval (fun w => p^w.1.card) ≤ p^j := by
  unfold emit Family.guard
  split_ifs with h
  · simp [h.2]
  · simpa using pow_nonneg hp j

private theorem sum_const_bound {α : Type*} (s : Finset α) {f : α → ℝ} {c : ℝ}
    (h : ∀ i ∈ s, f i ≤ c) : ∑ i ∈ s, f i ≤ (s.card : ℝ)*c := by
  simpa using Finset.sum_le_sum h

private theorem walk_charge {D : ℕ} (hdeg : G.maxDegree ≤ D) {u v : Fin n} {t e : ℕ}
    (b : BudgetParams) (hD : 0 < D) (f : G.Walk u v → ℝ)
    (h : ∀ w ∈ G.finsetWalkLength (t+1) u v, f w ≤ b.pStar D ^ (t+1+e)) :
    ∑ w ∈ G.finsetWalkLength (t+1) u v, f w ≤ b.ρ^(t+1+e)/(D : ℝ)^(1+e) := by
  have hp : 0 ≤ b.pStar D := div_nonneg b.ρ_pos.le (Nat.cast_nonneg _)
  apply (sum_const_bound _ h).trans
  calc
    _ ≤ (D : ℝ)^t * (b.pStar D)^(t+1+e) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast walks_card G hdeg t u v) (pow_nonneg hp _)
    _ = _ := by
      unfold BudgetParams.pStar
      rw [div_pow,show t+1+e = t+(1+e) by omega,pow_add (D : ℝ) t (1+e)]
      field_simp [show (D : ℝ) ≠ 0 by exact_mod_cast hD.ne'] <;> ring

private theorem geom_budget (b : BudgetParams) (L : ℕ) :
    ∑ j ∈ Finset.Icc b.g L, b.ρ^j ≤ 2*b.V := by
  have he : Finset.Icc b.g L = Finset.Ico b.g (L+1) := by
    ext j; simp only [Finset.mem_Icc,Finset.mem_Ico]; omega
  rw [he]
  apply (geom_sum_Ico_le_of_lt_one b.ρ_pos.le b.ρ_lt_one).trans
  have h : 0 < 1-b.ρ := sub_pos.mpr b.ρ_lt_one
  have h' : 0 < 1-b.ρ^2 := by nlinarith [mul_pos h (show 0 < 1+b.ρ by linarith [b.ρ_pos])]
  have eq : b.ρ^b.g / (1-b.ρ) = (1+b.ρ)*b.V := by
    unfold BudgetParams.V
    field_simp [h.ne',h'.ne']
    <;> ring
  rw [eq]
  exact mul_le_mul_of_nonneg_right (by linarith [b.ρ_lt_one])
    (div_nonneg (pow_nonneg b.ρ_pos.le _) h'.le)

private theorem root_charge (b : BudgetParams) {D : ℕ} (hdeg : G.maxDegree ≤ D) (hD : 0 < D)
    (F : Finset (Assign G Q)) (u : Fin n) (L : ℕ) :
    (freshRootFamily G F u b.g L).eval (fun w => (b.pStar D)^w.1.card) ≤
      ((Q : ℝ)^2 / D) * (2*b.V) := by
  simp only [freshRootFamily,Family.eval_branch]
  have hpos : 0 ≤ b.pStar D := div_nonneg b.ρ_pos.le (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ j ∈ Finset.Icc b.g L, ((Q : ℝ)^2/D)*b.ρ^j := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := (Finset.mem_Icc.mp hj).1
      obtain ⟨t,rfl⟩ : ∃ t, j=t+1 := ⟨j-1,by have := b.g_ge_six; omega⟩
      have h (ac : Fin Q × Fin Q) := walk_charge G hdeg (u := u) (v := u) (t := t)
        (e := 0) b hD _ (fun q _ => eval_emit_le G F (trace G q ac.1 ac.2) (t+1) (fun _ => walkEdges G q) hpos)
      apply (sum_const_bound _ (fun ac _ => h ac)).trans
      apply le_of_eq
      simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
        Nat.add_zero, pow_one] <;> ring
    _ = ((Q : ℝ)^2/D)*∑ j ∈ Finset.Icc b.g L, b.ρ^j := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (geom_budget b L) (by positivity)

private theorem arm_charge (b : BudgetParams) {D : ℕ} (hdeg : G.maxDegree ≤ D) (hD : 0 < D)
    (F : Finset (Assign G Q)) (u v : Fin n) (L : ℕ) :
    (freshArmFamily G F u v b.g L).eval (fun w => (b.pStar D)^w.1.card) ≤
      ((Q : ℝ)^3/(D : ℝ)^2)*(2*b.V) := by
  have hpos : 0 ≤ b.pStar D := div_nonneg b.ρ_pos.le (Nat.cast_nonneg _)
  have hD' : 0 < (D : ℝ) := by exact_mod_cast hD
  have hcard : Fintype.card (SquareFrame G u v Q) ≤ Q*D^2 := by
    calc
      _ ≤ Fintype.card (Fin Q × G.neighborSet u × G.neighborSet v) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ ≤ _ := by
        simp only [Fintype.card_prod,Fintype.card_fin,G.card_neighborSet_eq_degree,pow_two]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ((G.degree_le_maxDegree u).trans hdeg)
          ((G.degree_le_maxDegree v).trans hdeg))
  have hV : 0 ≤ b.V := by
    unfold BudgetParams.V
    exact div_nonneg (pow_nonneg b.ρ_pos.le _)
      (sub_nonneg.mpr (by simpa using pow_le_one₀ b.ρ_pos.le b.ρ_lt_one.le (n := 2)))
  unfold freshArmFamily
  simp only [Family.eval_branch]
  have hframe (i : SquareFrame G u v Q) :
      (∑ j ∈ Finset.Icc b.g L, ∑ ac : Fin Q × Fin Q,
        ∑ w ∈ G.finsetWalkLength (j-1) i.val.2.2.val i.val.2.1.val,
          (emit G F (insert (leftAssign G u v i) (insert (rightAssign G u v i)
            (trace G (w.cons i.property.2.2) ac.1 ac.2))) (j+2) (fun _ => i.val.1)).eval
              (fun w => (b.pStar D)^w.1.card)) ≤ ((Q : ℝ)^2/(D : ℝ)^4)*(2*b.V) := by
    calc
      _ ≤ ∑ j ∈ Finset.Icc b.g L, ((Q : ℝ)^2/(D : ℝ)^4)*b.ρ^j := by
        refine Finset.sum_le_sum fun j hj => ?_
        obtain ⟨t,rfl⟩ : ∃ t, j=t+2 :=
          ⟨j-2,by have := (Finset.mem_Icc.mp hj).1; have := b.g_ge_six; omega⟩
        simp only [show t+2-1=t+1 by omega]
        refine (sum_const_bound _ (c := b.ρ^(t+2)/(D : ℝ)^4) ?_).trans ?_
        · intro ac _
          refine (walk_charge G hdeg (t := t) (e := 3) b hD _ ?_).trans ?_
          · intro w _
            exact eval_emit_le G _ _ _ _ hpos
          · exact div_le_div_of_nonneg_right
              (pow_le_pow_of_le_one b.ρ_pos.le b.ρ_lt_one.le (by omega : t+2 ≤ t+1+3))
              (by positivity)
        · apply le_of_eq
          simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
          ring
      _ = ((Q : ℝ)^2/(D : ℝ)^4)*∑ j ∈ Finset.Icc b.g L, b.ρ^j := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (geom_budget b L) (by positivity)
  apply (sum_const_bound _ (fun i _ => hframe i)).trans
  rw [Finset.card_univ]
  calc
    _ ≤ ((Q : ℝ)*(D : ℝ)^2)*(((Q : ℝ)^2/(D : ℝ)^4)*(2*b.V)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = _ := by field_simp [hD'.ne'] <;> ring

private theorem shared_charge (b : BudgetParams) {D : ℕ} (hdeg : G.maxDegree ≤ D) (hD : 0 < D)
    (F : Finset (Assign G Q)) (L : ℕ) (hQ : (Q : ℝ) ≤ 2*D) :
    (sharedFamily G F L).eval (fun w => (b.pStar D)^w.1.card) ≤
      (F.card : ℝ)^2*((L : ℝ)+1)*(1+4*L) := by
  let p := b.pStar D
  have hp : 0 ≤ p := div_nonneg b.ρ_pos.le (Nat.cast_nonneg _)
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  let m := (F.card : ℝ)
  let cost := 2*m*(L : ℝ)/D
  have hcharge (z : Assign G Q) (j : ℕ) (c : Fin Q) :
      (Family.branch (pins G F) fun v => Family.branch (Finset.range L) fun t =>
        Family.branch (G.finsetWalkLength (t+1) z.1.val.out.2 v) fun q =>
        emit G F (trace G q c z.2) (t+1) (recover G z c j)).eval (fun w => p^w.1.card) ≤ cost := by
    simp only [Family.eval_branch]
    have hstep (v : Fin n) (t : ℕ) : (∑ q ∈ G.finsetWalkLength (t+1) z.1.val.out.2 v,
        (emit G F (trace G q c z.2) (t+1) (recover G z c j)).eval (fun w => p^w.1.card)) ≤ 1/(D : ℝ) := by
      apply (walk_charge G hdeg (t := t) (e := 0) b hD _ (fun q _ => eval_emit_le G _ _ _ _ hp)).trans
      simpa using div_le_div_of_nonneg_right (pow_le_one₀ b.ρ_pos.le b.ρ_lt_one.le (n := t+1)) hd.le
    apply (sum_const_bound _ (c := (L : ℝ)*(1/(D : ℝ))) (fun v _ => by
      simpa using sum_const_bound _ (fun t (_ : t ∈ Finset.range L) => hstep v t))).trans
    calc
      _ ≤ (2*m)*((L : ℝ)*(1/(D : ℝ))) :=
        mul_le_mul_of_nonneg_right (by dsimp only [m]; exact_mod_cast pins_card G F) (by positivity)
      _ = cost := by dsimp [cost]; ring
  have hc0 : 0 ≤ cost := by dsimp [cost,m]; positivity
  unfold sharedFamily
  simp only [Family.eval_branch]
  have inner (z : Assign G Q) (j : ℕ) :
      (∑ c : Fin Q, (if c ∈ F.image Prod.snd then Family.one (∅,recover G z c j) else
        Family.branch (pins G F) fun v => Family.branch (Finset.range L) fun t =>
        Family.branch (G.finsetWalkLength (t+1) z.1.val.out.2 v) fun q =>
        emit G F (trace G q c z.2) (t+1) (recover G z c j)).eval (fun w => p^w.1.card)) ≤
        m*(1+4*L) := by
    calc
      _ ≤ ∑ c : Fin Q, ((if c ∈ F.image Prod.snd then (1 : ℝ) else 0)+cost) := by
        refine Finset.sum_le_sum fun c _ => ?_
        by_cases hc : c ∈ F.image Prod.snd
        · simp [hc,hc0]
        · simpa only [hc,if_false,zero_add] using hcharge z j c
      _ = ((F.image Prod.snd).card : ℝ)+(Q : ℝ)*cost := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ m+(2*(D : ℝ))*cost :=
        add_le_add (by dsimp only [m]; exact_mod_cast (Finset.card_image_le (s := F) (f := Prod.snd)))
          (mul_le_mul_of_nonneg_right hQ hc0)
      _ = _ := by dsimp [cost]; field_simp [hd.ne'] <;> ring
  calc
    _ ≤ (F.card : ℝ)*(((L : ℝ)+1)*(m*(1+4*L))) := sum_const_bound _ (fun z _ => by
      simpa using sum_const_bound _ (fun j (_ : j ∈ Finset.range (L+1)) => inner z j))
    _ = _ := by dsimp [m]; ring

end Charges

namespace Family

@[simp] private theorem has_branch_iff {α β} {s : Finset β} {f : β → Family α} {a} :
    (branch s f).Has a ↔ ∃ i ∈ s, (f i).Has a := by
  constructor
  · rintro ⟨⟨i,j⟩,hj,ha⟩
    obtain ⟨hi,hj⟩ := Finset.mem_sigma.mp hj
    exact ⟨i,hi,j,hj,ha⟩
  · rintro ⟨i,hi,ha⟩; exact has_branch _ _ hi ha
@[simp] private theorem has_guard_iff {α} {s : Family α} {P : Prop} {a} :
    (guard P s).Has a ↔ P ∧ s.Has a := by
  dsimp only [guard]
  split_ifs with h <;> simp [Has, empty, h]
@[simp] private theorem has_one_iff {α} {a b : α} : (one a).Has b ↔ a = b := by
  constructor
  · rintro ⟨_, _, rfl⟩; rfl
  · intro h; exact ⟨(), Finset.mem_singleton_self (), h⟩
@[simp] private theorem has_map_iff {α β} {s : Family α} {f : α → β} {b} :
    (mapVal f s).Has b ↔ ∃ a, s.Has a ∧ f a = b := by
  constructor
  · rintro ⟨i,hi,rfl⟩; exact ⟨_,⟨i,hi,rfl⟩,rfl⟩
  · rintro ⟨a,ha,rfl⟩; exact has_mapVal f ha
@[simp] private theorem has_append_iff {α} {s t : Family α} {a} :
    (append s t).Has a ↔ s.Has a ∨ t.Has a := by
  constructor
  · rintro ⟨i,hi,h⟩
    rcases i with i | i
    · rcases Finset.mem_disjSum.mp hi with ⟨x, hx, h'⟩ | ⟨x, _, h'⟩
      · cases h'; exact Or.inl ⟨i, hx, h⟩
      · cases h'
    · rcases Finset.mem_disjSum.mp hi with ⟨x, _, h'⟩ | ⟨x, hx, h'⟩
      · cases h'
      · cases h'; exact Or.inr ⟨i, hx, h⟩
  · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
    · exact ⟨Sum.inl i, Finset.mem_disjSum.mpr (Or.inl ⟨i, hi, rfl⟩), rfl⟩
    · exact ⟨Sum.inr i, Finset.mem_disjSum.mpr (Or.inr ⟨i, hi, rfl⟩), rfl⟩

end Family

section Iteration

variable {n Q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

private def cyclePlan {β : Type} (F : Finset (Assign G Q)) (L copies : ℕ)
    (fresh : Family (Witness G Q β)) : Family (Finset (Assign G Q)) :=
  (Family.branch (Finset.range copies) fun _ => (sharedFamily G F L).mapVal Prod.fst).append
    (fresh.mapVal Prod.fst)

private theorem plan_eval {β : Type} (F : Finset (Assign G Q)) (L copies : ℕ)
    (s : Family (Witness G Q β)) (f : Finset (Assign G Q) → ℝ) :
    (cyclePlan G F L copies s).eval f =
      (copies : ℝ)*(sharedFamily G F L).eval (fun w => f w.1) + s.eval (fun w => f w.1) := by
  simp [cyclePlan]

private theorem shared_size (F : Finset (Assign G Q)) (L : ℕ) {w} (h : (sharedFamily G F L).Has w) :
    Disjoint w.1 F ∧ w.1.card ≤ L+2 := by
  simp only [sharedFamily,Family.has_branch_iff] at h
  obtain ⟨z,hz,j,hj,c,hc,h⟩ := h
  split_ifs at h with hold
  · obtain rfl := Family.has_one_iff.mp h
    simp
  · simp only [Family.has_branch_iff,emit,Family.has_guard_iff,Family.has_one_iff] at h
    obtain ⟨v,hv,t,ht,q,hq,⟨hdis,hlen⟩,rfl⟩ := h
    have ht' := Finset.mem_range.mp ht
    exact ⟨hdis,hlen.le.trans (by omega)⟩

private theorem root_size (F : Finset (Assign G Q)) (u : Fin n) (g L : ℕ) {w}
    (h : (freshRootFamily G F u g L).Has w) : Disjoint w.1 F ∧ w.1.card ≤ L+2 := by
  simp only [freshRootFamily,Family.has_branch_iff,emit,Family.has_guard_iff,Family.has_one_iff] at h
  obtain ⟨j,hj,ac,_,q,_,⟨hdis,hlen⟩,rfl⟩ := h
  exact ⟨hdis,hlen.le.trans ((Finset.mem_Icc.mp hj).2.trans (by omega))⟩

private theorem arm_size (F : Finset (Assign G Q)) (u v : Fin n) (g L : ℕ) {w}
    (h : (freshArmFamily G F u v g L).Has w) : Disjoint w.1 F ∧ w.1.card ≤ L+2 := by
  simp only [freshArmFamily,Family.has_branch_iff,emit,Family.has_guard_iff,Family.has_one_iff] at h
  obtain ⟨i,_,j,hj,ac,_,q,_,⟨hdis,hlen⟩,rfl⟩ := h
  exact ⟨hdis,hlen.le.trans (Nat.add_le_add_right (Finset.mem_Icc.mp hj).2 2)⟩

private theorem plan_size {β : Type} (F : Finset (Assign G Q)) (L copies : ℕ) (s : Family (Witness G Q β))
    (hs : ∀ w, s.Has w → Disjoint w.1 F ∧ w.1.card ≤ L+2)
    {P} (h : (cyclePlan G F L copies s).Has P) : Disjoint P F ∧ P.card ≤ L+2 := by
  simp only [cyclePlan,Family.has_append_iff,Family.has_map_iff,Family.has_branch_iff] at h
  rcases h with ⟨_,_,w,hw,rfl⟩ | ⟨w,hw,rfl⟩
  · exact shared_size G F L hw
  · exact hs w hw

end Iteration

private theorem colored_moment {n D : ℕ} (b : BudgetParams) (hd : HostData b.toParams)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hD : hd.D₀ ≤ D) (hdeg : G.maxDegree ≤ D)
    (u : Fin n) (X : Coloring G (b.toParams.Q D) → ℕ)
    (plan : Finset (Assign G (b.toParams.Q D)) → Family (Finset (Assign G (b.toParams.Q D))))
    {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hcap : BudgetParams.M D ≤ Nat.floor ((D : ℝ)^b.toParams.θ))
    (bounded : ∀ F P, (plan F).Has P → Disjoint P F ∧ P.card ≤ BudgetParams.L D+2)
    (count : ∀ Φ, IsProperPartialColoring G Φ → ∀ F : Finset (Assign G (b.toParams.Q D)), F.card ≤ BudgetParams.M D → Spells G Φ F →
      (X Φ : ℝ) ≤ C + (plan F).eval (seen G Φ))
    (cost : ∀ F : Finset (Assign G (b.toParams.Q D)), F.card ≤ BudgetParams.M D →
      (plan F).eval (fun P => (b.pStar D)^P.card) ≤ B) :
    (hd.tapeDist G hD).expect (fun ω => (X (tapePhi G b.toParams D ω) : ℝ)^BudgetParams.k D *
      FinDist.ind (GoodEvent G b.toParams D hd.sMin u (BudgetParams.L D+4)) ω) ≤
      (C+B)^BudgetParams.k D := by
  classical
  let S := Finset (Assign G (b.toParams.Q D))
  let I := (F : S) × (plan F).Index
  let embed (F : S) : (plan F).Index ↪ I := ⟨fun i => ⟨F, i⟩, by intro x y h; cases h; rfl⟩
  let next := fun F : S => (plan F).nodes.map (embed F)
  let child := fun (F : S) (i : I) => F ∪ (plan i.1).value i.2
  let Φ := tapePhi G b.toParams D
  let Good := GoodEvent G b.toParams D hd.sMin u (BudgetParams.L D+4)
  let A := fun F : S => {ω | Spells G (Φ ω) F ∧ ω ∈ Good}
  let weight := fun F : S => (b.pStar D)^F.card
  let valid := fun (t : ℕ) (F : S) => F.card + t*(BudgetParams.L D+3) ≤ BudgetParams.M D
  have hnn : 0 ≤ b.pStar D := div_nonneg b.ρ_pos.le (Nat.cast_nonneg _)
  have h := extension_moment (hd.tapeDist G hD) (fun ω => (X (Φ ω) : ℝ)) (fun _ => Nat.cast_nonneg _)
    A weight next child valid hC hB
  have hmain : (hd.tapeDist G hD).expect (fun ω => (X (Φ ω) : ℝ)^BudgetParams.k D *
      FinDist.ind (A ∅) ω) ≤ (C+B)^BudgetParams.k D * weight ∅ := by
    apply h
    · intro F hv
      have hm : F.card ≤ BudgetParams.M D := by simpa [valid] using hv
      have hbase := hd.prescription_prob_le G hD hdeg u _ le_rfl F ∅ (by simp) (by simpa using hm.trans hcap)
        Good (fun _ hg => hg)
      simpa [A,weight,Spells,Φ,BudgetParams.pStar,Params.ρ,BudgetParams.toParams,BudgetParams.ρ] using hbase
    · intro t F hv
      dsimp [valid] at hv ⊢
      rw [Nat.succ_mul] at hv; omega
    · intro t F hv i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨hdj,hs⟩ := bounded F _ ⟨j,hj,rfl⟩
      change (F ∪ (plan F).value j).card + t*(BudgetParams.L D+3) ≤ _
      rw [Finset.card_union_of_disjoint hdj.symm]
      dsimp only [valid] at hv
      rw [Nat.succ_mul] at hv; omega
    · intro t F hv ω
      by_cases hg : ω ∈ A F
      · obtain ⟨hf,hg'⟩ := hg
        have hm : F.card ≤ BudgetParams.M D := (Nat.le_add_right _ _).trans hv
        have he := count (Φ ω) (hd.tapePhi_proper G D ω) F hm hf
        rw [FinDist.ind_apply_mem (show ω ∈ A F from ⟨hf,hg'⟩),mul_one,mul_one]
        unfold next
        rw [Finset.sum_map]
        apply he.trans
        apply add_le_add le_rfl
        apply Finset.sum_le_sum
        intro i hi
        have heq : ω ∈ A (child F (embed F i)) ↔ Spells G (Φ ω) ((plan F).value i) := by
          change (Spells G (Φ ω) (F ∪ (plan F).value i) ∧ ω ∈ Good) ↔ _
          simp only [Spells, Finset.forall_mem_union] at hf ⊢
          exact ⟨fun h => h.1.2, fun h => ⟨⟨hf,h⟩,hg'⟩⟩
        simp only [seen,FinDist.ind,heq,le_refl]
      · rw [FinDist.ind_apply_notMem hg,mul_zero,mul_zero,zero_add]
        exact Finset.sum_nonneg fun i _ => FinDist.ind_nonneg _ _
    · intro t F hv
      have hm : F.card ≤ BudgetParams.M D := (Nat.le_add_right _ _).trans hv
      change (∑ i ∈ (plan F).nodes.map (embed F), weight (child F i)) ≤ _
      rw [Finset.sum_map]
      calc
        _ = ∑ i ∈ (plan F).nodes, (b.pStar D)^((plan F).value i).card * weight F := by
          apply Finset.sum_congr rfl
          intro i hi
          dsimp only [weight]
          rw [show child F (embed F i) = F ∪ (plan F).value i from rfl]
          rw [Finset.card_union_of_disjoint (bounded F _ ⟨i,hi,rfl⟩).1.symm,pow_add,mul_comm]
        _ ≤ _ := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (cost F hm) (pow_nonneg hnn _)
    · simp [valid,BudgetParams.M]
  have hroot : A ∅ = Good := by
    ext ω
    exact ⟨fun h => h.2, fun h => ⟨fun _ hx => (Finset.notMem_empty _ hx).elim, h⟩⟩
  have hw0 : weight ∅ = 1 := by dsimp only [weight, S]; simp
  rw [hroot, hw0, mul_one] at hmain
  exact hmain

private noncomputable def overlapCost (D : ℕ) : ℝ :=
  let m := (BudgetParams.M D : ℝ)
  let L := (BudgetParams.L D : ℝ)
  m + (1+2*L)*m^2*(L+1)*(1+4*L)

private theorem eventually_cycle_budget (b : BudgetParams) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ D : ℕ in atTop, BudgetParams.M D ≤ Nat.floor ((D : ℝ)^b.toParams.θ) ∧
      overlapCost D ≤ c*D ∧ (b.toParams.Q D : ℝ) ≤ 5/4*D ∧ 0 < D := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop 1,
    eventually_log_pow_le b.toParams.θ_pos (show (0:ℝ)<1/10 by norm_num) 5,
    eventually_log_pow_le (show (0:ℝ)<1 by norm_num) (show 0<c/20000 by positivity) 16,
    eventually_ge_atTop 8] with D hx h5 h16 h8
  let x := Real.log (D : ℝ)
  change 1 ≤ x at hx
  have x0 := le_trans zero_le_one hx
  have L : (BudgetParams.L D : ℝ) ≤ 2*x^2 := by
    have h := Nat.ceil_lt_add_one (sq_nonneg x)
    change (⌈x^2⌉₊ : ℝ) ≤ _
    linarith [one_le_pow₀ hx (n := 2)]
  have k : (BudgetParams.k D : ℝ) ≤ 2*x^3 := by
    have h := Nat.ceil_lt_add_one (pow_nonneg x0 3)
    change (⌈x^3⌉₊ : ℝ) ≤ _
    linarith [one_le_pow₀ hx (n := 3)]
  have h1 := one_le_pow₀ hx (n := 2)
  have M : (BudgetParams.M D : ℝ) ≤ 10*x^5 := by
    unfold BudgetParams.M
    push_cast
    calc
      _ ≤ (2*x^3)*(5*x^2) := mul_le_mul k (by linarith) (by positivity) (by positivity)
      _ = _ := by ring
  have hDD : (8 : ℝ) ≤ D := by exact_mod_cast h8
  refine ⟨Nat.le_floor (by dsimp [x] at M; linarith),?_,?_,by omega⟩
  · have h₁ : 1+2*(BudgetParams.L D : ℝ) ≤ 5*x^2 := by linarith
    have h₂ : (BudgetParams.L D : ℝ)+1 ≤ 3*x^2 := by linarith
    have h₃ : 1+4*(BudgetParams.L D : ℝ) ≤ 9*x^2 := by linarith
    have h :
        overlapCost D ≤ 10*x^5 + (5*x^2)*(10*x^5)^2*(3*x^2)*(9*x^2) := by
      unfold overlapCost
      dsimp only
      gcongr <;> first | assumption | positivity
    have hpow : x^5 ≤ x^16 := pow_le_pow_right₀ hx (by decide)
    rw [Real.rpow_one] at h16
    change x^16 ≤ _ at h16
    nlinarith [pow_nonneg x0 16, mul_nonneg hc.le (Nat.cast_nonneg D)]
  · have hα : b.α ≤ 9/8 := by dsimp [BudgetParams.α]; linarith [b.E₀_le_half]
    have h := Nat.ceil_lt_add_one (a := b.α*(D : ℝ)) (mul_nonneg (by linarith [b.α_gt_one]) (Nat.cast_nonneg _))
    change (⌈b.α*(D : ℝ)⌉₊ : ℝ) ≤ _
    linarith [mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg D)]

private theorem V_nonneg (b : BudgetParams) : 0 ≤ b.V :=
  div_nonneg (pow_nonneg b.ρ_pos.le _) (sub_nonneg.mpr (pow_le_one₀ b.ρ_pos.le b.ρ_lt_one.le))

private theorem overlapCost_root {D : ℕ} {m : ℕ} (hm : m ≤ BudgetParams.M D) :
    (m : ℝ)^2*((BudgetParams.L D : ℝ)+1)*(1+4*(BudgetParams.L D : ℝ)) ≤ overlapCost D := by
  let l := (BudgetParams.L D : ℝ)
  let M := (BudgetParams.M D : ℝ)
  have h : (m : ℝ) ≤ M := by dsimp only [M]; exact_mod_cast hm
  have hl : 0 ≤ l := Nat.cast_nonneg _
  have hM : 0 ≤ M := Nat.cast_nonneg _
  calc
    _ ≤ M^2*(l+1)*(1+4*l) := by dsimp only [l]; gcongr
    _ ≤ M + (1+2*l)*M^2*(l+1)*(1+4*l) := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hl (sq_nonneg M)) (by linarith : 0 ≤ l+1))
        (by linarith : 0 ≤ 1+4*l)]
    _ = _ := rfl

private theorem overlapCost_star {D : ℕ} {m : ℕ} (hm : m ≤ BudgetParams.M D) :
    (BudgetParams.M D : ℝ) + 2*(BudgetParams.L D : ℝ)*
      ((m : ℝ)^2*((BudgetParams.L D : ℝ)+1)*(1+4*(BudgetParams.L D : ℝ))) ≤ overlapCost D := by
  unfold overlapCost
  dsimp only
  rw [show ∀ (l m : ℝ), 2*l*(m^2*(l+1)*(1+4*l)) = (2*l)*m^2*(l+1)*(1+4*l) by intros; ring]
  have h : (m : ℝ) ≤ (BudgetParams.M D : ℝ) := by exact_mod_cast hm
  gcongr <;> first | assumption | positivity | linarith

/-- The moment bound for intermediate bichromatic cycles through a vertex.
A cycle meeting a prescribed edge is read from that edge. If its other
color is new, it suffices to expose its initial fresh segment up to the
next prescribed endpoint. Properness recovers the rest at fixed length. -/
theorem zCount_tail_le (b : BudgetParams) (hd : HostData b.toParams) :
    ∀ᶠ D : ℕ in atTop, ∀ (hD : hd.D₀ ≤ D) {n : ℕ} (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj], G.maxDegree ≤ D → ∀ u : Fin n,
      (hd.tapeDist G hD).probOf
        {ω | b.z₀*(D : ℝ) < (ZCount G b.g (BudgetParams.L D) (tapePhi G b.toParams D ω) u : ℝ) ∧
          ω ∈ GoodEvent G b.toParams D hd.sMin u (BudgetParams.L D+4)} ≤
        (10 : ℝ)⁻¹ ^ BudgetParams.k D := by
  have hz : 0 < b.z₀ := div_pos b.γ_pos (by norm_num)
  filter_upwards [eventually_cycle_budget b (show 0 < b.z₀/100 by positivity)] with D h
  obtain ⟨hcap,he,hQ,hDpos⟩ := h
  intro hD n G _ hdeg u
  let Q := b.toParams.Q D
  let L := BudgetParams.L D
  let root := fun F : Finset (Assign G Q) => freshRootFamily G F u b.g L
  let plan := fun F => cyclePlan G F L 1 (root F)
  let B := overlapCost D + ((Q : ℝ)^2/D)*(2*b.V)
  have hδ : 0 < (D : ℝ) := by exact_mod_cast hDpos
  have hn : 0 ≤ overlapCost D := by dsimp [overlapCost]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity [V_nonneg b]
  have hcost (F : Finset (Assign G Q)) (hm : F.card ≤ BudgetParams.M D) :
      (plan F).eval (fun P => (b.pStar D)^P.card) ≤ B := by
    rw [show plan F = cyclePlan G F L 1 (root F) by rfl,plan_eval]
    simp only [Nat.cast_one,one_mul]
    exact add_le_add ((shared_charge G b hdeg hDpos F L (by dsimp [Q]; linarith)).trans
      (overlapCost_root hm)) (root_charge G b hdeg hDpos F u L)
  have hmoment := colored_moment b hd G hD hdeg u (fun Φ => ZCount G b.g L Φ u) plan
    (C := 0) le_rfl hB hcap (fun F P h => plan_size G F L 1 (root F)
      (fun _ hw => root_size G F u b.g L hw) h)
    (fun Φ hp F _ hf => by simpa [plan,plan_eval] using z_expansion G hp hf u b.g L)
    hcost
  rw [zero_add] at hmoment
  refine tail_of_moment _ _ (fun _ => Nat.cast_nonneg _) _ (mul_pos hz hδ) hB ?_ hmoment
  have hh : (Q : ℝ)^2/(D : ℝ) ≤ (25/16)*(D : ℝ) := by
    apply (div_le_iff₀ hδ).mpr
    calc
      _ ≤ (5/4*(D : ℝ))^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _
      _ = _ := by ring
  have hv := mul_le_mul_of_nonneg_right b.nine_V_lt.le hδ.le
  have hb := mul_le_mul_of_nonneg_right hh (by positivity [V_nonneg b] : 0 ≤ 2*b.V)
  dsimp [B]
  linarith [mul_nonneg hz.le hδ.le]

/-- Tail for side colors whose opposite edge lies on an intermediate
bichromatic cycle avoiding that side color. -/
theorem wStarCount_tail_le (b : BudgetParams) (hd : HostData b.toParams) :
    ∀ᶠ D : ℕ in atTop, ∀ (hD : hd.D₀ ≤ D) {n : ℕ} (G : SimpleGraph (Fin n))
      [DecidableRel G.Adj], G.maxDegree ≤ D → ∀ u v : Fin n, G.Adj u v →
      (hd.tapeDist G hD).probOf
        {ω | b.w*(D : ℝ) < (WStarCount G b.g (BudgetParams.L D) (tapePhi G b.toParams D ω) u v : ℝ) ∧
          ω ∈ GoodEvent G b.toParams D hd.sMin u (BudgetParams.L D+4)} ≤
        (10 : ℝ)⁻¹ ^ BudgetParams.k D := by
  have hw : 0 < b.w := div_pos b.γ_pos (by norm_num)
  filter_upwards [eventually_cycle_budget b (show 0 < b.w/100 by positivity)] with D h
  obtain ⟨hcap,he,hQ,hDpos⟩ := h
  intro hD n G _ hdeg u v huv
  let L := BudgetParams.L D
  let M := BudgetParams.M D
  let Q := b.toParams.Q D
  let fresh := fun F : Finset (Assign G Q) => freshArmFamily G F u v b.g L
  let plan := fun F => cyclePlan G F L (2*L) (fresh F)
  let B := (overlapCost D - (M : ℝ)) + ((Q : ℝ)^3/(D : ℝ)^2)*(2*b.V)
  have hδ : 0 < (D : ℝ) := by exact_mod_cast hDpos
  have hm0 : 0 ≤ overlapCost D - (M : ℝ) := by
    simp only [overlapCost,M,add_sub_cancel_left]
    positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity [V_nonneg b]
  have hcost (F : Finset (Assign G Q)) (hm : F.card ≤ M) : (plan F).eval (fun P => (b.pStar D)^P.card) ≤ B := by
    rw [show plan F = cyclePlan G F L (2*L) (fresh F) by rfl,plan_eval]
    push_cast
    apply add_le_add _ (arm_charge G b hdeg hDpos F u v L)
    have h := mul_le_mul_of_nonneg_left (shared_charge G b hdeg hDpos F L (by dsimp [Q]; linarith))
      (show 0 ≤ 2*(L : ℝ) by positivity)
    linarith [overlapCost_star hm]
  have hmoment := colored_moment b hd G hD hdeg u (fun Φ => WStarCount G b.g L Φ u v) plan
    (C := (M : ℝ)) (Nat.cast_nonneg _) hB hcap (fun F P h => plan_size G F L (2*L) (fresh F)
      (fun _ hi => arm_size G F u v b.g L hi) h)
    (fun Φ hp F hm hf => by
      have h := star_expansion G hp hf u v huv b.g L
      have hle : (F.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm
      dsimp [plan]
      rw [plan_eval]
      push_cast
      linarith) hcost
  refine tail_of_moment _ _ (fun _ => Nat.cast_nonneg _) _ (mul_pos hw hδ)
    (add_nonneg (Nat.cast_nonneg _) hB) ?_ hmoment
  have hh : (Q : ℝ)^3/(D : ℝ)^2 ≤ (125/64)*(D : ℝ) := by
    apply (div_le_iff₀ (sq_pos_of_pos hδ)).mpr
    calc
      _ ≤ (5/4*(D : ℝ))^3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ _
      _ = _ := by ring
  have hv := mul_le_mul_of_nonneg_right b.twenty_seven_V_lt.le hδ.le
  have hb := mul_le_mul_of_nonneg_right hh (by positivity [V_nonneg b] : 0 ≤ 2*b.V)
  dsimp [B]
  linarith [mul_nonneg hw.le hδ.le]

/-- A simultaneous partial coloring after deletion of one edge from every
intermediate bichromatic cycle. All degree thresholds are uniform in the graph. -/
theorem exists_good_partial_coloring_via_lll (b : BudgetParams) (hd : HostData b.toParams) :
    ∀ᶠ D : ℕ in atTop, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.maxDegree ≤ D →
      ∃ Ψ : G.edgeSet → Option (Fin (b.toParams.Q D)), IsProperPartialColoring G Ψ ∧
        NoShortBichromaticCycle G (BudgetParams.L D+1) Ψ ∧
        (∀ v, (blankDegreeOf G Ψ v : ℝ) ≤ (b.γ+b.z₀)*D) ∧
        ∀ u v, G.Adj u v → (W0Count G Ψ u v : ℝ) ≤ 3*b.δ*D/4 := by
  filter_upwards [eventually_ge_atTop hd.D₀,eventually_ge_atTop 2,eventually_lll_numeric hd,
    zCount_tail_le b hd,w0Count_tail_le b hd,wStarCount_tail_le b hd] with D hD h₂ hn hz h0 hs
  intro n G _ hdeg
  exact avoid_and_delete b hd G hD hdeg h₂ hn.2 hn.1 (hz hD G hdeg) (h0 hD G hdeg) (hs hD G hdeg)

end

end AECC.TrajMoments
