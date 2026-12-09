import AECC.Defs
import AECC.ProbTools
import AECC.LocalCut.CycleCanon
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Completing the partial coloring with a disjoint palette -/

namespace AECC.TrajMoments

open AECC.SpecGate AECC.ProbTools AECC.LocalCut
open scoped BigOperators
open Classical

noncomputable section

variable {n Q : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
variable (Φ : G.edgeSet → Option (Fin Q))

private abbrev Blank := {e : G.edgeSet // Φ e = none}

private def atVertex (v : Fin n) : Finset (Blank G Φ) :=
  Finset.univ.filter fun e => v ∈ e.val.val

private theorem card_atVertex (v : Fin n) :
    (atVertex G Φ v).card ≤ blankDegreeOf G Φ v := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2, e.property⟩
  · exact Subtype.val_injective.injOn

private def nextVerts (u : Fin n) (c : Option (Fin Q)) : Finset (Fin n) :=
  Finset.univ.filter fun v => ∃ h : G.Adj u v, Φ ⟨s(u,v), h⟩ = c

private theorem mem_next {u v : Fin n} {c : Option (Fin Q)} :
    v ∈ nextVerts G Φ u c ↔ ∃ h : G.Adj u v, Φ ⟨s(u,v), h⟩ = c := by
  simp [nextVerts]

private theorem next_symm {u v : Fin n} {c : Option (Fin Q)}
    (h : v ∈ nextVerts G Φ u c) : u ∈ nextVerts G Φ v c := by
  obtain ⟨ha, hc⟩ := (mem_next G Φ).mp h
  refine (mem_next G Φ).mpr ⟨ha.symm, ?_⟩
  have he : (⟨s(v,u), ha.symm⟩ : G.edgeSet) = ⟨s(u,v), ha⟩ := Subtype.ext Sym2.eq_swap
  simpa only [he] using hc

private theorem card_next_blank (u : Fin n) :
    (nextVerts G Φ u none).card ≤ blankDegreeOf G Φ u := by
  let T := nextVerts G Φ u none
  let f (v : T) : G.edgeSet :=
    ⟨s(u,v.val), ((mem_next G Φ).mp v.property).choose⟩
  have hf (v : T) : Φ (f v) = none := ((mem_next G Φ).mp v.property).choose_spec
  have h := Finset.card_le_card_of_injOn (s := Finset.univ) (t :=
    Finset.univ.filter (fun e : G.edgeSet => u ∈ e.val ∧ Φ e = none)) f
    (fun v _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [f], hf v⟩)
    (by
      intro a _ b _ hab
      apply Subtype.ext
      have hval := congrArg Subtype.val hab
      change s(u,a.val) = s(u,b.val) at hval
      rcases Sym2.eq_iff.mp hval with h | h <;> grind)
  simpa [T, blankDegreeOf] using h

private theorem card_next_old (hp : IsProperPartialColoring G Φ) (u : Fin n) (a : Fin Q) :
    (nextVerts G Φ u (some a)).card ≤ 1 := by
  apply Finset.card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨hux, hc⟩ := (mem_next G Φ).mp hx
  obtain ⟨huy, hd⟩ := (mem_next G Φ).mp hy
  by_contra hne
  have he : (⟨s(u,x), hux⟩ : G.edgeSet) ≠ ⟨s(u,y), huy⟩ := by
    intro heq
    have hval := congrArg Subtype.val heq
    change s(u,x) = s(u,y) at hval
    rcases Sym2.eq_iff.mp hval with h | h <;> grind
  exact hp _ _ he _ _ hc hd ⟨u, by simp, by simp⟩ rfl

private def oldColors (u : Fin n) : Finset (Fin Q) :=
  Finset.univ.filter fun a => (nextVerts G Φ u (some a)).Nonempty

private theorem card_oldColors (u : Fin n) : (oldColors G Φ u).card ≤ G.maxDegree := by
  let T := oldColors G Φ u
  have hex (a : T) : (nextVerts G Φ u (some a.val)).Nonempty :=
    (Finset.mem_filter.mp a.property).2
  let f (a : T) := Classical.choose (hex a)
  have hf (a : T) : ∃ h : G.Adj u (f a), Φ ⟨s(u,f a), h⟩ = some a.val :=
    (mem_next G Φ).mp (Classical.choose_spec (hex a))
  have h := Finset.card_le_card_of_injOn (s := Finset.univ) (t := G.neighborFinset u) f
    (fun a _ => (G.mem_neighborFinset u (f a)).mpr (hf a).choose)
    (by
      intro a _ b _ hab
      obtain ⟨ha, hca⟩ := hf a
      obtain ⟨hb, hcb⟩ := hf b
      have he : (⟨s(u,f a), ha⟩ : G.edgeSet) = ⟨s(u,f b), hb⟩ :=
        Subtype.ext (congrArg (fun v => s(u, v)) hab)
      exact Subtype.ext (Option.some.inj (hca.symm.trans ((congrArg Φ he).trans hcb))))
  exact (show T.card ≤ G.degree u by simpa [G.card_neighborFinset_eq_degree] using h).trans
    (G.degree_le_maxDegree u)

private def squareColors (u v : Fin n) : Finset (Fin Q) :=
  Finset.univ.filter fun a => ∃ x y : Fin n, ∃ h : G.Adj x y,
    IsSquareArm G Φ u v a x y ∧ Φ ⟨s(x,y), h⟩ = none

/-- The visited vertices after a specified number of free blank steps. -/
private def freshTails (u : Fin n) : ℕ → Finset (List (Fin n))
  | 0 => {[]}
  | k + 1 => (nextVerts G Φ u none).biUnion fun v =>
      (freshTails v k).image (List.cons v)

private theorem card_freshTails {r : ℕ} (hr : ∀ v, blankDegreeOf G Φ v ≤ r) :
    ∀ k u, (freshTails G Φ u k).card ≤ r ^ k := by
  intro k
  induction k with
  | zero => simp [freshTails]
  | succ k ih =>
    intro u
    calc
      _ ≤ (nextVerts G Φ u none).card * r ^ k :=
        Finset.card_biUnion_le_card_mul _ _ _ fun v _ => Finset.card_image_le.trans (ih v)
      _ ≤ r * r ^ k := Nat.mul_le_mul_right _ ((card_next_blank G Φ u).trans (hr u))
      _ = _ := (pow_succ' _ _).symm

/-- Starting just after the first old arm, grow pairs of blank and old edges.
At depth zero the last vertex is forced by the old arm at the other endpoint. -/
private def mixedTails (a : Fin Q) (u w : Fin n) : ℕ → Finset (List (Fin n))
  | 0 => (nextVerts G Φ u (some a)).image (fun x => [x])
  | k + 1 => (nextVerts G Φ w none).biUnion fun x =>
      (nextVerts G Φ x (some a)).biUnion fun y =>
        (mixedTails a u y k).image (fun t => x :: y :: t)

private theorem card_mixedTails {r : ℕ} (hp : IsProperPartialColoring G Φ)
    (hr : ∀ v, blankDegreeOf G Φ v ≤ r) (a : Fin Q) (u : Fin n) :
    ∀ k w, (mixedTails G Φ a u w k).card ≤ r ^ k := by
  intro k
  induction k with
  | zero => intro w; simpa [mixedTails] using
      (Finset.card_image_le.trans (card_next_old G Φ hp u a) :
        ((nextVerts G Φ u (some a)).image (fun x => [x])).card ≤ 1)
  | succ k ih =>
    intro w
    calc
      _ ≤ (nextVerts G Φ w none).card * r ^ k := by
        apply Finset.card_biUnion_le_card_mul
        intro x _
        exact (Finset.card_biUnion_le_card_mul _ _ (r ^ k) fun y _ =>
          Finset.card_image_le.trans (ih y)).trans
          (by simpa using Nat.mul_le_mul_right (r ^ k) (card_next_old G Φ hp x a))
      _ ≤ r * r ^ k := Nat.mul_le_mul_right _ ((card_next_blank G Φ w).trans (hr w))
      _ = _ := (pow_succ' _ _).symm

private def traceSupport (l : List (Fin n)) : Finset (Blank G Φ) :=
  Finset.univ.filter fun e => e.val.val ∈ chainSym2 l

private def adjSupports (e : Blank G Φ) : Finset (Finset (Blank G Φ)) :=
  let uv := dirEdge G e.val
  (atVertex G Φ uv.1 ∪ atVertex G Φ uv.2).image fun t => {e,t}

private def freshSupports (e : Blank G Φ) (k : ℕ) : Finset (Finset (Blank G Φ)) :=
  let uv := dirEdge G e.val
  (freshTails G Φ uv.2 (k+2)).image fun t =>
    traceSupport G Φ (uv.1 :: uv.2 :: (t ++ [uv.1]))

private def mixedSupports (e : Blank G Φ) (k : ℕ) : Finset (Finset (Blank G Φ)) :=
  let uv := dirEdge G e.val
  let colors := if k = 0 then squareColors G Φ uv.1 uv.2 else oldColors G Φ uv.2
  colors.biUnion fun a => (nextVerts G Φ uv.2 (some a)).biUnion fun y =>
    (mixedTails G Φ a uv.1 y k).image fun t =>
      traceSupport G Φ (uv.1 :: uv.2 :: y :: (t ++ [uv.1]))

private abbrev SquareBound (s : ℕ) :=
  ∀ e : G.edgeSet, Φ e = none → ∀ u v : Fin n, e.val = s(u,v) → W0Count G Φ u v ≤ s

private theorem card_adjSupports {r : ℕ} (hr : ∀ v, blankDegreeOf G Φ v ≤ r) (e : Blank G Φ) :
    (adjSupports G Φ e).card ≤ 2*r := by
  have h₁ := (card_atVertex G Φ (dirEdge G e.val).1).trans (hr _)
  have h₂ := (card_atVertex G Φ (dirEdge G e.val).2).trans (hr _)
  unfold adjSupports
  exact Finset.card_image_le.trans ((Finset.card_union_le _ _).trans (by omega))

private theorem card_mixedSupports {D r s : ℕ} (hd : G.maxDegree ≤ D)
    (hp : IsProperPartialColoring G Φ) (hr : ∀ v, blankDegreeOf G Φ v ≤ r)
    (hs : SquareBound G Φ s) (e : Blank G Φ) (k : ℕ) :
    (mixedSupports G Φ e k).card ≤ (if k = 0 then s else D) * r ^ k := by
  let uv := dirEdge G e.val
  let A := if k = 0 then squareColors G Φ uv.1 uv.2 else oldColors G Φ uv.2
  have hA : A.card ≤ (if k = 0 then s else D) := by
    by_cases hk : k = 0
    · have hW := hs e.val e.property uv.1 uv.2 (dirEdge_eq G e.val)
      have hcard : (squareColors G Φ uv.1 uv.2).card ≤ s := by
        refine le_trans (Finset.card_le_card_of_injOn id ?_ (fun _ _ _ _ h => h)) hW
        intro a ha
        simp only [Finset.mem_coe, squareColors, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        simpa [W0Count] using ha
      simpa only [A, hk, ↓reduceIte] using hcard
    · simp only [A, hk, ↓reduceIte]
      exact (card_oldColors G Φ uv.2).trans hd
  apply le_trans _ (Nat.mul_le_mul_right (r^k) hA)
  apply Finset.card_biUnion_le_card_mul
  intro a _
  exact (Finset.card_biUnion_le_card_mul _ _ (r^k) fun y _ =>
    Finset.card_image_le.trans (card_mixedTails G Φ hp hr a uv.1 k y)).trans
    (by simpa using Nat.mul_le_mul_right (r^k) (card_next_old G Φ hp uv.2 a))

/-! A support is admitted once if it has a rooted description at every one
of its coordinates. This indexes events by sets, independently of orientation. -/

private abbrev Kind (L : ℕ) := Bool ⊕ (Fin (L+1) ⊕ Fin (L+1))

private def arity {L} : Kind L → ℕ
  | .inl _ => 2
  | .inr (.inl k) => k.val + 4
  | .inr (.inr k) => k.val + 3

private def twoFresh {L} : Kind L → Bool
  | .inr (.inl _) => true
  | _ => false

private def rooted {L} (j : Kind L) (e : Blank G Φ) :=
  match j with
  | .inl false => adjSupports G Φ e
  | .inl true => mixedSupports G Φ e 0
  | .inr (.inl k) => freshSupports G Φ e k.val
  | .inr (.inr k) => mixedSupports G Φ e (k.val + 1)

private def multiplicity (D r s : ℕ) {L} : Kind L → ℕ
  | .inl false => 2*r
  | .inl true => s
  | .inr (.inl k) => r ^ (k.val+2)
  | .inr (.inr k) => D * r ^ (k.val+1)

private theorem card_rooted {D r s L : ℕ} (hd : G.maxDegree ≤ D)
    (hp : IsProperPartialColoring G Φ) (hr : ∀ v, blankDegreeOf G Φ v ≤ r)
    (hs : SquareBound G Φ s) (j : Kind L) (e : Blank G Φ) :
    (rooted G Φ j e).card ≤ multiplicity D r s j := by
  rcases j with (_ | _) | (k | k)
  · exact card_adjSupports G Φ hr e
  · simpa [rooted, multiplicity] using card_mixedSupports G Φ hd hp hr hs e 0
  · exact Finset.card_image_le.trans (card_freshTails G Φ hr _ _)
  · simpa [rooted, multiplicity] using card_mixedSupports G Φ hd hp hr hs e (k.val+1)

private def pool {L} (j : Kind L) : Finset (Finset (Blank G Φ)) :=
  Finset.univ.filter fun S => S.card = arity j ∧ ∀ e ∈ S, S ∈ rooted G Φ j e

private theorem mem_pool {L} {j : Kind L} {S : Finset (Blank G Φ)} :
    S ∈ pool G Φ j ↔ S.card = arity j ∧ ∀ e ∈ S, S ∈ rooted G Φ j e := by
  simp [pool]

private def palettes (q : ℕ) : Bool → Finset (Finset (Fin q))
  | false => Finset.univ.image fun b => {b}
  | true => (Finset.univ : Finset (Fin q × Fin q)).image fun ab => {ab.1, ab.2}

private def bad {κ : Type*} {L q : ℕ} (j : Kind L) (S : Finset κ) : Set (κ → Fin q) :=
  {f | ∃ C ∈ palettes q (twoFresh j), ∀ e ∈ S, f e ∈ C}

private theorem bad_dep {κ : Type*} {L q : ℕ} (j : Kind L) (S : Finset κ) :
    EventDependsOn (bad (q := q) j S) S := by
  intro f g h
  constructor
  · rintro ⟨C, hC, hf⟩
    exact ⟨C, hC, fun e he => h e he ▸ hf e he⟩
  · rintro ⟨C, hC, hg⟩
    exact ⟨C, hC, fun e he => (h e he).symm ▸ hg e he⟩

private theorem box_prob {κ : Type*} [Fintype κ] [DecidableEq κ] {q : ℕ} [Nonempty (Fin q)]
    (S : Finset κ) (C : Finset (Fin q)) :
    (prodDist (fun _ : κ => FinDist.uniform (Fin q))).probOf
      {f | ∀ e ∈ S, f e ∈ C} = ((C.card : ℝ) / q) ^ S.card := by
  let w := fun _ : κ => FinDist.uniform (Fin q)
  let A (e : κ) : Set (κ → Fin q) := {f | f e ∈ C}
  have hA : ∀ e ∈ S, EventDependsOn (A e) {e} := by
    intro e _ f g h
    change f e ∈ C ↔ g e ∈ C
    rw [h e (by simp)]
  have hind : (S : Set κ).PairwiseDisjoint (fun e => ({e} : Finset κ)) := by
    intro e _ t _ h
    exact Finset.disjoint_singleton.mpr h
  have hc : (FinDist.uniform (Fin q)).probOf (C : Set (Fin q)) = (C.card : ℝ) / q := by
    unfold FinDist.probOf FinDist.uniform
    simp only [Fintype.card_fin]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    have hf : Finset.univ.filter (fun x : Fin q => x ∈ (C : Set (Fin q))) = C := by
      ext x; simp
    rw [hf]
  have hc' (e : κ) : (prodDist w).probOf (A e) = (C.card : ℝ) / q :=
    (prodDist_probOf_coord w e (C : Set (Fin q))).trans hc
  have heq : {f : κ → Fin q | ∀ e ∈ S, f e ∈ C} = ⋂ e ∈ S, A e := by
    ext f; simp [A]
  rw [heq, prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint w S A _ hA hind]
  simp only [hc', Finset.prod_const]

private def probBound (q : ℕ) {L : ℕ} (j : Kind L) : ℝ :=
  if twoFresh j then (q : ℝ)^2 * (2 / q : ℝ) ^ arity j
  else (q : ℝ) * (1 / q : ℝ) ^ arity j

private theorem bad_prob {κ : Type*} [Fintype κ] [DecidableEq κ] {q L : ℕ}
    [Nonempty (Fin q)] (j : Kind L) (S : Finset κ) (hS : S.card = arity j) :
    (prodDist (fun _ : κ => FinDist.uniform (Fin q))).probOf (bad j S) ≤ probBound q j := by
  let P := palettes q (twoFresh j)
  let A (C : Finset (Fin q)) : Set (κ → Fin q) := {f | ∀ e ∈ S, f e ∈ C}
  let μ := prodDist (fun _ : κ => FinDist.uniform (Fin q))
  have heq : bad j S = ⋃ C ∈ P, A C := by ext f; simp [bad, P, A]
  have hbound (k m : ℕ) (hk : P.card ≤ k) (hm : ∀ C ∈ P, C.card ≤ m) :
      μ.probOf (bad j S) ≤ (k : ℝ) * ((m : ℝ) / q) ^ arity j := by
    rw [heq]
    calc
      _ ≤ ∑ C ∈ P, μ.probOf (A C) := μ.probOf_biUnion_le P A
      _ ≤ ∑ _C ∈ P, ((m : ℝ) / q) ^ arity j := by
        apply Finset.sum_le_sum
        intro C hC
        rw [show μ.probOf (A C) = _ from box_prob S C, hS]
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_right (by exact_mod_cast hm C hC) (by positivity)) _
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)
  cases hb : twoFresh j with
  | false =>
    have hk : P.card ≤ q := by
      simpa only [P, hb, palettes, Finset.card_univ, Fintype.card_fin] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin q))) (f := fun b => ({b} : Finset (Fin q))))
    have hm : ∀ C ∈ P, C.card ≤ 1 := by
      intro C hC
      simp only [P, hb, palettes, Finset.mem_image] at hC
      obtain ⟨b, _, rfl⟩ := hC
      simp
    simpa [probBound, hb] using hbound q 1 hk hm
  | true =>
    have hk : P.card ≤ q^2 := by
      simpa [P, hb, palettes, pow_two] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin q × Fin q)))
          (f := fun ab => ({ab.1, ab.2} : Finset (Fin q))))
    have hm : ∀ C ∈ P, C.card ≤ 2 := by
      intro C hC
      simp only [P, hb, palettes, Finset.mem_image] at hC
      obtain ⟨⟨a,b⟩, _, rfl⟩ := hC
      exact Finset.card_le_two
    simpa [probBound, hb] using hbound (q^2) 2 hk hm

private def allowance {L} : Kind L → ℝ
  | .inl false => 1/4
  | .inl true => 1/8
  | .inr (.inl k) => (1/4) * (1/2 : ℝ)^k.val
  | .inr (.inr k) => (1/128) * (1/2 : ℝ)^k.val

private theorem charge_per_kind {D r s q L : ℕ} (hq : 0 < (q : ℝ))
    (hr : (r : ℝ) / q ≤ 1/32) (hs : (s : ℝ) / q ≤ 1/32)
    (hd : (D : ℝ) * r / (q : ℝ)^2 ≤ 1/1024) (j : Kind L) :
    (multiplicity D r s j : ℝ) * (2 ^ arity j * probBound q j) ≤ allowance j := by
  rcases j with (_ | _) | (k | k)
  · change ((2*r : ℕ) : ℝ) * (2^2 * ((q : ℝ) * (1/q : ℝ)^2)) ≤ 1/4
    push_cast
    calc
      _ = 8 * ((r : ℝ) / q) := by field_simp [hq.ne'] <;> ring
      _ ≤ _ := by linarith
  · change (s : ℝ) * (2^2 * ((q : ℝ) * (1/q : ℝ)^2)) ≤ 1/8
    calc
      _ = 4 * ((s : ℝ) / q) := by field_simp [hq.ne'] <;> ring
      _ ≤ _ := by linarith
  · have hbase : 4 * ((r : ℝ)/q) ≤ 1/2 := by linarith
    have hsq : ((r : ℝ)/q)^2 ≤ (1/32 : ℝ)^2 := pow_le_pow_left₀ (by positivity) hr 2
    change ((r ^ (k.val+2) : ℕ) : ℝ) *
      (2^(k.val+4) * ((q : ℝ)^2 * (2/q : ℝ)^(k.val+4))) ≤ _
    push_cast
    calc
      _ = (256 * ((r : ℝ)/q)^2) * (4*((r : ℝ)/q))^k.val := by
        simp only [pow_add, show (4 : ℝ) = 2*2 by norm_num, mul_pow, div_pow]
        field_simp [hq.ne'] <;> ring
      _ ≤ (1/4 : ℝ) * (1/2 : ℝ)^k.val :=
        mul_le_mul (by norm_num at hsq ⊢; linarith) (pow_le_pow_left₀ (by positivity) hbase _)
          (by positivity) (by norm_num)
  · have hbase : 2 * ((r : ℝ)/q) ≤ 1/2 := by linarith
    change ((D * r^(k.val+1) : ℕ) : ℝ) *
      (2^(k.val+3) * ((q : ℝ) * (1/q : ℝ)^(k.val+3))) ≤ _
    push_cast
    calc
      _ = (8*((D : ℝ)*r/(q : ℝ)^2)) * (2*((r : ℝ)/q))^k.val := by
        simp only [pow_add, mul_pow, div_pow, one_pow]
        field_simp [hq.ne'] <;> ring
      _ ≤ (1/128 : ℝ) * (1/2 : ℝ)^k.val :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by positivity) hbase _)
          (by positivity) (by norm_num)

private theorem sum_allowance (L : ℕ) : (∑ j : Kind L, allowance j) ≤ 1 := by
  have h : (∑ k : Fin (L+1), (1/2 : ℝ)^k.val) ≤ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (1/2 : ℝ)^i)]
    exact sum_geometric_two_le _
  simp only [Fintype.sum_sum_type, Fintype.sum_bool, allowance, ← Finset.mul_sum]
  linarith

private theorem avoid_pool {D r s q L : ℕ} [Nonempty (Fin q)] (hd : G.maxDegree ≤ D)
    (hp : IsProperPartialColoring G Φ) (hr : ∀ v, blankDegreeOf G Φ v ≤ r)
    (hs : SquareBound G Φ s) (hq : 0 < (q : ℝ))
    (hrq : (r : ℝ) / q ≤ 1/32) (hsq : (s : ℝ) / q ≤ 1/32)
    (hdr : (D : ℝ) * r / (q : ℝ)^2 ≤ 1/1024) :
    ∃ f : Blank G Φ → Fin q, ∀ (j : Kind L) (S : Finset (Blank G Φ)),
      S ∈ pool G Φ j → f ∉ bad j S := by
  let I := (j : Kind L) × ↥(pool G Φ j)
  let w := fun _ : Blank G Φ => FinDist.uniform (Fin q)
  let B (b : I) := bad (q := q) b.1 b.2.val
  let supp (b : I) := b.2.val
  have hdep (b : I) : EventDependsOn (B b) (supp b) := bad_dep _ _
  have hne (b : I) : (supp b).Nonempty := by
    apply Finset.card_pos.mp
    rw [show (supp b).card = arity b.1 from ((mem_pool G Φ).mp b.2.property).1]
    rcases b.1 with _ | (k | k) <;> simp [arity]
  have hcharge (e : Blank G Φ) :
      ∑ b ∈ Finset.univ.filter (fun b : I => e ∈ supp b),
        (2 : ℝ)^(supp b).card * (prodDist w).probOf (B b) ≤ 1 := by
    rw [Finset.sum_filter, Fintype.sum_sigma]
    apply le_trans _ (sum_allowance L)
    apply Finset.sum_le_sum
    intro j _
    let P := pool G Φ j
    let T := P.filter (fun S => e ∈ S)
    have hT : T.card ≤ multiplicity D r s j := by
      apply le_trans _ (card_rooted G Φ hd hp hr hs j e)
      apply Finset.card_le_card
      intro S hS
      obtain ⟨hP, he⟩ := Finset.mem_filter.mp hS
      exact ((mem_pool G Φ).mp hP).2 e he
    change (∑ t : P, if e ∈ t.val then
      (2 : ℝ)^t.val.card * (prodDist w).probOf (bad j t.val) else 0) ≤ allowance j
    rw [Finset.sum_coe_sort P (fun S => if e ∈ S then
      (2 : ℝ)^S.card * (prodDist w).probOf (bad j S) else 0), ← Finset.sum_filter]
    calc
      _ ≤ ∑ _S ∈ T, (2 : ℝ)^arity j * probBound q j := by
        apply Finset.sum_le_sum
        intro S hS
        have hcard := ((mem_pool G Φ).mp (Finset.mem_filter.mp hS).1).1
        rw [hcard]
        exact mul_le_mul_of_nonneg_left (bad_prob j S hcard) (by positivity)
      _ ≤ (multiplicity D r s j : ℝ) * (2 ^ arity j * probBound q j) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hT)
        unfold probBound
        split <;> positivity
      _ ≤ _ := charge_per_kind hq hrq hsq hdr j
  obtain ⟨f, hf⟩ := (variable_lll_completion w B supp hdep hne hcharge).2.2
  exact ⟨f, fun j S hS => hf ⟨j, S, hS⟩⟩

/-! Relating the rooted enumerations to actual walks. -/

private def cycleSupport {w : Fin n} (p : G.Walk w w) : Finset (Blank G Φ) :=
  Finset.univ.filter fun t => t.val.val ∈ p.edges

private theorem trace_eq_cycle {w : Fin n} (p : G.Walk w w) (t : Blank G Φ)
    {l : List (Fin n)} (hc : IsCanonCycle G t.val l)
    (he : ∀ e : G.edgeSet, e ∈ canonCycleEdgeFinset G hc ↔ e.val ∈ p.edges) :
    traceSupport G Φ (l ++ [(dirEdge G t.val).1]) = cycleSupport G Φ p := by
  ext b
  simp only [traceSupport, cycleSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ((mem_canonCycleEdgeFinset_iff G hc b.val).symm.trans (he b.val))

private theorem cycleSupport_card {w : Fin n} (p : G.Walk w w) (T : Finset G.edgeSet)
    (hT : ∀ e : G.edgeSet, e ∈ T ↔ e.val ∈ p.edges ∧ Φ e = none) :
    (cycleSupport G Φ p).card = T.card := by
  let S := cycleSupport G Φ p
  have heq : S.image Subtype.val = T := by
    ext e
    constructor
    · intro h
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
      exact (hT _).mpr ⟨(Finset.mem_filter.mp ht).2, t.property⟩
    · intro h
      obtain ⟨he, hb⟩ := (hT e).mp h
      exact Finset.mem_image.mpr ⟨⟨e,hb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  exact (Finset.card_image_of_injective S Subtype.val_injective).symm.trans (congrArg Finset.card heq)

private theorem fresh_tail_mem (u v : Fin n) (xs : List (Fin n))
    (hc : (v :: (xs ++ [u])).IsChain G.Adj)
    (hb : ∀ e ∈ chainEdges G (v :: (xs ++ [u])) hc, Φ e = none) :
    xs ∈ freshTails G Φ v xs.length := by
  induction xs generalizing v with
  | nil => simp [freshTails]
  | cons x t ih =>
    have hs := List.isChain_cons_cons.mp hc
    have hx : x ∈ nextVerts G Φ v none :=
      (mem_next G Φ).mpr ⟨hs.1, hb _ (by simp [chainEdges])⟩
    have ht := ih x hs.2 (fun e he => hb _ (by
      change e ∈ _ :: chainEdges G (x :: (t ++ [u])) hs.2
      exact List.mem_cons_of_mem _ he))
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_image.mpr ⟨t, ht, rfl⟩⟩

private lemma mem_canonCycleEdgeFinset_eq {e : G.edgeSet} {l : List (Fin n)}
    (hl : IsCanonCycle G e l) (t : G.edgeSet) :
    t ∈ canonCycleEdgeFinset G hl ↔ t ∈ canonCycleEdges G hl := by
  rw [mem_canonCycleEdgeFinset_iff, ← map_val_chainEdges G _ hl.closed_chain, List.mem_map]
  exact ⟨fun ⟨x, hx, hval⟩ => Subtype.ext hval ▸ hx, fun ht => ⟨t, ht, rfl⟩⟩

private theorem fresh_root {k : ℕ} {e : Blank G Φ} {l : List (Fin n)}
    (hc : IsCanonCycle G e.val l) (hlen : l.length = k+4)
    (hb : ∀ t ∈ canonCycleEdgeFinset G hc, Φ t = none) :
    traceSupport G Φ (l ++ [(dirEdge G e.val).1]) ∈ freshSupports G Φ e k := by
  rcases hc.2.2.2.1 with ⟨xs, rfl⟩
  let uv := dirEdge G e.val
  have hlen' : xs.length = k+2 := by simp only [List.length_cons] at hlen <;> omega
  have hch : (uv.2 :: (xs ++ [uv.1])).IsChain G.Adj := (List.isChain_cons_cons.mp hc.closed_chain).2
  have hx := fresh_tail_mem G Φ uv.1 uv.2 xs hch (by
    intro t ht
    apply hb
    rw [mem_canonCycleEdgeFinset_iff]
    change t.val ∈ chainSym2 (uv.1 :: uv.2 :: (xs ++ [uv.1]))
    rw [chainSym2, List.mem_cons]
    right
    rw [← map_val_chainEdges G (uv.2 :: (xs ++ [uv.1])) hch]
    exact List.mem_map_of_mem ht)
  exact Finset.mem_image.mpr ⟨xs, by simpa only [hlen'] using hx, rfl⟩

private def paired (a : Fin Q) (u : Fin n) : List (Fin n) → Prop
  | [] => True
  | [_] => False
  | v :: w :: t => v ∈ nextVerts G Φ u none ∧ w ∈ nextVerts G Φ v (some a) ∧ paired a w t

private theorem paired_of_parities (a : Fin Q) (u : Fin n) (xs : List (Fin n))
    (hc : (u :: xs).IsChain G.Adj) (hlen : xs.length % 2 = 0)
    (hb : ∀ e ∈ evenSublist (chainEdges G (u :: xs) hc), Φ e = none)
    (ha : ∀ e ∈ oddSublist (chainEdges G (u :: xs) hc), Φ e = some a) :
    paired G Φ a u xs := by
  induction xs using List.twoStepInduction generalizing u with
  | nil => trivial
  | singleton x => simp at hlen
  | cons_cons v w t ih _ =>
    have hs := List.isChain_cons_cons.mp hc
    have hs' := List.isChain_cons_cons.mp hs.2
    refine ⟨(mem_next G Φ).mpr ⟨hs.1, hb _ (by simp [chainEdges, evenSublist])⟩,
      (mem_next G Φ).mpr ⟨hs'.1, ha _ (by simp [chainEdges, oddSublist])⟩, ?_⟩
    apply ih w hs'.2
    · simp only [List.length_cons] at hlen; omega
    · intro e he
      apply hb
      change e ∈ _ :: evenSublist (chainEdges G (w :: t) hs'.2)
      exact List.mem_cons_of_mem _ he
    · intro e he
      apply ha
      change e ∈ _ :: oddSublist (chainEdges G (w :: t) hs'.2)
      exact List.mem_cons_of_mem _ he

private theorem mixed_tail_mem (a : Fin Q) (u : Fin n) (k : ℕ) (w : Fin n) (t : List (Fin n))
    (hlen : t.length = 2*k+1) (h : paired G Φ a w (t ++ [u])) :
    t ∈ mixedTails G Φ a u w k := by
  induction k generalizing w t with
  | zero =>
    cases t with
    | nil => simp at hlen
    | cons x t =>
      have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
      subst t
      exact Finset.mem_image.mpr ⟨x, next_symm G Φ h.2.1, rfl⟩
  | succ k ih =>
    cases t with
    | nil => simp at hlen
    | cons x t =>
      cases t with
      | nil => simp at hlen <;> omega
      | cons y t =>
        have ht : t.length = 2*k+1 := by simp only [List.length_cons] at hlen <;> omega
        exact Finset.mem_biUnion.mpr ⟨x, h.1,
          Finset.mem_biUnion.mpr ⟨y, h.2.1, Finset.mem_image.mpr ⟨t, ih y t ht h.2.2, rfl⟩⟩⟩

private theorem mixed_root {k : ℕ} {e : Blank G Φ} {l : List (Fin n)} (a : Fin Q)
    (hc : IsCanonCycle G e.val l) (hlen : l.length = 2*(k+2))
    (hb : ∀ t ∈ evenSublist (canonCycleEdges G hc), Φ t = none)
    (ha : ∀ t ∈ oddSublist (canonCycleEdges G hc), Φ t = some a) :
    traceSupport G Φ (l ++ [(dirEdge G e.val).1]) ∈ mixedSupports G Φ e k := by
  rcases hc.2.2.2.1 with ⟨rest, rfl⟩
  let uv := dirEdge G e.val
  cases rest with
  | nil => simp at hlen <;> omega
  | cons y t =>
    have ht : t.length = 2*k+1 := by simp only [List.length_cons] at hlen <;> omega
    have h := paired_of_parities G Φ a uv.1 (uv.2 :: y :: (t ++ [uv.1]))
      hc.closed_chain (by simp [ht] <;> omega) hb ha
    have hy := h.2.1
    have hm := mixed_tail_mem G Φ a uv.1 k y t ht h.2.2
    apply Finset.mem_biUnion.mpr
    refine ⟨a, ?_, Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_image.mpr ⟨t, hm, rfl⟩⟩⟩
    change a ∈ (if k = 0 then squareColors G Φ uv.1 uv.2 else oldColors G Φ uv.2)
    split_ifs with hk
    · subst k
      cases t with
      | nil => simp at ht
      | cons x t =>
        have ht' : t = [] := List.length_eq_zero_iff.mp (by simpa using ht)
        subst t
        have hblank := h.2.2.1
        have hlast := next_symm G Φ h.2.2.2.1
        obtain ⟨hux, huxc⟩ := (mem_next G Φ).mp hlast
        obtain ⟨hvy, hvyc⟩ := (mem_next G Φ).mp hy
        obtain ⟨hxy, hxyc⟩ := (mem_next G Φ).mp (next_symm G Φ hblank)
        have hnd : [uv.1,uv.2,y,x].Nodup := hc.1
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
          not_or, List.nodup_nil, and_true] at hnd
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, x, y, hxy, ?_, hxyc⟩
        exact ⟨by grind, by grind, by grind, by grind, hxy.ne, ⟨hux,huxc⟩, ⟨hvy,hvyc⟩, hxy⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hy⟩

private theorem adj_root {e t : Blank G Φ}
    (h : ∃ v : Fin n, v ∈ e.val.val ∧ v ∈ t.val.val) :
    ({e,t} : Finset (Blank G Φ)) ∈ adjSupports G Φ e := by
  obtain ⟨v, he, ht⟩ := h
  rw [dirEdge_eq G e.val, Sym2.mem_iff] at he
  refine Finset.mem_image.mpr ⟨t, Finset.mem_union.mpr ?_, rfl⟩
  rcases he with h | h
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ ht⟩)
  · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ ht⟩)

private def joined {q : ℕ} (f : Blank G Φ → Fin q) (e : G.edgeSet) : Fin Q ⊕ Fin q :=
  if h : Φ e = none then .inr (f ⟨e,h⟩)
  else .inl ((Φ e).get (by cases hc : Φ e <;> simp_all))

private theorem joined_blank {q : ℕ} (f : Blank G Φ → Fin q) (t : Blank G Φ) :
    joined G Φ f t.val = .inr (f t) := dif_pos t.property

private theorem joined_old {q : ℕ} (f : Blank G Φ → Fin q) {e : G.edgeSet} {a : Fin Q}
    (h : Φ e = some a) : joined G Φ f e = .inl a := by
  have hb : Φ e ≠ none := by simp [h]
  unfold joined
  rw [dif_neg hb]
  exact congrArg Sum.inl (Option.some.inj ((Option.some_get _).trans h))

private theorem old_iff {q : ℕ} (f : Blank G Φ → Fin q) (e : G.edgeSet) (a : Fin Q) :
    joined G Φ f e = .inl a ↔ Φ e = some a := by
  cases h : Φ e with
  | none => rw [joined_blank G Φ f ⟨e,h⟩] <;> simp [h]
  | some b => rw [joined_old G Φ f h] <;> simp [h]

private theorem blank_of_fresh {q : ℕ} (f : Blank G Φ → Fin q) {e : G.edgeSet} {b : Fin q}
    (h : joined G Φ f e = .inr b) : Φ e = none := by
  cases he : Φ e with
  | none => rfl
  | some a => rw [joined_old G Φ f he] at h; contradiction

private abbrev Avoids {q : ℕ} (L : ℕ) (f : Blank G Φ → Fin q) :=
  ∀ (j : Kind L) (S : Finset (Blank G Φ)), S ∈ pool G Φ j → f ∉ bad j S

private theorem joined_proper {L q : ℕ} (f : Blank G Φ → Fin q) (hf : Avoids G Φ L f)
    (hp : IsProperPartialColoring G Φ) (e t : G.edgeSet) (hne : e ≠ t)
    (hshare : ∃ v : Fin n, v ∈ e.val ∧ v ∈ t.val) : joined G Φ f e ≠ joined G Φ f t := by
  intro heq
  cases he : Φ e with
  | some a =>
    have ht := (old_iff G Φ f t a).mp (heq.symm.trans (joined_old G Φ f he))
    exact hp e t hne a a he ht hshare rfl
  | none =>
    let b : Blank G Φ := ⟨e,he⟩
    have hright := heq.symm.trans (joined_blank G Φ f b)
    let c : Blank G Φ := ⟨t,blank_of_fresh G Φ f hright⟩
    have hbc : b ≠ c := fun h => hne (congrArg Subtype.val h)
    have hcol : f c = f b := Sum.inr.inj ((joined_blank G Φ f c).symm.trans hright)
    let S : Finset (Blank G Φ) := {b,c}
    apply hf (.inl false) S
    · apply (mem_pool G Φ).mpr
      refine ⟨Finset.card_pair_eq_two_iff.mpr hbc, ?_⟩
      intro z hz
      have hz' : z = b ∨ z = c := by simpa [S] using hz
      rcases hz' with rfl | rfl
      · exact adj_root G Φ hshare
      · have hs' : ∃ v : Fin n, v ∈ c.val.val ∧ v ∈ b.val.val := by
          obtain ⟨v,h₁,h₂⟩ := hshare; exact ⟨v,h₂,h₁⟩
        have hS : S = {c, b} := Finset.pair_comm b c
        exact hS ▸ adj_root G Φ hs'
    · refine ⟨{f b}, Finset.mem_image.mpr ⟨f b, Finset.mem_univ _, rfl⟩, ?_⟩
      intro z hz
      have hz' : z = b ∨ z = c := by simpa [S] using hz
      rcases hz' with rfl | rfl <;> simp [hcol]

private theorem no_all_fresh {q L : ℕ} (f : Blank G Φ → Fin q) (hf : Avoids G Φ L f)
    (hp : IsProperPartialColoring G Φ) {w : Fin n} (p : G.Walk w w) (hc : p.IsCycle)
    (hlen : p.length ≤ L) (a b : Fin q)
    (cover : ∀ e : G.edgeSet, e.val ∈ p.edges →
      joined G Φ f e = .inr a ∨ joined G Φ f e = .inr b) : False := by
  have hb (e : G.edgeSet) (he : e.val ∈ p.edges) : Φ e = none := by
    rcases cover e he with h | h <;> exact blank_of_fresh G Φ f h
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil p.edges (fun hz => hc.not_nil (SimpleGraph.Walk.edges_eq_nil.mp hz))
  let e₀ : G.edgeSet := ⟨z,p.edges_subset_edgeSet hz⟩
  obtain ⟨l,hl,hll,he⟩ := exists_canonCycle_of_isCycle G p hc e₀ hz
  obtain ⟨h,hh,h2,_⟩ := canonCycle_bichromatic_even_alternating G hl (joined G Φ f)
    (fun e _ t _ => joined_proper G Φ f hf hp e t) (.inr a) (.inr b)
    (fun e h' => cover e ((he e).mp h'))
  let k : Fin (L+1) := ⟨p.length - 4, by omega⟩
  have hk : p.length = k.val+4 := by dsimp [k]; omega
  let S := cycleSupport G Φ p
  have hcard : S.card = p.length :=
    (cycleSupport_card G Φ p (canonCycleEdgeFinset G hl) (fun e => by
      rw [he]; exact ⟨fun h' => ⟨h', hb e h'⟩, And.left⟩)).trans
      ((card_canonCycleEdgeFinset G hl).trans hll)
  apply hf (.inr (.inl k)) S
  · apply (mem_pool G Φ).mpr
    refine ⟨hcard.trans hk, ?_⟩
    intro t ht
    obtain ⟨l',hl',hlen',he'⟩ := exists_canonCycle_of_isCycle G p hc t.val
      (Finset.mem_filter.mp ht).2
    change cycleSupport G Φ p ∈ freshSupports G Φ t k.val
    rw [← trace_eq_cycle G Φ p t hl' he']
    exact fresh_root G Φ hl' (hlen'.trans hk) (fun e hee => hb e ((he' e).mp hee))
  · refine ⟨{a,b}, Finset.mem_image.mpr ⟨(a,b), Finset.mem_univ _, rfl⟩, ?_⟩
    intro t ht
    have ht' := cover t.val (Finset.mem_filter.mp ht).2
    rw [joined_blank G Φ f t] at ht'
    simpa using ht'

/-- Orient the alternating classes by the distinguished blank edge. -/
private theorem mixed_description {q L : ℕ} (f : Blank G Φ → Fin q) (hf : Avoids G Φ L f)
    (hp : IsProperPartialColoring G Φ) {w : Fin n} (p : G.Walk w w) (hc : p.IsCycle)
    (a : Fin Q) (b : Fin q)
    (cover : ∀ e : G.edgeSet, e.val ∈ p.edges →
      joined G Φ f e = .inr b ∨ joined G Φ f e = .inl a)
    (t : Blank G Φ) (ht : t.val.val ∈ p.edges) :
    ∃ (l : List (Fin n)) (hl : IsCanonCycle G t.val l), l.length = p.length ∧
      (∀ e : G.edgeSet, e ∈ canonCycleEdgeFinset G hl ↔ e.val ∈ p.edges) ∧
      (∃ h : ℕ, 2 ≤ h ∧ l.length = 2*h) ∧
      (∀ e ∈ evenSublist (canonCycleEdges G hl), Φ e = none) ∧
      (∀ e ∈ oddSublist (canonCycleEdges G hl), Φ e = some a) := by
  obtain ⟨l,hl,hlen,he⟩ := exists_canonCycle_of_isCycle G p hc t.val ht
  obtain ⟨h,hh,h2,halt⟩ := canonCycle_bichromatic_even_alternating G hl (joined G Φ f)
    (fun e _ e' _ => joined_proper G Φ f hf hp e e') (.inr b) (.inl a)
    (fun e he' => cover e ((he e).mp he'))
  refine ⟨l,hl,hlen,he,⟨h,hh,h2⟩,?_⟩
  rcases halt with ⟨heven,hodd⟩ | ⟨heven,_⟩
  · exact ⟨fun e he' => blank_of_fresh G Φ f (heven e he'),
      fun e he' => (old_iff G Φ f e a).mp (hodd e he')⟩
  · have hpos : 0 < (canonCycleEdges G hl).length := by rw [length_canonCycleEdges]; omega
    have hm := (getElem_mem_even_or_odd (j := 0) hpos).1 rfl
    rw [getElem_zero_canonCycleEdges G hl hpos] at hm
    have heq := heven t.val hm
    rw [joined_blank G Φ f t] at heq
    contradiction

private theorem no_mixed {q L : ℕ} (f : Blank G Φ → Fin q) (hf : Avoids G Φ L f)
    (hp : IsProperPartialColoring G Φ) (hn : NoShortBichromaticCycle G (L+1) Φ)
    {w : Fin n} (p : G.Walk w w) (hc : p.IsCycle) (hlen : p.length ≤ L)
    (a : Fin Q) (b : Fin q)
    (cover : ∀ e : G.edgeSet, e.val ∈ p.edges →
      joined G Φ f e = .inr b ∨ joined G Φ f e = .inl a) : False := by
  obtain ⟨e,he,hne,_⟩ := hn p hc (by omega) a a
  have heb : Φ e = none := by
    rcases cover e he with h | h
    · exact blank_of_fresh G Φ f h
    · exact (hne ((old_iff G Φ f e a).mp h)).elim
  obtain ⟨l,hl,hll,heq,⟨h,hh,hhlen⟩,hblank,hold⟩ :=
    mixed_description G Φ f hf hp p hc a b cover ⟨e,heb⟩ he
  let S := cycleSupport G Φ p
  let E := canonCycleEdges G hl
  let T := (evenSublist E).toFinset
  have hT (t : G.edgeSet) : t ∈ T ↔ t.val ∈ p.edges ∧ Φ t = none := by
    change t ∈ (evenSublist E).toFinset ↔ _
    rw [List.mem_toFinset]
    constructor
    · intro ht
      have ht' : t ∈ canonCycleEdgeFinset G hl :=
        (mem_canonCycleEdgeFinset_eq G hl t).mpr ((evenSublist_sublist E).subset ht)
      exact ⟨(heq t).mp ht', hblank t ht⟩
    · rintro ⟨ht,hcol⟩
      have hm : t ∈ E := (mem_canonCycleEdgeFinset_eq G hl t).mp ((heq t).mpr ht)
      rcases mem_evenSublist_or_oddSublist hm with hm | hm
      · exact hm
      · have hno := hold t hm; rw [hcol] at hno; contradiction
  have hcard : S.card = h := by
    calc
      S.card = T.card := cycleSupport_card G Φ p T hT
      _ = (evenSublist E).length := List.toFinset_card_of_nodup
        (List.Nodup.sublist (evenSublist_sublist E) (nodup_canonCycleEdges G hl))
      _ = h := length_evenSublist_of_even ((length_canonCycleEdges G hl).trans hhlen)
  let k := h - 2
  have hk : h = k+2 := by dsimp [k]; omega
  have hkind : ∃ j : Kind L, arity j = h ∧ twoFresh j = false ∧
      ∀ t, rooted G Φ j t = mixedSupports G Φ t k := by
    by_cases hz : k = 0
    · refine ⟨.inl true, by change 2 = h; omega, rfl, fun t => ?_⟩
      simp only [rooted, hz]
    · let i : Fin (L+1) := ⟨k-1, by omega⟩
      have hi : i.val + 1 = k := by dsimp [i]; omega
      refine ⟨.inr (.inr i), by change i.val+3 = h; omega, rfl, fun t => ?_⟩
      change mixedSupports G Φ t (i.val+1) = _
      rw [hi]
  obtain ⟨j,harity,hmono,hroot⟩ := hkind
  apply hf j S
  · apply (mem_pool G Φ).mpr
    refine ⟨hcard.trans harity.symm, ?_⟩
    intro t ht
    obtain ⟨l',hl',hll',heq',_,hb',ho'⟩ :=
      mixed_description G Φ f hf hp p hc a b cover t (Finset.mem_filter.mp ht).2
    rw [hroot]
    change cycleSupport G Φ p ∈ _
    rw [← trace_eq_cycle G Φ p t hl' heq']
    exact mixed_root G Φ a hl' (by omega) hb' ho'
  · refine ⟨{b}, ?_, ?_⟩
    · rw [hmono]
      exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩
    · intro t ht
      have hc' := cover t.val (Finset.mem_filter.mp ht).2
      rw [joined_blank G Φ f t] at hc'
      simpa using hc'

private theorem joined_no_short {q L : ℕ} (f : Blank G Φ → Fin q) (hf : Avoids G Φ L f)
    (hp : IsProperPartialColoring G Φ) (hn : NoShortBichromaticCycle G (L+1) Φ)
    {w : Fin n} (p : G.Walk w w) (hc : p.IsCycle) (hlen : p.length < L+1)
    (c d : Fin Q ⊕ Fin q) :
    ∃ e : G.edgeSet, e.val ∈ p.edges ∧ joined G Φ f e ≠ c ∧ joined G Φ f e ≠ d := by
  by_contra h
  have cover (e : G.edgeSet) (he : e.val ∈ p.edges) :
      joined G Φ f e = c ∨ joined G Φ f e = d := by
    by_cases h₁ : joined G Φ f e = c
    · exact Or.inl h₁
    · exact Or.inr (by by_contra h₂; exact h ⟨e,he,h₁,h₂⟩)
  rcases c with a | b <;> rcases d with a' | b'
  · obtain ⟨e,he,ha,ha'⟩ := hn p hc hlen a a'
    rcases cover e he with h₁ | h₂
    · exact ha ((old_iff G Φ f e a).mp h₁)
    · exact ha' ((old_iff G Φ f e a').mp h₂)
  · exact no_mixed G Φ f hf hp hn p hc (by omega) a b' (fun e he => (cover e he).symm)
  · exact no_mixed G Φ f hf hp hn p hc (by omega) a' b cover
  · exact no_all_fresh G Φ f hf hp p hc (by omega) b b' cover

/-- A disjoint palette of fresh colors completes the partial coloring while
preserving properness and excluding bichromatic cycles of length at most
`L`. When all edges already carry colors, the fresh palette is empty. -/
theorem color_blanks_via_variable_lll {D L r s : ℕ} (_hD : 1 ≤ D)
    (hdeg : G.maxDegree ≤ D) (hprop : IsProperPartialColoring G Φ)
    (hnoshort : NoShortBichromaticCycle G (L+1) Φ)
    (hblank_deg : ∀ v : Fin n, blankDegreeOf G Φ v ≤ r)
    (hsq : ∀ e : G.edgeSet, Φ e = none → ∀ u v : Fin n,
      e.val = s(u,v) → W0Count G Φ u v ≤ s) :
    let M := max (max (r : ℝ) (s : ℝ)) (Real.sqrt ((D : ℝ) * r))
    let q := if (Finset.univ.filter fun e : G.edgeSet => Φ e = none).Nonempty
             then Nat.ceil (32*M) else 0
    ∃ ψ : G.edgeSet → Fin (Q+q), IsProperEdgeColoring G (Q+q) ψ ∧
      NoShortBichromaticCycle G (L+1) (fun e => some (ψ e)) ∧ (q : ℝ) ≤ 32*M+1 := by
  intro M q
  let blanks := Finset.univ.filter fun e : G.edgeSet => Φ e = none
  have hrM : (r : ℝ) ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have hsM : (s : ℝ) ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have hdM : Real.sqrt ((D : ℝ)*r) ≤ M := le_max_right _ _
  have hM : 0 ≤ M := (Nat.cast_nonneg r).trans hrM
  have hex : ∃ f : Blank G Φ → Fin q, Avoids G Φ L f := by
    by_cases hB : blanks.Nonempty
    · have hqdef : q = Nat.ceil (32*M) := if_pos hB
      obtain ⟨e,he⟩ := hB
      let t : Blank G Φ := ⟨e,(Finset.mem_filter.mp he).2⟩
      let v := (dirEdge G e).1
      have hvt : t ∈ atVertex G Φ v := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        change (dirEdge G e).1 ∈ e.val
        rw [dirEdge_eq G e]; simp
      have hrpos : 0 < r := (Finset.card_pos.mpr ⟨t,hvt⟩).trans_le
        ((card_atVertex G Φ v).trans (hblank_deg v))
      have hlow : 32*M ≤ (q : ℝ) := by rw [hqdef]; exact Nat.le_ceil _
      have hrpos' : 0 < (r : ℝ) := Nat.cast_pos.mpr hrpos
      have hq : 0 < (q : ℝ) := by linarith
      letI : Nonempty (Fin q) := ⟨⟨0, Nat.cast_pos.mp hq⟩⟩
      apply avoid_pool G Φ hdeg hprop hblank_deg hsq hq
      · rw [div_le_iff₀ hq]; linarith
      · rw [div_le_iff₀ hq]; linarith
      · have hsqrt : 32 * Real.sqrt ((D : ℝ)*r) ≤ (q : ℝ) := by linarith
        have hpow := pow_le_pow_left₀ (by positivity) hsqrt 2
        rw [mul_pow, Real.sq_sqrt (by positivity)] at hpow
        rw [div_le_iff₀ (pow_pos hq 2)]
        linarith
    · have hempty (t : Blank G Φ) : False :=
        hB ⟨t.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _, t.property⟩⟩
      refine ⟨fun t => (hempty t).elim, ?_⟩
      intro j S hS _
      have hcard := ((mem_pool G Φ).mp hS).1
      have hpos : 0 < arity j := by rcases j with _ | (k | k) <;> simp [arity]
      have hScard : 0 < S.card := hcard.symm ▸ hpos
      obtain ⟨t,_⟩ := Finset.card_pos.mp hScard
      exact hempty t
  obtain ⟨f,hf⟩ := hex
  let enc : (Fin Q ⊕ Fin q) ≃ Fin (Q+q) := finSumFinEquiv
  refine ⟨fun e => enc (joined G Φ f e), ?_, ?_, ?_⟩
  · intro e t hne hshare heq
    exact joined_proper G Φ f hf hprop e t hne hshare (enc.injective heq)
  · intro w p hc hlen c d
    obtain ⟨e,he,hc',hd'⟩ := joined_no_short G Φ f hf hprop hnoshort p hc hlen
      (enc.symm c) (enc.symm d)
    refine ⟨e,he,?_,?_⟩
    · intro heq; exact hc' (enc.eq_symm_apply.mpr (Option.some.inj heq))
    · intro heq; exact hd' (enc.eq_symm_apply.mpr (Option.some.inj heq))
  · by_cases hB : blanks.Nonempty
    · have hqdef : q = Nat.ceil (32*M) := if_pos hB
      rw [hqdef]; exact (Nat.ceil_lt_add_one (by linarith : 0 ≤ 32*M)).le
    · have hqdef : q = 0 := if_neg hB
      rw [hqdef, Nat.cast_zero]
      linarith

end

end AECC.TrajMoments
