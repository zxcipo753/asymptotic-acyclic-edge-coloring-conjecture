import AECC.TreeNibble.Marginal

/-! # Splitting the joint selection and blank-edge event -/

namespace AECC.TreeNibble

open scoped BigOperators
open AECC AECC.ProbTools AECC.SpecGate

namespace SplitProof

open SimpleGraph.Walk

private theorem liftBranch {W : Type*} {I : SimpleGraph W} {L n : ℕ}
    (girth : ∀ {v} (q : I.Walk v v), q.IsCycle → L < q.length)
    {a b c z : W} (hab : I.Adj a b) (hac : I.Adj a c) (hbc : b ≠ c)
    (hn : 2 * n + 2 ≤ L) (hz : ReachAvoid I b a n z) : ReachAvoid I a c (n + 1) z := by
  classical
  obtain ⟨q, hl, ha⟩ := hz
  apply reachAvoid_step hab hac.ne
  refine ⟨q, hl, fun hc => ?_⟩
  exact reachAvoid_disjoint_of_girth girth hab hac hbc hn c
    ⟨⟨q.takeUntil c hc, (q.length_takeUntil_le_length hc).trans hl,
       fun h => ha (q.support_takeUntil_subset_support hc h)⟩, reachAvoid_self hac.ne.symm⟩

private theorem countWitnesses {A B : Type*} (s : Finset A) (t : Finset B) (rel : A → B → Prop)
    (ex : ∀ a ∈ s, ∃ b ∈ t, rel a b)
    (uniq : ∀ a ∈ s, ∀ a' ∈ s, ∀ b, rel a b → rel a' b → a = a') : s.card ≤ t.card := by
  classical
  let f (a : s) : t := ⟨(ex a a.property).choose, (ex a a.property).choose_spec.1⟩
  apply Finset.card_le_card_of_injective (f := f)
  intro a a' eq
  apply Subtype.ext
  apply uniq a a.property a' a'.property (f a)
  · exact (ex a a.property).choose_spec.2
  · rw [eq]
    exact (ex a' a'.property).choose_spec.2

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {p : Params} {D : ℕ} {S : Finset (Assign G (p.Q D))}

local notation "X" => Assign G (p.Q D)
local notation "Rsrc" => Res G (p.Q D)
local notation "Cyc" => AltCycleFactor G (p.Q D) p.J
local notation "Fac" => Factor G (p.Q D) p.J
local notation "Node" => X ⊕ Fac
local notation "Center" => X ⊕ G.edgeSet
local notation "Key" => Cyc ⊕ (Rsrc × X)
local notation "I" => incGraph G (p.Q D) p.J S
local notation "Ω" => X → Option (Fin p.R) × (Fin p.R → Bool)
set_option quotPrecheck false
local notation "job" => fun (e : G.edgeSet) => (Sum.inl (Sum.inl e) : Fac)
local notation "W" => fun (rk : Ω) => willing G (J := p.J) S (fun z => (rk z).1) (fun z => (rk z).2)
local notation "Sig" => fun (rk : Ω) => signalsOf G S (fun z => (rk z).1) (W rk)
local notation "Pass" => fun (rk : Ω) => factorPassesOf G S (fun z => (rk z).1) (W rk)
local notation "Sel" => fun (rk : Ω) => selectedBy G p.J S (fun z => (rk z).1) (fun z => (rk z).2)
local notation "Blank" => fun (rk : Ω) i e => partialColoringAt G p.J S (fun z => (rk z).1)
  (fun z => (rk z).2) i e = none

private def toNode : Center → Node := Sum.elim Sum.inl (fun e => .inr (job e))

/-- A colored center has one branch per cycle, and one per other assignment at
each incident resource. The sum indexes the two kinds without multiplicities. -/
private def eligible (S : Finset X) (x : X) : Key → Prop
  | .inl c => factorActive G S (.inr c) ∧ meets G x (.inr c)
  | .inr (r, y) => meets G (J := p.J) x (.inl r) ∧ y ∈ S ∧ y ≠ x ∧ meets G (J := p.J) y (.inl r)

private def toward (S : Finset X) (x : X) : Key → Center → Prop
  | .inl c, b => ReachAvoid (incGraph G (p.Q D) p.J S) (.inr (.inr c)) (.inl x) (2 * p.t - 1) (toNode b)
  | .inr (r, y), b => ReachAvoid (incGraph G (p.Q D) p.J S) (.inl y) (.inr (.inl r)) (2 * p.t - 2) (toNode b)

private def cutWitness (C : Finset Center) (a : Center) (rel : Center → Prop) : Prop :=
  ∃ b ∈ C, b ≠ a ∧ rel b

open Classical in
private noncomputable def omittedCycles (S : Finset X) (C : Finset Center) (x : X) : Finset Cyc :=
  Finset.univ.filter fun c =>
    eligible S x (.inl c) ∧ cutWitness C (.inl x) (toward S x (.inl c))

open Classical in
private noncomputable def cutChildren (S : Finset X) (C : Finset Center) (x : X) (r : Rsrc) :
    Finset X :=
  S.filter fun y => y ≠ x ∧ meets G (J := p.J) y (.inl r) ∧
    cutWitness C (.inl x) (toward S x (.inr (r, y)))

open Classical in
private noncomputable def resourcesAt (x : X) : Finset Rsrc :=
  Finset.univ.filter fun r => meets G (J := p.J) x (.inl r)

open Classical in
private noncomputable def colorCuts (S : Finset X) (C : Finset Center) (x : X) : Finset Key :=
  (omittedCycles S C x).disjSum ((resourcesAt x).biUnion fun r => {r} ×ˢ cutChildren S C x r)

private theorem mem_colorCuts {C : Finset Center} {x : X} {k : Key} :
    k ∈ colorCuts S C x ↔ eligible S x k ∧ cutWitness C (.inl x) (toward S x k) := by
  classical
  cases k with
  | inl c => simp [colorCuts, omittedCycles]
  | inr a =>
    rcases a with ⟨r, y⟩
    rw [colorCuts, Finset.inr_mem_disjSum, Finset.mem_biUnion]
    constructor
    · rintro ⟨r', hr', h⟩
      obtain ⟨hr, hy⟩ := Finset.mem_product.mp h
      obtain rfl : r = r' := Finset.mem_singleton.mp hr
      obtain ⟨hs, hn, hm, hc⟩ := Finset.mem_filter.mp hy
      exact ⟨⟨(Finset.mem_filter.mp hr').2, hs, hn, hm⟩, hc⟩
    · rintro ⟨⟨hr, hs, hn, hm⟩, hc⟩
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨hs, hn, hm, hc⟩⟩⟩

private theorem colorCuts_card_eq (C : Finset Center) (x : X) :
    (colorCuts S C x).card = (omittedCycles S C x).card +
      ∑ r ∈ resourcesAt x, (cutChildren S C x r).card := by
  classical
  unfold colorCuts
  rw [Finset.card_disjSum, Finset.card_biUnion]
  · simp
  · intro r _ r' _ hn
    apply Finset.disjoint_left.mpr
    rintro ⟨a, y⟩ ha hb
    exact hn ((Finset.mem_singleton.mp (Finset.mem_product.mp ha).1).symm.trans
      (Finset.mem_singleton.mp (Finset.mem_product.mp hb).1))

private def blankToward (S : Finset X) (e : G.edgeSet) (y : X) (b : Center) : Prop :=
  ReachAvoid (incGraph G (p.Q D) p.J S) (.inl y) (.inr (job e)) (2 * p.t - 1) (toNode b)

open Classical in
private noncomputable def cutChildrenBlank (S : Finset X) (C : Finset Center) (e : G.edgeSet) : Finset X :=
  (listsAtJob G S e).filter fun y => cutWitness C (.inr e) (blankToward S e y)

private theorem radius (p : Params) : 4 * p.t ≤ p.T ∧ 2 ≤ p.t := by
  unfold Params.T Params.t
  omega

private theorem colorCuts_card (hS : IsPrunedGraph G p D S) (C : Finset Center) {x : X}
    (hx : x ∈ S) : (colorCuts S C x).card ≤ C.card := by
  classical
  have girth := @incGraph_no_short_cycle _ _ _ G _ p D S hS
  obtain ⟨hT, ht⟩ := radius p
  let first : Key → Fac := Sum.elim Sum.inr (fun a => .inl a.1)
  have adj (k : Key) (he : eligible S x k) : (I).Adj (.inl x) (.inr (first k)) := by
    cases k with
    | inl c => exact ⟨hx, he.1, he.2⟩
    | inr a => exact ⟨hx, trivial, he.1⟩
  have reach (k : Key) (he : eligible S x k) (b : Center) (h : toward S x k b) :
      ReachAvoid I (.inr (first k)) (.inl x) (2 * p.t - 1) (toNode b) := by
    cases k with
    | inl c => exact h
    | inr a =>
      have hy : (I).Adj (.inr (.inl a.1)) (.inl a.2) := ⟨he.2.1, trivial, he.2.2.2⟩
      have ha : (I).Adj (.inr (.inl a.1)) (.inl x) := ⟨hx, trivial, he.1⟩
      exact reachAvoid_mono (by omega : 2 * p.t - 2 + 1 ≤ 2 * p.t - 1)
        (liftBranch girth hy ha (by simpa using he.2.2.1) (by omega) h)
  apply le_trans _ (Finset.card_le_card (Finset.erase_subset (.inl x) C))
  apply countWitnesses _ _ (toward S x)
  · intro k hk
    obtain ⟨b, hb, hn, h⟩ := (mem_colorCuts.mp hk).2
    exact ⟨b, Finset.mem_erase.mpr ⟨hn, hb⟩, h⟩
  intro k hk l hl b h₁ h₂
  have ek : eligible S x k := (mem_colorCuts.mp hk).1
  have el : eligible S x l := (mem_colorCuts.mp hl).1
  have eq : first k = first l := by
    by_contra hn
    exact reachAvoid_disjoint_of_girth girth (adj k ek) (adj l el) (by simpa using hn)
      (by omega) _ ⟨reach k ek b h₁, reach l el b h₂⟩
  cases k with
  | inl c =>
    cases l with
    | inl d => simpa [first] using eq
    | inr a => simp [first] at eq
  | inr a =>
    rcases a with ⟨r, y⟩
    cases l with
    | inl c => simp [first] at eq
    | inr a =>
      rcases a with ⟨r', y'⟩
      obtain rfl : r = r' := by simpa [first] using eq
      suffices y = y' by simp [this]
      by_contra hn
      have hy : (I).Adj (.inr (.inl r)) (.inl y) := ⟨ek.2.1, trivial, ek.2.2.2⟩
      have hy' : (I).Adj (.inr (.inl r)) (.inl y') := ⟨el.2.1, trivial, el.2.2.2⟩
      exact reachAvoid_disjoint_of_girth girth hy hy' (by simpa using hn)
        (by omega : 2 * (2 * p.t - 2) + 2 ≤ p.T) _ ⟨h₁, h₂⟩

private theorem omittedCycles_add_cutChildren_le (hS : IsPrunedGraph G p D S) (C : Finset Center)
    {x : X} (hx : x ∈ S) : (omittedCycles S C x).card +
      ∑ r ∈ resourcesAt x, (cutChildren S C x r).card ≤ C.card :=
  (colorCuts_card_eq C x).symm.trans_le (colorCuts_card hS C hx)

private theorem cutChildrenBlank_card (hS : IsPrunedGraph G p D S) (C : Finset Center) (e : G.edgeSet) :
    (cutChildrenBlank S C e).card ≤ C.card := by
  classical
  have adj (y : X) (hy : y ∈ cutChildrenBlank S C e) : (I).Adj (.inr (job e)) (.inl y) := by
    obtain ⟨hs, hm⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hy).1
    exact ⟨hs, trivial, hm⟩
  apply le_trans _ (Finset.card_le_card (Finset.erase_subset (.inr e) C))
  apply countWitnesses _ _ (blankToward S e)
  · intro y hy
    obtain ⟨b, hb, hn, h⟩ := (Finset.mem_filter.mp hy).2
    exact ⟨b, Finset.mem_erase.mpr ⟨hn, hb⟩, h⟩
  intro y hy y' hy' b h h'
  by_contra hn
  have := radius p
  exact reachAvoid_disjoint_of_girth (incGraph_no_short_cycle G hS) (adj y hy) (adj y' hy')
    (by simpa using hn) (by omega : 2 * (2 * p.t - 1) + 2 ≤ p.T) _ ⟨h, h'⟩

variable (S) in
private def test (rk : Ω) (x : X) (s : Fin p.R) : Key → Prop
  | .inl c => Pass rk (.inr c) x s
  | .inr (r, y) => ¬ Sig rk y (.inl r) s

variable (S) in
private def colorEvent (C : Finset Center) (i : ℕ) (x : X) : Set Ω :=
  {rk | ∃ s : Fin p.R, s.val < i ∧ x ∈ S ∧ (rk x).1 = some s ∧ (rk x).2 s = true ∧
    ∀ k, eligible S x k → k ∉ colorCuts S C x → test S rk x s k}

omit [Fintype V] [DecidableRel G.Adj] in
private theorem passes_iff_tests (rk : Ω) (x : X) (s : Fin p.R) :
    (∀ h : Fac, factorActive G S h → meets G x h → Pass rk h x s) ↔
      ∀ k, eligible S x k → test S rk x s k := by
  constructor
  · intro hp k he
    cases k with
    | inl c => exact hp _ he.1 he.2
    | inr a => exact hp (.inl a.1) trivial he.1 a.2 he.2.1 he.2.2.1 he.2.2.2
  · intro hp h ha hm
    cases h with
    | inr c => exact hp (.inl c) ⟨ha, hm⟩
    | inl r => exact fun y hy hn hmy => hp (.inr (r, y)) ⟨hm, hy, hn, hmy⟩

private theorem selected_subset (C : Finset Center) (i : ℕ) (x : X) :
    {rk : Ω | Sel rk i x} ⊆ colorEvent S C i x := by
  rintro rk ⟨s, hs, hx, hr, hk, hp⟩
  exact ⟨s, hs, hx, hr, hk, fun k he _ => (passes_iff_tests rk x s).mp hp k he⟩

private noncomputable def keySupport (S : Finset X) (x : X) : Key → Finset X
  | .inl c => branchSupp G S (.inr (.inr c)) (.inl x) (2 * p.R + 1)
  | .inr (r, y) => branchSupp (J := p.J) G S (.inl y) (.inr (.inl r)) (2 * p.R)

open Classical in
private noncomputable def suppColor (S : Finset X) (C : Finset Center) (x : X) : Finset X :=
  insert x ((Finset.univ.filter fun k => eligible S x k ∧ k ∉ colorCuts S C x).biUnion
    (keySupport S x))

private theorem color_dep (hS : IsPrunedGraph G p D S) (C : Finset Center) (i : ℕ)
    {x : X} (hx : x ∈ S) : EventDependsOn (colorEvent S C i x) (suppColor S C x) := by
  classical
  intro a b agree
  have hx' := agree x (Finset.mem_insert_self ..)
  apply exists_congr
  intro s
  simp only [hx', hx, true_and]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun k => forall_congr' fun he => forall_congr' fun hn => ?_
  have eq (z : X) (hz : z ∈ keySupport S x k) : a z = b z :=
    agree z (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he, hn⟩, hz⟩))
  have hs := s.isLt
  cases k with
  | inl c =>
    exact factorPassesOf_dependsOn_branchSupp G hS hx
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩) s a b
      (fun z hz => eq z (branchSupp_mono G (by omega : 2 * s.val + 1 ≤ 2 * p.R + 1) hz))
  | inr a' =>
    exact not_congr (signalsOf_dependsOn_branchSupp G hS he.2.1 he.2.2.2 s a b
      (fun z hz => eq z (branchSupp_mono G (by omega : 2 * s.val ≤ 2 * p.R) hz)))

omit [Fintype V] [DecidableRel G.Adj] in
private theorem signaled_marked {rk : Ω} {y : X} {h : Fac} {s : Fin p.R}
    (hs : Sig rk y h s) : (rk y).1.isSome := by
  rcases hs.2.2 with ⟨j, _, hw⟩ | hr
  · obtain ⟨_, _, _, hr, _⟩ := willing_implies_raw G hw
    simp [hr]
  · simp [hr]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem exists_other (c : Cyc) (x : X) : ∃ y ∈ c.val, y ≠ x :=
  Finset.exists_mem_ne (by have := (altCycleFactor_card_bounds G p c).1; omega) x

private noncomputable def representative (x : X) : Key → X
  | .inl c => (exists_other c x).choose
  | .inr a => a.2

omit [Fintype V] [DecidableRel G.Adj] in
private theorem rep_ne {x : X} {k : Key} (he : eligible S x k) : representative x k ≠ x := by
  cases k with
  | inl c => exact (exists_other c x).choose_spec.2
  | inr a => exact he.2.2.1

omit [Fintype V] [DecidableRel G.Adj] in
private theorem failed_marked (rk : Ω) (x : X) (s : Fin p.R) (k : Key)
    (hf : ¬ test S rk x s k) : (rk (representative x k)).1.isSome := by
  classical
  cases k with
  | inl c =>
    apply signaled_marked (S := S) (h := .inr c) (s := s)
    exact Classical.byContradiction fun hn => hf
      ⟨_, (exists_other c x).choose_spec.1, (exists_other c x).choose_spec.2, hn⟩
  | inr a => exact signaled_marked (not_not.mp hf)

private theorem raw_pair (hKd : p.K ≤ p.d D) (x y : X) (hne : y ≠ x) :
    (nibbleCondDist G p hKd S).probOf {rk | (rk x).1.isSome ∧ (rk y).1.isSome} =
      ((p.K : ℝ) / p.d D) ^ 2 := by
  classical
  let A (z : X) : Set Ω := {rk | (rk z).1.isSome}
  have dep (z : X) : EventDependsOn (A z) {z} := by
    intro a b eq
    change (a z).1.isSome = true ↔ (b z).1.isSome = true
    rw [eq z (Finset.mem_singleton_self z)]
  change (nibbleCondDist G p hKd S).probOf (A x ∩ A y) = _
  rw [show (nibbleCondDist G p hKd S).probOf (A x ∩ A y) = _ from
    prodDist_probOf_inter_eq_mul_of_disjoint _ (dep x) (dep y) (by simpa using hne.symm)]
  change (nibbleCondDist G p hKd S).probOf (A x) * (nibbleCondDist G p hKd S).probOf (A y) = _
  simp only [A, nibbleCondDist_probOf_raw_isSome, sq]

private theorem enlarged_prob {α β : Type*} [Fintype α] (μ : FinDist α) (U E : Set α)
    (s : Finset β) (B : β → Set α) (b : ℝ) (cover : ∀ a ∈ U, a ∈ E ∨ ∃ j ∈ s, a ∈ B j)
    (hb : ∀ j ∈ s, μ.probOf (B j) ≤ b) :
    μ.probOf U ≤ μ.probOf E + (s.card : ℝ) * b := by
  classical
  apply (μ.probOf_mono (B := E ∪ ⋃ j ∈ s, B j) ?_).trans
  · exact (μ.probOf_union_le _ _).trans
      (add_le_add_right ((μ.probOf_biUnion_le s B).trans ((Finset.sum_le_sum hb).trans_eq
        (by simp))) _)
  · intro a ha
    simpa only [Set.mem_union, Set.mem_iUnion, exists_prop] using cover a ha

private theorem color_prob (hS : IsPrunedGraph G p D S) (hKd : p.K ≤ p.d D)
    (C : Finset Center) (i : ℕ) {x : X} (hx : x ∈ S) :
    (nibbleCondDist G p hKd S).probOf (colorEvent S C i x) ≤
      (nibbleCondDist G p hKd S).probOf {rk | Sel rk i x} +
      (C.card : ℝ) * (p.K : ℝ) ^ 2 / (p.d D : ℝ) ^ 2 := by
  classical
  let B (k : Key) : Set Ω := {rk | (rk x).1.isSome ∧ (rk (representative x k)).1.isSome}
  apply (enlarged_prob (nibbleCondDist G p hKd S) (colorEvent S C i x) {rk | Sel rk i x}
    (colorCuts S C x) B (((p.K : ℝ) / p.d D) ^ 2) ?_ ?_).trans
  · rw [div_pow, mul_div_assoc (C.card : ℝ)]
    exact add_le_add_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (colorCuts_card hS C hx)) (by positivity)) _
  · rintro rk ⟨s, hs, hx, hr, hk, hp⟩
    by_cases hf : ∀ k, eligible S x k → test S rk x s k
    · exact Or.inl ⟨s, hs, hx, hr, hk, (passes_iff_tests rk x s).mpr hf⟩
    · simp only [not_forall] at hf
      obtain ⟨k, he, hn⟩ := hf
      exact Or.inr ⟨k, Classical.byContradiction (fun h => hn (hp k he h)),
        by simp [hr], failed_marked rk x s k hn⟩
  · intro k hk
    exact (raw_pair hKd x _ (rep_ne (mem_colorCuts.mp hk).1)).le

omit [Fintype V] [DecidableRel G.Adj] in
/-- Only the keep coin at the actual raw time can be observed. -/
private theorem willing_congr_none_raw {raw : X → Option (Fin p.R)} {k l : X → Fin p.R → Bool}
    (coins : ∀ x s, raw x = some s → k x s = l x s) (n : ℕ) :
    ∀ x (f : Fac), willing G S raw k x f n = willing G S raw l x f n := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro x f
    rw [willing.eq_1, willing.eq_1 (keep := l)]
    have prev : (fun (y : X) (g : Fac) j => if j < n then willing G S raw k y g j else false) =
        (fun y g j => if j < n then willing G S raw l y g j else false) := by
      funext y g j
      by_cases hj : j < n <;> simp [hj, ih]
    simp only [prev]
    split <;> rename_i hn
    · by_cases h : raw x = some ⟨n, hn⟩
      · rw [coins x _ h]
      · simp [h]
    · rfl

omit [Fintype V] [DecidableRel G.Adj] in
private theorem selectedAt_congr_raw {a b : Ω} (raw : ∀ x, (a x).1 = (b x).1)
    (coins : ∀ x s, (a x).1 = some s → (a x).2 s = (b x).2 s)
    (x : X) (s : Fin p.R) :
    selectedAt G p.J S (fun y => (a y).1) (fun y => (a y).2) x s ↔
      selectedAt G p.J S (fun y => (b y).1) (fun y => (b y).2) x s := by
  have eq := funext raw
  have hw : W a = W b := by
    change willing G S _ _ = willing G S _ _
    rw [← eq]
    funext y f n
    exact willing_congr_none_raw coins n y f
  unfold selectedAt
  dsimp only at hw
  rw [hw, ← eq]
  by_cases hr : (a x).1 = some s
  · simp only [coins x s hr]
  · simp [hr]

omit [Fintype V] [DecidableRel G.Adj] in
private theorem selected_congr_raw {a b : Ω} (raw : ∀ x, (a x).1 = (b x).1)
    (coins : ∀ x s, (a x).1 = some s → (a x).2 s = (b x).2 s)
    (i : ℕ) (x : X) : Sel a i x ↔ Sel b i x :=
  exists_congr fun s => and_congr_right fun _ => selectedAt_congr_raw raw coins x s

omit [Fintype V] [DecidableRel G.Adj] in
private theorem partialColoringAt_congr_raw {a b : Ω} (raw : ∀ x, (a x).1 = (b x).1)
    (coins : ∀ x s, (a x).1 = some s → (a x).2 s = (b x).2 s) (i : ℕ) (e : G.edgeSet) :
    partialColoringAt G p.J S (fun y => (a y).1) (fun y => (a y).2) i e =
      partialColoringAt G p.J S (fun y => (b y).1) (fun y => (b y).2) i e := by
  apply Option.ext
  intro c
  rw [partialColoringAt_eq_some_iff, partialColoringAt_eq_some_iff]
  exact selected_congr_raw raw coins i (e, c)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem blank_iff (rk : Ω) (i : ℕ) (e : G.edgeSet) :
    Blank rk i e ↔ ∀ y ∈ listsAtJob G S e, ¬ Sel rk i y := by
  constructor
  · rintro hn ⟨a, c⟩ hy hs
    have he : a = e := (Finset.mem_filter.mp hy).2
    subst a
    have h := (partialColoringAt_eq_some_iff G p.J S _ _ i e c).2 hs
    exact Option.some_ne_none c (h.symm.trans hn)
  · intro h
    cases he : partialColoringAt G p.J S (fun z => (rk z).1) (fun z => (rk z).2) i e with
    | none => exact he
    | some c =>
      have hs := (partialColoringAt_eq_some_iff G p.J S _ _ i e c).1 he
      obtain ⟨s, _, hsel⟩ := hs
      exact False.elim (h (e, c) (Finset.mem_filter.mpr ⟨hsel.1, rfl⟩)
        ((partialColoringAt_eq_some_iff G p.J S _ _ i e c).1 he))

open Classical in
private noncomputable def rkCut (t : Finset X) (rk : Ω) : Ω :=
  fun z => if z ∈ t then (none, fun _ => false) else rk z

private def marked (t : Finset X) : Set Ω := {rk | ∃ z ∈ t, (rk z).1.isSome}

variable (S) in
private def blankEvent (C : Finset Center) (i : ℕ) (e : G.edgeSet) : Set Ω :=
  let t := cutChildrenBlank S C e
  marked t ∪ {rk | Blank (rkCut t rk) i e}

omit [Fintype V] [DecidableRel G.Adj] in
private theorem blankEvent_eq (C : Finset Center) (i : ℕ) (e : G.edgeSet) :
    blankEvent S C i e = marked (cutChildrenBlank S C e) ∪ {rk | Blank rk i e} := by
  classical
  let t := cutChildrenBlank S C e
  ext rk
  change rk ∈ marked t ∨ Blank (rkCut t rk) i e ↔ rk ∈ marked t ∨ Blank rk i e
  by_cases hm : rk ∈ marked t
  · simp [hm]
  simp only [hm, false_or]
  have noneAt (z : X) (hz : z ∈ t) : (rk z).1 = none := by
    cases h : (rk z).1 with
    | none => rfl
    | some s => exact False.elim (hm ⟨z, hz, by simp [h]⟩)
  apply iff_of_eq
  apply congrArg (fun o => o = none)
  apply partialColoringAt_congr_raw (a := rkCut t rk) (b := rk)
  · intro z
    by_cases hz : z ∈ t <;> simp [rkCut, hz, noneAt]
  · intro z s hs
    by_cases hz : z ∈ t
    · simp [rkCut, hz] at hs
    · simp [rkCut, hz]

private theorem blank_prob (hS : IsPrunedGraph G p D S) (hKd : p.K ≤ p.d D)
    (C : Finset Center) (i : ℕ) (e : G.edgeSet) :
    (nibbleCondDist G p hKd S).probOf (blankEvent S C i e) ≤
      (nibbleCondDist G p hKd S).probOf {rk | Blank rk i e} + (C.card : ℝ) * p.K / p.d D := by
  rw [blankEvent_eq, mul_div_assoc]
  apply (enlarged_prob (nibbleCondDist G p hKd S) _ {rk | Blank rk i e} (cutChildrenBlank S C e)
    (fun y => {rk | (rk y).1.isSome}) ((p.K : ℝ) / p.d D)
    (fun _ h => h.symm) (fun y _ => (nibbleCondDist_probOf_raw_isSome G p hKd S y).le)).trans
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (cutChildrenBlank_card hS C e))
    (by positivity)) _

open Classical in
private noncomputable def suppBlank (S : Finset X) (C : Finset Center) (e : G.edgeSet) : Finset X :=
  cutChildrenBlank S C e ∪ ((listsAtJob G S e) \ cutChildrenBlank S C e).biUnion fun y =>
    branchSupp G S (.inl y) (.inr (job e)) (2 * p.R)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem selectedAt_job (rk : Ω) (y : X) (e : G.edgeSet) (hy : y.1 = e) (s : Fin p.R) :
    selectedAt G p.J S (fun z => (rk z).1) (fun z => (rk z).2) y s ↔
      W rk y (job e) s.val = true ∧ Pass rk (job e) y s := by
  constructor
  · exact fun h => ⟨selectedAt_implies_willing G h hy, h.2.2.2 _ trivial hy⟩
  · rintro ⟨hw, hp⟩
    obtain ⟨_, hs, _, hr, hk, h⟩ := willing_implies_raw G hw
    refine ⟨hs, hr, hk, fun f ha hf => ?_⟩
    by_cases he : f = job e
    · exact he ▸ hp
    · exact h f ha hf he

private theorem blank_dep (hS : IsPrunedGraph G p D S) (C : Finset Center) (i : ℕ) (e : G.edgeSet) :
    EventDependsOn (blankEvent S C i e) (suppBlank S C e) := by
  classical
  let t := cutChildrenBlank S C e
  intro a b agree
  change (_ ∨ Blank (rkCut t a) i e) ↔ (_ ∨ Blank (rkCut t b) i e)
  apply or_congr
  · exact exists_congr fun z => and_congr_right fun hz => by
      rw [agree z (Finset.mem_union_left _ hz)]
  rw [blank_iff, blank_iff]
  have branch {y : X} (hy : y ∈ listsAtJob G S e) (hn : y ∉ t)
      (z : X) (hz : z ∈ branchSupp G S (.inl y) (.inr (job e)) (2 * p.R)) :
      rkCut t a z = rkCut t b z := by
    have eq := agree z (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨y, Finset.mem_sdiff.mpr ⟨hy, hn⟩, hz⟩))
    simp [rkCut, eq]
  have sig (s : Fin p.R) {y : X} (hy : y ∈ listsAtJob G S e) :
      Sig (rkCut t a) y (job e) s ↔ Sig (rkCut t b) y (job e) s := by
    by_cases hn : y ∈ t
    · have no (rk : Ω) (hs : Sig (rkCut t rk) y (job e) s) : False := by
        simpa [rkCut, hn] using signaled_marked hs
      exact ⟨fun h => (no a h).elim, fun h => (no b h).elim⟩
    · obtain ⟨hyS, he⟩ := Finset.mem_filter.mp hy
      exact signalsOf_dependsOn_branchSupp G hS hyS (show meets G y (job e) from he) s _ _
        (fun z hz => branch hy hn z (branchSupp_mono G (by have := s.isLt; omega) hz))
  refine forall_congr' fun y => forall_congr' fun hy => not_congr (exists_congr fun s =>
    and_congr_right fun _ => ?_)
  obtain ⟨hyS, he⟩ := Finset.mem_filter.mp hy
  by_cases hn : y ∈ t
  · simp [selectedAt, rkCut, hn]
  rw [selectedAt_job _ y e he, selectedAt_job _ y e he]
  apply and_congr
  · have hw := willing_dependsOn_branchSupp G hS hyS (show meets G y (job e) from he)
      s.isLt (rkCut t a) (rkCut t b) (fun z hz => branch hy hn z
        (branchSupp_mono G (by have := s.isLt; omega) hz))
    exact (Bool.eq_iff_iff.mp hw)
  · exact forall_congr' fun z => forall_congr' fun hz => forall_congr' fun _ =>
      forall_congr' fun hm => not_congr (sig s (Finset.mem_filter.mpr ⟨hz, hm⟩))

/-! The two prefixes furnished by the intersection lemma meet at a vertex
belonging to both centers' central pieces. A retained branch cannot contain
that meeting vertex beyond its parent. Its initial segment and the opposite
prefix would witness the excluded cut. -/

private def centralPiece : Center → Set Node
  | .inl x, .inl y => y = x
  | .inl x, .inr (.inl r) => meets G (J := p.J) x (.inl r)
  | .inl _, .inr (.inr _) => False
  | .inr e, .inl y => y.1 = e
  | .inr e, .inr h => h = job e

private def otherNode (C : Finset Center) (c : Center) (v : Node) : Prop :=
  ∃ b ∈ C, b ≠ c ∧ toNode b = v

private def PrefixMeeting {ι : Type*} [DecidableEq ι] {A : SimpleGraph ι}
    (B : Set ι) (other : ι → Prop) (t : ℕ) {a z : ι} (q : A.Walk a z) : Prop :=
  ∀ w (hw : w ∈ q.support) b, other b → ∀ r : A.Walk b w, r.length ≤ t →
    (∀ u, u ∈ (q.takeUntil w hw).support → u ∈ r.support → u = w) → w ∈ B

private theorem meeting_cons {ι : Type*} [DecidableEq ι] {A : SimpleGraph ι}
    {B : Set ι} {other : ι → Prop} {t : ℕ} {a v z : ι} (ha : a ∈ B)
    (av : A.Adj a v) {q : A.Walk v z} (hq : PrefixMeeting B other t q) :
    PrefixMeeting B other t (.cons av q) := by
  intro w hw b hb r hr meet
  by_cases eq : a = w
  · exact eq ▸ ha
  have hw' : w ∈ q.support := (List.mem_cons.mp hw).resolve_left (Ne.symm eq)
  apply hq w hw' b hb r hr
  intro u hu
  apply meet
  rw [takeUntil_cons hw' eq]
  exact (q.takeUntil w hw').support_subset_support_cons av hu

private theorem meeting_branch {ι : Type*} [DecidableEq ι] {A : SimpleGraph ι}
    {B : Set ι} {other : ι → Prop} {t n : ℕ} {a v z : ι} (ha : a ∈ B)
    (av : A.Adj a v) (q : A.Walk v z) (avoid : a ∉ q.support) (hl : q.length + t ≤ n)
    (retain : ∀ b, other b → ¬ ReachAvoid A v a n b) : PrefixMeeting B other t (.cons av q) := by
  intro w hw b hb r hr meet
  by_cases eq : a = w
  · exact eq ▸ ha
  exfalso
  apply retain b hb
  have hw' : w ∈ q.support := (List.mem_cons.mp hw).resolve_left (Ne.symm eq)
  refine ⟨(q.takeUntil w hw').append r.reverse, ?_, ?_⟩
  · rw [length_append, length_reverse]
    have := q.length_takeUntil_le_length hw'
    omega
  · rw [mem_support_append_iff]
    rintro (h | h)
    · exact avoid (q.support_takeUntil_subset_support hw' h)
    · exact eq (meet a (by rw [takeUntil_cons hw' eq]; exact start_mem_support _) (by simpa using h))

omit [Fintype V] [DecidableRel G.Adj] in
private theorem central_disjoint {F : Finset X} {H : Finset G.edgeSet} (comp : Compatible G F)
    (separate : ∀ x ∈ F, x.1 ∉ H) {a b : Center} (ha : a ∈ F.disjSum H)
    (hb : b ∈ F.disjSum H) (hne : a ≠ b) {w : Node} :
    w ∈ centralPiece a → w ∈ centralPiece b → False := by
  cases a with
  | inl x =>
    have hx := Finset.inl_mem_disjSum.mp ha
    cases b with
    | inl y =>
      have hy := Finset.inl_mem_disjSum.mp hb
      have hn : x ≠ y := fun eq => hne (congrArg Sum.inl eq)
      cases w with
      | inl z => exact fun h h' => hn (h.symm.trans h')
      | inr f =>
        cases f with
        | inl r =>
          cases r with
          | inl e => exact comp x hx y hy hn (.inl e)
          | inr v => exact comp x hx y hy hn (.inr v)
        | inr c => exact fun h _ => h
    | inr e =>
      have he := Finset.inr_mem_disjSum.mp hb
      cases w with
      | inl z =>
        intro h h'
        change z = x at h
        change z.1 = e at h'
        exact separate x hx ((h ▸ h'.symm) ▸ he)
      | inr f =>
        intro h h'
        change f = job e at h'
        subst f
        exact separate x hx ((show x.1 = e from h) ▸ he)
  | inr e =>
    have he := Finset.inr_mem_disjSum.mp ha
    cases b with
    | inl x =>
      have hx := Finset.inl_mem_disjSum.mp hb
      cases w with
      | inl z =>
        intro h h'
        change z = x at h'
        subst z
        exact separate x hx ((show x.1 = e from h) ▸ he)
      | inr f =>
        intro h h'
        change f = job e at h
        subst f
        exact separate x hx ((show x.1 = e from h') ▸ he)
    | inr e' =>
      cases w with
      | inl z => exact fun h h' => hne (congrArg Sum.inr (h.symm.trans h'))
      | inr f =>
        intro h h'
        have eq : job e = job e' := h.symm.trans h'
        exact hne (congrArg Sum.inr (Sum.inl.inj (Sum.inl.inj eq)))

open Classical in
private def HasCenterWalk (S : Finset X) (C : Finset Center) (c : Center) (z : X) : Prop :=
  ∃ q : (incGraph G (p.Q D) p.J S).Walk (toNode c) (.inl z),
    q.IsPath ∧ q.length ≤ p.t ∧ PrefixMeeting (centralPiece c) (otherNode C c) p.t q

private theorem color_walk (hS : IsPrunedGraph G p D S) (C : Finset Center) {x z : X}
    (hx : x ∈ S) (hz : z ∈ suppColor S C x) : HasCenterWalk S C (.inl x) z := by
  classical
  simp only [HasCenterWalk, toNode, Sum.elim_inl]
  have xt : (Sum.inl x : Node) ∈ centralPiece (.inl x) := rfl
  rcases Finset.mem_insert.mp hz with rfl | hz
  · exact ⟨.nil, IsPath.nil, Nat.zero_le _, fun w hw _ _ _ _ _ => by
      obtain rfl : w = Sum.inl z := List.mem_singleton.mp hw
      exact xt⟩
  obtain ⟨k, hk, hz⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨he, hn⟩ := (Finset.mem_filter.mp hk).2
  have retain (b : Center) (hb : b ∈ C) (hne : b ≠ .inl x) : ¬ toward S x k b :=
    fun h => hn (mem_colorCuts.mpr ⟨he, b, hb, hne, h⟩)
  have ht : p.t = 2 * p.R + 4 := rfl
  cases k with
  | inl c =>
    have adj : (I).Adj (.inl x) (.inr (.inr c)) := ⟨hx, he.1, he.2⟩
    obtain ⟨q, hl, avoid⟩ := (mem_branchSupp G).mp hz
    have hq := q.length_bypass_le_length
    have hav := fun h => avoid (q.support_bypass_subset_support h)
    refine ⟨q.bypass.cons adj, q.bypass_isPath.cons hav, by simp only [length_cons]; omega, ?_⟩
    apply meeting_branch xt adj q.bypass hav (n := 2 * p.t - 1) (by omega)
    rintro _ ⟨b, hb, hne, rfl⟩
    exact retain b hb hne
  | inr a =>
    rcases a with ⟨r, y⟩
    have ax : (I).Adj (.inl x) (.inr (.inl r)) := ⟨hx, trivial, he.1⟩
    have ay : (I).Adj (.inr (.inl r)) (.inl y) := ⟨he.2.1, trivial, he.2.2.2⟩
    obtain ⟨q, hl, avoid⟩ := (mem_branchSupp G).mp hz
    have hq := q.length_bypass_le_length
    have hav := fun h => avoid (q.support_bypass_subset_support h)
    have noX : Sum.inl x ∉ q.bypass.support := by
      intro hm
      have := radius p
      apply reachAvoid_disjoint_of_girth (incGraph_no_short_cycle G hS) ay ax.symm
        (by simpa using he.2.2.1) (r := 2 * p.R) (by omega) (.inl x)
      exact ⟨⟨q.bypass.takeUntil _ hm, (q.bypass.length_takeUntil_le_length hm).trans (hq.trans hl),
        fun h => hav (q.bypass.support_takeUntil_subset_support hm h)⟩, reachAvoid_self (by simp)⟩
    refine ⟨(q.bypass.cons ay).cons ax, (q.bypass_isPath.cons hav).cons (by simpa using noX),
      by simp only [length_cons]; omega, meeting_cons xt ax ?_⟩
    apply meeting_branch (show Sum.inr (.inl r) ∈ centralPiece (.inl x) from he.1) ay q.bypass
      hav (n := 2 * p.t - 2) (by omega)
    rintro _ ⟨b, hb, hne, rfl⟩
    exact retain b hb hne

private theorem blank_walk (C : Finset Center) (e : G.edgeSet) {z : X}
    (hz : z ∈ suppBlank S C e) : HasCenterWalk S C (.inr e) z := by
  classical
  simp only [HasCenterWalk, toNode, Sum.elim_inr]
  have root : Sum.inr (job e) ∈ centralPiece (.inr e) := rfl
  have ht : p.t = 2 * p.R + 4 := rfl
  rcases Finset.mem_union.mp hz with hz | hz
  · obtain ⟨hs, he⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
    have adj : (I).Adj (.inr (job e)) (.inl z) := ⟨hs, trivial, he⟩
    refine ⟨.cons adj .nil, IsPath.nil.cons (by simp), by simp only [length_cons, length_nil]; omega,
      meeting_cons root adj ?_⟩
    intro w hw _ _ _ _ _
    obtain rfl : w = Sum.inl z := by simpa using hw
    exact he
  · obtain ⟨y, hy, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hy, hn⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨hs, he⟩ := Finset.mem_filter.mp hy
    have adj : (I).Adj (.inr (job e)) (.inl y) := ⟨hs, trivial, he⟩
    obtain ⟨q, hl, avoid⟩ := (mem_branchSupp G).mp hz
    have hq := q.length_bypass_le_length
    have hav := fun h => avoid (q.support_bypass_subset_support h)
    refine ⟨q.bypass.cons adj, q.bypass_isPath.cons hav, by simp only [length_cons]; omega, ?_⟩
    apply meeting_branch root adj q.bypass hav (n := 2 * p.t - 1) (by omega)
    rintro _ ⟨b, hb, hne, rfl⟩ h
    exact hn (Finset.mem_filter.mpr ⟨hy, b, hb, hne, h⟩)

private noncomputable def suppCenter (S : Finset X) (C : Finset Center) : Center → Finset X :=
  Sum.elim (suppColor S C) (suppBlank S C)

private theorem suppCenter_pairwiseDisjoint (hS : IsPrunedGraph G p D S)
    {F : Finset X} {H : Finset G.edgeSet} (hFS : F ⊆ S) (comp : Compatible G F)
    (separate : ∀ x ∈ F, x.1 ∉ H) :
    ((F.disjSum H : Finset Center) : Set Center).PairwiseDisjoint (suppCenter S (F.disjSum H)) := by
  classical
  let C := F.disjSum H
  have paths (c : Center) (hc : c ∈ C) (z : X) (hz : z ∈ suppCenter S C c) :
      HasCenterWalk S C c z := by
    cases c with
    | inl x => exact color_walk hS C (hFS (Finset.inl_mem_disjSum.mp hc)) hz
    | inr e => exact blank_walk C e hz
  intro a ha b hb hne
  apply Finset.disjoint_left.mpr
  intro z za zb
  obtain ⟨p₁, h₁, l₁, s₁⟩ := paths a ha z za
  obtain ⟨p₂, h₂, l₂, s₂⟩ := paths b hb z zb
  obtain ⟨w, hw₁, hw₂, q₁, q₂, hq₁, hq₂, lq₁, lq₂, _, _, meet, _⟩ :=
    walk_disjoint_intersection_path p₁ p₂
  have ht := (radius p).1
  have eq₁ := path_eq_takeUntil_of_girth (incGraph_no_short_cycle G hS) q₁ p₁ hq₁ h₁ hw₁ (by omega)
  have eq₂ := path_eq_takeUntil_of_girth (incGraph_no_short_cycle G hS) q₂ p₂ hq₂ h₂ hw₂ (by omega)
  apply central_disjoint comp separate ha hb hne (w := w)
  · exact s₁ w hw₁ _ ⟨b, hb, hne.symm, rfl⟩ q₂ (lq₂.trans l₂) (eq₁ ▸ meet)
  · apply s₂ w hw₂ _ ⟨a, ha, hne, rfl⟩ q₁ (lq₁.trans l₁)
    intro u hu hv
    exact meet u hv (eq₂ ▸ hu)

private theorem split_at (hS : IsPrunedGraph G p D S) (hKd : p.K ≤ p.d D)
    {F : Finset X} {H : Finset G.edgeSet} (hFS : F ⊆ S) (comp : Compatible G F)
    (separate : ∀ x ∈ F, x.1 ∉ H) (i : ℕ)
    (color : ∀ x ∈ S, (nibbleCondDist G p hKd S).probOf {rk | Sel rk i x} = p.τAt i / p.d D)
    (blank : ∀ e, (nibbleCondDist G p hKd S).probOf {rk | Blank rk i e} =
      1 - ((listsAtJob G S e).card : ℝ) * p.τAt i / p.d D) :
    let m : ℝ := ((F.card + H.card : ℕ) : ℝ)
    (nibbleCondDist G p hKd S).probOf {rk | (∀ x ∈ F, Sel rk i x) ∧ (∀ e ∈ H, Blank rk i e)} ≤
      (p.τAt i / p.d D + m * (p.K : ℝ) ^ 2 / (p.d D : ℝ) ^ 2) ^ F.card *
        ∏ e ∈ H, (1 - ((listsAtJob G S e).card : ℝ) * p.τAt i / p.d D + m * p.K / p.d D) := by
  classical
  intro m
  let C := F.disjSum H
  let μ := nibbleCondDist G p hKd S
  let U : Center → Set Ω := Sum.elim (colorEvent S C i) (blankEvent S C i)
  let bound : Center → ℝ := Sum.elim
    (fun _ => p.τAt i / p.d D + m * (p.K : ℝ) ^ 2 / (p.d D : ℝ) ^ 2)
    (fun e => 1 - ((listsAtJob G S e).card : ℝ) * p.τAt i / p.d D + m * p.K / p.d D)
  have card : (C.card : ℝ) = m := by simp only [C, Finset.card_disjSum, m]
  have dep (c : Center) (hc : c ∈ C) : EventDependsOn (U c) (suppCenter S C c) := by
    cases c with
    | inl x => exact color_dep hS C i (hFS (Finset.inl_mem_disjSum.mp hc))
    | inr e => exact blank_dep hS C i e
  calc
    _ ≤ μ.probOf (⋂ c ∈ C, U c) := by
      apply μ.probOf_mono
      rintro rk ⟨hF, hH⟩
      simp only [Set.mem_iInter]
      intro c hc
      cases c with
      | inl x => exact selected_subset C i x (hF x (Finset.inl_mem_disjSum.mp hc))
      | inr e =>
        change rk ∈ blankEvent S C i e
        rw [blankEvent_eq]
        exact Or.inr (hH e (Finset.inr_mem_disjSum.mp hc))
    _ = ∏ c ∈ C, μ.probOf (U c) :=
      prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint _ C U (suppCenter S C) dep
        (suppCenter_pairwiseDisjoint hS hFS comp separate)
    _ ≤ ∏ c ∈ C, bound c := by
      apply Finset.prod_le_prod₀ (fun c _ => μ.probOf_nonneg (U c))
      intro c hc
      cases c with
      | inl x =>
        have hx := hFS (Finset.inl_mem_disjSum.mp hc)
        have h := color_prob hS hKd C i hx
        rw [color x hx, card] at h
        exact h
      | inr e =>
        have h := blank_prob hS hKd C i e
        rw [blank e, card] at h
        exact h
    _ = _ := by simp [C, bound, Finset.prod_disjSum]

end Graph

end SplitProof

universe u

/-- Lemma 5. A uniform joint upper bound for prescribed selections and blank jobs
on every finite vertex type. -/
theorem lemma_split_gen (p : Params) :
    ∃ D₃ : ℕ, ∀ D : ℕ, D₃ ≤ D → ∀ (hKd : p.K ≤ p.d D),
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (S : Finset (Assign G (p.Q D))),
        IsPrunedGraph G p D S →
        ∀ (F : Finset (Assign G (p.Q D))) (H : Finset G.edgeSet),
          F ⊆ S → Compatible G F →
          (∀ x ∈ F, x.1 ∉ H) →
          ∀ i ≤ p.R,
            let m : ℝ := ((F.card + H.card : ℕ) : ℝ)
            (nibbleCondDist G p hKd S).probOf
              {rk | (∀ x ∈ F, selectedBy G p.J S (fun y => (rk y).1) (fun y => (rk y).2) i x) ∧
                    (∀ e ∈ H, partialColoringAt G p.J S (fun y => (rk y).1) (fun y => (rk y).2) i e = none)} ≤
              (p.τAt i / (p.d D : ℝ) + m * (p.K : ℝ) ^ 2 / (p.d D : ℝ) ^ 2) ^ F.card *
                ∏ e ∈ H, (1 - ((listsAtJob G S e).card : ℝ) * p.τAt i / (p.d D : ℝ) +
                  m * (p.K : ℝ) / (p.d D : ℝ)) := by
  obtain ⟨D₃, threshold⟩ := lemma_marginal_gen.{u} p
  refine ⟨D₃, ?_⟩
  intro D hD hKd V _ _ G _ S hS F H hFS comp separate i hi
  obtain ⟨_, _, color, blank⟩ := threshold D hD hKd G S hS
  exact SplitProof.split_at hS hKd hFS comp separate i
    (fun x hx => color x hx i hi) (fun e => blank e i hi)

/-- Lemma 5 specialized to graphs on `Fin n`. -/
theorem lemma_split (p : Params) :
    ∃ D₃ : ℕ, ∀ D : ℕ, D₃ ≤ D → ∀ (hKd : p.K ≤ p.d D),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (S : Finset (Assign G (p.Q D))),
        IsPrunedGraph G p D S →
        ∀ (F : Finset (Assign G (p.Q D))) (H : Finset G.edgeSet),
          F ⊆ S → Compatible G F →
          (∀ x ∈ F, x.1 ∉ H) →
          ∀ i ≤ p.R,
            let m : ℝ := ((F.card + H.card : ℕ) : ℝ)
            (nibbleCondDist G p hKd S).probOf
              {rk | (∀ x ∈ F, selectedBy G p.J S (fun y => (rk y).1) (fun y => (rk y).2) i x) ∧
                    (∀ e ∈ H, partialColoringAt G p.J S (fun y => (rk y).1) (fun y => (rk y).2) i e = none)} ≤
              (p.τAt i / (p.d D : ℝ) + m * (p.K : ℝ) ^ 2 / (p.d D : ℝ) ^ 2) ^ F.card *
                ∏ e ∈ H, (1 - ((listsAtJob G S e).card : ℝ) * p.τAt i / (p.d D : ℝ) +
                  m * (p.K : ℝ) / (p.d D : ℝ)) := by
  obtain ⟨D₃, threshold⟩ := lemma_split_gen.{0} p
  exact ⟨D₃, fun D hD hKd _ G _ S => threshold D hD hKd G S⟩

end AECC.TreeNibble
