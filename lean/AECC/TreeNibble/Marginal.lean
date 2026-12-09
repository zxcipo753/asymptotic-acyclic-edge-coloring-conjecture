import AECC.TreeNibble.TreeSupports
import AECC.ProbTools.Inequalities

/-! # Marginals of the conditional tree nibble -/

namespace AECC.TreeNibble

open scoped BigOperators
open AECC AECC.ProbTools AECC.SpecGate
theorem exists_D_d_ge (p : Params) (M : ℕ) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → M ≤ p.d D := by
  refine ⟨⌈(M : ℝ) ^ p.ν⁻¹⌉₊, fun D hD => Nat.le_floor ?_⟩
  have h := (Nat.le_ceil ((M : ℝ) ^ p.ν⁻¹)).trans (Nat.cast_le.mpr hD)
  simpa [← Real.rpow_mul (Nat.cast_nonneg M), p.ν_pos.ne'] using
    Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg M) _) h p.ν_pos.le

theorem exists_D_Kd (p : Params) :
    ∃ D₀ : ℕ, ∀ D : ℕ, D₀ ≤ D → 1 ≤ D ∧ p.K ≤ p.d D := by
  obtain ⟨N, hN⟩ := exists_D_d_ge p p.K
  exact ⟨max 1 N, fun D hD => ⟨(le_max_left ..).trans hD, hN D ((le_max_right ..).trans hD)⟩⟩

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableRel G.Adj] in
theorem altCycleAssigns_card_eq_length {Q : ℕ} {u : V} (q : G.Walk u u)
    (hq : q.IsCycle) (c₁ c₂ : Fin Q) : (altCycleAssigns G q c₁ c₂).card = q.length := by
  classical
  unfold altCycleAssigns
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j eq
    exact List.nodup_iff_injective_get.mp hq.edges_nodup
      (congrArg (fun x : Assign G Q => x.1.val) eq)

omit [Fintype V] [DecidableRel G.Adj] in
theorem altCycleFactor_card_mem_J (p : Params) {Q : ℕ} (cyc : AltCycleFactor G Q p.J) :
    cyc.1.card ∈ p.J := by
  obtain ⟨u, q, a, b, hq, hj, _, he⟩ := cyc.property
  rwa [he, altCycleAssigns_card_eq_length G q hq]

omit [Fintype V] [DecidableRel G.Adj] in
theorem altCycleFactor_card_bounds (p : Params) {Q : ℕ} (cyc : AltCycleFactor G Q p.J) :
    4 ≤ cyc.1.card ∧ cyc.1.card ≤ p.g - 2 :=
  Finset.mem_Icc.mp (Finset.mem_filter.mp (altCycleFactor_card_mem_J G p cyc)).1

open Classical in
theorem res_at_assign_card_le_three {Q : ℕ} (x : Assign G Q) :
    (Finset.univ.filter fun r : Res G Q => meets G (J := ∅) x (.inl r)).card ≤ 3 := by
  obtain ⟨u,v,he⟩ : ∃ u v, x.1.val = s(u,v) :=
    Sym2.inductionOn x.1.val fun a b => ⟨a,b,rfl⟩
  apply le_trans (b := ({Sum.inl x.1, Sum.inr (u,x.2), Sum.inr (v,x.2)} : Finset (Res G Q)).card)
    _ Finset.card_le_three
  apply Finset.card_le_card
  intro r hr
  have hm := (Finset.mem_filter.mp hr).2
  rcases r with e | ⟨w,c⟩
  · change x.1 = e at hm
    simp [hm]
  · change x.2 = c ∧ w ∈ x.1.val at hm
    rw [he, Sym2.mem_iff] at hm
    obtain ⟨rfl, rfl | rfl⟩ := hm <;> simp

omit [Fintype V] [DecidableRel G.Adj] in
theorem listsAtJob_card_eq_resDegree {Q : ℕ} (S : Finset (Assign G Q)) (e : G.edgeSet) :
    (listsAtJob G S e).card = resDegree G S (.inl e) := by
  classical
  unfold listsAtJob resDegree
  apply congrArg Finset.card
  ext y
  simp only [Finset.mem_filter]
  rfl

theorem listsAtJob_card_le_of_isPruned {p : Params} {D : ℕ} {S : Finset (Assign G (p.Q D))}
    (hS : IsPrunedGraph G p D S) (e : G.edgeSet) :
    ((listsAtJob G S e).card : ℝ) ≤ (1 + p.ζ) * (p.d D : ℝ) := by
  rw [listsAtJob_card_eq_resDegree]
  exact hS.res_cap (.inl e)

variable (p : Params) {D : ℕ} (hKd : p.K ≤ p.d D) {S : Finset (Assign G (p.Q D))}
variable (hS : IsPrunedGraph G p D S)

local notation "X" => Assign G (p.Q D)
local notation "H" => Factor G (p.Q D) p.J
local notation "Ω" => X → Option (Fin p.R) × (Fin p.R → Bool)
local notation "P" => nibbleCondDist G p hKd S
set_option quotPrecheck false
local notation "W" => fun (rk : Ω) => willing G (J := p.J) S (fun z => (rk z).1) (fun z => (rk z).2)
local notation "Sig" => fun (rk : Ω) => signalsOf G S (fun z => (rk z).1) (W rk)
local notation "Pass" => fun (rk : Ω) => factorPassesOf G S (fun z => (rk z).1) (W rk)
local notation "Sel" => fun (rk : Ω) => selectedAt G p.J S (fun z => (rk z).1) (fun z => (rk z).2)
local notation "ByRound" => fun (rk : Ω) => selectedBy G p.J S (fun z => (rk z).1) (fun z => (rk z).2)

private theorem raw_some (s : Fin p.R) :
    (rawTimeDist p hKd).probOf {t | t = some s} = p.μ D := by
  classical
  simp [FinDist.probOf]

private noncomputable abbrev coins (S : Finset X) (x : X) :=
  prodDist fun i : Fin p.R => FinDist.bernoulli (aProb G p D S i.val x)
    (aProb_nonneg G p D S i.val x) (aProb_le_one G p D S i.val x)

private noncomputable abbrev coord (S : Finset X) (x : X) :=
  (rawTimeDist p hKd).prod (coins G p S x)

theorem nibbleCondDist_probOf_raw_some (S : Finset X) (x : X) (s : Fin p.R) :
    (nibbleCondDist G p hKd S).probOf {rk | (rk x).1 = some s} = p.μ D := by
  exact (prodDist_probOf_coord (coord G p hKd S) x {v | v.1 = some s}).trans <|
    (FinDist.prod_probOf_fst _ _ {t | t = some s}).trans (raw_some p hKd s)

theorem nibbleCondDist_probOf_raw_isSome (S : Finset X) (x : X) :
    (nibbleCondDist G p hKd S).probOf {rk | (rk x).1.isSome} = (p.K : ℝ) / p.d D := by
  exact (prodDist_probOf_coord (coord G p hKd S) x {v | v.1.isSome}).trans <|
    (FinDist.prod_probOf_fst _ _ {t : Option (Fin p.R) | t.isSome}).trans (rawTimeDist_probOf_isSome_eq_div p hKd)

theorem nibbleCondDist_probOf_raw_keep (S : Finset X) (x : X) (s : Fin p.R) :
    (nibbleCondDist G p hKd S).probOf {rk | (rk x).1 = some s ∧ (rk x).2 s = true} =
      p.μ D * aProb G p D S s.val x := by
  refine (prodDist_probOf_coord (coord G p hKd S) x ({t | t = some s} ×ˢ {v | v s = true})).trans ?_
  rw [coord, FinDist.prod_probOf_prod, raw_some]
  congr 1
  exact (prodDist_probOf_coord (fun i : Fin p.R => FinDist.bernoulli (aProb G p D S i.val x)
    (aProb_nonneg G p D S i.val x) (aProb_le_one G p D S i.val x)) s {true}).trans (FinDist.bernoulli_probOf_true _ _ _)

omit [Fintype V] [DecidableRel G.Adj] in
theorem willing_lt_R {Q R : ℕ} {J : Finset ℕ} {A : Finset (Assign G Q)}
    {raw : Assign G Q → Option (Fin R)} {keep : Assign G Q → Fin R → Bool}
    {x : Assign G Q} {f : Factor G Q J} {i : ℕ} (hw : willing G A raw keep x f i = true) :
    i < R := (willing_implies_raw G hw).choose

open Classical in
theorem wProb_eq_unfold (S : Finset X) (x : X) (f : H) (i : ℕ) :
    wProb G p D S x f i = if x ∈ S ∧ meets G x f then
      p.μ D * aProb G p D S i x * ∏ h ∈ (activeFactorsAt G S x).erase f, passProb G p D S h x i
    else 0 := by
  let prev := fun y (h : H) (s : ℕ) => if s < i then wProb G p D S y h s else 0
  have hz (y : X) (h : H) : zProbOf G (p.μ D) prev y h i = zProb G p D S y h i := by
    unfold zProbOf zProb
    congr 1
    exact Finset.sum_congr rfl fun s hs => by simp [prev, Finset.mem_range.mp hs]
  have hp (h : H) : passProbOf G S (p.μ D) prev h x i = passProb G p D S h x i := by
    cases h with
    | inl r => exact Finset.prod_congr rfl fun y _ => congrArg (1 - ·) (hz y _)
    | inr c => exact congrArg (1 - ·) (Finset.prod_congr rfl fun y _ => hz y _)
  have hb : bProbOf G S (p.μ D) prev i x = bProb G p D S i x :=
    Finset.prod_congr rfl fun h _ => hp h
  rw [wProb.eq_1]
  change (if _ then _ * aProbOf _ _ _ _ _ prev _ _ * _ else _) = _
  unfold aProb aProbOf
  simp only [hb, bProb, hp, prev] at *

private theorem probOf_disjoint_union {α ι : Type*} [Fintype α] (μ : FinDist α)
    (t : Finset ι) (E : ι → Set α) (hd : (t : Set ι).PairwiseDisjoint E) :
    μ.probOf (⋃ j ∈ t, E j) = ∑ j ∈ t, μ.probOf (E j) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [μ.probOf_empty]
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert, μ.probOf_union_eq_of_disjoint,
      ih (fun a ha b hb => hd (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb))]
    apply Set.disjoint_left.mpr
    intro ω hω hmem
    obtain ⟨j,hj,hωj⟩ := Set.mem_iUnion₂.mp hmem
    exact Set.disjoint_left.mp (hd (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem hj)
      (fun eq => ha (eq ▸ hj))) hω hωj

private theorem signals_step {i : ℕ} (hi : i < p.R)
    (ih : ∀ s < i, ∀ y f, (P).probOf {rk | W rk y f s = true} = wProb G p D S y f s)
    {y : X} (hy : y ∈ S) {h : H} (hm : meets G y h) :
    (P).probOf {rk | Sig rk y h ⟨i,hi⟩} = zProb G p D S y h i := by
  classical
  let A : Set Ω := {rk | (rk y).1 = some ⟨i,hi⟩}
  let B (s : ℕ) : Set Ω := {rk | W rk y h s = true}
  have he : {rk : Ω | Sig rk y h ⟨i,hi⟩} = A ∪ ⋃ s ∈ Finset.range i, B s := by
    ext rk
    change (_ ∧ _ ∧ _) ↔ _
    simp only [hy, hm, true_and, Set.mem_union, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro (⟨s,hs,hw⟩ | ha)
      · exact Or.inr ⟨s.val, hs, hw⟩
      · exact Or.inl ha
    · rintro (ha | ⟨s,hs,hw⟩)
      · exact Or.inr ha
      · exact Or.inl ⟨⟨s, hs.trans hi⟩, hs, hw⟩
  rw [he, (P).probOf_union_eq_of_disjoint, probOf_disjoint_union, zProb, zProbOf]
  · exact congrArg₂ (· + ·) (nibbleCondDist_probOf_raw_some G p hKd S y _)
      (Finset.sum_congr rfl fun s hs => ih s (Finset.mem_range.mp hs) y h)
  · intro a _ b _ hn
    apply Set.disjoint_left.mpr
    intro rk ha hb
    obtain ⟨_,_,_,hra,_⟩ := willing_implies_raw G (show W rk y h a = true from ha)
    obtain ⟨_,_,_,hrb,_⟩ := willing_implies_raw G (show W rk y h b = true from hb)
    exact hn (congrArg Fin.val (Option.some.inj (hra.symm.trans hrb)))
  · apply Set.disjoint_left.mpr
    intro rk ha hb
    obtain ⟨s,hs,hw⟩ := Set.mem_iUnion₂.mp hb
    obtain ⟨_,_,_,hr,_⟩ := willing_implies_raw G (show W rk y h s = true from hw)
    exact (Finset.mem_range.mp hs).ne (congrArg Fin.val (Option.some.inj (hr.symm.trans ha)))

include hKd hS

private theorem passes_step (i : Fin p.R)
    (hz : ∀ y ∈ S, ∀ f : H, meets G y f →
      (P).probOf {rk | Sig rk y f i} = zProb G p D S y f i.val)
    {x : X} {h : H} (hh : h ∈ activeFactorsAt G S x) :
    (P).probOf {rk | Pass rk h x i} = passProb G p D S h x i.val := by
  classical
  obtain ⟨ha, _⟩ : factorActive G S h ∧ meets G x h := (Finset.mem_filter.mp hh).2
  let A (y : X) : Set Ω := {rk | Sig rk y h i}
  let supp (y : X) := branchSupp G S (.inl y) (.inr h) (2 * i.val)
  have support (y : X) (hy : y ∈ S) (hm : meets G y h) : EventDependsOn (A y) (supp y) :=
    signalsOf_dependsOn_branchSupp G hS hy hm i
  have disj (t : Finset X) (ht : ∀ y ∈ t, y ∈ S ∧ meets G y h) :
      (t : Set X).PairwiseDisjoint supp := by
    intro y hy z hz hn
    apply branchSupp_disjoint_of_adj G hS (u := .inr h)
    · exact ⟨(ht y hy).1, ha, (ht y hy).2⟩
    · exact ⟨(ht z hz).1, ha, (ht z hz).2⟩
    · simpa using hn
    · have := two_mul_R_add_four_le_T p
      have := i.isLt
      unfold Params.T Params.t at *
      omega
  cases h with
  | inl r =>
    let t := S.filter fun y => y ≠ x ∧ meets G (J := p.J) y (.inl r)
    have ht (y) (hy : y ∈ t) := And.intro (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2.2
    have he : {rk : Ω | Pass rk (.inl r) x i} = ⋂ y ∈ t, (A y)ᶜ := by
      ext rk
      simp [A, t, factorPassesOf, and_imp]
    rw [he, show (P).probOf (⋂ y ∈ t, (A y)ᶜ) = _ from
      prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint (coord G p hKd S) t _
        supp (fun y hy => eventDependsOn_compl (support y (ht y hy).1 (ht y hy).2)) (disj t ht)]
    exact Finset.prod_congr rfl fun y hy => ((P).probOf_compl _).trans
      (congrArg (1 - ·) (hz y (ht y hy).1 _ (ht y hy).2))
  | inr c =>
    let t := c.1.erase x
    have ht (y) (hy : y ∈ t) : y ∈ S ∧ meets G y (.inr c) :=
      ⟨ha (Finset.mem_of_mem_erase hy), Finset.mem_of_mem_erase hy⟩
    have he : {rk : Ω | Pass rk (.inr c) x i} = (⋂ y ∈ t, A y)ᶜ := by
      ext rk
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iInter, t, Finset.mem_erase,
        A, factorPassesOf, not_forall]
      grind
    rw [he, (P).probOf_compl]
    apply congrArg (1 - ·)
    exact (prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint (coord G p hKd S) t A supp
      (fun y hy => support y (ht y hy).1 (ht y hy).2) (disj t ht)).trans
      (Finset.prod_congr rfl fun y hy => hz y (ht y hy).1 _ (ht y hy).2)

private theorem passes_with_coin (i : Fin p.R) {x : X} (hx : x ∈ S)
    (t : Finset H) (ht : t ⊆ activeFactorsAt G S x)
    (hp : ∀ h ∈ t, (P).probOf {rk | Pass rk h x i} = passProb G p D S h x i.val) :
    (P).probOf {rk | ((rk x).1 = some i ∧ (rk x).2 i = true) ∧ ∀ h ∈ t, Pass rk h x i} =
      p.μ D * aProb G p D S i.val x * ∏ h ∈ t, passProb G p D S h x i.val := by
  classical
  let A : Set Ω := {rk | (rk x).1 = some i ∧ (rk x).2 i = true}
  let B (h : H) : Set Ω := {rk | Pass rk h x i}
  let supp (h : H) := branchSupp G S (.inr h) (.inl x) (2 * i.val + 1)
  have dep (h) (hh : h ∈ t) : EventDependsOn (B h) (supp h) :=
    factorPassesOf_dependsOn_branchSupp G hS hx (ht hh) i
  have hA : EventDependsOn A {x} := by
    intro a b hab
    simp only [A, Set.mem_ofPred_eq, hab x (Finset.mem_singleton_self x)]
  have hdis : Disjoint {x} (t.biUnion supp) := by
    simpa only [Finset.disjoint_singleton_left, Finset.mem_biUnion, not_exists, not_and] using
      (show ∀ h ∈ t, x ∉ supp h from fun _ _ => notMem_branchSupp_self G)
  have adj (h) (hh : h ∈ t) : (incGraph G (p.Q D) p.J S).Adj (.inl x) (.inr h) :=
    ⟨hx, (Finset.mem_filter.mp (ht hh)).2⟩
  have hd : (t : Set H).PairwiseDisjoint supp := by
    intro a ha b hb hn
    apply branchSupp_disjoint_of_adj G hS (adj a ha) (adj b hb) (by simpa using hn)
    have := i.isLt
    unfold Params.T Params.t
    omega
  have he : {rk : Ω | ((rk x).1 = some i ∧ (rk x).2 i = true) ∧ ∀ h ∈ t, Pass rk h x i} =
      A ∩ ⋂ h ∈ t, B h := by ext rk; simp [A, B]
  rw [he]
  exact (prodDist_probOf_inter_eq_mul_of_disjoint (coord G p hKd S) hA
    (eventDependsOn_biInter t B supp dep) hdis).trans <|
    congrArg₂ (· * ·) (nibbleCondDist_probOf_raw_keep G p hKd S x i)
      ((prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint (coord G p hKd S) t B supp dep hd).trans
        (Finset.prod_congr rfl hp))

theorem willing_probOf_eq_wProb {i : ℕ} (hi : i < p.R) (x : X) (f : H) :
    (P).probOf {rk | W rk x f i = true} = wProb G p D S x f i := by
  classical
  induction i using Nat.strong_induction_on generalizing x f with
  | h i ih =>
    rw [wProb_eq_unfold]
    by_cases hm : x ∈ S ∧ meets G x f
    · rw [ite_eq_left hm]
      let t := (activeFactorsAt G S x).erase f
      apply Eq.trans _ (passes_with_coin G p hKd hS ⟨i,hi⟩ hm.1 t (Finset.erase_subset ..) ?_)
      · apply (P).probOf_congr
        intro rk
        change (willing .. = true) ↔ _
        rw [willing_eq_unfold]
        simp [hi, hm.1, hm.2, t, activeFactorsAt, and_imp, and_assoc]
        grind
      · intro h hh
        apply passes_step G p hKd hS _ _ (Finset.mem_of_mem_erase hh)
        intro y hy g hg
        exact signals_step G p hKd hi (fun s hs => ih s hs (hs.trans hi)) hy hg
    · rw [ite_eq_right hm, ← (P).probOf_empty]
      apply (P).probOf_congr
      intro rk
      change (willing .. = true) ↔ False
      rw [willing_eq_unfold]
      exact iff_false_intro fun ⟨_, hx, hf, _⟩ => hm ⟨hx,hf⟩

theorem signalsOf_probOf_eq_zProb {y : X} (hy : y ∈ S) {h : H} (hm : meets G y h)
    {i : ℕ} (hi : i < p.R) :
    (P).probOf {rk | Sig rk y h ⟨i,hi⟩} = zProb G p D S y h i :=
  signals_step G p hKd hi (fun _ hs => willing_probOf_eq_wProb G p hKd hS (hs.trans hi)) hy hm

theorem factorPassesOf_probOf_eq_passProb {x : X} (_hx : x ∈ S) {h : H}
    (hh : h ∈ activeFactorsAt G S x) {i : ℕ} (hi : i < p.R) :
    (P).probOf {rk | Pass rk h x ⟨i,hi⟩} = passProb G p D S h x i :=
  passes_step G p hKd hS _ (fun _ hy _ hm => signalsOf_probOf_eq_zProb G p hKd hS hy hm hi) hh

theorem wProb_nonneg {i : ℕ} (hi : i < p.R) (x : X) (f : H) : 0 ≤ wProb G p D S x f i := by
  rw [← willing_probOf_eq_wProb G p hKd hS hi]
  exact (P).probOf_nonneg _

theorem zProb_nonneg {i : ℕ} (hi : i < p.R) (x : X) (f : H) : 0 ≤ zProb G p D S x f i :=
  add_nonneg (p.μ_nonneg D) (Finset.sum_nonneg fun _ hs =>
    wProb_nonneg G p hKd hS ((Finset.mem_range.mp hs).trans hi) x f)

theorem selectedAt_probOf_eq {x : X} (hx : x ∈ S) {i : ℕ} (hi : i < p.R) :
    (P).probOf {rk | Sel rk x ⟨i,hi⟩} =
      p.μ D * aProb G p D S i x * bProb G p D S i x := by
  classical
  refine Eq.trans ?_ (passes_with_coin G p hKd hS ⟨i,hi⟩ hx _ (fun _ h => h)
    (fun _ hh => factorPassesOf_probOf_eq_passProb G p hKd hS hx hh hi))
  apply (P).probOf_congr
  intro rk
  simp [selectedAt, hx, activeFactorsAt, and_imp, and_assoc]

private theorem bProb_nonneg {x : X} (hx : x ∈ S) {i : ℕ} (hi : i < p.R) :
    0 ≤ bProb G p D S i x := by
  apply Finset.prod_nonneg
  intro h hh
  change 0 ≤ passProb G p D S h x i
  rw [← factorPassesOf_probOf_eq_passProb G p hKd hS hx hh hi]
  exact (P).probOf_nonneg _

omit hKd hS in
theorem aProb_le_div {i : ℕ} {x : X} (hb : 0 < bProb G p D S i x) :
    aProb G p D S i x ≤ p.τ / ((p.K : ℝ) * bProb G p D S i x) := by
  change max 0 (if bProb G p D S i x = 0 then 1 else min 1 _) ≤ _
  rw [ite_eq_right hb.ne']
  exact max_le (div_nonneg p.τ_pos.le (mul_nonneg (Nat.cast_nonneg _) hb.le)) (min_le_right ..)

theorem selectedAt_probOf_le {x : X} (hx : x ∈ S) {i : ℕ} (hi : i < p.R) :
    (P).probOf {rk | Sel rk x ⟨i,hi⟩} ≤ p.τ / ((p.R : ℝ) * p.d D) := by
  rw [selectedAt_probOf_eq G p hKd hS hx hi]
  rcases (bProb_nonneg G p hKd hS hx hi).eq_or_lt with he | hb
  · rw [← he, mul_zero]
    exact div_nonneg p.τ_pos.le (by positivity)
  · calc
      _ ≤ p.μ D * (p.τ / ((p.K : ℝ) * bProb G p D S i x)) * bProb G p D S i x := by
        gcongr
        · exact p.μ_nonneg D
        · exact aProb_le_div G p hb
      _ = _ := by
        have hK : (0 : ℝ) < p.K := Nat.cast_pos.mpr p.K_pos
        unfold Params.μ
        field_simp

omit hS in
private theorem selectedBy_sum (x : X) {k : ℕ} (hk : k ≤ p.R) :
    (P).probOf {rk | ByRound rk k x} =
      ∑ j : Fin k, (P).probOf {rk | Sel rk x (j.castLE hk)} := by
  classical
  let E (j : Fin k) : Set Ω := {rk | Sel rk x (j.castLE hk)}
  have he : {rk : Ω | ByRound rk k x} = ⋃ j ∈ Finset.univ, E j := by
    ext rk
    simp only [Set.mem_iUnion, Finset.mem_univ, exists_const, Set.mem_ofPred_eq, selectedBy, E]
    exact ⟨fun ⟨j,hj,hs⟩ => ⟨⟨j.val,hj⟩,hs⟩, fun ⟨j,hs⟩ => ⟨j.castLE hk,j.isLt,hs⟩⟩
  rw [he]
  apply probOf_disjoint_union
  intro a _ b _ hn
  apply Set.disjoint_left.mpr
  intro rk ha hb
  have ea := (show Sel rk x (a.castLE hk) from ha).2.1
  have eb := (show Sel rk x (b.castLE hk) from hb).2.1
  exact hn (Fin.ext (congrArg (fun j : Fin p.R => j.val) (Option.some.inj (ea.symm.trans eb))))

theorem selectedBy_probOf_le_rounds {x : X} (hx : x ∈ S) {k : ℕ} (hk : k ≤ p.R) :
    (P).probOf {rk | ByRound rk k x} ≤ (k : ℝ) * p.τ / ((p.R : ℝ) * p.d D) := by
  rw [selectedBy_sum G p hKd x hk]
  calc
    _ ≤ ∑ _j : Fin k, p.τ / ((p.R : ℝ) * p.d D) :=
      Finset.sum_le_sum fun j _ => selectedAt_probOf_le G p hKd hS hx (j.isLt.trans_le hk)
    _ = _ := by simp [mul_div_assoc]

theorem selectedBy_probOf_le {x : X} (hx : x ∈ S) {k : ℕ} (hk : k ≤ p.R) :
    (P).probOf {rk | ByRound rk k x} ≤ p.τ / p.d D := by
  apply (selectedBy_probOf_le_rounds G p hKd hS hx hk).trans
  have hR : (0 : ℝ) < p.R := Nat.cast_pos.mpr p.R_pos
  rw [div_mul_eq_div_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [div_le_iff₀ hR, mul_comm p.τ]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) p.τ_pos.le

omit hS in
/-- All coordinates of a finite set satisfying the same raw-time test. -/
private theorem raw_all_prob (t : Finset X) (E : Set (Option (Fin p.R))) :
    (P).probOf {rk | ∀ y ∈ t, (rk y).1 ∈ E} = (rawTimeDist p hKd).probOf E ^ t.card := by
  classical
  let A (y : X) : Set Ω := {rk | (rk y).1 ∈ E}
  have he : {rk : Ω | ∀ y ∈ t, (rk y).1 ∈ E} = ⋂ y ∈ t, A y := by ext; simp [A]
  rw [he]
  refine (prodDist_probOf_biInter_eq_prod_of_pairwiseDisjoint (coord G p hKd S) t A
    (fun y => {y}) ?_ ?_).trans (Finset.prod_eq_pow_card ?_)
  · intro y _ a b hab
    simp [A, hab y (Finset.mem_singleton_self _)]
  · intro a _ b _ hn
    simpa using hn
  · intro y _
    exact (prodDist_probOf_coord (coord G p hKd S) y {v | v.1 ∈ E}).trans
      (FinDist.prod_probOf_fst _ _ E)

omit [Fintype V] [DecidableRel G.Adj] hKd hS in
private theorem signal_raw_isSome {rk : Ω} {y : X} {f : H} {s : Fin p.R}
    (hs : Sig rk y f s) : (rk y).1.isSome := by
  rcases hs.2.2 with ⟨j,_,hw⟩ | hr
  · obtain ⟨_,_,_,hr,_⟩ := willing_implies_raw G hw
    simp [hr]
  · simp [hr]

omit [Fintype V] [DecidableRel G.Adj] hS hKd in
private theorem willing_selected_or_fails {rk : Ω} {y : X} {f : H} {s : Fin p.R}
    (hw : W rk y f s.val = true) : Sel rk y s ∨ ¬ Pass rk f y s := by
  classical
  by_cases hf : Pass rk f y s
  · obtain ⟨_, hy, _, hr, hk, hp⟩ := willing_implies_raw G hw
    refine Or.inl ⟨hy,hr,hk,fun g ha hm => ?_⟩
    by_cases hg : g = f
    · exact hg ▸ hf
    · exact hp g ha hm hg
  · exact Or.inr hf

theorem zProb_cycle_le (hpow : 2 * (p.K : ℝ)^4 ≤ (p.d D : ℝ)^3)
    (c : AltCycleFactor G (p.Q D) p.J) (hc : c.1 ⊆ S) {y : X} (hy : y ∈ c.1)
    {i : ℕ} (hi : i < p.R) : zProb G p D S y (.inr c) i ≤ 2 / (p.d D : ℝ) := by
  classical
  let A : Set Ω := {rk | (rk y).1 = some ⟨i,hi⟩}
  let B : Set Ω := {rk | ByRound rk i y}
  let C : Set Ω := {rk | ∀ z ∈ c.1, (rk z).1.isSome}
  have sub : {rk : Ω | Sig rk y (.inr c) ⟨i,hi⟩} ⊆ A ∪ (B ∪ C) := by
    intro rk hs
    rcases hs.2.2 with ⟨s,hsi,hw⟩ | hr
    · right
      rcases willing_selected_or_fails G p (s := s) hw with hsel | hf
      · exact Or.inl ⟨s,hsi,hsel⟩
      · right
        intro z hz
        by_cases he : z = y
        · subst z
          obtain ⟨_,_,_,hr,_⟩ := willing_implies_raw G hw
          simp [hr]
        · apply signal_raw_isSome G p (f := .inr c) (s := s)
          exact Classical.byContradiction fun hn => hf ⟨z,hz,he,hn⟩
    · exact Or.inl hr
  have hd : (0 : ℝ) < p.d D := Nat.cast_pos.mpr (p.K_pos.trans_le hKd)
  have hR : (0 : ℝ) < p.R := Nat.cast_pos.mpr p.R_pos
  have hk : (p.K : ℝ) / p.d D ≤ 1 := (div_le_one hd).2 (Nat.cast_le.mpr hKd)
  have hC : (P).probOf C ≤ (p.K / (p.d D : ℝ)) ^ 4 := by
    change (P).probOf {rk | ∀ z ∈ c.1, (rk z).1 ∈ {t : Option (Fin p.R) | t.isSome}} ≤ _
    rw [raw_all_prob G p hKd, rawTimeDist_probOf_isSome_eq_div]
    exact pow_le_pow_of_le_one (by positivity) hk (altCycleFactor_card_bounds G p c).1
  have h4 : (p.K / (p.d D : ℝ))^4 ≤ (1/2 : ℝ) / p.d D := by
    rw [div_pow, div_le_div_iff₀ (pow_pos hd 4) hd]
    nlinarith [mul_le_mul_of_nonneg_right hpow hd.le]
  have hμ : p.μ D ≤ (1/4 : ℝ) / p.d D := by
    rw [Params.μ, div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right p.K_div_R_le hd.le
  rw [← signalsOf_probOf_eq_zProb G p hKd hS (hc hy) (show meets G y (.inr c) from hy) hi]
  calc
    _ ≤ (P).probOf A + ((P).probOf B + (P).probOf C) :=
      ((P).probOf_mono sub).trans (((P).probOf_union_le ..).trans
        (add_le_add_right ((P).probOf_union_le B C) _))
    _ ≤ (1/4 : ℝ) / p.d D + (1 / p.d D + (1/2 : ℝ) / p.d D) := by
      exact add_le_add ((nibbleCondDist_probOf_raw_some G p hKd S y _).le.trans hμ)
        (add_le_add ((selectedBy_probOf_le G p hKd hS (hc hy) hi.le).trans
          (div_le_div_of_nonneg_right p.τ_lt_one.le hd.le)) (hC.trans h4))
    _ ≤ _ := by field_simp; norm_num

theorem passProb_cycle_ge (hd4 : 4 ≤ p.d D) (hpow : 2 * (p.K : ℝ)^4 ≤ (p.d D : ℝ)^3)
    (c : AltCycleFactor G (p.Q D) p.J) (hc : c.1 ⊆ S) {x : X} (hx : x ∈ c.1)
    {i : ℕ} (hi : i < p.R) :
    1 - (2 / (p.d D : ℝ)) ^ (c.1.card - 1) ≤ passProb G p D S (.inr c) x i ∧
    (2 / (p.d D : ℝ)) ^ (c.1.card - 1) ≤ 1 / 2 := by
  classical
  have hd : (4 : ℝ) ≤ p.d D := by exact_mod_cast hd4
  have ht : 2 / (p.d D : ℝ) ≤ 1/2 := (div_le_iff₀ (by linarith)).2 (by linarith)
  constructor
  · apply sub_le_sub_left
    change (∏ y ∈ c.1.erase x, zProb G p D S y (.inr c) i) ≤ _
    rw [← Finset.card_erase_of_mem hx, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun y _ => zProb_nonneg G p hKd hS hi y _)
      (fun y hy => zProb_cycle_le G p hKd hS hpow c hc (Finset.mem_of_mem_erase hy) hi)
  · have hlen := (altCycleFactor_card_bounds G p c).1
    calc
      _ ≤ (2 / (p.d D : ℝ)) ^ 1 := pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
      _ ≤ _ := by simpa using ht

omit hKd hS in
private theorem prob_exists_le {α ι : Type*} [Fintype α] (μ : FinDist α) (t : Finset ι)
    (E : ι → Set α) {b : ℝ} (hb : ∀ j ∈ t, μ.probOf (E j) ≤ b) :
    μ.probOf {ω | ∃ j ∈ t, ω ∈ E j} ≤ (t.card : ℝ) * b := by
  classical
  have he : {ω | ∃ j ∈ t, ω ∈ E j} = ⋃ j ∈ t, E j := by ext; simp
  rw [he]
  exact (μ.probOf_biUnion_le t E).trans ((Finset.sum_le_sum hb).trans_eq (by simp))

omit [Fintype V] [DecidableRel G.Adj] hKd hS in
/-- If the root is unmarked, the first unselected willing neighbor must have
another neighbor with the same raw time. Earlier willingness there would
contradict the choice of the first round. -/
private theorem resource_failure_cover {x : X} (r : Res G (p.Q D)) (i : Fin p.R)
    (t : Finset X) (ht : ∀ y, y ∈ t ↔ y ∈ S ∧ y ≠ x ∧ meets G (J := p.J) y (.inl r))
    {rk : Ω} (hf : ¬ Pass rk (.inl r) x i) :
    (∃ y ∈ t, (rk y).1 = some i) ∨ (∃ y ∈ t, ByRound rk i.val y) ∨
    (rk x).1.isSome ∨ ∃ s : Fin p.R, ∃ U ∈ t.powersetCard 2, ∀ z ∈ U, (rk z).1 = some s := by
  classical
  have witness {v : X} {s : Fin p.R} (hn : ¬ Pass rk (.inl r) v s) :
      ∃ y ∈ S, y ≠ v ∧ meets G (J := p.J) y (.inl r) ∧ Sig rk y (.inl r) s := by
    change ¬ (∀ y ∈ S, y ≠ v → meets G (J := p.J) y (.inl r) → ¬ _) at hn
    simp only [not_forall, not_not] at hn
    obtain ⟨y,hy,hn,hm,hs⟩ := hn
    exact ⟨y,hy,hn,hm,hs⟩
  obtain ⟨y,hy,hyx,hmy,hsy⟩ := witness hf
  have hyt := (ht y).2 ⟨hy,hyx,hmy⟩
  rcases hsy.2.2 with ⟨j,hji,hw⟩ | hr
  · let pred (n : ℕ) := ∃ z ∈ t, W rk z (.inl r) n = true
    have hex : ∃ n, pred n := ⟨j.val,y,hyt,hw⟩
    have hmin : Nat.find hex < i.val := (Nat.find_min' hex ⟨y,hyt,hw⟩).trans_lt hji
    let s : Fin p.R := ⟨Nat.find hex, hmin.trans i.isLt⟩
    obtain ⟨a,ha,hwa⟩ := Nat.find_spec hex
    rcases willing_selected_or_fails G p (s := s) hwa with hsel | hfail
    · exact Or.inr (Or.inl ⟨a,ha,s,hmin,hsel⟩)
    · obtain ⟨b,hb,hba,hmb,hsb⟩ := witness hfail
      by_cases hbx : b = x
      · subst b
        exact Or.inr (Or.inr (Or.inl (signal_raw_isSome G p hsb)))
      · have hbt := (ht b).2 ⟨hb,hbx,hmb⟩
        have hrb : (rk b).1 = some s := by
          rcases hsb.2.2 with ⟨k,hks,hwk⟩ | hraw
          · exact False.elim (Nat.find_min hex hks ⟨b,hbt,hwk⟩)
          · exact hraw
        obtain ⟨_,_,_,hra,_⟩ := willing_implies_raw G hwa
        refine Or.inr (Or.inr (Or.inr ⟨s,{b,a},Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩))
        · exact Finset.insert_subset hbt (Finset.singleton_subset_iff.mpr ha)
        · simp [hba]
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hrb
          · simpa [Finset.mem_singleton.mp hz] using hra
  · exact Or.inl ⟨y,hyt,hr⟩

omit hKd hS in
private theorem pairs_card_le {α : Type*} (t : Finset α) :
    ((t.powersetCard 2).card : ℝ) ≤ (t.card : ℝ)^2 / 2 := by
  rw [Finset.card_powersetCard, Nat.choose_two_right, le_div_iff₀ (by norm_num : (0:ℝ) < 2), sq]
  exact_mod_cast (Nat.div_mul_le_self (t.card * (t.card - 1)) 2).trans
    (Nat.mul_le_mul_left _ (Nat.sub_le ..))

theorem passProb_resource_ge
    (hsmall : (p.K : ℝ)^2 * (1 + p.ζ) ≤ (p.d D : ℝ) * (p.ξ / 8))
    {x : X} (hx : x ∈ S) (r : Res G (p.Q D)) (hm : meets G (J := p.J) x (.inl r))
    {i : ℕ} (hi : i < p.R) : p.ξ / 2 ≤ passProb G p D S (.inl r) x i := by
  classical
  let s : Fin p.R := ⟨i,hi⟩
  let t := S.filter fun y => y ≠ x ∧ meets G (J := p.J) y (.inl r)
  have ht (y : X) : y ∈ t ↔ y ∈ S ∧ y ≠ x ∧ meets G (J := p.J) y (.inl r) := Finset.mem_filter
  let A : Set Ω := {rk | ∃ y ∈ t, (rk y).1 = some s}
  let B : Set Ω := {rk | ∃ y ∈ t, ByRound rk i y}
  let C : Set Ω := {rk | (rk x).1.isSome}
  let tie (j : Fin p.R) : Set Ω :=
    {rk | ∃ U ∈ t.powersetCard 2, ∀ z ∈ U, (rk z).1 = some j}
  let E : Set Ω := ⋃ j, tie j
  have hfail : {rk : Ω | Pass rk (.inl r) x s}ᶜ ⊆ A ∪ (B ∪ (C ∪ E)) := by
    intro rk hn
    rcases resource_failure_cover G p r s t ht hn with h | h | h | ⟨j,hj⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j,hj⟩)))
  have hA : (P).probOf A ≤ t.card * p.μ D :=
    prob_exists_le (P) t (fun y => {rk | (rk y).1 = some s})
      (fun y _ => (nibbleCondDist_probOf_raw_some G p hKd S y s).le)
  have hB : (P).probOf B ≤ t.card * (p.τ / (p.d D : ℝ)) :=
    prob_exists_le (P) t (fun y => {rk | ByRound rk i y})
      (fun y hy => selectedBy_probOf_le G p hKd hS ((ht y).mp hy).1 hi.le)
  have htie (j : Fin p.R) : (P).probOf (tie j) ≤ ((t.powersetCard 2).card : ℝ) * (p.μ D)^2 := by
    apply prob_exists_le (P) _ (fun U => {rk | ∀ z ∈ U, (rk z).1 ∈ {u | u = some j}})
    intro U hU
    rw [raw_all_prob G p hKd, raw_some, (Finset.mem_powersetCard.mp hU).2]
  have hE : (P).probOf E ≤ (p.R : ℝ) * ((t.card : ℝ)^2 / 2 * (p.μ D)^2) := by
    have hu := prob_exists_le (P) Finset.univ tie (fun j _ => htie j)
    simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, true_and] at hu
    have he : E = {rk | ∃ j, rk ∈ tie j} := by ext; simp [E]
    rw [he]
    apply hu.trans
    gcongr
    exact pairs_card_le t
  have hd : (0 : ℝ) < p.d D := Nat.cast_pos.mpr (p.K_pos.trans_le hKd)
  have hR : (0 : ℝ) < p.R := Nat.cast_pos.mpr p.R_pos
  have hK : (1 : ℝ) ≤ p.K := by exact_mod_cast p.K_pos
  have hz := p.ζ_pos
  have hcard : (t.card : ℝ) ≤ (1 + p.ζ) * (p.d D : ℝ) := by
    apply le_trans _ (hS.res_cap r)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hys,_,hym⟩ := (ht y).mp hy
    apply Finset.mem_filter.mpr
    exact ⟨hys, by cases r <;> exact hym⟩
  have hC : (P).probOf C ≤ p.ξ / 8 := by
    rw [show (P).probOf C = _ from nibbleCondDist_probOf_raw_isSome G p hKd S x, div_le_iff₀ hd]
    calc
      (p.K : ℝ) ≤ (p.K : ℝ)^2 := by nlinarith
      _ ≤ (p.K : ℝ)^2 * (1 + p.ζ) := by nlinarith [mul_nonneg (sq_nonneg (p.K : ℝ)) hz.le]
      _ ≤ _ := by linarith
  have hA' : (P).probOf A ≤ (1 + p.ζ) * p.K / p.R := by
    apply hA.trans
    calc
      _ ≤ ((1 + p.ζ) * (p.d D : ℝ)) * p.μ D := mul_le_mul_of_nonneg_right hcard (p.μ_nonneg D)
      _ = _ := by unfold Params.μ; field_simp
  have hB' : (P).probOf B ≤ (1 + p.ζ) * p.τ := by
    apply hB.trans
    calc
      _ ≤ ((1 + p.ζ) * (p.d D : ℝ)) * (p.τ / (p.d D : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (div_nonneg p.τ_pos.le hd.le)
      _ = _ := by field_simp
  have hE' : (P).probOf E ≤ (1 + p.ζ)^2 * (p.K : ℝ)^2 / (2 * p.R) := by
    apply hE.trans
    calc
      _ ≤ (p.R : ℝ) * (((1 + p.ζ) * (p.d D : ℝ))^2 / 2 * (p.μ D)^2) := by gcongr
      _ = _ := by unfold Params.μ; field_simp
  have hh : Sum.inl r ∈ activeFactorsAt (J := p.J) G S x := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, trivial, hm⟩
  have hf := (P).probOf_mono hfail
  rw [(P).probOf_compl, show (P).probOf {rk | Pass rk (.inl r) x s} = _ from
    factorPassesOf_probOf_eq_passProb G p hKd hS hx hh hi] at hf
  have hcap : (1 + p.ζ) * p.τ + p.ξ / 4 + p.ξ / 8 ≤ 1 - p.ξ / 2 := by
    unfold Params.ζ Params.τ
    nlinarith [sq_nonneg p.ξ]
  linarith [(P).probOf_union_le A (B ∪ (C ∪ E)), (P).probOf_union_le B (C ∪ E),
    (P).probOf_union_le C E, p.R_tie_ineq]

theorem bProb_ge_cStar (hd4 : 4 ≤ p.d D)
    (hsmall : (p.K : ℝ)^2 * (1 + p.ζ) ≤ (p.d D : ℝ) * (p.ξ / 8))
    (hpow : 2 * (p.K : ℝ)^4 ≤ (p.d D : ℝ)^3)
    {x : X} (hx : x ∈ S) {i : ℕ} (hi : i < p.R) : p.cStar ≤ bProb G p D S i x := by
  classical
  let Rset := Finset.univ.filter fun r : Res G (p.Q D) => meets G (J := ∅) x (.inl r)
  let Cset := Finset.univ.filter fun c : AltCycleFactor G (p.Q D) p.J => c.1 ⊆ S ∧ x ∈ c.1
  let weight (c : AltCycleFactor G (p.Q D) p.J) := (2 / (p.d D : ℝ)) ^ (c.1.card - 1)
  have hfac : activeFactorsAt (J := p.J) G S x = Rset.disjSum Cset := by
    ext f
    unfold activeFactorsAt
    cases f with
    | inl r =>
      rw [Finset.inl_mem_disjSum, Finset.mem_filter, show r ∈ Rset ↔ _ from Finset.mem_filter]
      cases r <;> simp only [factorActive, Finset.mem_univ, true_and] <;> rfl
    | inr c =>
      rw [Finset.inr_mem_disjSum, Finset.mem_filter, show c ∈ Cset ↔ _ from Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, factorActive, meets]
  have hr : (p.ξ / 2)^3 ≤ ∏ r ∈ Rset, passProb G p D S (.inl r) x i := by
    have hbase : 0 ≤ p.ξ / 2 := by linarith [p.ξ_pos]
    calc
      _ ≤ (p.ξ / 2)^Rset.card := pow_le_pow_of_le_one hbase (by linarith [p.ξ_lt_one_eighth])
        (res_at_assign_card_le_three G x)
      _ = ∏ _r ∈ Rset, p.ξ / 2 := (Finset.prod_const _).symm
      _ ≤ _ := by
        apply Finset.prod_le_prod₀ (fun _ _ => hbase)
        intro r hr
        apply passProb_resource_ge G p hKd hS hsmall hx r _ hi
        have hm := (Finset.mem_filter.mp hr).2
        cases r <;> exact hm
  have hw (c) (hc : c ∈ Cset) :
      1 - weight c ≤ passProb G p D S (.inr c) x i ∧ weight c ≤ 1 / 2 := by
    obtain ⟨hsub,hmem⟩ := (Finset.mem_filter.mp hc).2
    exact passProb_cycle_ge G p hKd hS hd4 hpow c hsub hmem hi
  have hs : ∑ c ∈ Cset, weight c ≤ 4 * ∑ j ∈ p.J, (2 : ℝ) ^ (j - 1) := by
    let size := fun c : AltCycleFactor G (p.Q D) p.J => c.1.card
    have maps (c) (_ : c ∈ Cset) : size c ∈ p.J := altCycleFactor_card_mem_J G p c
    rw [← Finset.sum_fiberwise_of_maps_to maps, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    let U := Cset.filter fun c => size c = j
    have hcard : U.card = cycDegree G p.J S j x := by
      unfold cycDegree
      apply congrArg Finset.card
      ext c
      change (c ∈ Cset.filter (fun c => size c = j)) ↔ _
      rw [Finset.mem_filter, show c ∈ Cset ↔ _ from Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, size]
      tauto
    have hd : (0 : ℝ) < p.d D := Nat.cast_pos.mpr (p.K_pos.trans_le hKd)
    calc
      _ = ∑ _c ∈ U, (2 / (p.d D : ℝ)) ^ (j - 1) := by
        apply Finset.sum_congr rfl
        intro c hc
        exact congrArg (fun n : ℕ => (2 / (p.d D : ℝ)) ^ (n - 1)) (Finset.mem_filter.mp hc).2
      _ = (cycDegree G p.J S j x : ℝ) * (2 / (p.d D : ℝ)) ^ (j - 1) := by simp [hcard]
      _ ≤ (4 * (p.d D : ℝ) ^ (j - 1)) * (2 / (p.d D : ℝ)) ^ (j - 1) :=
        mul_le_mul_of_nonneg_right (hS.cyc_cap x hx j hj) (by positivity)
      _ = _ := by rw [div_pow]; field_simp
  have hc : Real.exp (-8 * ∑ j ∈ p.J, (2 : ℝ) ^ (j - 1)) ≤
      ∏ c ∈ Cset, passProb G p D S (.inr c) x i := by
    calc
      _ ≤ Real.exp (-2 * ∑ c ∈ Cset, weight c) := Real.exp_le_exp.mpr (by linarith)
      _ ≤ ∏ c ∈ Cset, (1 - weight c) := exp_neg_two_mul_sum_le_prod_one_sub Cset
        (fun c _ => by dsimp [weight]; positivity) (fun c hc => (hw c hc).2)
      _ ≤ _ := Finset.prod_le_prod₀ (fun c hc => by linarith [(hw c hc).2]) (fun c hc => (hw c hc).1)
  change _ ≤ ∏ f ∈ activeFactorsAt G S x, passProb G p D S f x i
  rw [hfac, Finset.prod_disjSum]
  exact mul_le_mul hr hc (Real.exp_pos _).le (le_trans (pow_nonneg (by linarith [p.ξ_pos]) 3) hr)

omit hKd hS in
theorem aProb_eq_div_of_cStar_le {i : ℕ} {x : X} (hb : p.cStar ≤ bProb G p D S i x) :
    aProb G p D S i x = p.τ / ((p.K : ℝ) * bProb G p D S i x) := by
  have hpos := p.cStar_pos.trans_le hb
  have hden : 1 ≤ (p.K : ℝ) * bProb G p D S i x :=
    p.one_le_K_mul_cStar.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  have hdiv := (div_le_one (zero_lt_one.trans_le hden)).2 (p.τ_lt_one.le.trans hden)
  change max 0 (if bProb G p D S i x = 0 then 1 else min 1 (p.τ / ((p.K : ℝ) * bProb G p D S i x))) = _
  rw [ite_eq_right hpos.ne', min_eq_right hdiv, max_eq_right]
  exact div_nonneg p.τ_pos.le (zero_le_one.trans hden)

theorem selectedAt_probOf_eq_tau {x : X} (hx : x ∈ S) (s : Fin p.R)
    (hb : p.cStar ≤ bProb G p D S s.val x) :
    (P).probOf {rk | Sel rk x s} = p.τ / ((p.R : ℝ) * p.d D) := by
  rw [selectedAt_probOf_eq G p hKd hS hx s.isLt, aProb_eq_div_of_cStar_le G p hb]
  have hK : (0 : ℝ) < p.K := Nat.cast_pos.mpr p.K_pos
  have hpos := p.cStar_pos.trans_le hb
  unfold Params.μ
  field_simp

theorem selectedBy_probOf_eq {x : X} (hx : x ∈ S) {k : ℕ} (hk : k ≤ p.R)
    (hb : ∀ j < k, p.cStar ≤ bProb G p D S j x) :
    (P).probOf {rk | ByRound rk k x} = p.τAt k / (p.d D : ℝ) := by
  rw [selectedBy_sum G p hKd x hk]
  calc
    _ = ∑ _j : Fin k, p.τ / ((p.R : ℝ) * p.d D) := Finset.sum_congr rfl fun j _ =>
      selectedAt_probOf_eq_tau G p hKd hS hx (j.castLE hk) (hb j.val j.isLt)
    _ = _ := by simp [Params.τAt, div_mul_eq_div_div, mul_div_assoc]

theorem blank_probOf_eq (e : G.edgeSet) {k : ℕ} (hk : k ≤ p.R)
    (hb : ∀ x ∈ listsAtJob G S e, ∀ j < k, p.cStar ≤ bProb G p D S j x) :
    (P).probOf {rk | partialColoringAt G p.J S (fun z => (rk z).1) (fun z => (rk z).2) k e = none} =
      1 - ((listsAtJob G S e).card : ℝ) * p.τAt k / (p.d D : ℝ) := by
  classical
  let t := listsAtJob G S e
  let A (x : X) : Set Ω := {rk | ByRound rk k x}
  have he : {rk : Ω | partialColoringAt G p.J S (fun z => (rk z).1) (fun z => (rk z).2) k e = none} =
      (⋃ x ∈ t, A x)ᶜ := by
    ext rk
    let φ := partialColoringAt G p.J S (fun z => (rk z).1) (fun z => (rk z).2) k e
    have hφ (c : Fin (p.Q D)) : φ = some c ↔ ByRound rk k (e,c) :=
      partialColoringAt_eq_some_iff G p.J S _ _ k e c
    change φ = none ↔ _
    simp only [Set.mem_compl_iff, Set.mem_iUnion]
    constructor
    · rintro hnone ⟨⟨a,c⟩,hm,hs⟩
      obtain rfl : a = e := (Finset.mem_filter.mp hm).2
      exact Option.some_ne_none c (((hφ c).2 hs).symm.trans hnone)
    · intro hn
      cases heq : φ with
      | none => rfl
      | some c =>
        have hs := (hφ c).1 heq
        obtain ⟨s,_,hsel⟩ := hs
        exact False.elim (hn ⟨(e,c),Finset.mem_filter.mpr ⟨hsel.1,rfl⟩,
          (hφ c).1 heq⟩)
  rw [he, (P).probOf_compl, probOf_disjoint_union]
  · congr 1
    calc
      _ = ∑ _x ∈ t, p.τAt k / (p.d D : ℝ) := Finset.sum_congr rfl fun x hx =>
        selectedBy_probOf_eq G p hKd hS (Finset.mem_filter.mp hx).1 hk (hb x hx)
      _ = _ := by simp [mul_div_assoc, t]
  · intro x hx y hy hn
    apply Set.disjoint_left.mpr
    intro rk hs ht
    exact selectedBy_unique_at_resource G (show ByRound rk k x from hs) (show ByRound rk k y from ht)
      hn (.inl e) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

end Graph

universe u

/-- One degree threshold works for every finite vertex type and every pruned set. -/
theorem lemma_marginal_gen (p : Params) :
    ∃ D₂ : ℕ, ∀ D : ℕ, D₂ ≤ D → ∀ (hKd : p.K ≤ p.d D),
      ∀ {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (S : Finset (Assign G (p.Q D))), IsPrunedGraph G p D S →
        (∀ x ∈ S, ∀ i < p.R, p.cStar ≤ bProb G p D S i x) ∧
        (∀ x ∈ S, ∀ f : Factor G (p.Q D) p.J, ∀ i < p.R,
          (nibbleCondDist G p hKd S).probOf
            {rk | willing G S (fun y => (rk y).1) (fun y => (rk y).2) x f i = true} =
            wProb G p D S x f i) ∧
        (∀ x ∈ S, ∀ i ≤ p.R,
          (nibbleCondDist G p hKd S).probOf
            {rk | selectedBy G p.J S (fun y => (rk y).1) (fun y => (rk y).2) i x} =
            p.τAt i / (p.d D : ℝ)) ∧
        (∀ e : G.edgeSet, ∀ i ≤ p.R,
          (nibbleCondDist G p hKd S).probOf
            {rk | partialColoringAt G p.J S (fun y => (rk y).1) (fun y => (rk y).2) i e = none} =
            1 - ((listsAtJob G S e).card : ℝ) * p.τAt i / (p.d D : ℝ)) := by
  let m := ⌈(p.K : ℝ)^2 * (1 + p.ζ) / (p.ξ / 8)⌉₊
  obtain ⟨D₂, hD₂⟩ := exists_D_d_ge p (max 4 (max m (2 * p.K^4)))
  refine ⟨D₂, ?_⟩
  intro D hD hKd V _ _ G _ S hS
  obtain ⟨hd4, hd⟩ := max_le_iff.mp (hD₂ D hD)
  obtain ⟨hm, hk⟩ := max_le_iff.mp hd
  have hsmall : (p.K : ℝ)^2 * (1 + p.ζ) ≤ (p.d D : ℝ) * (p.ξ / 8) :=
    (div_le_iff₀ (by linarith [p.ξ_pos])).mp (Nat.ceil_le.mp hm)
  have hpow : 2 * (p.K : ℝ)^4 ≤ (p.d D : ℝ)^3 := by
    have hk' : 2 * (p.K : ℝ)^4 ≤ (p.d D : ℝ) := by exact_mod_cast hk
    have hone : (1 : ℝ) ≤ p.d D := by exact_mod_cast (by omega : 1 ≤ p.d D)
    exact hk'.trans (by simpa using pow_le_pow_right₀ hone (by decide : 1 ≤ 3))
  have hb := fun x (hx : x ∈ S) i (hi : i < p.R) =>
    bProb_ge_cStar G p hKd hS hd4 hsmall hpow hx hi
  refine ⟨hb, fun x _ f i hi => willing_probOf_eq_wProb G p hKd hS hi x f, ?_, ?_⟩
  · intro x hx k hkR
    exact selectedBy_probOf_eq G p hKd hS hx hkR (fun j hj => hb x hx j (hj.trans_le hkR))
  · intro e k hkR
    exact blank_probOf_eq G p hKd hS e hkR (fun x hx j hj =>
      hb x (Finset.mem_filter.mp hx).1 j (hj.trans_le hkR))

theorem lemma_marginal (p : Params) :
    ∃ D₂ : ℕ, ∀ D : ℕ, D₂ ≤ D → ∀ (hKd : p.K ≤ p.d D),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (S : Finset (Assign G (p.Q D))), IsPrunedGraph G p D S →
        (∀ x ∈ S, ∀ i < p.R, p.cStar ≤ bProb G p D S i x) ∧
        (∀ x ∈ S, ∀ f : Factor G (p.Q D) p.J, ∀ i < p.R,
          (nibbleCondDist G p hKd S).probOf
            {rk | willing G S (fun y => (rk y).1) (fun y => (rk y).2) x f i = true} =
            wProb G p D S x f i) ∧
        (∀ x ∈ S, ∀ i ≤ p.R,
          (nibbleCondDist G p hKd S).probOf
            {rk | selectedBy G p.J S (fun y => (rk y).1) (fun y => (rk y).2) i x} =
            p.τAt i / (p.d D : ℝ)) ∧
        (∀ e : G.edgeSet, ∀ i ≤ p.R,
          (nibbleCondDist G p hKd S).probOf
            {rk | partialColoringAt G p.J S (fun y => (rk y).1) (fun y => (rk y).2) i e = none} =
            1 - ((listsAtJob G S e).card : ℝ) * p.τAt i / (p.d D : ℝ)) := by
  obtain ⟨D₂, hD₂⟩ := lemma_marginal_gen.{0} p
  exact ⟨D₂, fun D hD hKd _ G _ S hS => hD₂ D hD hKd G S hS⟩

end AECC.TreeNibble
