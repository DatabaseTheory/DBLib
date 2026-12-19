/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.Route
import DBLib.Polymatroid.IntegralSolution
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A sparse flow for a family of routes. Each use of a source term
moves weight from its condition to the condition of the next
term, or to the destination. We keep one coordinate per source
term and one per vertex except the destination. A basic solution
preserves the uses and the balances. Cancelling cycles can only
decrease the uses.

Key declarations:

* `Polymatroid.RouteEdge`
* `Polymatroid.IsUnitRoutable.exists_sparse_flow`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

/-- A source term, given by its condition and target, and the set reached after using it. -/
public abbrev RouteEdge (V : Type*) := (Finset V × Finset V) × Finset V

/-- The set from which a transition uses its source term, with `T` always available. -/
@[expose] public def RouteEdge.tail (T : Finset V) (e : RouteEdge V) := T ∪ e.1.1

/-- Unit mass at a single index. -/
@[expose] public def routeMass {ι : Type*} [DecidableEq ι] (a i : ι) : ℝ :=
  if a = i then 1 else 0

/-- The amount of a source term used by the flow. -/
@[expose] public noncomputable def routeUse (E : Finset (RouteEdge V)) (f : RouteEdge V → ℝ)
    (p : Finset V × Finset V) := ∑ e ∈ E, f e * routeMass e.1 p

/-- Every nonempty subset has a transition with no predecessor in that subset. -/
@[expose] public def RouteAcyclic (T : Finset V) (E : Finset (RouteEdge V)) : Prop :=
  ∀ C ⊆ E, C.Nonempty → ∃ e ∈ C, ∀ d ∈ C, d.2 ≠ RouteEdge.tail T e

private def entry (T Z : Finset V) : List (CondTerm V) → Finset V
  | [] => T ∪ Z
  | s :: _ => T ∪ s.given

private def edges (T Z : Finset V) : List (CondTerm V) → List (RouteEdge V)
  | [] => []
  | s :: r => ((s.given, s.target), entry T Z r) :: edges T Z r

private theorem entry_subset {T S Z : Finset V} {r : List (CondTerm V)}
    (hr : IsRoute T S r Z) (hTS : T ⊆ S) : entry T Z r ⊆ S := by
  cases r with
  | nil => exact Finset.union_subset hTS hr
  | cons s r => exact Finset.union_subset hTS hr.1

private theorem edge_valid {T S Z : Finset V} {r : List (CondTerm V)}
    (hr : IsRoute T S r Z) {e : RouteEdge V} (he : e ∈ edges T Z r) :
    T ⊆ e.2 ∧ e.2 ⊆ RouteEdge.tail T e ∪ e.1.2 := by
  induction r generalizing S with
  | nil => exact absurd he (List.not_mem_nil)
  | cons s r ih =>
    rcases List.mem_cons.mp he with rfl | h
    · refine ⟨?_, entry_subset hr.2 (Finset.subset_union_left.trans Finset.subset_union_left)⟩
      change T ⊆ entry T Z r
      cases r <;> exact Finset.subset_union_left
    · exact ih hr.2 h

variable [Fintype V]

private theorem edge_sum (T Z : Finset V) (r : List (CondTerm V)) (g : RouteEdge V → ℝ) :
    ∑ e, ((edges T Z r).count e : ℝ) * g e = ((edges T Z r).map g).sum := by
  induction edges T Z r with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih, List.map_cons,
      List.sum_cons, beq_iff_eq, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact add_comm _ _

omit [Fintype V] in
private theorem edge_use (T Z : Finset V) (r : List (CondTerm V)) (p : Finset V × Finset V) :
    ((edges T Z r).map fun e => routeMass e.1 p).sum = (r.count ⟨p.1, p.2⟩ : ℝ) := by
  obtain ⟨A, B⟩ := p
  induction r with
  | nil => simp [edges]
  | cons s r ih =>
    obtain ⟨X, Y⟩ := s
    simp only [edges, List.map_cons, List.sum_cons, ih]
    simp only [List.count_cons, beq_iff_eq,
      Nat.cast_add, apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, routeMass,
      Prod.mk.injEq, CondTerm.mk.injEq]
    exact add_comm _ _

omit [Fintype V] in
private theorem edge_balance (T Z : Finset V) (r : List (CondTerm V)) (U : Finset V) :
    ((edges T Z r).map fun e => routeMass (RouteEdge.tail T e) U - routeMass e.2 U).sum =
      routeMass (entry T Z r) U - routeMass (T ∪ Z) U := by
  induction r with
  | nil => simp [edges, entry]
  | cons s r ih =>
    simp only [edges, List.map_cons, List.sum_cons, ih]
    simp only [RouteEdge.tail, entry]
    ring

private theorem mass_nonneg {ι : Type*} [DecidableEq ι] (a i : ι) : 0 ≤ routeMass a i := by
  unfold routeMass
  split <;> simp

/- Add the transitions of all routes, counting repeated occurrences. -/
private theorem IsUnitRoutable.exists_flow {w : Finset V → Finset V → ℝ} {T Z : Finset V}
    (h : IsUnitRoutable w T Z) :
    ∃ f : RouteEdge V → ℝ, (∀ e, 0 ≤ f e) ∧
      (∀ e, f e ≠ 0 → T ⊆ e.2 ∧ e.2 ⊆ RouteEdge.tail T e ∪ e.1.2) ∧
      (∀ p, routeUse Finset.univ f p ≤ w p.1 p.2) ∧
      ∀ U, ∑ e, f e * (routeMass (RouteEdge.tail T e) U - routeMass e.2 U) =
        routeMass T U - routeMass (T ∪ Z) U := by
  obtain ⟨R, a, hR, ha, hw⟩ := h
  let f := fun e => ∑ r ∈ R, a r * ((edges T Z r).count e : ℝ)
  have hsum : ∀ g : RouteEdge V → ℝ, ∑ e, f e * g e =
      ∑ r ∈ R, a r * ((edges T Z r).map g).sum := by
    intro g
    simp only [f, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, edge_sum]
  refine ⟨f, fun e => Finset.sum_nonneg fun r hr =>
    mul_nonneg (hR r hr).2 (Nat.cast_nonneg _), ?_, ?_, ?_⟩
  · intro e he
    by_contra hbad
    apply he
    refine Finset.sum_eq_zero fun r hr => ?_
    have hn : e ∉ edges T Z r := fun hm => hbad (edge_valid (hR r hr).1 hm)
    rw [List.count_eq_zero_of_not_mem hn, Nat.cast_zero, mul_zero]
  · intro p
    rw [routeUse, hsum]
    simp only [edge_use]
    exact hw _ _
  · intro U
    rw [hsum]
    have hentry : ∀ r ∈ R, entry T Z r = T := by
      intro r hr
      apply Finset.Subset.antisymm (entry_subset (hR r hr).1 (Finset.Subset.refl _))
      cases r <;> exact Finset.subset_union_left
    simp only [edge_balance]
    rw [← one_mul (routeMass T U - _), ← ha, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r hr => by rw [hentry r hr]

/- A basic solution needs only the coordinates that occur in a nonzero column. -/
private theorem sparse_sum {ι κ : Type*} [Fintype ι] (v : ι → κ → ℝ) (s : Finset κ)
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hs : ∀ i, x i ≠ 0 → ∀ j ∉ s, v i j = 0) :
    ∃ (E : Finset ι) (y : ι → ℝ), E.card ≤ s.card ∧ (∀ i ∈ E, 0 < y i ∧ x i ≠ 0) ∧
      ∀ j, ∑ i ∈ E, y i * v i j = ∑ i, x i * v i j := by
  classical
  obtain ⟨y, hy, heq, hind, hz⟩ :=
    exists_basic_solution (fun i (j : s) => v i j.val) hx
  let E := Finset.univ.filter fun i => y i ≠ 0
  have hE : ∀ i ∈ E, 0 < y i ∧ x i ≠ 0 := by
    intro i hi
    have hn := (Finset.mem_filter.mp hi).2
    exact ⟨(hy i).lt_of_ne' hn, fun h => hn (hz i h)⟩
  refine ⟨E, y, (card_support_le_of_linearIndepOn hind).trans_eq (Fintype.card_coe s), hE, ?_⟩
  intro j
  by_cases hj : j ∈ s
  · have h := congrFun heq ⟨j, hj⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    refine Eq.trans ?_ h
    refine Finset.sum_subset (Finset.subset_univ _) fun i hi hn => ?_
    have h0 : y i = 0 := by_contra fun h => hn (Finset.mem_filter.mpr ⟨hi, h⟩)
    rw [h0, zero_mul]
  · rw [Finset.sum_eq_zero (s := E) fun i hi => by rw [hs i (hE i hi).2 j hj, mul_zero]]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : x i = 0
    · rw [h, zero_mul]
    · rw [hs i h j hj, mul_zero]

/- The balances sum to zero, so we can omit the destination coordinate. -/
private theorem balance_sum (T : Finset V) (E : Finset (RouteEdge V)) (f : RouteEdge V → ℝ) :
    ∑ U, ∑ e ∈ E, f e * (routeMass (RouteEdge.tail T e) U - routeMass e.2 U) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  simp [routeMass]

private theorem IsUnitRoutable.exists_few_edges {w : Finset V → Finset V → ℝ} {T Z : Finset V}
    (h : IsUnitRoutable w T Z) :
    ∃ (E : Finset (RouteEdge V)) (f : RouteEdge V → ℝ),
      E.card ≤ 2 * (Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card ∧
      (∀ e ∈ E, 0 < f e ∧ T ⊆ e.2 ∧ e.2 ⊆ RouteEdge.tail T e ∪ e.1.2) ∧
      (∀ p, routeUse E f p ≤ w p.1 p.2) ∧
      ∀ U, ∑ e ∈ E, f e * (routeMass (RouteEdge.tail T e) U - routeMass e.2 U) =
        routeMass T U - routeMass (T ∪ Z) U := by
  classical
  obtain ⟨x, hx, hv, hw, hb⟩ := h.exists_flow
  let K := Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0
  let N := K.image fun p => T ∪ p.1
  have hK : ∀ e, x e ≠ 0 → e.1 ∈ K := by
    intro e he
    have hle := (Finset.single_le_sum (f := fun d => x d * routeMass d.1 e.1)
      (fun d _ => mul_nonneg (hx d) (mass_nonneg _ _)) (Finset.mem_univ e)).trans (hw e.1)
    rw [routeMass, ite_eq_left rfl, mul_one] at hle
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hx e).lt_of_ne' he |>.trans_le hle).ne'⟩
  have htail : ∀ e, x e ≠ 0 → RouteEdge.tail T e ∈ N := fun e he =>
    Finset.mem_image_of_mem (fun p => T ∪ p.1) (hK e he)
  -- Outside N only the destination can receive weight.
  have hhead : ∀ e, x e ≠ 0 → e.2 ≠ T ∪ Z → e.2 ∈ N := by
    intro e he hne
    by_contra hn
    have hzero : ∑ d, x d * routeMass (RouteEdge.tail T d) e.2 = 0 := by
      refine Finset.sum_eq_zero fun d _ => ?_
      by_cases hd : x d = 0
      · rw [hd, zero_mul]
      · rw [routeMass, ite_eq_right (show RouteEdge.tail T d ≠ e.2 from
          fun h => hn (h ▸ htail d hd)), mul_zero]
    have hle := Finset.single_le_sum (f := fun d => x d * routeMass d.2 e.2)
      (fun d _ => mul_nonneg (hx d) (mass_nonneg _ _)) (Finset.mem_univ e)
    simp only [show routeMass e.2 e.2 = 1 from ite_eq_left rfl, mul_one] at hle
    have heq := hb e.2
    simp only [mul_sub, Finset.sum_sub_distrib, hzero,
      show routeMass (T ∪ Z) e.2 = 0 from ite_eq_right (Ne.symm hne)] at heq
    linarith [(hx e).lt_of_ne' he, mass_nonneg T e.2]
  let v : RouteEdge V → (Finset V × Finset V) ⊕ Finset V → ℝ := fun e =>
    Sum.elim (routeMass e.1) (fun U => if U = T ∪ Z then 0 else
      routeMass (RouteEdge.tail T e) U - routeMass e.2 U)
  have hs : ∀ e, x e ≠ 0 → ∀ j ∉ K.disjSum N, v e j = 0 := by
    intro e he j hj
    cases j with
    | inl p =>
      simp only [Finset.inl_mem_disjSum] at hj
      exact ite_eq_right (fun h : e.1 = p => hj (h ▸ hK e he))
    | inr U =>
      simp only [Finset.inr_mem_disjSum] at hj
      change (if U = T ∪ Z then (0 : ℝ) else
        routeMass (RouteEdge.tail T e) U - routeMass e.2 U) = 0
      split
      · rfl
      rename_i hU
      rw [routeMass, ite_eq_right (show RouteEdge.tail T e ≠ U from fun h => hj (h ▸ htail e he)),
        routeMass, ite_eq_right (show e.2 ≠ U from fun h => hj (h ▸ hhead e he (h ▸ hU))), sub_zero]
  obtain ⟨E, f, hcard, hE, heq⟩ := sparse_sum v _ hx hs
  let balance := fun (S : Finset (RouteEdge V)) (g : RouteEdge V → ℝ) (U : Finset V) =>
    ∑ e ∈ S, g e * (routeMass (RouteEdge.tail T e) U - routeMass e.2 U)
  have hbal : ∀ U, U ≠ T ∪ Z → balance E f U = balance Finset.univ x U := by
    intro U hU
    have h := heq (.inr U)
    simp only [v, Sum.elim_inr, ite_eq_right hU] at h
    exact h
  refine ⟨E, f, hcard.trans ?_, fun e he => ⟨(hE e he).1, hv e (hE e he).2⟩,
    fun p => (heq (.inl p)).trans_le (hw p), fun U => Eq.trans ?_ (hb U)⟩
  · rw [Finset.card_disjSum, two_mul]
    exact Nat.add_le_add_left Finset.card_image_le _
  by_cases hU : U = T ∪ Z
  · have hsum : ∑ D ∈ Finset.univ.erase U, balance E f D =
        ∑ D ∈ Finset.univ.erase U, balance Finset.univ x D :=
      Finset.sum_congr rfl fun D hD => hbal D (hU ▸ (Finset.mem_erase.mp hD).1)
    have htotal : ∑ D, balance E f D = ∑ D, balance Finset.univ x D :=
      (balance_sum T E f).trans (balance_sum T Finset.univ x).symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ U),
      ← Finset.add_sum_erase _ (balance Finset.univ x) (Finset.mem_univ U), hsum] at htotal
    exact add_right_cancel htotal
  · exact hbal U hU

omit [Fintype V] in
/- If every edge has a predecessor, a smallest nonempty set closed under a choice
of predecessors is permuted by that choice. Its total balance is zero. -/
private theorem exists_cycle {T : Finset V} {E : Finset (RouteEdge V)}
    (h : ¬ RouteAcyclic T E) :
    ∃ C ⊆ E, C.Nonempty ∧
      ∀ U, ∑ e ∈ C, (routeMass (RouteEdge.tail T e) U - routeMass e.2 U) = 0 := by
  classical
  unfold RouteAcyclic at h
  push Not at h
  obtain ⟨S, hS, hne, hpred⟩ := h
  choose! p hp heq using hpred
  let F := S.powerset.filter fun C => C.Nonempty ∧ C.image p ⊆ C
  have hF : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),
    hne, Finset.image_subset_iff.mpr hp⟩
  obtain ⟨C, hC, hmin⟩ := F.exists_min_image Finset.card ⟨S, hF⟩
  obtain ⟨hCS, hneC, hsub⟩ := Finset.mem_filter.mp hC
  have hCS' := Finset.mem_powerset.mp hCS
  have him : C.image p ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub.trans hCS'),
    hneC.image _, Finset.image_mono p hsub⟩
  have hequal := Finset.eq_of_subset_of_card_le hsub (hmin _ him)
  have hinj := Finset.card_image_iff.mp (congrArg Finset.card hequal)
  refine ⟨C, hCS'.trans hS, hneC, fun U => ?_⟩
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  calc
    _ = ∑ e ∈ C.image p, routeMass e.2 U := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun e hmem => by rw [heq e (hCS' hmem)]
    _ = _ := by rw [hequal]

omit [Fintype V] in
private theorem cancel_cycles (T : Finset V) (E : Finset (RouteEdge V)) (x : RouteEdge V → ℝ)
    (hx : ∀ e ∈ E, 0 < x e) :
    ∃ (S : Finset (RouteEdge V)) (f : RouteEdge V → ℝ), S ⊆ E ∧ RouteAcyclic T S ∧
      (∀ e ∈ S, 0 < f e ∧ f e ≤ x e) ∧
      ∀ U, ∑ e ∈ S, f e * (routeMass (RouteEdge.tail T e) U - routeMass e.2 U) =
        ∑ e ∈ E, x e * (routeMass (RouteEdge.tail T e) U - routeMass e.2 U) := by
  classical
  induction E using Finset.strongInductionOn generalizing x with
  | _ E ih =>
  by_cases h : RouteAcyclic T E
  · exact ⟨E, x, Finset.Subset.refl E, h, fun e he => ⟨hx e he, le_rfl⟩, fun _ => rfl⟩
  obtain ⟨C, hC, hne, hzero⟩ := exists_cycle h
  obtain ⟨a, ha, hmin⟩ := C.exists_min_image x hne
  let y := fun e => x e - if e ∈ C then x a else 0
  have hy : ∀ e ∈ E, 0 ≤ y e ∧ y e ≤ x e := by
    intro e he
    by_cases hc : e ∈ C
    · rw [show y e = x e - x a from by simp [y, hc]]
      exact ⟨sub_nonneg.mpr (hmin _ hc), sub_le_self _ (hx a (hC ha)).le⟩
    · simpa [y, hc] using (hx e he).le
  let D := E.filter fun e => 0 < y e
  have hDE : D ⊂ E := by
    refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    have hpos := (Finset.mem_filter.mp (hsub (hC ha))).2
    simp [y, ha] at hpos
  obtain ⟨S, f, hS, hacyc, hf, hb⟩ := ih D hDE y fun e he => (Finset.mem_filter.mp he).2
  refine ⟨S, f, hS.trans hDE.1, hacyc, fun e he =>
    ⟨(hf e he).1, (hf e he).2.trans (hy e (hDE.1 (hS he))).2⟩, fun U => (hb U).trans ?_⟩
  let g := fun e : RouteEdge V => routeMass (RouteEdge.tail T e) U - routeMass e.2 U
  have hall : ∑ e ∈ D, y e * g e = ∑ e ∈ E, y e * g e := by
    refine Finset.sum_subset hDE.1 fun e he hn => ?_
    have hz : y e = 0 := le_antisymm
      (not_lt.mp fun hpos => hn (Finset.mem_filter.mpr ⟨he, hpos⟩)) (hy e he).1
    rw [hz, zero_mul]
  rw [hall]
  simp only [y, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr hC, ← Finset.mul_sum, g, hzero U, mul_zero, sub_zero]

/--
A unit routing can be realized by an acyclic flow with at most
`2 * k` positive transitions, where `k` counts the positive
source terms. A transition using `h(Y | X)` starts at `T ∪ X` and
ends at some `D` with `T ⊆ D ⊆ T ∪ X ∪ Y`.
-/
public theorem IsUnitRoutable.exists_sparse_flow {w : Finset V → Finset V → ℝ} {T Z : Finset V}
    (h : IsUnitRoutable w T Z) :
    ∃ (E : Finset (RouteEdge V)) (f : RouteEdge V → ℝ),
      E.card ≤ 2 * (Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card ∧
      RouteAcyclic T E ∧ (∀ e ∈ E, 0 < f e ∧ T ⊆ e.2 ∧ e.2 ⊆ RouteEdge.tail T e ∪ e.1.2) ∧
      (∀ p, routeUse E f p ≤ w p.1 p.2) ∧
      ∀ U, ∑ e ∈ E, f e * (routeMass (RouteEdge.tail T e) U - routeMass e.2 U) =
        routeMass T U - routeMass (T ∪ Z) U := by
  obtain ⟨D, x, hcard, hx, hw, hb⟩ := h.exists_few_edges
  obtain ⟨E, f, hE, ha, hf, heq⟩ := cancel_cycles T D x fun e he => (hx e he).1
  refine ⟨E, f, (Finset.card_le_card hE).trans hcard, ha, fun e he =>
    ⟨(hf e he).1, (hx e (hE he)).2⟩, fun p => le_trans ?_ (hw p), fun U => (heq U).trans (hb U)⟩
  unfold routeUse
  exact (Finset.sum_le_sum fun e he =>
    mul_le_mul_of_nonneg_right (hf e he).2 (mass_nonneg e.1 p)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hE fun e he _ =>
        mul_nonneg (hx e he).1.le (mass_nonneg _ _))

end Polymatroid
