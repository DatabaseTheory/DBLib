/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.RoutePass
public import DBLib.Polymatroid.SparseRoute
public import DBLib.Polymatroid.WeightedProofSequence
import DBLib.Polymatroid.IdentityForm
import DBLib.Polymatroid.ProofSequenceExistence
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Short proof sequences for one target `B`. The variables of `B` are
reached one at a time. If `T` is what has been reached, then we
hold the term `h(T)` with unit weight, and the `T`-lifts of all
source terms with their original weights. A round routes
unit weight from `T` to the next variable and restores the source
terms.

A sparse acyclic flow lets the routes share transitions. Each
transition takes two steps going forward and three going back.
Thus the cost per round is linear in the number of source terms.

When every source term has at most one variable in `X`, any
order of `B` works. After one round per variable, the term
`h(B)` already has unit weight.

Key declarations:

* `Polymatroid.liftedWeights`
* `Polymatroid.IsUnitRoutable.exists_round`
* `Polymatroid.exists_weightedProves_of_single_target_simple_source_terms`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

------------------------------------------------------------
-- Adding Many Sequences
------------------------------------------------------------

/- Unit weight on a single term, and zero on all others. -/
private def unit (s : CondTerm V) (X Y : Finset V) : ℝ := if s = ⟨X, Y⟩ then 1 else 0

private theorem unit_nonneg (s : CondTerm V) (X Y : Finset V) : 0 ≤ unit s X Y := by
  unfold unit
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem count_singleton_eq_unit (s : CondTerm V) (X Y : Finset V) :
    ((({s} : Multiset (CondTerm V)).count ⟨X, Y⟩ : ℕ) : ℝ) = unit s X Y := by
  rw [Multiset.count_singleton, unit]
  by_cases h : s = ⟨X, Y⟩
  · rw [ite_eq_left h, ite_eq_left h.symm, Nat.cast_one]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Nat.cast_zero]

/- Sequences indexed by a finite set can be added. -/
private theorem exists_sum_sequence {ι : Type*} (s : Finset ι) {L : ℕ}
    {w w' : ι → Finset V → Finset V → ℝ} (hw : ∀ i ∈ s, ∀ X Y, 0 ≤ w i X Y)
    (h : ∀ i ∈ s, ∃ steps, steps.length ≤ L ∧ IsWeightedProofSequence steps (w i) (w' i)) :
    ∃ steps, steps.length ≤ s.card * L ∧ IsWeightedProofSequence steps
      (fun X Y => ∑ i ∈ s, w i X Y) (fun X Y => ∑ i ∈ s, w' i X Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], Nat.zero_le _, rfl⟩
  | insert i s hi ih =>
    obtain ⟨steps₁, hLen₁, h₁⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨steps₂, hLen₂, h₂⟩ := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨steps₁ ++ steps₂, ?_, ?_⟩
    · rw [List.length_append, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
      exact add_le_add hLen₂ hLen₁
    · simp only [Finset.sum_insert hi]
      exact h₁.add h₂ (hw i (Finset.mem_insert_self i s)) fun X Y =>
        Finset.sum_nonneg fun j hj => hw j (Finset.mem_insert_of_mem hj) X Y

------------------------------------------------------------
-- One Round
------------------------------------------------------------

variable [Fintype V]

/--
The weights of the terms after the variables of `T` have been
reached. The term `h(T)` has unit weight, and each `T`-lift
`h(C | T ∪ A)` gets the weight `w A C` of the source term
`h(C | A)`. Weights of source terms that become equal are added.
-/
@[expose] public def liftedWeights (w : Finset V → Finset V → ℝ) (T : Finset V) :
    Finset V → Finset V → ℝ := fun X Y =>
  (if X = ∅ ∧ Y = T then 1 else 0) + ∑ A, if T ∪ A = X then w A Y else 0

/- The same weights, with one summand for each source term. -/
private theorem liftedWeights_eq (w : Finset V → Finset V → ℝ) (T X Y : Finset V) :
    liftedWeights w T X Y = unit ⟨∅, T⟩ X Y +
      ∑ p : Finset V × Finset V, w p.1 p.2 * unit (CondTerm.lift T ⟨p.1, p.2⟩) X Y := by
  have hUnit : ∀ A C : Finset V, (unit ⟨A, C⟩ X Y : ℝ) = if A = X then if C = Y then 1 else 0
      else 0 := fun A C => by
    simp only [unit, CondTerm.mk.injEq, ite_and]
  rw [Fintype.sum_prod_type]
  unfold liftedWeights
  congr 1
  · simp only [unit, CondTerm.mk.injEq, eq_comm]
  · refine Finset.sum_congr rfl fun A _ => ?_
    simp only [CondTerm.lift, hUnit]
    split_ifs
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp only [mul_zero, Finset.sum_const_zero]

omit [Fintype V] in
/- Going forward, save the part of the union outside the new set. Going back,
condition the saved term on Z, then undo the two forward steps. -/
private theorem transition {A Y D : Finset V} (hD : D ⊆ A ∪ Y) (Z : Finset V)
    {c : ℝ} (hc : 0 ≤ c) :
    ∃ l r : List (WeightedStep V), l.length = 2 ∧ r.length = 3 ∧
      IsWeightedProofSequence l
        (fun X W => c * (unit ⟨∅, A⟩ X W + unit ⟨A, Y⟩ X W))
        (fun X W => c * (unit ⟨∅, D⟩ X W + unit ⟨D, A ∪ Y⟩ X W)) ∧
      IsWeightedProofSequence r
        (fun X W => c * (unit ⟨∅, D ∪ Z⟩ X W + unit ⟨D, A ∪ Y⟩ X W))
        (fun X W => c * (unit ⟨∅, A ∪ Z⟩ X W + unit ⟨A ∪ Z, Y⟩ X W)) := by
  have h₁ := (ProofStep.composition A Y).isProofSequence 0
  have h₂ := (ProofStep.decomposition D (A ∪ Y)).isProofSequence 0
  have h₃ := (ProofStep.submodularity D (A ∪ Y) Z).isProofSequence {⟨∅, D ∪ Z⟩}
  have h₄ := (ProofStep.composition (D ∪ Z) (A ∪ Y)).isProofSequence 0
  have h₅ := (ProofStep.decomposition (A ∪ Z) Y).isProofSequence 0
  have hDZ : D ∪ Z ∪ (A ∪ Y) = A ∪ Z ∪ Y := by
    rw [Finset.union_right_comm, Finset.union_eq_right.mpr hD, Finset.union_right_comm]
  simp only [ProofStep.consumes, ProofStep.produces, hDZ, Finset.union_eq_right.mpr hD,
    zero_add, Multiset.insert_eq_cons, ← Multiset.singleton_add] at h₁ h₂ h₃ h₄ h₅
  have hl := (h₁.append h₂).isWeightedProofSequence.scale hc
  have hr := ((h₃.append h₄).append h₅).isWeightedProofSequence.scale hc
  simp only [Multiset.count_add, Nat.cast_add, count_singleton_eq_unit] at hl hr
  exact ⟨_, _, rfl, rfl, hl, hr⟩

/- The whole terms currently available and the source terms still to use.
The backward pass adds Z to the whole terms and to all conditions. -/
private noncomputable def inventory (T Z : Finset V) (a : Finset V → ℝ)
    (E : Finset (RouteEdge V)) (f : RouteEdge V → ℝ) (X Y : Finset V) :=
  (∑ U, a U * unit ⟨∅, U ∪ Z⟩ X Y) +
    ∑ e ∈ E, f e * unit ⟨RouteEdge.tail T e ∪ Z, e.1.2⟩ X Y

private theorem inventory_nonneg (T Z : Finset V) {a : Finset V → ℝ}
    {E : Finset (RouteEdge V)} {f : RouteEdge V → ℝ} (ha : ∀ U, 0 ≤ a U)
    (hf : ∀ e ∈ E, 0 < f e) (X Y : Finset V) : 0 ≤ inventory T Z a E f X Y :=
  add_nonneg (Finset.sum_nonneg fun U _ => mul_nonneg (ha U) (unit_nonneg _ _ _))
    (Finset.sum_nonneg fun e he => mul_nonneg (hf e he).le (unit_nonneg _ _ _))

private theorem inventory_add (T Z A : Finset V) (b : Finset V → ℝ) (c : ℝ)
    (E : Finset (RouteEdge V)) (f : RouteEdge V → ℝ) (X Y : Finset V) :
    inventory T Z (fun U => b U + c * routeMass A U) E f X Y =
      c * unit ⟨∅, A ∪ Z⟩ X Y + inventory T Z b E f X Y := by
  simp only [inventory, routeMass, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [Fintype V] in
/- A transition with no predecessor is affordable. Removing it moves its weight
from the tail to the head and leaves the same destination. -/
private theorem remove_edge {T Z : Finset V} {E : Finset (RouteEdge V)} {f : RouteEdge V → ℝ}
    {a : Finset V → ℝ} (ha : ∀ U, 0 ≤ a U) (hf : ∀ e ∈ E, 0 < f e)
    (hb : ∀ U, ∑ e ∈ E, f e * (routeMass (RouteEdge.tail T e) U - routeMass e.2 U) =
      a U - routeMass (T ∪ Z) U) {e : RouteEdge V} (he : e ∈ E)
    (hp : ∀ d ∈ E, d.2 ≠ RouteEdge.tail T e) :
    ∃ b : Finset V → ℝ, (∀ U, 0 ≤ b U) ∧
      a = (fun U => b U + f e * routeMass (RouteEdge.tail T e) U) ∧
      ∀ U, ∑ d ∈ E.erase e, f d * (routeMass (RouteEdge.tail T d) U - routeMass d.2 U) =
        b U + f e * routeMass e.2 U - routeMass (T ∪ Z) U := by
  let A := RouteEdge.tail T e
  have hle : f e ≤ a A := by
    have hn : ∀ d ∈ E, 0 ≤ f d * (routeMass (RouteEdge.tail T d) A - routeMass d.2 A) := by
      intro d hd
      rw [show routeMass d.2 A = 0 from ite_eq_right (hp d hd), sub_zero]
      apply mul_nonneg (hf d hd).le
      unfold routeMass
      split <;> simp
    have h := (Finset.single_le_sum hn he).trans_eq (hb A)
    rw [show routeMass (RouteEdge.tail T e) A = 1 from ite_eq_left rfl,
      show routeMass e.2 A = 0 from ite_eq_right (hp e he), sub_zero, mul_one] at h
    apply h.trans
    apply sub_le_self
    unfold routeMass
    split <;> simp
  refine ⟨fun U => a U - f e * routeMass A U, fun U => ?_, ?_, fun U => ?_⟩
  · dsimp only
    by_cases h : A = U
    · rw [← h, routeMass, ite_eq_left rfl, mul_one]
      exact sub_nonneg.mpr hle
    · rw [routeMass, ite_eq_right h, mul_zero, sub_zero]
      exact ha U
  · funext U
    exact (sub_add_cancel _ _).symm
  · have h := hb U
    rw [← Finset.add_sum_erase _ _ he] at h
    dsimp only [A]
    linarith

/- Run every transition once in each direction, sharing it among all routes. -/
private theorem flow_pass {T Z : Finset V} {E : Finset (RouteEdge V)} {f : RouteEdge V → ℝ}
    {a : Finset V → ℝ} (ha : ∀ U, 0 ≤ a U) (hacyc : RouteAcyclic T E)
    (hf : ∀ e ∈ E, 0 < f e ∧ e.2 ⊆ RouteEdge.tail T e ∪ e.1.2)
    (hb : ∀ U, ∑ e ∈ E, f e * (routeMass (RouteEdge.tail T e) U - routeMass e.2 U) =
      a U - routeMass (T ∪ Z) U) :
    ∃ steps, steps.length = 5 * E.card ∧
      IsWeightedProofSequence steps (inventory T ∅ a E f) (inventory T Z a E f) := by
  induction E using Finset.strongInductionOn generalizing a with
  | _ E ih =>
  rcases E.eq_empty_or_nonempty with rfl | hne
  · have heq : a = routeMass (T ∪ Z) := by
      funext U
      exact sub_eq_zero.mp ((hb U).symm.trans (Finset.sum_empty))
    refine ⟨[], by simp, ?_⟩
    change inventory T ∅ a ∅ f = inventory T Z a ∅ f
    funext X Y
    simp [heq, inventory, routeMass, ite_mul]
  obtain ⟨e, he, hp⟩ := hacyc E (Finset.Subset.refl _) hne
  obtain ⟨b, hbn, haeq, hb'⟩ := remove_edge ha (fun d hd => (hf d hd).1) hb he hp
  have hsub := Finset.erase_subset e E
  have hc := (hf e he).1.le
  have hnext : ∀ U, 0 ≤ b U + f e * routeMass e.2 U := by
    intro U
    apply add_nonneg (hbn U) (mul_nonneg hc _)
    unfold routeMass
    split <;> simp
  obtain ⟨m, hm, hseq⟩ := ih _ (Finset.erase_ssubset he) hnext
    (fun S hS => hacyc S (hS.trans hsub)) (fun d hd => hf d (hsub hd)) hb'
  obtain ⟨l, r, hl, hr, hleft, hright⟩ := transition (hf e he).2 Z hc
  have hn := fun d hd => (hf d (hsub hd)).1
  have h₁ := hleft.add_right (inventory_nonneg T ∅ hbn hn)
  have h₂ := hseq.add_right (u := fun X Y =>
      f e * unit ⟨e.2, RouteEdge.tail T e ∪ e.1.2⟩ X Y)
    (fun X Y => mul_nonneg hc (unit_nonneg _ _ _))
  have h₃ := hright.add_right (inventory_nonneg T Z hbn hn)
  have hmove : ∀ W X Y, inventory T W a E f X Y =
      f e * (unit ⟨∅, RouteEdge.tail T e ∪ W⟩ X Y +
        unit ⟨RouteEdge.tail T e ∪ W, e.1.2⟩ X Y) + inventory T W b (E.erase e) f X Y := by
    intro W X Y
    rw [haeq, inventory_add, inventory, inventory, ← Finset.add_sum_erase _ _ he]
    ring
  simp only [inventory_add, Finset.union_empty, mul_add, add_right_comm _ (f e *
    unit ⟨e.2, RouteEdge.tail T e ∪ e.1.2⟩ _ _)] at h₁ h₂ h₃
  refine ⟨l ++ m ++ r, ?_, ?_⟩
  · rw [List.length_append, List.length_append, hl, hr, hm, Finset.card_erase_of_mem he]
    have := Finset.card_pos.mpr hne
    omega
  · have h := (h₁.append h₂).append h₃
    convert h using 1 <;> funext X Y <;> rw [hmove] <;> simp [mul_add]

/- Regroup the flow by the source term used. -/
private theorem inventory_eq (T Z : Finset V) (E : Finset (RouteEdge V)) (f : RouteEdge V → ℝ)
    (X Y : Finset V) :
    inventory T Z (routeMass T) E f X Y = unit ⟨∅, T ∪ Z⟩ X Y +
      ∑ p : Finset V × Finset V, routeUse E f p *
        unit (CondTerm.lift (T ∪ Z) ⟨p.1, p.2⟩) X Y := by
  simp only [inventory, routeUse, routeMass, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := E)]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, CondTerm.lift, RouteEdge.tail, Finset.union_right_comm T _ Z]

/--
One round replaces `T` by `T ∪ Z`. For `k` source terms with
nonzero weight, at most `2 * k` transitions take five steps each.
At most `k` more steps condition the unused weight on `Z`.
-/
public theorem IsUnitRoutable.exists_round {w : Finset V → Finset V → ℝ} {T Z : Finset V}
    (h : IsUnitRoutable w T Z) :
    ∃ steps, IsWeightedProofSequence steps (liftedWeights w T)
        (liftedWeights w (T ∪ Z)) ∧
      steps.length ≤
        11 * (Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card := by
  obtain ⟨E, f, hCard, hacyc, hf, hCap, hb⟩ := h.exists_sparse_flow
  have ha : ∀ U, 0 ≤ routeMass T U := by
    intro U
    unfold routeMass
    split <;> simp
  obtain ⟨steps₁, hLen₁, h₁⟩ := flow_pass ha hacyc (fun e he =>
    ⟨(hf e he).1, (hf e he).2.2⟩) hb
  let K := Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0
  let u := fun p : Finset V × Finset V => w p.1 p.2 - routeUse E f p
  have hu : ∀ p, 0 ≤ u p := fun p => sub_nonneg.mpr (hCap p)
  have huK : ∀ p, p ∉ K → u p = 0 := by
    intro p hp
    have hw : w p.1 p.2 = 0 := by_contra fun hne =>
      hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩)
    have hUsed : 0 ≤ routeUse E f p := by
      refine Finset.sum_nonneg fun e he => mul_nonneg (hf e he).1.le ?_
      unfold routeMass
      split <;> simp
    exact le_antisymm ((sub_le_self _ hUsed).trans_eq hw) (hu p)
  -- Condition the rest of each source term on `Z`.
  obtain ⟨steps₂, hLen₂, h₂⟩ := exists_sum_sequence K (L := 1)
    (w := fun p X Y => u p * unit (CondTerm.lift T ⟨p.1, p.2⟩) X Y)
    (w' := fun p X Y => u p * unit (CondTerm.lift (T ∪ Z) ⟨p.1, p.2⟩) X Y)
    (fun p _ X Y => mul_nonneg (hu p) (unit_nonneg _ X Y)) fun p _ => by
      have hSeq := (((ProofStep.submodularity (T ∪ p.1) p.2 Z).isProofSequence
        0).isWeightedProofSequence).scale (hu p)
      simp only [ProofStep.consumes, ProofStep.produces, zero_add, count_singleton_eq_unit,
        Finset.union_right_comm T p.1 Z] at hSeq
      exact ⟨_, le_rfl, hSeq⟩
  have hEnds : ∀ Z, (fun X Y => inventory T Z (routeMass T) E f X Y +
      ∑ p ∈ K, u p * unit (CondTerm.lift (T ∪ Z) ⟨p.1, p.2⟩) X Y) =
      liftedWeights w (T ∪ Z) := by
    intro Z
    funext X Y
    have hK : ∑ p ∈ K, u p * unit (CondTerm.lift (T ∪ Z) ⟨p.1, p.2⟩) X Y =
        ∑ p, u p * unit (CondTerm.lift (T ∪ Z) ⟨p.1, p.2⟩) X Y :=
      Finset.sum_subset (Finset.subset_univ K) fun p _ hp => by rw [huK p hp, zero_mul]
    rw [hK, inventory_eq, liftedWeights_eq, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold u
    ring
  have hAll := h₁.add h₂ (inventory_nonneg T ∅ ha fun e he => (hf e he).1)
    (fun X Y => Finset.sum_nonneg fun p _ => mul_nonneg (hu p) (unit_nonneg _ X Y))
  have hStart := hEnds ∅
  rw [Finset.union_empty] at hStart
  rw [hStart, hEnds] at hAll
  refine ⟨_, hAll, ?_⟩
  rw [List.length_append, hLen₁]
  rw [mul_one] at hLen₂
  dsimp only [K] at hLen₂
  omega

------------------------------------------------------------
-- Starting the Proof
------------------------------------------------------------

/-
Before the first round we need `h(∅)` with unit weight. Each route
starts with an unconditional source term `h(Y)`, and decomposing
it into `h(∅)` and `h(Y | ∅)` preserves the source weight.
-/
private theorem IsUnitRoutable.exists_start {w : Finset V → Finset V → ℝ} {Z : Finset V}
    (hw : ∀ X Y, 0 ≤ w X Y) (h : IsUnitRoutable w ∅ Z) (hZ : Z.Nonempty) :
    ∃ steps, IsWeightedProofSequence steps w (liftedWeights w ∅) ∧
      steps.length ≤
        (Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card + 1 := by
  classical
  obtain ⟨R, f, hR, hSum, hCap, hCard⟩ := h.exists_few_routes
  have hStart : ∀ R' ⊆ R, ∃ steps, steps.length ≤ R'.card ∧ IsWeightedProofSequence steps w
      (fun X Y => w X Y + (∑ r ∈ R', f r) * unit ⟨∅, ∅⟩ X Y) := by
    intro R'
    induction R' using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨[], le_rfl, ?_⟩
      simp only [Finset.sum_empty, zero_mul, add_zero]
      rfl
    | insert r R' hr ih =>
      intro hSub
      obtain ⟨steps, hLen, hSeq⟩ := ih ((Finset.subset_insert r R').trans hSub)
      have hrR := hSub (Finset.mem_insert_self r R')
      obtain ⟨hRoute, hf, _⟩ := hR r hrR
      -- The route starts with an unconditional source term of enough weight.
      obtain ⟨Y, hY⟩ : ∃ Y, (⟨∅, Y⟩ : CondTerm V) ∈ r := by
        cases r with
        | nil => exact absurd (Finset.subset_empty.mp hRoute) hZ.ne_empty
        | cons s rest =>
          have hGiven : s.given = ∅ := Finset.subset_empty.mp hRoute.1
          exact ⟨s.target, hGiven ▸ List.mem_cons_self⟩
      have hfw : f r ≤ w ∅ Y := by
        refine le_trans ?_ ((Finset.single_le_sum
          (f := fun r => f r * (r.count ⟨∅, Y⟩ : ℝ))
          (fun r hr => mul_nonneg (hR r hr).2.1.le (Nat.cast_nonneg _)) hrR).trans (hCap ∅ Y))
        exact le_mul_of_one_le_right hf.le (Nat.one_le_cast.mpr (List.count_pos_iff.mpr hY))
      have hc : 0 ≤ ∑ r ∈ R', f r := Finset.sum_nonneg fun r' hr' =>
        (hR r' (hSub (Finset.mem_insert_of_mem hr'))).2.1.le
      refine ⟨steps ++ [⟨f r, .decomposition ∅ Y⟩], ?_, hSeq.append ⟨hf.le, fun X Y' => ?_, ?_⟩⟩
      · rw [List.length_append, Finset.card_insert_of_notMem hr]
        exact Nat.succ_le_succ hLen
      · simp only [ProofStep.consumes, Finset.empty_union, count_singleton_eq_unit]
        refine le_add_of_le_of_nonneg ?_ (mul_nonneg hc (unit_nonneg _ X Y'))
        unfold unit
        split_ifs with hEq
        · rw [mul_one]
          cases hEq
          exact hfw
        · rw [mul_zero]
          exact hw X Y'
      · funext X Y'
        simp only [WeightedStep.apply, ProofStep.consumes, ProofStep.produces, Finset.empty_union,
          Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.count_add, Nat.cast_add,
          count_singleton_eq_unit, Finset.sum_insert hr]
        ring
  obtain ⟨steps, hLen, hSeq⟩ := hStart R (Finset.Subset.refl R)
  refine ⟨steps, ?_, hLen.trans hCard⟩
  convert hSeq using 1
  funext X Y
  have hUnit : (unit ⟨∅, ∅⟩ X Y : ℝ) = if X = ∅ ∧ Y = ∅ then 1 else 0 := by
    simp only [unit, CondTerm.mk.injEq, eq_comm]
  rw [hSum, one_mul, add_comm (w X Y), hUnit]
  simp only [liftedWeights, Finset.empty_union, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/- Something can be routed only if some source term has nonzero weight. -/
private theorem IsUnitRoutable.card_pos {w : Finset V → Finset V → ℝ} {Z : Finset V}
    (h : IsUnitRoutable w ∅ Z) (hZ : Z.Nonempty) :
    0 < (Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card := by
  obtain ⟨R, f, hR, hSum, _⟩ := h.exists_few_routes
  obtain ⟨r, hr⟩ : R.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact zero_ne_one hSum
  obtain ⟨hRoute, _, hLen⟩ := hR r hr
  have hPos : 0 < r.length := by
    cases r with
    | nil => exact absurd (Finset.subset_empty.mp hRoute) hZ.ne_empty
    | cons s rest => exact Nat.succ_pos _
  have hX := hPos.trans_le hLen
  obtain ⟨X, hMem⟩ := Finset.card_pos.mp hX
  obtain ⟨Y, hY⟩ := (Finset.mem_filter.mp hMem).2
  exact Finset.card_pos.mpr ⟨(X, Y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩⟩

------------------------------------------------------------
-- Short Proof Sequences
------------------------------------------------------------

/- Add the variables of B one at a time. Each round starts with
the lifted weights produced by the preceding rounds. -/
private theorem exists_rounds {w : Finset V → Finset V → ℝ} {B : Finset V}
    (hRoute : ∀ t ∈ B, ∀ T, IsUnitRoutable w T {t}) :
    ∃ steps, IsWeightedProofSequence steps (liftedWeights w ∅) (liftedWeights w B) ∧
      steps.length ≤ B.card *
        (11 * (Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card) := by
  induction B using Finset.induction_on with
  | empty => exact ⟨[], rfl, Nat.zero_le _⟩
  | insert t T ht ih =>
    obtain ⟨steps₁, h₁, hLen₁⟩ := ih fun u hu => hRoute u (Finset.mem_insert_of_mem hu)
    obtain ⟨steps₂, h₂, hLen₂⟩ := (hRoute t (Finset.mem_insert_self t T) T).exists_round
    rw [Finset.union_comm T, ← Finset.insert_eq] at h₂
    refine ⟨steps₁ ++ steps₂, h₁.append h₂, ?_⟩
    rw [List.length_append, Finset.card_insert_of_notMem ht, Nat.succ_mul]
    exact add_le_add hLen₁ hLen₂

/- Initialization costs at most 2k steps, and each round costs at most 11k. -/
private theorem length_bound {m k a b : ℕ} (hm : 0 < m) (hk : 0 < k)
    (ha : a ≤ k + 1) (hb : b ≤ m * (11 * k)) :
    a + b ≤ 13 * m * k := by
  have hmk : k ≤ m * k := Nat.le_mul_of_pos_left _ hm
  rw [show m * (11 * k) = 11 * (m * k) by ring] at hb
  rw [mul_assoc]
  omega

/--
Suppose that every source term with nonzero weight has at most one
variable in `X`, that the weights are nonnegative, and that
`h(B) ≤ ∑ X, ∑ Y, w X Y * h(Y | X)` holds for every polymatroid.
Then it has a weighted proof sequence with at most
`13 * |B| * k` steps, where `k` is the number of source
terms with nonzero weight.
-/
public theorem exists_weightedProves_of_single_target_simple_source_terms
    {w : Finset V → Finset V → ℝ} {B : Finset V}
    (hw : ∀ X Y, 0 ≤ w X Y) (hB : B.Nonempty) (hCard : ∀ X Y, w X Y ≠ 0 → X.card ≤ 1)
    (hLe : ∀ h : Polymatroid V, h B ≤ ∑ X, ∑ Y, w X Y * h.cond Y X) :
    ∃ steps, WeightedProves steps w (fun Z => if Z = B then 1 else 0) ∧
      steps.length ≤ 13 * B.card *
        (Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card := by
  have hRoute : ∀ t ∈ B, ∀ T, IsUnitRoutable w T {t} :=
    fun _ ht => isUnitRoutable_of_card_le_one hw hCard hLe ht
  obtain ⟨t, ht⟩ := hB
  have hFirst := hRoute t ht ∅
  obtain ⟨steps₁, h₁, hLen₁⟩ := hFirst.exists_start hw (Finset.singleton_nonempty t)
  obtain ⟨steps₂, h₂, hLen₂⟩ := exists_rounds hRoute
  refine ⟨steps₁ ++ steps₂, ⟨_, h₁.append h₂, fun Z => ?_⟩, ?_⟩
  · simp only [liftedWeights, true_and]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun X _ => ?_)
    split
    · exact hw _ _
    · exact le_rfl
  · rw [List.length_append]
    exact length_bound (Finset.card_pos.mpr ⟨t, ht⟩)
      (hFirst.card_pos (Finset.singleton_nonempty t)) hLen₁ hLen₂

end Polymatroid
