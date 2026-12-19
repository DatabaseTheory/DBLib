/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.Route
import DBLib.Polymatroid.RoutePass
import DBLib.Polymatroid.SparseRoute
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
Ordinary-import clients of routes. The list `h(01), h(2 | 0)` is
a route from the empty set to `2`, but `h(2 | 0)` alone needs `0`
in the starting set. A source term with two variables in `X` needs
both of them at once. The bound on `h(012)` gives a routing to
`2`, with at most three routes of length at most two. The
corresponding acyclic flow uses at most four transitions. Nothing can
be routed without source terms. Ten steps follow the first route
and restore its two source terms.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

example : IsRoute (V := Fin 3) ∅ ∅ [⟨∅, {0, 1}⟩, ⟨{0}, {2}⟩] {2} := by
  simp only [IsRoute]
  decide

example : ¬ IsRoute (V := Fin 3) ∅ ∅ [⟨{0}, {2}⟩] {2} := by
  simp only [IsRoute]
  decide

example : IsRoute (V := Fin 3) {0} {0} [⟨{0}, {2}⟩] {2} := by
  simp only [IsRoute]
  decide

/- After `h(1)`, the current set is `{1}`, because `0` is not in the starting set. -/
example : ¬ IsRoute (V := Fin 3) ∅ ∅ [⟨∅, {0}⟩, ⟨∅, {1}⟩, ⟨{0, 1}, {2}⟩] {2} := by
  simp only [IsRoute]
  decide

example : IsRoute (V := Fin 3) {0, 1} {0, 1} [⟨{0, 1}, {2}⟩] {2} := by
  simp only [IsRoute]
  decide

/- The source terms `h(01)` and `h(2 | 0)`, each with unit weight. -/
private def weights (X Y : Finset (Fin 3)) : ℝ :=
  (if X = ∅ then if Y = {0, 1} then 1 else 0 else 0) +
    if X = {0} then if Y = {2} then 1 else 0 else 0

/- They bound `h(012)`, so unit weight can be routed to `2`. -/
private theorem isUnitRoutable_weights : IsUnitRoutable weights ∅ {2} := by
  refine isUnitRoutable_of_card_le_one (B := {0, 1, 2}) (fun X Y => ?_) (fun X Y hXY => ?_)
    (fun h => ?_) (by decide) ∅
  · exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  · by_contra hCard
    refine hXY ?_
    rw [weights, ite_eq_right, ite_eq_right, add_zero]
    · rintro rfl
      exact hCard (by decide)
    · rintro rfl
      exact hCard (by decide)
  · simp only [weights, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      h.cond_empty]
    have hComp := h.composition {0, 1} {2}
    have hAnti := h.cond_anti_mono {2} (show ({0} : Finset (Fin 3)) ⊆ {0, 1} by decide)
    rw [show ({0, 1} ∪ {2} : Finset (Fin 3)) = {0, 1, 2} by decide] at hComp
    linarith

private theorem weights_support : ∀ X Y : Finset (Fin 3), weights X Y ≠ 0 →
    (X, Y) ∈ ({(∅, {0, 1}), ({0}, {2})} : Finset (Finset (Fin 3) × Finset (Fin 3))) := by
  intro X Y hXY
  by_contra hMem
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and] at hMem
  refine hXY ?_
  rw [weights]
  split_ifs with h₁ h₂ h₃ h₄ h₅ h₆ <;>
    first
      | exact absurd h₂ (hMem.1 h₁)
      | exact absurd ‹Y = {2}› (hMem.2 ‹X = {0}›)
      | exact add_zero 0

/- Two source terms and at most two independent balances. -/
example : ∃ (E : Finset (RouteEdge (Fin 3))) (f : RouteEdge (Fin 3) → ℝ),
    E.card ≤ 4 ∧ RouteAcyclic ∅ E ∧ (∀ p, routeUse E f p ≤ weights p.1 p.2) ∧
    ∑ e ∈ E, f e * (routeMass (RouteEdge.tail ∅ e) ∅ - routeMass e.2 ∅) = 1 := by
  obtain ⟨E, f, hcard, ha, _, hw, hb⟩ := isUnitRoutable_weights.exists_sparse_flow
  refine ⟨E, f, hcard.trans ?_, ha, hw, (hb ∅).trans ?_⟩
  · have hle : (Finset.univ.filter fun p : Finset (Fin 3) × Finset (Fin 3) =>
        weights p.1 p.2 ≠ 0).card ≤ 2 :=
      (Finset.card_le_card fun p hp =>
        weights_support p.1 p.2 (Finset.mem_filter.mp hp).2).trans (by decide)
    omega
  · simp [routeMass]

/- The two source terms have two different sets `X`. -/
example : ∃ (R : Finset (List (CondTerm (Fin 3)))) (f : List (CondTerm (Fin 3)) → ℝ),
    (∀ r ∈ R, IsRoute ∅ ∅ r {2} ∧ r.length ≤ 2) ∧ ∑ r ∈ R, f r = 1 ∧ R.card ≤ 3 := by
  obtain ⟨R, f, hR, hSum, _, hCard⟩ := isUnitRoutable_weights.exists_few_routes
  refine ⟨R, f, fun r hr => ⟨(hR r hr).1, (hR r hr).2.2.trans ?_⟩, hSum, hCard.trans ?_⟩
  · refine (Finset.card_le_card (t := {∅, {0}}) fun X hMem => ?_).trans (by decide)
    obtain ⟨Y, hY⟩ := (Finset.mem_filter.mp hMem).2
    have h := weights_support X Y hY
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h ⊢
    exact h.imp And.left And.left
  · exact Nat.succ_le_succ ((Finset.card_le_card fun p hp =>
      weights_support p.1 p.2 (Finset.mem_filter.mp hp).2).trans (by decide))

/- Ten steps reach `2` and leave both source terms lifted to it. -/
example : ∃ steps, steps.length = 10 ∧ IsProofSequence (V := Fin 3) steps
    {⟨∅, ∅⟩, ⟨∅, {0, 1}⟩, ⟨{0}, {2}⟩} {⟨∅, {2}⟩, ⟨{2}, {0, 1}⟩, ⟨{0, 2}, {2}⟩} := by
  have hr : IsRoute (V := Fin 3) ∅ ∅ [⟨∅, {0, 1}⟩, ⟨{0}, {2}⟩] {2} := by
    simp only [IsRoute]
    decide
  obtain ⟨steps, hLen, hSeq⟩ := hr.exists_pass (Finset.Subset.refl ∅)
  refine ⟨steps, hLen, ?_⟩
  convert hSeq using 1 <;> decide +kernel

/- Conditioning a valid inequality on `1` gives a valid inequality. -/
example (h : Polymatroid (Fin 3))
    (hLe : ∀ h : Polymatroid (Fin 3), h {0, 1, 2} ≤ ∑ X, ∑ Y, weights X Y * h.cond Y X) :
    h {0, 1, 2} ≤ h {1} + ∑ X, ∑ Y, weights X Y * h.cond Y ({1} ∪ X) :=
  le_add_sum_cond_union hLe {1} h

/- Without source terms, nothing can be routed to a variable outside the starting set. -/
example : ¬ IsUnitRoutable (V := Fin 3) (fun _ _ => 0) ∅ {2} := by
  rintro ⟨R, f, hR, hSum, hCap⟩
  have hZero : ∀ r ∈ R, f r = 0 := by
    intro r hr
    cases r with
    | nil => exact absurd (hR _ hr).1 (by simp only [IsRoute]; decide)
    | cons s rest =>
      have hTerm := (Finset.single_le_sum (f := fun r => f r * (r.count ⟨s.given, s.target⟩ : ℝ))
        (fun r hr => mul_nonneg (hR r hr).2 (Nat.cast_nonneg _)) hr).trans
          (hCap s.given s.target)
      have hCount : (1 : ℝ) ≤ ((s :: rest).count ⟨s.given, s.target⟩ : ℕ) :=
        Nat.one_le_cast.mpr (List.count_pos_iff.mpr List.mem_cons_self)
      have hf := (hR _ hr).2
      dsimp only at hTerm
      nlinarith
  rw [Finset.sum_eq_zero hZero] at hSum
  exact zero_ne_one hSum

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.IsUnitRoutable.mono, `Polymatroid.isUnitRoutable_of_card_le_one,
      `Polymatroid.IsUnitRoutable.exists_few_routes, `Polymatroid.IsUnitRoutable.exists_sparse_flow,
      `Polymatroid.le_add_sum_cond_union,
      `Polymatroid.IsRoute.exists_pass] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
