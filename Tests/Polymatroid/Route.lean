/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.Route
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
Ordinary-import clients of routes. The list `h(01), h(2 | 0)` is
a route from the empty set to `2`, but `h(2 | 0)` alone needs `0`
in the starting set. A source term with two elements in `X` needs
both of them at once. The bound on `h(012)` gives a routing to
`2`, and nothing can be routed without source terms.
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

/- The source terms `h(01)` and `h(2 | 0)`, each with weight one. -/
private def weights (X Y : Finset (Fin 3)) : ℝ :=
  (if X = ∅ then if Y = {0, 1} then 1 else 0 else 0) +
    if X = {0} then if Y = {2} then 1 else 0 else 0

/- They bound `h(012)`, so weight one can be routed to `2`. -/
example : IsRoutable weights ∅ {2} := by
  refine isRoutable_of_card_le_one (B := {0, 1, 2}) (fun X Y => ?_) (fun X Y hXY => ?_)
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

/- Without source terms, nothing can be routed to an element outside the starting set. -/
example : ¬ IsRoutable (V := Fin 3) (fun _ _ => 0) ∅ {2} := by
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
  for n in [`Polymatroid.IsRoutable.mono, `Polymatroid.isRoutable_of_card_le_one] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
