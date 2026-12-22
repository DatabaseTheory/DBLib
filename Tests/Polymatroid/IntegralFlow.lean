/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.IntegralFlow
import Lean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
Ordinary-import clients of integral Shannon-flow inequalities.
The inequality `h(012) ≤ h(0) + h(12)` has two witnesses, and
their average has weight one half on four submodularities.
Doubling everything gives an integral inequality.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid ShannonFlow

/- One occurrence of the pair `(A, B)`. -/
private def one (A B X Y : Finset (Fin 3)) : ℕ := if X = A then if Y = B then 1 else 0 else 0

private theorem sum_one_mul (A B : Finset (Fin 3)) (G : Finset (Fin 3) → Finset (Fin 3) → ℝ) :
    ∑ X, ∑ Y, (one A B X Y : ℝ) * G X Y = G A B := by
  simp only [one, apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_one, Nat.cast_zero, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/- The doubled inequality `2 h(012) ≤ 2 h(0) + 2 h(12)` with the sum of both witnesses. -/
private theorem doubled : IsIntegralShannonFlow
    (fun B => if B = {0, 1, 2} then 2 else 0)
    (fun X Y => 2 * one ∅ {0} X Y + 2 * one ∅ {1, 2} X Y)
    (fun _ _ => 0)
    (fun X Y => one {0} {1} X Y + one {0, 1} {1, 2} X Y + one {0} {2} X Y +
      one {0, 2} {1, 2} X Y) := by
  refine ⟨by decide, ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
    fun _ _ h => absurd rfl h, by decide +kernel⟩, excess_eq_iff.mpr fun g hg => ?_⟩
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, add_mul, mul_assoc,
    zero_mul, Finset.sum_add_distrib, ← Finset.mul_sum, sum_one_mul, Finset.sum_const_zero,
    apply_ite (Nat.cast : ℕ → ℝ), ite_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.empty_union, hg]
  rw [show ({0} ∪ {1} : Finset (Fin 3)) = {0, 1} by decide,
    show ({0} ∩ {1} : Finset (Fin 3)) = ∅ by decide,
    show ({0, 1} ∪ {1, 2} : Finset (Fin 3)) = {0, 1, 2} by decide,
    show ({0, 1} ∩ {1, 2} : Finset (Fin 3)) = {1} by decide,
    show ({0} ∪ {2} : Finset (Fin 3)) = {0, 2} by decide,
    show ({0} ∩ {2} : Finset (Fin 3)) = ∅ by decide,
    show ({0, 2} ∪ {1, 2} : Finset (Fin 3)) = {0, 1, 2} by decide,
    show ({0, 2} ∩ {1, 2} : Finset (Fin 3)) = {2} by decide, hg]
  linarith

/- Every polymatroid satisfies the doubled inequality. -/
example (h : Polymatroid (Fin 3)) : 2 * h {0, 1, 2} ≤ 2 * h {0} + 2 * h {1, 2} := by
  have hLe := doubled.sum_le h
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero, add_mul, mul_assoc,
    Finset.sum_add_distrib, ← Finset.mul_sum, sum_one_mul, apply_ite (Nat.cast : ℕ → ℝ), ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, h.cond_empty] at hLe
  exact hLe

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.IsIntegralShannonFlow.sum_le,
      `Polymatroid.IsIntegralShannonFlow.isShannonFlowInequality, `Polymatroid.sum_targets_eq,
      `Polymatroid.isShannonFlowInequality_iff_exists_integral] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
