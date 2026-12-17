/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.GeneralProofSequence
import DBLib.Polymatroid.IntegralSolution
import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Ordinary-import clients of short proof sequences for arbitrary
Shannon-flow inequalities.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

/- The number of steps is the same for all real weights. -/
example {lam : Finset (Fin 3) → ℝ} {w : Finset (Fin 3) → Finset (Fin 3) → ℝ}
    (hSF : IsShannonFlowInequality lam w) (hEmpty : lam ∅ = 0) :
    ∃ steps, WeightedProves steps w lam ∧ steps.length ≤ 576 * 3 ^ 5 * 64 ^ 3 :=
  hSF.exists_short_weightedProves hEmpty

/- For every real weight `t` between zero and one, `t h(01) + (1 - t) h(0) ≤ h(01)`. -/
private theorem split_inequality {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    IsShannonFlowInequality
      (fun B : Finset (Fin 2) => if B = {0, 1} then t else if B = {0} then 1 - t else 0)
      (fun X Y => if X = ∅ then (if Y = {0, 1} then 1 else 0) else 0) := by
  have hNe : ({0, 1} : Finset (Fin 2)) ≠ {0} := by decide
  have hSum : ∀ g : Finset (Fin 2) → ℝ,
      ∑ B, (if B = {0, 1} then t else if B = {0} then 1 - t else 0) * g B =
        t * g {0, 1} + (1 - t) * g {0} := fun g => by
    rw [Finset.sum_eq_add_of_mem _ _ (Finset.mem_univ _) (Finset.mem_univ _) hNe fun B _ hB => by
      rw [ite_eq_right hB.1, ite_eq_right hB.2, zero_mul],
      ite_eq_left rfl, ite_eq_right hNe.symm, ite_eq_left rfl]
  refine ⟨fun B => ?_, ?_, fun X Y => ?_, fun h => ?_⟩
  · split_ifs <;> linarith
  · have h := hSum fun _ => 1
    simp only [mul_one] at h
    rw [h]
    ring
  · split_ifs <;> norm_num
  · rw [hSum]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      Finset.sum_ite_irrel, Finset.sum_const_zero, h.cond_empty]
    have hMono := h.mono (show ({0} : Finset (Fin 2)) ⊆ {0, 1} by decide)
    nlinarith [mul_le_mul_of_nonneg_left hMono (sub_nonneg.mpr h₁)]

/- An irrational weight needs no more steps than a rational one. -/
example : ∃ steps : List (WeightedStep (Fin 2)), WeightedProves steps
    (fun X Y => if X = ∅ then (if Y = {0, 1} then 1 else 0) else 0)
    (fun B => if B = {0, 1} then √2 / 2 else if B = {0} then 1 - √2 / 2 else 0) ∧
    steps.length ≤ 576 * 2 ^ 5 * 64 ^ 2 := by
  have h : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  exact (split_inequality (by positivity) (by linarith)).exists_short_weightedProves
    (by rw [ite_eq_right (by decide), ite_eq_right (by decide)])

/- A multiple of `(1, 0)` or of `(0, 1)` can be subtracted from `(√2, 1)`. -/
example : ∃ (y : Fin 2 → ℕ) (c : ℝ), y 0 + y 1 = 1 ∧ 0 < c ∧ c * y 0 ≤ √2 ∧ c * y 1 ≤ 1 := by
  obtain ⟨d, y, c, hd, hLe, hy, hc, hPart, _⟩ := exists_nat_part
    (A := fun (_ : Fin 1) (_ : Fin 2) => 1) (b := fun _ => 1) (x := ![√2, 1]) (s := √2 + 1)
    (by decide) (by decide)
    (fun j => by fin_cases j; exacts [Real.sqrt_nonneg 2, zero_le_one]) (by positivity) (fun _ => by
      simp only [Fin.sum_univ_two, Int.cast_one, one_mul, mul_one, Matrix.cons_val_zero,
        Matrix.cons_val_one])
  have h := hy 0
  simp only [Fin.sum_univ_two, one_mul, mul_one] at h
  have hd₁ : d = 1 := le_antisymm hLe hd
  exact ⟨y, c, by omega, hc, hPart 0, hPart 1⟩

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.exists_nat_part,
      `Polymatroid.IsShannonFlowInequality.exists_short_weightedProves,
      `Polymatroid.isShannonFlowInequality_iff_exists_short_weightedProves] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
