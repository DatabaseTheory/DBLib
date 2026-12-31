/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.IntegralSolution
import DBLib.Polymatroid.WitnessSize
import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Ordinary-import clients of the bounds on integral witnesses. The
system `x + y = y + z = x + z = 1` has no integral solution, but
one of its multiples up to `3!` does. The bound fails for the
system `3 x + 2 y = 1`, whose entries are too large. Over two
variables, a Shannon-flow inequality with denominator three
becomes integral after multiplying by at most `3 * 3!`. We also extract
an integral part from an irrational solution.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

private def triangle : Matrix (Fin 3) (Fin 3) ℤ := fun i j => if j = i then 0 else 1

/- The only solution is one half everywhere, so the multiple is even. -/
example : ∃ (d : ℕ) (y : Fin 3 → ℕ), 0 < d ∧ d ≤ 6 ∧ 2 ∣ d ∧
    ∀ i, ∑ j, triangle i j * (y j : ℤ) = d := by
  obtain ⟨d, y, hd, hLe, hy, _⟩ := exists_nat_solution (K := ℚ) (A := triangle)
    (b := fun _ => 1) (x := fun _ => 1 / 2) (by decide) (fun _ => by norm_num) (by decide +kernel)
  simp only [mul_one] at hy
  refine ⟨d, y, hd, hLe, ?_, hy⟩
  have h₀ : (0 : ℤ) * y 0 + 1 * y 1 + 1 * y 2 = d := (Fin.sum_univ_three _).symm.trans (hy 0)
  have h₁ : (1 : ℤ) * y 0 + 0 * y 1 + 1 * y 2 = d := (Fin.sum_univ_three _).symm.trans (hy 1)
  have h₂ : (1 : ℤ) * y 0 + 1 * y 1 + 0 * y 2 = d := (Fin.sum_univ_three _).symm.trans (hy 2)
  omega

/- The bound `d ≤ m!` fails for other entries. With one equation, `m! = 1`. -/
example : (∃ x : Fin 2 → ℚ, (∀ j, 0 ≤ x j) ∧ 3 * x 0 + 2 * x 1 = 1) ∧
    ¬ ∃ (d : ℕ) (y : Fin 2 → ℕ), 0 < d ∧ d ≤ 1 ∧ 3 * y 0 + 2 * y 1 = d * 1 := by
  refine ⟨⟨fun _ => 1 / 5, fun _ => by norm_num, by norm_num⟩, ?_⟩
  rintro ⟨d, y, hd, hLe, h⟩
  omega

/- Denominator three over two variables. -/
example {lam : Finset (Fin 2) → ℚ} {w : Finset (Fin 2) → Finset (Fin 2) → ℚ}
    (hSF : IsShannonFlowInequality (fun B => (lam B : ℝ)) (fun X Y => (w X Y : ℝ)))
    (hlam : ∀ B, ∃ k : ℕ, (k : ℚ) = (3 : ℕ) * lam B)
    (hw : ∀ X Y, ∃ k : ℕ, (k : ℚ) = (3 : ℕ) * w X Y) :
    ∃ N : ℕ, N ≤ 18 ∧ ∃ lam' w' μ' σ', (∀ B, (lam' B : ℚ) = N * lam B) ∧
      IsIntegralShannonFlow lam' w' μ' σ' := by
  obtain ⟨N, lam', w', μ', σ', _, hN, hlam', _, hInt, _⟩ :=
    hSF.exists_small_integral (by decide) hlam hw
  have hBound : 3 * (2 ^ Fintype.card (Fin 2) - 1).factorial ≤ 18 := by decide
  exact ⟨N, hN.trans hBound, lam', w', μ', σ', hlam', hInt⟩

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
  for n in [`Polymatroid.exists_integral_multiple,
      `Polymatroid.exists_nat_solution,
      `Polymatroid.exists_nat_part,
      `Polymatroid.IsShannonFlowInequality.exists_small_integral] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
