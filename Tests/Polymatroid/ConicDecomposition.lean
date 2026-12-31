/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.ConicDecomposition
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.Real.Sqrt

/-!
Ordinary-import clients of conic decomposition. A zero target
weight stays zero in every summand. Even when the only target
is the empty set, an irrational surplus of source weight must
be recovered exactly.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

/- An inequality without the empty target decomposes into inequalities without it. -/
example {V : Type*} [DecidableEq V] [Fintype V] {lam : Finset V → ℝ}
    {w : Finset V → Finset V → ℝ} (hSF : IsShannonFlowInequality lam w) (h0 : lam ∅ = 0) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (a : Fin n → Finset V → ℕ)
      (b : Fin n → Finset V → Finset V → ℕ),
      (∀ j, a j ∅ = 0 ∧ ∃ μ σ, IsIntegralShannonFlow (a j) (b j) μ σ) ∧
      (∀ B, lam B = ∑ j, c j * a j B) ∧ ∀ X Y, w X Y = ∑ j, c j * b j X Y := by
  obtain ⟨n, c, a, b, μ, σ, hc, hI, ha, hb⟩ := hSF.exists_conic_decomposition
  refine ⟨n, c, a, b, fun j => ⟨?_, μ j, σ j, hI j⟩, ha, hb⟩
  have hsum := (ha ∅).symm.trans h0
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    mul_nonneg (hc i).le (Nat.cast_nonneg (a i ∅)))).mp hsum j (Finset.mem_univ j)
  exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hc j).ne')

/- The inequality h(∅) ≤ √2 h(0) needs no source weight to hold. The decomposition
still accounts for all of it, and every integral summand has a target. -/
example : ∃ (n : ℕ) (c : Fin n → ℝ) (a : Fin n → Finset (Fin 1) → ℕ)
    (b : Fin n → Finset (Fin 1) → Finset (Fin 1) → ℕ),
    (∀ j, 0 < c j ∧ 0 < ∑ B, a j B) ∧
    1 = ∑ j, c j * a j ∅ ∧ √2 = ∑ j, c j * b j ∅ {0} := by
  have hSF : IsShannonFlowInequality
      (fun B : Finset (Fin 1) => if B = ∅ then 1 else 0)
      (fun X Y => if X = ∅ ∧ Y = {0} then √2 else 0) := by
    refine ⟨fun B => ?_, ?_, fun X Y => ?_, fun h => ?_⟩
    · split <;> simp
    · simp
    · split
      · exact Real.sqrt_nonneg _
      · exact le_rfl
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        h.map_empty]
      refine Finset.sum_nonneg fun X _ => Finset.sum_nonneg fun Y _ => ?_
      split
      · exact mul_nonneg (Real.sqrt_nonneg _) (h.cond_nonneg _ _)
      · exact le_rfl
  obtain ⟨n, c, a, b, _, _, hc, hI, ha, hb⟩ := hSF.exists_conic_decomposition
  refine ⟨n, c, a, b, fun j => ⟨hc j, (hI j).target_pos⟩, ?_, ?_⟩
  · simpa using ha ∅
  · simpa using hb ∅ {0}

/- The decomposition relies on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  let n := `Polymatroid.IsShannonFlowInequality.exists_conic_decomposition
  unless env.contains n do
    throwError "missing: {n}"
  for a in (← Lean.collectAxioms n) do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "unexpected axiom in {n}: {a}"
