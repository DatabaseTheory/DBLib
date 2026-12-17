/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.ScalingProofSequence
import Lean
import Mathlib.Tactic.Linarith

/-!
Ordinary-import clients of short proof sequences for arbitrary
integral inequalities. The triangle inequality
`2 h(012) ≤ h(01) + h(12) + h(02)` is repeated `c` times. The
number of steps grows only with the logarithm of `c`.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

private def sources : Multiset (CondTerm (Fin 3)) := {⟨∅, {0, 1}⟩, ⟨∅, {1, 2}⟩, ⟨∅, {0, 2}⟩}

private def targets : Multiset (Finset (Fin 3)) := {{0, 1, 2}, {0, 1, 2}}

private theorem balanced_triangle (c : ℕ) : Balanced (c • targets) (c • sources) 0
    (c • {({0, 1}, {1, 2}), ({0, 2}, {1})}) := fun g hg => by
  simp only [sources, targets, Multiset.insert_eq_cons, Multiset.map_nsmul, Multiset.sum_nsmul,
    Multiset.map_cons, Multiset.sum_cons, Multiset.map_singleton, Multiset.sum_singleton,
    Multiset.map_zero, Multiset.sum_zero, condVal, subVal, hg, Finset.empty_union, nsmul_eq_mul]
  rw [show ({0, 1} ∪ {1, 2} : Finset (Fin 3)) = {0, 1, 2} by decide,
    show ({0, 1} ∩ {1, 2} : Finset (Fin 3)) = {1} by decide,
    show ({0, 2} ∪ {1} : Finset (Fin 3)) = {0, 1, 2} by decide,
    show ({0, 2} ∩ {1} : Finset (Fin 3)) = ∅ by decide, hg]
  linarith

example (c : ℕ) : ∃ steps : List (WeightedStep (Fin 3)),
    WeightedProves steps (fun X Y => (c • sources).count ⟨X, Y⟩)
      (fun B => (c • targets).count B) ∧
    steps.length ≤ 72 * 3 ^ 4 * 8 ^ 3 * (1 + Nat.log 2 (c * 2)) := by
  obtain ⟨steps, hSteps, hLen⟩ := (balanced_triangle c).exists_weightedProves fun h =>
    absurd (Multiset.mem_of_mem_nsmul h) (by decide)
  refine ⟨steps, hSteps, hLen.trans_eq ?_⟩
  rw [Fintype.card_fin, Multiset.card_nsmul]
  rfl

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.IsRoute.exists_walk, `Polymatroid.Balanced.exists_weightedProves,
      `Polymatroid.IsIntegralShannonFlow.exists_weightedProves] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
