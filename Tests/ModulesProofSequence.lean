/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.ProofSequence
import Lean
import Mathlib.Tactic.Linarith

/-!
Ordinary-import clients of proof sequences. Five steps prove
`h(012) + h(123) ≤ h(01) + h(12) + h(23)`, and a step whose terms
are not in the bag is rejected.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

private def sources : Multiset (CondTerm (Fin 4)) := {⟨∅, {0, 1}⟩, ⟨∅, {1, 2}⟩, ⟨∅, {2, 3}⟩}

private def steps : List (ProofStep (Fin 4)) :=
  [.decomposition {1} {0}, .submodularity {1} {0} {2}, .composition {1, 2} {0},
    .submodularity ∅ {2, 3} {1}, .composition {1} {2, 3}]

/- The kernel runs the steps. No axiom is added by `decide +kernel`. -/
private theorem proves_path : Proves steps sources {{0, 1, 2}, {1, 2, 3}} := by
  refine ⟨{⟨∅, {0, 1, 2}⟩, ⟨∅, {1, 2, 3}⟩}, ?_, by decide +kernel⟩
  simp only [steps, IsProofSequence]
  decide +kernel

/- Soundness turns the steps into an inequality. -/
example (h : Polymatroid (Fin 4)) :
    h {0, 1, 2} + h {1, 2, 3} ≤ h {0, 1} + h {1, 2} + h {2, 3} := by
  have hLe := proves_path.sum_le h
  simp only [sources, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, CondTerm.value, h.cond_empty] at hLe
  linarith

/- Composition needs the term `h(23 | 1)`, not `h(23)`. -/
example : ¬ IsProofSequence (V := Fin 4) [.composition {1} {2, 3}]
    {⟨∅, {1}⟩, ⟨∅, {2, 3}⟩} {⟨∅, {1, 2, 3}⟩} := by
  simp only [IsProofSequence]
  decide +kernel

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.ProofStep.sum_produces_le, `Polymatroid.IsProofSequence.sum_le,
      `Polymatroid.Proves.sum_le, ``proves_path] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
