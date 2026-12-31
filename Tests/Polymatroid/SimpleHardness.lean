/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.SimpleHardness
import Mathlib.Tactic.NormNum

/-!
A single edge gives a sum of 15, which becomes the minimum of the swapped
targets. Check both sides of the decision threshold and the empty graph.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid Polymatroid.SimpleHardness

private abbrev edge : SimpleGraph (Fin 2) := ⊤

private theorem positive (v) : 0 < edge.degree v := by
  simp

private theorem alpha : edge.indepNum = 1 := by
  rw [← SimpleGraph.cliqueNum_compl, edge, compl_top, SimpleGraph.cliqueNum_bot]

private theorem edges : Fintype.card edge.edgeSet = 1 := by decide

example : IsGreatest (primalValues (constraints edge) (targets edge)) 15 := by
  have h := optimum edge positive
  rw [alpha, edges, Fintype.card_fin] at h
  norm_num at h
  exact h

example (k : ℕ) :
    16 - (k : ℝ) ∈ upperBounds (primalValues (constraints edge) (targets edge)) ↔ k ≤ 1 := by
  have h := reduction edge positive k
  rw [alpha, edges, Fintype.card_fin] at h
  norm_num at h
  exact h.symm

example : (constraints edge).length = 20 := by
  rw [constraints_length, edges, Fintype.card_fin]

attribute [-instance] SimpleGraph.fintypeEdgeSetBot in
example : IsGreatest (primalValues (constraints (⊥ : SimpleGraph (Fin 0)))
    (targets (⊥ : SimpleGraph (Fin 0)))) 0 := by
  have h := optimum (⊥ : SimpleGraph (Fin 0)) (fun v => Fin.elim0 v)
  rw [← SimpleGraph.cliqueNum_compl, compl_bot, SimpleGraph.cliqueNum_top] at h
  simpa using h
