/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.Hardness
import Mathlib.Tactic.NormNum

/-!
The graph consisting of one edge has independence number one and gives
a half-integral optimum. Varying the threshold checks the direction of
the reduction. The graph without vertices gives a zero optimum.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid Polymatroid.IndependentSet Finset

private abbrev edge : SimpleGraph (Fin 2) := ⊤

private theorem alpha : edge.indepNum = 1 := by
  rw [← SimpleGraph.cliqueNum_compl, edge, compl_top, SimpleGraph.cliqueNum_bot]

example : IsGreatest (primalValues (constraints edge) [univ]) (25 / 2) := by
  have hm : Fintype.card edge.edgeSet = 1 := by
    decide
  have he := optimum edge
  rw [alpha, hm, Fintype.card_fin] at he
  norm_num at he ⊢
  exact he

example (k : ℕ) :
    3 * (Fintype.card (Fin 2) : ℝ) + 7 * Fintype.card edge.edgeSet - k / 2 ∈
      upperBounds (primalValues (constraints edge) [univ]) ↔ k ≤ 1 := by
  rw [← reduction, alpha]

/- Use the same enumeration of edges as the generic graph construction. -/
attribute [-instance] SimpleGraph.fintypeEdgeSetBot in
example : IsGreatest (primalValues (constraints (⊥ : SimpleGraph (Fin 0))) [univ]) 0 := by
  have he := optimum (⊥ : SimpleGraph (Fin 0))
  rw [← SimpleGraph.cliqueNum_compl, compl_bot, SimpleGraph.cliqueNum_top] at he
  simpa using he
