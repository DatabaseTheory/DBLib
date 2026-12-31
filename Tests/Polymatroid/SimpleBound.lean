/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.SimpleBound
import DBLib.Polymatroid.Instances

/-!
A single constraint on two variables suffices at unit cost. Both sinks
may use the full capacity. A directed cycle with no source gives no flow.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid Finset

private def pair : List (DegreeConstraint Bool) := [⟨⟨∅, univ⟩, 1, zero_le_one⟩]

example : IsLeast (simpleFlowCosts pair univ) 1 := by
  have upper : (1 : ℝ) ∈ upperBounds (primalValues pair [univ]) := by
    rintro t ⟨h, hs, ht⟩
    have he : h.cond univ ∅ ≤ 1 := hs pair[0] (by simp [pair])
    rw [cond_empty] at he
    exact (ht _ (by simp)).trans he
  obtain ⟨M, hp, hd⟩ := simple_bound_duality pair univ (by simp [pair]) ⟨1, upper⟩
  have lower : 1 ≤ M := by
    apply hp.2
    refine ⟨step ∅, ?_, ?_⟩
    · simp [Satisfies, pair, cond_empty, step_apply]
    · simp [step_apply]
  exact le_antisymm (upper hp.1) lower ▸ hd

private def cycle : List (DegreeConstraint Bool) :=
  [⟨⟨{false}, {true}⟩, 0, le_rfl⟩, ⟨⟨{true}, {false}⟩, 0, le_rfl⟩]

example : simpleFlowCosts cycle {true} = ∅ := by
  rw [← dualValues_eq_simpleFlowCosts cycle _ (by simp [cycle]), dualValues_eq_empty_iff,
    hasFiniteBound_iff]
  have hc : emptyClosure cycle ⊆ ∅ :=
    (emptyClosure_isLeast cycle).2 (show ClosedUnder cycle ∅ by simp [ClosedUnder, cycle])
  simp [subset_empty.mp hc]
