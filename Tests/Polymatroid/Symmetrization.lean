/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.Symmetrization
import DBLib.Polymatroid.Instances
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
The original targets have values 0, x, x with x at most one. The cyclic
construction gives a common maximum of 2/3. Check the wraparound at the
last copy and that removing the unit bound makes the average unbounded.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid Polymatroid.Symmetrization

private def dc : List (DegreeConstraint Unit) := [⟨⟨∅, {()}⟩, 1, zero_le_one⟩]

private def B (i : Fin 3) : Finset Unit := if i = 0 then ∅ else {()}

example : (2, ()) ∉ target B 1 ∧ (2, ()) ∈ target B 2 := by
  simp only [mem_target]
  decide

private theorem total (h : Polymatroid Unit) :
    ∑ i, h (B i) = h {()} + h {()} := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_two]
  change h ∅ + (h {()} + h {()}) = _
  rw [h.map_empty, zero_add]

example : IsGreatest (primalValues (constraints 3 3 dc) (targets B)) (2 / 3) := by
  constructor
  · apply (average dc B _).mpr
    refine ⟨step ∅, ?_, ?_⟩
    · simp [Satisfies, dc, cond_empty, step_apply]
    · rw [total]
      norm_num [step_apply]
  · intro t ht
    obtain ⟨h, hs, hl⟩ := (average dc B t).mp ht
    have h1 : h {()} ≤ 1 := by simpa [dc, Satisfies, cond_empty] using hs
    rw [total] at hl
    apply hl.trans
    norm_num
    linarith

example (t : ℝ) : t ∈ primalValues (constraints 3 3 []) (targets B) := by
  rw [average]
  let h := conic {∅} (fun _ : Finset Unit => 3 * max t 0)
    (fun _ _ => mul_nonneg (by norm_num) (le_max_right _ _)) step
  refine ⟨h, by simp [Satisfies], ?_⟩
  rw [total]
  have h1 : h {()} = 3 * max t 0 := by simp [h, conic_apply, step_apply]
  rw [h1]
  norm_num
  linarith [le_max_left t 0, le_max_right t 0]
