/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.AcyclicBound

/-!
A constraint with two conditioning variables and overlap between the two sets
admits modularization. A pair of opposite dependencies admits no acyclic order.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid Finset

private def dc : List (DegreeConstraint (Fin 4)) :=
  [⟨⟨∅, {0, 1}⟩, 1, zero_le_one⟩, ⟨⟨{0, 1}, {1, 2, 3}⟩, 0, le_rfl⟩]

private theorem acyclic : IsAcyclicDC dc := by
  refine ⟨⟨Fin.val, Fin.val_injective⟩, ?_⟩
  simp [dc]

/- The two constraints bound h(V) by one. A modular optimum exists. -/
private theorem optimum : ∃ g : Polymatroid (Fin 4), g.IsModular ∧ g.Satisfies dc ∧ g univ = 1 := by
  have upper : 1 ∈ upperBounds (primalValues dc [univ]) := by
    rintro t ⟨h, hs, ht⟩
    have ha : h.cond {0, 1} ∅ ≤ 1 := hs dc[0] (by simp [dc])
    have hb : h.cond {1, 2, 3} {0, 1} ≤ 0 := hs dc[1] (by simp [dc])
    rw [cond_empty] at ha
    apply (ht univ (by simp)).trans
    have he : ({0, 1} ∪ {1, 2, 3} : Finset (Fin 4)) = univ := by decide
    rw [← he, ← h.composition]
    exact (add_le_of_nonpos_right hb).trans ha
  obtain ⟨g, hg, hs, hp⟩ := acyclic.exists_modular_optimum ⟨1, upper⟩
  refine ⟨g, hg, hs, le_antisymm (upper hp.1) (hp.2 ?_)⟩
  exact ⟨step ∅, by simp [Satisfies, dc, Polymatroid.cond, step_apply], by simp [step_apply]⟩

example : 1 ∈ modularValues dc := by
  rw [← acyclic.values_eq_modularValues]
  obtain ⟨g, _, hs, he⟩ := optimum
  exact ⟨g, hs, he⟩

private def cycle : List (DegreeConstraint Bool) :=
  [⟨⟨{false}, {true}⟩, 0, le_rfl⟩, ⟨⟨{true}, {false}⟩, 0, le_rfl⟩]

example : ¬ IsAcyclicDC cycle := by
  rintro ⟨π, h⟩
  have hab : π false < π true := h cycle[0] (by simp [cycle]) _ (by decide) _ (by decide)
  exact hab.not_ge (h cycle[1] (by simp [cycle]) _ (by decide) _ (by decide)).le
