/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.BoundDuality
import DBLib.Polymatroid.Instances

/-!
The closure reaches a target through a chain of dependencies but cannot
enter a disjoint cycle. With a target in each component the common optimum
is one. With both targets in the cycle the dual is infeasible.
The fractional cover examples test repeated edges and an uncovered vertex.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

private def dc : List (DegreeConstraint (Fin 4)) :=
  [⟨⟨{0}, {1}⟩, 0, le_rfl⟩, ⟨⟨∅, {0}⟩, 1, zero_le_one⟩,
   ⟨⟨{2}, {3}⟩, 0, le_rfl⟩, ⟨⟨{3}, {2}⟩, 0, le_rfl⟩]

private theorem mixed_finite : HasFiniteBound dc [{2}, {1}] := by
  have hc := (emptyClosure_isLeast dc).1
  apply (hasFiniteBound_iff dc _).2
  have h0 : {0} ⊆ emptyClosure dc := hc dc[1] (by simp [dc]) (Finset.empty_subset _)
  exact ⟨{1}, by simp, hc dc[0] (by simp [dc]) h0⟩

private theorem cycle_unbounded : ¬ HasFiniteBound dc [{2}, {3}] := by
  have hs : emptyClosure dc ⊆ {0, 1} := by
    apply (emptyClosure_isLeast dc).2
    change ClosedUnder dc {0, 1}
    simp [ClosedUnder, dc]
  rw [hasFiniteBound_iff]
  rintro ⟨B, hB, hb⟩
  have := hb.trans hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
  rcases hB with rfl | rfl <;> simp at this

/- The step polymatroid gives both targets value one. No feasible polymatroid
can give {1} more than one, since h(1 | 0) = 0 and h(0) ≤ 1. -/
private theorem mixed_optimum :
    IsGreatest (primalValues dc [{2}, {1}]) 1 ∧ IsLeast (dualValues dc [{2}, {1}]) 1 := by
  obtain ⟨M, hp, hd⟩ := bound_duality _ _ mixed_finite
  have lower : 1 ≤ M := by
    apply hp.2
    refine ⟨step ∅, ?_, ?_⟩
    · simp [Satisfies, dc, Polymatroid.cond, step_apply]
    · simp [step_apply]
  have upper : M ≤ 1 := by
    obtain ⟨h, hs, ht⟩ := hp.1
    have h0 : h.cond {0} ∅ ≤ 1 := hs dc[1] (by simp [dc])
    have h1 : h.cond {1} {0} ≤ 0 := hs dc[0] (by simp [dc])
    rw [cond_empty] at h0
    refine (ht {1} (by simp)).trans ((h.mono (Finset.subset_union_right (s₁ := {0}))).trans ?_)
    rw [← h.composition]
    exact (add_le_of_nonpos_right h1).trans h0
  exact le_antisymm upper lower ▸ And.intro hp hd

example : ∃ lam, IsGreatest (weightedValues dc [{2}, {1}] lam) 1 := by
  obtain ⟨lam, _, _, M, hp, hw⟩ := exists_optimal_target_weights _ _ mixed_finite
  exact ⟨lam, hp.unique mixed_optimum.1 ▸ hw⟩

example : dualValues dc [{2}, {3}] = ∅ :=
  (dualValues_eq_empty_iff _ _).2 cycle_unbounded

example (lam : Fin 2 → ℝ) (hl : ∀ j, 0 ≤ lam j) (hsum : ∑ j, lam j = 1) :
    ¬ BddAbove (weightedValues dc [{2}, {3}] lam) :=
  weightedValues_unbounded _ _ cycle_unbounded lam hl hsum

/- Repeating the whole edge with costs one and zero makes the optimum zero. -/
private def repeated : List (DegreeConstraint Unit) :=
  [⟨⟨∅, Finset.univ⟩, 1, zero_le_one⟩, ⟨⟨∅, Finset.univ⟩, 0, le_rfl⟩]

example : IsLeast (fractionalCoverCosts repeated) 0 := by
  obtain ⟨M, hp, hd⟩ := bound_eq_min_fractionalCover repeated (by simp [repeated])
    (fun v => ⟨repeated[0], by simp [repeated], Finset.mem_univ v⟩)
  obtain ⟨h, hs, rfl⟩ := hp.1
  have hle : h.cond Finset.univ ∅ ≤ 0 := hs repeated[1] (by simp [repeated])
  rw [cond_empty] at hle
  exact le_antisymm hle (h.nonneg _) ▸ hd

example : fractionalCoverCosts ([] : List (DegreeConstraint Unit)) = ∅ := by
  rw [← dualValues_eq_fractionalCoverCosts _ (by simp), dualValues_eq_empty_iff]
  exact unbounded_of_uncovered _ () (by simp)

/- Edge {0, 1} covers the target {0}. The uncovered variable 2 matters only
when it belongs to the target. -/
private def singleEdge : List (DegreeConstraint (Fin 3)) :=
  [⟨⟨∅, {0, 1}⟩, 1, zero_le_one⟩]

example : IsLeast (fractionalCoverCostsOn singleEdge {0}) 1 := by
  obtain ⟨M, hp, hd⟩ := bound_eq_min_fractionalCoverOn singleEdge {0}
    (by simp [singleEdge]) (by simp [singleEdge])
  have lower : 1 ≤ M := by
    apply hp.2
    exact ⟨step ∅, by simp [Satisfies, singleEdge, cond_empty, step_apply], by simp [step_apply]⟩
  obtain ⟨h, hs, rfl⟩ := hp.1
  have he : h.cond {0, 1} ∅ ≤ 1 := hs singleEdge[0] (by simp [singleEdge])
  rw [cond_empty] at he
  have upper := (h.mono (show {0} ⊆ ({0, 1} : Finset (Fin 3)) by decide)).trans he
  exact le_antisymm upper lower ▸ hd

example : ¬ HasFiniteBound singleEdge [{0, 2}] :=
  unbounded_of_uncovered_mem singleEdge (v := 2) (by decide) (by simp [singleEdge])
