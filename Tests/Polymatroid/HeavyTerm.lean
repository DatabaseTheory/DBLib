/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.HeavyTerm
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Ordinary-import clients of heavy terms. The inequality
`h(012) ≤ h(01) + h(12)` has a submodularity term of `01` and
`12`. With threshold `1 / 200`, the sets `01` and `12` can be
reached, and the theorem finds a heavy target or a heavy
submodularity term. With a threshold above every weight, only
the empty set can be reached.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

/- Unit weight on the pair `(A, B)`, and zero on all others. -/
private def one (A B X Y : Finset (Fin 3)) : ℝ := if X = A then if Y = B then 1 else 0 else 0

private theorem one_nonneg (A B X Y : Finset (Fin 3)) : 0 ≤ one A B X Y := by
  unfold one
  split_ifs <;> norm_num

private theorem eq_of_one_ne_zero {A B X Y : Finset (Fin 3)} (h : one A B X Y ≠ 0) :
    X = A ∧ Y = B := by
  unfold one at h
  split_ifs at h with hX hY
  · exact ⟨hX, hY⟩
  · exact absurd rfl h
  · exact absurd rfl h

/- Monotonicity from `1` to the empty set, and submodularity of `01` and `12`. -/
private theorem witness : IsWitnessWeights (one ∅ {1}) (one {0, 1} {1, 2}) := by
  refine ⟨one_nonneg _ _, one_nonneg _ _, fun X Y h => ?_, fun X Y h => ?_⟩
  all_goals
    obtain ⟨rfl, rfl⟩ := eq_of_one_ne_zero h
    decide

private theorem sum_one (A B : Finset (Fin 3)) (f : Finset (Fin 3) → Finset (Fin 3) → ℝ) :
    ∑ X, ∑ Y, one A B X Y * f X Y = f A B := by
  simp only [one, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/- The source terms `h(01)` and `h(12)`. -/
private def weights (X Y : Finset (Fin 3)) : ℝ := one ∅ {0, 1} X Y + one ∅ {1, 2} X Y

private theorem excess_eq (Z : Finset (Fin 3)) (hZ : Z ≠ ∅) :
    ShannonFlow.excess weights (one ∅ {1}) (one {0, 1} {1, 2}) Z =
      if Z = {0, 1, 2} then 1 else 0 := by
  refine (ShannonFlow.excess_eq_iff (lam := fun Z => if Z = {0, 1, 2} then 1 else 0)).mpr
    (fun g hg => ?_) Z hZ
  simp only [weights, add_mul, Finset.sum_add_distrib, sum_one, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.empty_union, hg]
  rw [show ({0, 1} ∪ {1, 2} : Finset (Fin 3)) = {0, 1, 2} by decide,
    show ({0, 1} ∩ {1, 2} : Finset (Fin 3)) = {1} by decide]
  ring

example : (∃ B, IsHeavilyReachable weights (1 / 200) B ∧
      1 / 200 ≤ if B = ({0, 1, 2} : Finset (Fin 3)) then (1 : ℝ) else 0) ∨
    ∃ I J, IsHeavilyReachable weights (1 / 200) I ∧ IsHeavilyReachable weights (1 / 200) J ∧
      ¬ IsHeavilyReachable weights (1 / 200) (I ∪ J) ∧ 1 / 200 ≤ one {0, 1} {1, 2} I J := by
  refine exists_heavy_target_or_submodularity witness excess_eq (by norm_num) ?_
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), Fintype.card_fin]
  norm_num

/- The source term `h(01)` has unit weight, so it reaches `0`. -/
example : IsHeavilyReachable weights 1 {0} := by
  have h := (isHeavilyReachable_empty weights 1).union (Y := {0, 1}) (by
    rw [weights, one, ite_eq_left rfl, ite_eq_left rfl]
    linarith [one_nonneg ∅ {1, 2} ∅ {0, 1}])
  exact h.of_subset (by decide)

/- No source term has weight three, so nothing but the empty set can be reached. -/
example : ¬ IsHeavilyReachable weights 3 {0} := by
  rintro ⟨_ | ⟨s, r⟩, hHeavy, hr⟩
  · exact absurd hr (by simp only [IsRoute]; decide)
  · have hLe : ∀ A B X Y, one A B X Y ≤ 1 := fun A B X Y => by
      unfold one
      split_ifs <;> norm_num
    have h := hHeavy s List.mem_cons_self
    rw [weights] at h
    linarith [hLe ∅ {0, 1} s.given s.target, hLe ∅ {1, 2} s.given s.target]

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.IsHeavilyReachable.union,
      `Polymatroid.exists_heavy_target_or_submodularity] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
