/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.ShortProofSequence
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
Ordinary-import clients of short proof sequences. The triangle
inequality with any real weight `c ≥ 1/2` has a proof sequence
whose length does not depend on `c`. The inequality
`h(02) ≤ h(0) + h(2 | 0)` tests a conditional source term and a target
smaller than the ground set. With no source terms, reaching a
subset of the starting set takes zero steps.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

/- Weight `c` on each term in a finite set, and zero on all others. -/
private def weightsOn (E : Finset (Finset (Fin 3) × Finset (Fin 3))) (c : ℝ)
    (X Y : Finset (Fin 3)) : ℝ := if (X, Y) ∈ E then c else 0

private theorem mem_of_weightsOn_ne {E : Finset (Finset (Fin 3) × Finset (Fin 3))} {c : ℝ}
    {X Y : Finset (Fin 3)} (h : weightsOn E c X Y ≠ 0) : (X, Y) ∈ E := by
  by_contra hMem
  exact h (ite_eq_right hMem)

private theorem weightsOn_nonneg (E : Finset (Finset (Fin 3) × Finset (Fin 3))) {c : ℝ}
    (hc : 0 ≤ c) (X Y : Finset (Fin 3)) : 0 ≤ weightsOn E c X Y := by
  unfold weightsOn
  split_ifs
  · exact hc
  · exact le_rfl

private theorem sum_weightsOn (E : Finset (Finset (Fin 3) × Finset (Fin 3))) (c : ℝ)
    (h : Polymatroid (Fin 3)) :
    ∑ X, ∑ Y, weightsOn E c X Y * h.cond Y X = ∑ p ∈ E, c * h.cond p.2 p.1 := by
  rw [← Finset.sum_product', Finset.univ_product_univ]
  simp only [weightsOn, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]

private def edges : Finset (Finset (Fin 3) × Finset (Fin 3)) :=
  {(∅, {0, 1}), (∅, {1, 2}), (∅, {0, 2})}

/- Three variables, three source terms and any real weight: at most `13 * 3 * 3` steps. -/
example {c : ℝ} (hc : 1 / 2 ≤ c) :
    ∃ steps, WeightedProves steps (weightsOn edges c) (fun Z => if Z = {0, 1, 2} then 1 else 0) ∧
      steps.length ≤ 117 := by
  obtain ⟨steps, hSteps, hLen⟩ :=
    exists_weightedProves_of_single_target_simple_source_terms (w := weightsOn edges c)
    (B := {0, 1, 2}) (weightsOn_nonneg edges (by linarith)) (by decide) (fun X Y hXY => by
      have hMem := mem_of_weightsOn_ne hXY
      simp only [edges, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) fun h => by
    rw [sum_weightsOn, edges, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [h.cond_empty]
    have h₁ := h.submodular {0, 1} {1, 2}
    have h₂ := h.submodular {0, 2} {1}
    rw [show ({0, 1} ∪ {1, 2} : Finset (Fin 3)) = {0, 1, 2} by decide,
      show ({0, 1} ∩ {1, 2} : Finset (Fin 3)) = {1} by decide] at h₁
    rw [show ({0, 2} ∪ {1} : Finset (Fin 3)) = {0, 1, 2} by decide,
      show ({0, 2} ∩ {1} : Finset (Fin 3)) = ∅ by decide, h.map_empty] at h₂
    nlinarith [h.nonneg {0, 1}, h.nonneg {1, 2}, h.nonneg {0, 2}]
  refine ⟨steps, hSteps, hLen.trans ?_⟩
  have hCard : (Finset.univ.filter fun p : Finset (Fin 3) × Finset (Fin 3) =>
      weightsOn edges c p.1 p.2 ≠ 0).card ≤ 3 :=
    Finset.card_le_card (t := edges) fun p hp => mem_of_weightsOn_ne (Finset.mem_filter.mp hp).2
  rw [show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide]
  omega

/- Only the two variables of the target contribute to the length bound. -/
example : ∃ steps, WeightedProves steps (weightsOn {(∅, {0}), ({0}, {2})} 1)
    (fun Z => if Z = {0, 2} then 1 else 0) ∧ steps.length ≤ 52 := by
  let E : Finset (Finset (Fin 3) × Finset (Fin 3)) := {(∅, {0}), ({0}, {2})}
  obtain ⟨steps, hSteps, hLen⟩ :=
    exists_weightedProves_of_single_target_simple_source_terms (w := weightsOn E 1)
      (B := {0, 2}) (weightsOn_nonneg E zero_le_one) (by decide) (fun X Y hXY => by
        have hMem := mem_of_weightsOn_ne hXY
        simp only [E, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide) fun h => by
      rw [sum_weightsOn, show E = {(∅, {0}), ({0}, {2})} from rfl,
        Finset.sum_insert (by decide), Finset.sum_singleton, one_mul, one_mul, h.cond_empty]
      have hComp := h.composition {0} {2}
      rw [show ({0} ∪ {2} : Finset (Fin 3)) = {0, 2} by decide] at hComp
      linarith
  refine ⟨steps, hSteps, hLen.trans ?_⟩
  have hCard : (Finset.univ.filter fun p : Finset (Fin 3) × Finset (Fin 3) =>
      weightsOn E 1 p.1 p.2 ≠ 0).card ≤ 2 :=
    Finset.card_le_card (t := E) fun p hp => mem_of_weightsOn_ne (Finset.mem_filter.mp hp).2
  rw [show ({0, 2} : Finset (Fin 3)).card = 2 by decide]
  omega

/- When k is zero, even the additive cost of a round must vanish. -/
example {T Z : Finset (Fin 3)} (hZ : Z ⊆ T) :
    IsWeightedProofSequence [] (liftedWeights 0 T) (liftedWeights 0 (T ∪ Z)) := by
  have hr : IsUnitRoutable 0 T Z := by
    refine ⟨{[]}, fun _ => 1, fun r hr => ?_, Finset.sum_singleton _ _, fun X Y => ?_⟩
    · rw [Finset.mem_singleton.mp hr]
      exact ⟨hZ, zero_le_one⟩
    · simp
  obtain ⟨steps, hsteps, hlen⟩ := hr.exists_round
  have hempty : steps = [] := by simpa using hlen
  exact hempty ▸ hsteps

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.IsUnitRoutable.exists_round,
      `Polymatroid.exists_weightedProves_of_single_target_simple_source_terms] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
