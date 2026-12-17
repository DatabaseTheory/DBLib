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
whose length does not depend on `c`. The bound
`h(012) ≤ h(0) + h(1) + h(2 | 01)` has a source term with two
variables in `X`. The variables can be reached in the order
`0, 1, 2`, so it has a short proof sequence as well.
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

/- Three variables, three source terms and any real weight: at most `14 * 3 * 3 * 4` steps. -/
example {c : ℝ} (hc : 1 / 2 ≤ c) :
    ∃ steps, WeightedProves steps (weightsOn edges c) (fun Z => if Z = {0, 1, 2} then 1 else 0) ∧
      steps.length ≤ 504 := by
  obtain ⟨steps, hSteps, hLen⟩ := exists_weightedProves_of_card_le_one (w := weightsOn edges c)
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
  rw [Fintype.card_fin, show ({0, 1, 2} : Finset (Fin 3)).card = 3 by decide]
  omega

private def chain : Finset (Finset (Fin 3) × Finset (Fin 3)) :=
  {(∅, {0}), (∅, {1}), ({0, 1}, {2})}

/- A single source term whose `X` has been reached is a route. -/
private theorem isUnitRoutable_chain {T X : Finset (Fin 3)} {t : Fin 3} (hX : X ⊆ T)
    (hMem : (X, {t}) ∈ chain) : IsUnitRoutable (weightsOn chain 1) T {t} := by
  refine ⟨{[⟨X, {t}⟩]}, fun _ => 1, fun r hr => ?_, Finset.sum_singleton _ _, fun A C => ?_⟩
  · rw [Finset.mem_singleton.mp hr]
    exact ⟨⟨hX, Finset.subset_union_right⟩, zero_le_one⟩
  · rw [Finset.sum_singleton, one_mul, List.count_singleton]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := CondTerm.mk.inj (beq_iff_eq.mp h)
      rw [weightsOn, ite_eq_left hMem, Nat.cast_one]
    · rw [Nat.cast_zero]
      exact weightsOn_nonneg chain zero_le_one A C

example : ∃ steps, WeightedProves steps (weightsOn chain 1)
    (fun Z => if Z = {0, 1, 2} then 1 else 0) := by
  obtain ⟨steps, hSteps, _⟩ := exists_weightedProves_of_isUnitRoutable (w := weightsOn chain 1)
    (B := {0, 1, 2}) (weightsOn_nonneg chain zero_le_one) (by decide) [0, 1, 2] (by decide)
    fun l₁ t l₂ hEq => by
      rcases l₁ with _ | ⟨a, _ | ⟨b, _ | ⟨c, l₁⟩⟩⟩
      · cases hEq
        exact isUnitRoutable_chain (Finset.Subset.refl ∅) (by decide)
      · cases hEq
        exact isUnitRoutable_chain (Finset.empty_subset _) (by decide)
      · cases hEq
        exact isUnitRoutable_chain (X := {0, 1}) (by decide) (by decide)
      · have hLen := congrArg List.length hEq
        simp only [List.length_append, List.length_cons, List.length_nil] at hLen
        omega
  exact ⟨steps, hSteps⟩

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.IsUnitRoutable.exists_round,
      `Polymatroid.exists_weightedProves_of_isUnitRoutable,
      `Polymatroid.exists_weightedProves_of_card_le_one] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
