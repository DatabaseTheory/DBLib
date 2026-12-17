/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.SourceSize
import Lean
import Mathlib.Tactic.Linarith

/-!
Ordinary-import clients of the bound on the number of source
terms. The inequality `h(02) ≤ h(01) + h(2 | 0)` has a witness
that first goes down from `h(01)` to `h(0)`. Postponing this
monotonicity gives a witness that goes down to the empty set only.
If `h(0)` is the only target, then at most nine of a hundred copies
of `h(0)` are needed.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

private theorem balanced_example : Balanced (V := Fin 3) {{0, 2}} {⟨∅, {0, 1}⟩, ⟨{0}, {2}⟩}
    {({0}, {1})} 0 := fun g hg => by
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.sum_cons,
    Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_zero, Multiset.sum_zero, condVal,
    monoVal, hg, Finset.empty_union]
  rw [show ({0} ∪ {2} : Finset (Fin 3)) = {0, 2} by decide,
    show ({0} ∪ {1} : Finset (Fin 3)) = {0, 1} by decide]
  linarith

/- There is still one target, and it contains `0` and `2`. -/
example : ∃ (B : Finset (Fin 3)) (𝒟 : Multiset (CondTerm (Fin 3)))
    (ℳ 𝒮 : Multiset (Finset (Fin 3) × Finset (Fin 3))), Balanced {B} 𝒟 ℳ 𝒮 ∧ {0, 2} ⊆ B ∧
      𝒟.card = 2 ∧ ∀ p ∈ ℳ, p.1 = ∅ := by
  obtain ⟨𝒵, 𝒟, ℳ, 𝒮, hBal, h𝒵, h𝒟, hℳ⟩ := balanced_example.exists_postponed
  obtain ⟨B, 𝒵₁, hB, h𝒵₁, rfl⟩ := Multiset.rel_cons_left.mp h𝒵
  obtain rfl := Multiset.rel_zero_left.mp h𝒵₁
  exact ⟨B, 𝒟, ℳ, 𝒮, hBal, hB, (Multiset.card_eq_card_of_rel h𝒟).symm, hℳ⟩

/- There are three variables and one target. -/
example : ∃ (𝒟 : Multiset (CondTerm (Fin 3))) (ℳ 𝒮 : Multiset (Finset (Fin 3) × Finset (Fin 3))),
    𝒟 ≤ Multiset.replicate 100 ⟨∅, {0}⟩ ∧ Balanced {{0}} 𝒟 ℳ 𝒮 ∧ 𝒟.card ≤ 9 := by
  have hBal : Balanced (V := Fin 3) {{0}} (Multiset.replicate 100 ⟨∅, {0}⟩)
      (Multiset.replicate 99 (∅, {0})) 0 := fun g hg => by
    simp only [Multiset.map_replicate, Multiset.sum_replicate, Multiset.map_singleton,
      Multiset.sum_singleton, Multiset.map_zero, Multiset.sum_zero, condVal, monoVal, hg,
      Finset.empty_union, nsmul_eq_mul, Nat.cast_ofNat]
    linarith
  obtain ⟨𝒟, ℳ, 𝒮, hLe, hBal', hCard⟩ := hBal.exists_few_source_terms
  exact ⟨𝒟, ℳ, 𝒮, hLe, hBal', hCard⟩

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.Balanced.exists_postponed,
      `Polymatroid.Balanced.exists_few_source_terms] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
