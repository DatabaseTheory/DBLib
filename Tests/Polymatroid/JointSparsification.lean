/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.JointSparsification
import Lean
import Mathlib.Tactic.Ring

/-!
Joint sparsification preserves the entire output when a decomposition
feeds a later composition through two increases in the conditioning set.
The general theorem gives the claimed asymptotic bound for n ≥ 1.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

variable {V : Type*} [DecidableEq V] [Fintype V]

/- A conditional term travels from X to X ∪ A and then X ∪ A ∪ B.
The composition uses a second whole term set aside at the beginning. -/
example (X Y A B : Finset V) (c : ℝ) (hc : 0 ≤ c) :
    let Z := X ∪ A ∪ B
    let d := ProofStep.decomposition X Y
    let t := ProofStep.composition Z Y
    ∃ steps, IsWeightedProofSequence steps
      (c • termWeights d.consumes + c • termWeights {⟨∅, Z⟩})
      (c • termWeights {⟨∅, X⟩} + c • termWeights t.produces) ∧
      steps.length ≤ 6 * (4 ^ Fintype.card V + 4 * 2 ^ Fintype.card V) := by
  intro Z d t
  let a := c • termWeights ({⟨∅, X⟩} : Multiset (CondTerm V))
  let b := c • termWeights ({⟨∅, Z⟩} : Multiset (CondTerm V))
  have ha : ProofRound a a := .idle fun _ _ => mul_nonneg hc (Nat.cast_nonneg _)
  have hb : ProofRound b b := .idle fun _ _ => mul_nonneg hc (Nat.cast_nonneg _)
  have hd := (ProofRound.step d hc).add hb
  have ht := ha.add (ProofRound.step t hc)
  rw [show d = .decomposition X Y from rfl, ProofStep.produces,
    Multiset.insert_eq_cons, ← Multiset.singleton_add, termWeights_add, smul_add] at hd
  rw [show t = .composition Z Y from rfl, ProofStep.consumes,
    Multiset.insert_eq_cons, ← Multiset.singleton_add, termWeights_add, smul_add,
    add_comm b, ← add_assoc] at ht
  have h₁ := (ha.add (ProofRound.step (.submodularity X Y A) hc)).add hb
  have h₂ := (ha.add (ProofRound.step (.submodularity (X ∪ A) Y B) hc)).add hb
  apply ProofRounds.exists_jointly_sparse_sequence
  exact .cons hd (.cons h₁ (.cons h₂ (.cons ht (.nil fun _ _ =>
    add_nonneg (mul_nonneg hc (Nat.cast_nonneg _)) (mul_nonneg hc (Nat.cast_nonneg _))))))

/- Absorb both lower-order terms into a constant times n² 4ⁿ. -/
example [Nonempty V] {w : Finset V → Finset V → ℝ} {lam : Finset V → ℝ}
    (h : IsShannonFlowInequality lam w) (h0 : lam ∅ = 0) :
    ∃ steps, WeightedProves steps w lam ∧
      steps.length ≤ 126 * Fintype.card V ^ 2 * 4 ^ Fintype.card V := by
  obtain ⟨steps, hs, hn⟩ := h.exists_short_weightedProves h0
  refine ⟨steps, hs, hn.trans ?_⟩
  let n := Fintype.card V
  have hp : 1 ≤ n ^ 2 := Nat.pow_pos (Fintype.card_pos (α := V))
  have he : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
  calc
    _ ≤ (108 * n ^ 2 + 6 * n ^ 2) * 4 ^ n + 12 * n ^ 2 * 4 ^ n :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right 6 hp) _))
        (Nat.mul_le_mul (Nat.le_mul_of_pos_right 12 hp) he)
    _ = 126 * n ^ 2 * 4 ^ n := by ring

/- Check the dependencies of both public bounds. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.ProofRounds.exists_jointly_sparse_sequence,
      `Polymatroid.IsShannonFlowInequality.exists_short_weightedProves] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
