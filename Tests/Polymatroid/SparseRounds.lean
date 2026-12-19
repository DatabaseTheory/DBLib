/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.SparseRounds
import Lean

/-!
A compressed round can be followed by the original next step. For a
nonempty ground set the resulting general bound is at most 40 n² 8ⁿ.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

variable {V : Type*} [DecidableEq V] [Fintype V] {w u v : Finset V → Finset V → ℝ}

/- The full intermediate state is preserved, including conditional terms. -/
example (h : ProofRound w u) {s : WeightedStep V} (hs : IsWeightedProofSequence [s] u v) :
    ∃ steps, IsWeightedProofSequence (steps ++ [s]) w v ∧
      steps.length ≤ 2 * 4 ^ Fintype.card V := by
  obtain ⟨steps, ht, hn⟩ := h.exists_short_sequence
  exact ⟨steps, ht.append hs, hn⟩

/- Absorb the cost of the two extra rounds into the asymptotic bound. -/
example [Nonempty V] {lam : Finset V → ℝ} (h : IsShannonFlowInequality lam w)
    (h0 : lam ∅ = 0) :
    ∃ steps, WeightedProves steps w lam ∧
      steps.length ≤ 40 * Fintype.card V ^ 2 * 8 ^ Fintype.card V := by
  obtain ⟨steps, hs, hn⟩ := h.exists_weightedProves_by_round h0
  refine ⟨steps, hs, hn.trans ?_⟩
  let n := Fintype.card V
  have h₁ : 1 ≤ n ^ 2 := Nat.pow_pos (Fintype.card_pos (α := V))
  have h₂ : 4 ^ n ≤ 8 ^ n := Nat.pow_le_pow_left (by decide) n
  have he : 4 * 4 ^ n ≤ 4 * n ^ 2 * 8 ^ n :=
    Nat.mul_le_mul (Nat.le_mul_of_pos_right 4 h₁) h₂
  rw [show (40 : ℕ) = 36 + 4 by decide, add_mul, add_mul]
  exact Nat.add_le_add_left he _

/- The single-round and general bounds use only standard axioms. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.ProofRound.exists_short_sequence,
      `Polymatroid.IsShannonFlowInequality.exists_weightedProves_by_round] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
