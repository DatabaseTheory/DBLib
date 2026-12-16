/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.ProofSequence
import DBLib.Polymatroid.ProofSequenceExistence
import DBLib.Polymatroid.Reset
import DBLib.Polymatroid.WitnessSize
import Lean
import Mathlib.Tactic.Linarith

/-!
Ordinary-import clients of proof sequences. Five steps prove
`h(012) + h(123) ≤ h(01) + h(12) + h(23)`, and a step whose terms
are not in the bag is rejected. Proof sequences and integral
witnesses are converted into each other, except when the empty set
is a target. A single round leaves an integral inequality with a
smaller witness. The length of a proof sequence is bounded without
a witness. The Reset Lemma drops a source term and keeps at least
one of two targets.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

private def sources : Multiset (CondTerm (Fin 4)) := {⟨∅, {0, 1}⟩, ⟨∅, {1, 2}⟩, ⟨∅, {2, 3}⟩}

private def steps : List (ProofStep (Fin 4)) :=
  [.decomposition {1} {0}, .submodularity {1} {0} {2}, .composition {1, 2} {0},
    .submodularity ∅ {2, 3} {1}, .composition {1} {2, 3}]

/- The kernel runs the steps. No axiom is added by `decide +kernel`. -/
private theorem proves_path : Proves steps sources {{0, 1, 2}, {1, 2, 3}} := by
  refine ⟨{⟨∅, {0, 1, 2}⟩, ⟨∅, {1, 2, 3}⟩}, ?_, by decide +kernel⟩
  simp only [steps, IsProofSequence]
  decide +kernel

/- Soundness turns the steps into an inequality. -/
example (h : Polymatroid (Fin 4)) :
    h {0, 1, 2} + h {1, 2, 3} ≤ h {0, 1} + h {1, 2} + h {2, 3} := by
  have hLe := proves_path.sum_le h
  simp only [sources, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, CondTerm.value, h.cond_empty] at hLe
  linarith

/- Composition needs the term `h(23 | 1)`, not `h(23)`. -/
example : ¬ IsProofSequence (V := Fin 4) [.composition {1} {2, 3}]
    {⟨∅, {1}⟩, ⟨∅, {2, 3}⟩} {⟨∅, {1, 2, 3}⟩} := by
  simp only [IsProofSequence]
  decide +kernel

/- The steps determine an integral witness, and the witness gives steps again. -/
example : ∃ μ σ, IsIntegralShannonFlow
    (fun B => ({{0, 1, 2}, {1, 2, 3}} : Multiset (Finset (Fin 4))).count B)
    (fun X Y => sources.count ⟨X, Y⟩) μ σ ∧
    ∃ steps', Proves steps' sources {{0, 1, 2}, {1, 2, 3}} ∧
      steps'.length ≤ 3 + ∑ X, ∑ Y, μ X Y + 3 * ∑ X, ∑ Y, σ X Y := by
  obtain ⟨μ, σ, hInt⟩ := proves_path.exists_isIntegralShannonFlow (by decide)
  exact ⟨μ, σ, hInt, hInt.exists_proves (by decide)⟩

/- The first round shrinks the quantity that bounds the number of steps. -/
example : ∃ (steps' : List (ProofStep (Fin 4))) (𝒟' : Multiset (CondTerm (Fin 4)))
    (μ σ μ' σ' : Finset (Fin 4) → Finset (Fin 4) → ℕ), IsProofSequence steps' sources 𝒟' ∧
      IsIntegralShannonFlow
        (fun B => ({{0, 1, 2}, {1, 2, 3}} : Multiset (Finset (Fin 4))).count B)
        (fun X Y => 𝒟'.count ⟨X, Y⟩) μ' σ' ∧
      𝒟'.card + ∑ X, ∑ Y, μ' X Y + 3 * ∑ X, ∑ Y, σ' X Y <
        3 + ∑ X, ∑ Y, μ X Y + 3 * ∑ X, ∑ Y, σ X Y := by
  obtain ⟨μ, σ, hInt⟩ := proves_path.exists_isIntegralShannonFlow (by decide)
  obtain ⟨steps', 𝒟', μ', σ', hNe, _, hSeq, hInt', hCard⟩ :=
    hInt.exists_round (by decide) (by decide +kernel)
  exact ⟨steps', 𝒟', μ, σ, μ', σ', hSeq, hInt',
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil hNe)) hCard⟩

/- Three source terms over four variables need at most `(1 + 3 * 10) * 3` steps. -/
example : ∃ steps', Proves steps' sources {{0, 1, 2}, {1, 2, 3}} ∧ steps'.length ≤ 93 := by
  obtain ⟨μ, σ, hInt⟩ := proves_path.exists_isIntegralShannonFlow (by decide)
  exact hInt.exists_short_proof (by decide)

/- A trivial monotonicity can have any weight, so the bound does not count it. -/
example (c : ℝ) {Z : Finset (Fin 2)} (hZ : Z ≠ ∅) : ShannonFlow.excess (fun _ _ => 0)
    (fun X Y => if X = {0} then if Y = {0} then c else 0 else 0) (fun _ _ => 0) Z = 0 := by
  refine (ShannonFlow.excess_eq_iff (lam := fun _ => 0)).mpr (fun g _ => ?_) Z hZ
  have h : ∀ X Y : Finset (Fin 2), (if X = {0} then if Y = {0} then c else 0 else 0) *
      (g (X ∪ Y) - g X) = 0 := fun X Y => by
    split_ifs with hX hY
    · rw [hX, hY, Finset.union_self, sub_self, mul_zero]
    · exact zero_mul _
    · exact zero_mul _
  simp only [h, zero_mul, Finset.sum_const_zero, sub_self]

/- The Reset Lemma also lowers the bound with the factor three. -/
example {𝒟 : Multiset (CondTerm (Fin 4))} {𝒵 : Multiset (Finset (Fin 4))}
    {ℳ 𝒮 : Multiset (Finset (Fin 4) × Finset (Fin 4))} (hBal : Balanced 𝒵 𝒟 ℳ 𝒮)
    {W : Finset (Fin 4)} (hW : ⟨∅, W⟩ ∈ 𝒟) :
    ∃ (𝒵' : Multiset (Finset (Fin 4))) (𝒟' : Multiset (CondTerm (Fin 4)))
      (ℳ' 𝒮' : Multiset (Finset (Fin 4) × Finset (Fin 4))), Balanced 𝒵' 𝒟' ℳ' 𝒮' ∧
      𝒟'.card + ℳ'.card + 3 * 𝒮'.card < 𝒟.card + ℳ.card + 3 * 𝒮.card := by
  obtain ⟨𝒵', 𝒟', ℳ', 𝒮', h, _, _, _, h𝒮, hCard⟩ := hBal.reset hW
  exact ⟨𝒵', 𝒟', ℳ', 𝒮', h, by omega⟩

/- Dropping the source term `h(12)` leaves an integral inequality with at least one target. -/
example : ∃ (𝒟' : Multiset (CondTerm (Fin 4))) (𝒵' : Multiset (Finset (Fin 4)))
    (μ' σ' : Finset (Fin 4) → Finset (Fin 4) → ℕ),
    𝒟' ≤ {⟨∅, {0, 1}⟩, ⟨∅, {2, 3}⟩} ∧ 𝒵' ≤ {{0, 1, 2}, {1, 2, 3}} ∧ 1 ≤ 𝒵'.card ∧
      IsIntegralShannonFlow (fun B => 𝒵'.count B) (fun X Y => 𝒟'.count ⟨X, Y⟩) μ' σ' := by
  obtain ⟨μ, σ, hInt⟩ := proves_path.exists_isIntegralShannonFlow (by decide)
  obtain ⟨𝒟', 𝒵', μ', σ', h𝒟, h𝒵, hCard, hInt', _⟩ := hInt.reset (W := {1, 2}) (by decide)
  have hPos : 1 ≤ 𝒵'.card := Nat.le_of_succ_le_succ hCard
  refine ⟨𝒟', 𝒵', μ', σ', ?_, h𝒵, hPos, hInt' (Multiset.card_pos.mp hPos)⟩
  rwa [show sources.erase ⟨∅, {1, 2}⟩ = {⟨∅, {0, 1}⟩, ⟨∅, {2, 3}⟩} by decide] at h𝒟

/- Without source terms no step can run, so `h(∅)` has no proof sequence. -/
example (steps' : List (ProofStep (Fin 1))) : ¬ Proves steps' 0 {∅} := by
  rintro ⟨𝒟', hSeq, h𝒵⟩
  cases steps' with
  | nil =>
    obtain rfl : 0 = 𝒟' := hSeq
    exact absurd h𝒵 (by decide)
  | cons s rest =>
    have hMem := Multiset.card_le_card hSeq.1
    cases s <;> exact absurd hMem (Nat.not_succ_le_zero _)

/- The flow balance equations do not notice the empty target. -/
example : IsIntegralShannonFlow (fun B => ({∅} : Multiset (Finset (Fin 1))).count B)
    (fun X Y => (0 : Multiset (CondTerm (Fin 1))).count ⟨X, Y⟩) (fun _ _ => 0) (fun _ _ => 0) := by
  refine ⟨by decide, fun Z hZ => ?_⟩
  rw [Multiset.count_singleton, if_neg hZ]
  simp only [ShannonFlow.excess, Multiset.count_zero, Nat.cast_zero, Finset.sum_const_zero,
    sub_zero, add_zero]

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.ProofStep.sum_produces_le, `Polymatroid.IsProofSequence.sum_le,
      `Polymatroid.Proves.sum_le, ``proves_path, `Polymatroid.Balanced.exists_round,
      `Polymatroid.IsIntegralShannonFlow.exists_round,
      `Polymatroid.IsIntegralShannonFlow.exists_proves,
      `Polymatroid.Proves.exists_isIntegralShannonFlow,
      `Polymatroid.exists_isIntegralShannonFlow_iff_exists_proves,
      `Polymatroid.isShannonFlowInequality_iff_exists_proves,
      `Polymatroid.ShannonFlow.sum_witness_le,
      `Polymatroid.IsShannonFlowInequality.exists_small_witness,
      `Polymatroid.IsIntegralShannonFlow.exists_small_witness,
      `Polymatroid.IsIntegralShannonFlow.exists_short_proof,
      `Polymatroid.Balanced.reset, `Polymatroid.IsIntegralShannonFlow.reset] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
