/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.IntegralRounds
import DBLib.Polymatroid.ConicDecomposition
import Lean

/-!
The depth bound gives a weighted proof sequence with the original
source and target weights. Proofs of different depths can be superimposed.
Two independent compositions may share an unconditional term if they
take disjoint shares of its weight.
The intermediate claims also apply to a single remaining target
and to identities with additional targets after postponement.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

variable {V : Type*} [DecidableEq V]

/- Two half-weight compositions together require just one copy of h(X). -/
example (X Y Z : Finset V) :
    let s := ProofStep.composition X Y
    let t := ProofStep.composition X Z
    ProofRound ((1 / 2 : ℝ) • termWeights s.consumes + (1 / 2 : ℝ) • termWeights t.consumes)
      ((1 / 2 : ℝ) • termWeights s.produces + (1 / 2 : ℝ) • termWeights t.produces) := by
  have h : (0 : ℝ) ≤ 1 / 2 := div_nonneg zero_le_one zero_le_two
  exact (ProofRound.step _ h).add (.step _ h)

/- Read all the rounds as ordinary weighted steps and check the final weights. -/
example [Fintype V] {lam : Finset V → ℕ} {w μ σ : Finset V → Finset V → ℕ}
    (h : IsIntegralShannonFlow lam w μ σ) (h0 : lam ∅ = 0) :
    ∃ v steps, ProofRounds (18 * Fintype.card V ^ 2 * 2 ^ Fintype.card V + 2)
      (fun X Y => (w X Y : ℝ)) v ∧ IsWeightedProofSequence steps (fun X Y => w X Y) v ∧
      WeightedProves steps (fun X Y => w X Y) (fun B => lam B) := by
  obtain ⟨v, hr, hz⟩ := h.exists_proofRounds h0
  obtain ⟨steps, hs⟩ := hr.exists_sequence
  exact ⟨v, steps, hr, hs, v, hs, hz⟩

/- Integral proofs of possibly different depths, with real coefficients
that may vanish. Check the weighted sequence for the combined inequality. -/
example {ι : Type*} [Fintype ι] {R : ℕ} {k : ι → ℕ} (hk : ∀ j, k j ≤ R)
    {a : ι → Finset V → ℕ} {w : ι → Finset V → Finset V → ℕ}
    {c : ι → ℝ} (hc : ∀ j, 0 ≤ c j)
    (h : ∀ j, ∃ v, ProofRounds (k j) (fun X Y => (w j X Y : ℝ)) v ∧
      ∀ B, (a j B : ℝ) ≤ v ∅ B) :
    ∃ steps, WeightedProves steps (fun X Y => ∑ j, c j * w j X Y)
      (fun B => ∑ j, c j * a j B) := by
  obtain ⟨v, hr, hz⟩ := ProofRounds.conic_combination (a := fun j X Y => (w j X Y : ℝ))
    (lam := fun j B => (a j B : ℝ)) hc fun j => ⟨k j, hk j, h j⟩
  obtain ⟨steps, hs⟩ := hr.exists_sequence
  exact ⟨steps, v, hs, hz⟩

/- The extra targets introduced by postponement still fit within the
original source count when the new identity has no trivial terms. -/
example [Fintype V] {Z : Multiset (Finset V)} {D : Multiset (CondTerm V)}
    {M S : Multiset (Finset V × Finset V)} (h : Balanced Z D M S) (hz : ∅ ∉ Z) :
    ∃ D' T S' C, Balanced T D' 0 S' ∧
      ProofRound (termWeights D) (termWeights D') ∧
      ProofRound (termWeights (targetTerms T)) (termWeights (targetTerms Z + C)) ∧
      ((∀ t ∈ D', ¬ t.target ⊆ t.given) →
        (∀ p ∈ S', ¬ p.1 ⊆ p.2 ∧ ¬ p.2 ⊆ p.1) → T.card ≤ D.card) := by
  obtain ⟨D', T, S', C, hc, ht, hb, hi, hf⟩ := h.exists_without_monotonicity hz
  refine ⟨D', T, S', C, hb, hi, hf, fun hd hs => ?_⟩
  obtain ⟨_, _, _, he, _, _, hn⟩ := hb.counting_bounds ht hd hs
  rw [← hc, he, Multiset.card_add, targetTerms, Multiset.card_map]
  exact hn.trans (Nat.le_add_right _ _)

/- A three-round pass decreases the potential even if no target is met.
Halving a singleton, on the other hand, must produce the target. -/
example [Fintype V] {B : Finset V} {D : Multiset (CondTerm V)}
    {S : Multiset (Finset V × Finset V)} (h : Balanced {B} D 0 S) (hb : B ≠ ∅) :
    (∃ Z E S' C, Balanced Z E 0 S' ∧ E.card + 2 * S'.card < D.card + 2 * S.card ∧
      ProofRounds 3 (termWeights D) (termWeights (C + E))) ∧
    ∃ F, ProofRounds (6 * Fintype.card V ^ 2) (termWeights D) (termWeights F) ∧
      targetTerms {B} ≤ F := by
  have hz : ∅ ∉ ({B} : Multiset (Finset V)) := by simp [Ne.symm hb]
  constructor
  · obtain ⟨P, Z, E, S', C, _, hbal, hn, hr⟩ := h.exists_three_rounds hz
    rw [Multiset.card_singleton] at hn
    rw [add_right_comm] at hr
    exact ⟨Z, E, S', targetTerms P + C, hbal, hn.trans (min_le_left _ _), hr⟩
  · obtain ⟨P, Z, E, _, C, he, _, hn, hr⟩ := h.exists_half_targets hz
    rw [Multiset.card_singleton] at hn
    obtain rfl : Z = 0 := Multiset.card_eq_zero.mp (by omega)
    rw [add_zero] at he
    refine ⟨_, hr, ?_⟩
    rw [he]
    exact (Multiset.le_add_right _ E).trans (Multiset.le_add_right _ C)

/- The round construction relies on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.IsIntegralShannonFlow.exists_proofRounds,
      `Polymatroid.IsIntegralShannonFlow.exists_bounded_decomposition,
      `Polymatroid.Balanced.exists_without_monotonicity,
      `Polymatroid.Balanced.counting_bounds,
      `Polymatroid.Balanced.exists_three_rounds,
      `Polymatroid.Balanced.exists_half_targets,
      `Polymatroid.ProofRounds.conic_combination,
      `Polymatroid.ProofRounds.exists_sequence] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
