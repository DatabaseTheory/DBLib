/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.WeightedProofSequence
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Parallel rounds of weighted proof steps. A round partitions the initial
weights among individual steps and an unused remainder. Adding two rounds
adds their inputs and outputs, so no step relies on another step in the
same round. A sequence of rounds can be read as a weighted proof sequence.

Key declarations:

* `Polymatroid.ProofRound`
* `Polymatroid.ProofRounds`
* `Polymatroid.ProofRounds.conic_combination`
* `Polymatroid.ProofRounds.exists_sequence`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

/-- Weights of terms in a bag, counted with multiplicity. -/
@[expose] public def termWeights (D : Multiset (CondTerm V)) : Finset V → Finset V → ℝ :=
  fun X Y => D.count ⟨X, Y⟩

/-- Taking the union of two bags adds their weights. -/
public theorem termWeights_add (D E : Multiset (CondTerm V)) :
    termWeights (D + E) = termWeights D + termWeights E := by
  funext X Y
  simp [termWeights]

/-- A finite batch of steps whose combined inputs are available at the start. -/
public inductive ProofRound : (Finset V → Finset V → ℝ) → (Finset V → Finset V → ℝ) → Prop
  /-- Leave unused weight unchanged. -/
  | idle {w} (hw : ∀ X Y, 0 ≤ w X Y) : ProofRound w w
  /-- Allocate precisely the inputs of one weighted step. -/
  | step (s : ProofStep V) {c : ℝ} (hc : 0 ≤ c) :
      ProofRound (c • termWeights s.consumes) (c • termWeights s.produces)
  /-- Run two batches together on their respective shares of the weights. -/
  | add {w u w' u'} : ProofRound w w' → ProofRound u u' → ProofRound (w + u) (w' + u')

/-- A sequence of exactly `r` rounds, allowing empty rounds. -/
public inductive ProofRounds :
    ℕ → (Finset V → Finset V → ℝ) → (Finset V → Finset V → ℝ) → Prop
  /-- With no rounds the initial weights are unchanged. -/
  | nil {w} (hw : ∀ X Y, 0 ≤ w X Y) : ProofRounds 0 w w
  /-- The output weights of one round are the input weights of the next. -/
  | cons {r w u v} : ProofRound w u → ProofRounds r u v → ProofRounds (r + 1) w v

variable {w u v z : Finset V → Finset V → ℝ} {r k : ℕ}

/-- A round begins with nonnegative weights. -/
public theorem ProofRound.nonneg (h : ProofRound w u) : ∀ X Y, 0 ≤ w X Y := by
  induction h with
  | idle hw => exact hw
  | step s hc => exact fun _ _ => mul_nonneg hc (Nat.cast_nonneg _)
  | add _ _ ih ih' => exact fun X Y => add_nonneg (ih X Y) (ih' X Y)

/-- Scaling a round scales the input and output of every step together. -/
public theorem ProofRound.scale (h : ProofRound w u) {c : ℝ} (hc : 0 ≤ c) :
    ProofRound (c • w) (c • u) := by
  induction h with
  | idle hw => exact .idle fun X Y => mul_nonneg hc (hw X Y)
  | step s hd =>
    rw [smul_smul, smul_smul]
    exact .step s (mul_nonneg hc hd)
  | add _ _ ih ih' =>
    rw [smul_add, smul_add]
    exact ih.add ih'

/-- The steps of a round give a weighted proof sequence. -/
public theorem ProofRound.exists_sequence (h : ProofRound w u) :
    ∃ steps, IsWeightedProofSequence steps w u := by
  induction h with
  | idle _ => exact ⟨[], rfl⟩
  | @step s c hc =>
    refine ⟨[⟨c, s⟩], hc, fun X Y => le_rfl, ?_⟩
    simp [IsWeightedProofSequence, WeightedStep.apply, termWeights, funext_iff]
  | add h₁ h₂ ih ih' =>
    obtain ⟨_, hs⟩ := ih
    obtain ⟨_, ht⟩ := ih'
    exact ⟨_, hs.add ht h₁.nonneg h₂.nonneg⟩

/-- Reading consecutive rounds in order gives a weighted proof sequence. -/
public theorem ProofRounds.exists_sequence (h : ProofRounds r w u) :
    ∃ steps, IsWeightedProofSequence steps w u := by
  induction h with
  | nil _ => exact ⟨[], rfl⟩
  | cons hr _ ih =>
    obtain ⟨_, hs⟩ := hr.exists_sequence
    obtain ⟨_, ht⟩ := ih
    exact ⟨_, hs.append ht⟩

/-- A sequence of empty rounds. -/
public theorem ProofRounds.idle (r : ℕ) (hw : ∀ X Y, 0 ≤ w X Y) : ProofRounds r w w := by
  induction r with
  | zero => exact .nil hw
  | succ _ ih => exact .cons (.idle hw) ih

/-- Run one sequence after another. -/
public theorem ProofRounds.append (h : ProofRounds r w u) (h' : ProofRounds k u v) :
    ProofRounds (r + k) w v := by
  induction h with
  | nil _ => rwa [zero_add]
  | cons hr _ ih =>
    rw [Nat.succ_add]
    exact .cons hr (ih h')

/-- Pad a shorter proof with empty rounds at the end. -/
public theorem ProofRounds.pad (h : ProofRounds r w u) (hr : r ≤ k) : ProofRounds k w u := by
  have hu : ∀ X Y, 0 ≤ u X Y := by
    clear hr
    induction h with
    | nil hw => exact hw
    | cons _ _ ih => exact ih
  rw [← Nat.add_sub_of_le hr]
  exact h.append (.idle _ hu)

/-- Superimpose two proofs of the same depth. -/
public theorem ProofRounds.add (h : ProofRounds r w u) (h' : ProofRounds r v z) :
    ProofRounds r (w + v) (u + z) := by
  induction h generalizing v z with
  | nil hw =>
    cases h' with
    | nil hv => exact .nil fun X Y => add_nonneg (hw X Y) (hv X Y)
  | cons hr _ ih =>
    cases h' with
    | cons ht hs => exact .cons (hr.add ht) (ih hs)

/-- Scale every step of a proof without changing its depth. -/
public theorem ProofRounds.scale (h : ProofRounds r w u) {c : ℝ} (hc : 0 ≤ c) :
    ProofRounds r (c • w) (c • u) := by
  induction h with
  | nil hw => exact .nil fun X Y => mul_nonneg hc (hw X Y)
  | cons hr _ ih => exact .cons (hr.scale hc) ih

/-- Superimpose all the proofs in a finite family of the same depth. -/
public theorem ProofRounds.sum {ι : Type*} (s : Finset ι)
    {a b : ι → Finset V → Finset V → ℝ} (h : ∀ i, ProofRounds r (a i) (b i)) :
    ProofRounds r (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact .idle r fun _ _ => le_rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i).add ih

/--
If each inequality in a finite family has a proof in at most `r` rounds,
so does every conic combination of the inequalities. Pad each proof to
`r` rounds, scale it by its coefficient and add the corresponding rounds.
-/
public theorem ProofRounds.conic_combination {ι : Type*} [Fintype ι]
    {a : ι → Finset V → Finset V → ℝ} {lam : ι → Finset V → ℝ} {c : ι → ℝ}
    (hc : ∀ j, 0 ≤ c j)
    (h : ∀ j, ∃ k ≤ r, ∃ v, ProofRounds k (a j) v ∧ ∀ B, lam j B ≤ v ∅ B) :
    ∃ v, ProofRounds r (fun X Y => ∑ j, c j * a j X Y) v ∧
      ∀ B, ∑ j, c j * lam j B ≤ v ∅ B := by
  choose k hk v hv hz using h
  have hr := ProofRounds.sum Finset.univ fun j => ((hv j).pad (hk j)).scale (hc j)
  have he : (∑ j, c j • a j) = fun X Y => ∑ j, c j * a j X Y := by
    funext X Y
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he] at hr
  refine ⟨_, hr, fun B => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hz j B) (hc j)

end Polymatroid
