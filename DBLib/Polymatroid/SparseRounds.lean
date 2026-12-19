/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.ProofRounds
import DBLib.Polymatroid.ConicDecomposition
import DBLib.Polymatroid.IntegralRounds
import DBLib.Polymatroid.IntegralSolution
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
Sparsifying rounds separately. For each term we preserve both the
weight consumed and the weight produced in a round. Carathéodory's
theorem for cones gives at most 2 · 4ⁿ steps with these same totals.
This leaves all intermediate weights unchanged when applied to a
sequence of rounds.

Key declarations:

* `Polymatroid.ProofRound.exists_short_sequence`
* `Polymatroid.IsShannonFlowInequality.exists_proofRounds`
* `Polymatroid.IsShannonFlowInequality.exists_weightedProves_by_round`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V] {w u : Finset V → Finset V → ℝ}

------------------------------------------------------------
-- A Single Round
------------------------------------------------------------

/- Separate the unused weights d from the inputs and outputs of the
individual steps. The index type distinguishes occurrences of a step. -/
private theorem ProofRound.parts (h : ProofRound w u) :
    ∃ (ι : Type) (_ : Fintype ι) (s : ι → ProofStep V) (x : ι → ℝ)
      (d : Finset V → Finset V → ℝ), (∀ i, 0 ≤ x i) ∧ (∀ X Y, 0 ≤ d X Y) ∧
      w = (∑ i, x i • termWeights (s i).consumes) + d ∧
      u = (∑ i, x i • termWeights (s i).produces) + d := by
  induction h with
  | @idle w hw =>
    refine ⟨Empty, inferInstance, Empty.elim, Empty.elim, w, fun i => i.elim, hw, ?_, ?_⟩ <;>
      simp
  | @step s c hc =>
    refine ⟨Unit, inferInstance, fun _ => s, fun _ => c, 0, fun _ => hc,
      fun _ _ => le_rfl, ?_, ?_⟩ <;> simp
  | add _ _ ih ih' =>
    obtain ⟨ι, _, s, x, d, hx, hd, rfl, rfl⟩ := ih
    obtain ⟨κ, _, t, y, e, hy, he, rfl, rfl⟩ := ih'
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim s t, Sum.elim x y, d + e, ?_,
      fun X Y => add_nonneg (hd X Y) (he X Y), ?_, ?_⟩
    · rintro (i | j)
      · exact hx i
      · exact hy j
    all_goals
      simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      ac_rfl

/- Allocate each retained step its own inputs. The resulting sequences
can be concatenated in any order, one step per index. -/
private theorem run_steps {ι : Type*} (s : ι → ProofStep V) {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (E : Finset ι) :
    ∃ steps, IsWeightedProofSequence steps (∑ i ∈ E, x i • termWeights (s i).consumes)
      (∑ i ∈ E, x i • termWeights (s i).produces) ∧ steps.length = E.card := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨[], rfl, rfl⟩
  | insert i E hi ih =>
    obtain ⟨steps, h, hlen⟩ := ih
    have hs : IsWeightedProofSequence [⟨x i, s i⟩] (x i • termWeights (s i).consumes)
        (x i • termWeights (s i).produces) := by
      refine ⟨hx i, fun _ _ => le_rfl, ?_⟩
      simp [IsWeightedProofSequence, WeightedStep.apply, funext_iff, termWeights]
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine ⟨_, hs.add h (fun _ _ => mul_nonneg (hx i) (Nat.cast_nonneg _)) ?_, ?_⟩
    · intro X Y
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (Nat.cast_nonneg _)
    · simp only [List.length_append, List.length_singleton, hlen, Finset.card_insert_of_notMem hi,
        add_comm]

variable [Fintype V]

/--
A round on n variables can be performed in at most 2 · 4ⁿ weighted
steps with exactly the same initial and final weights.
-/
public theorem ProofRound.exists_short_sequence (h : ProofRound w u) :
    ∃ steps, IsWeightedProofSequence steps w u ∧ steps.length ≤ 2 * 4 ^ Fintype.card V := by
  classical
  obtain ⟨ι, _, s, x, d, hx, hd, rfl, rfl⟩ := h.parts
  -- For each term the two coordinates record consumption and production separately.
  let v := fun (i : ι) (p : Bool × Finset V × Finset V) =>
    termWeights (if p.1 then (s i).consumes else (s i).produces) p.2.1 p.2.2
  obtain ⟨y, hy, heq, hind, _⟩ := exists_basic_solution v hx
  let E := Finset.univ.filter fun i => y i ≠ 0
  have hn : E.card ≤ 2 * 4 ^ Fintype.card V := by
    apply (card_support_le_of_linearIndepOn hind).trans
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_finset, ← mul_pow]
    exact le_rfl
  have hsum : ∑ i ∈ E, y i • v i = ∑ i, x i • v i := by
    refine Eq.trans ?_ heq
    refine Finset.sum_subset (Finset.subset_univ _) fun i hi hn => ?_
    have hz : y i = 0 := by_contra fun e => hn (Finset.mem_filter.mpr ⟨hi, e⟩)
    rw [hz, zero_smul]
  have hflows (f : ProofStep V → Multiset (CondTerm V)) (b : Bool)
      (hb : ∀ t, (if b then t.consumes else t.produces) = f t) :
      ∑ i ∈ E, y i • termWeights (f (s i)) = ∑ i, x i • termWeights (f (s i)) := by
    funext X Y
    simpa only [Finset.sum_apply, Pi.smul_apply, v, hb] using congrFun hsum (b, X, Y)
  rw [← hflows ProofStep.consumes true (fun _ => rfl),
    ← hflows ProofStep.produces false (fun _ => rfl)]
  obtain ⟨steps, hs, hlen⟩ := run_steps s hy E
  exact ⟨steps, hs.add_right hd, hlen.trans_le hn⟩

/-- Compress each of r rounds separately, keeping every intermediate weight. -/
public theorem ProofRounds.exists_short_sequence {r : ℕ} (h : ProofRounds r w u) :
    ∃ steps, IsWeightedProofSequence steps w u ∧
      steps.length ≤ r * (2 * 4 ^ Fintype.card V) := by
  induction h with
  | nil _ => exact ⟨[], rfl, Nat.zero_le _⟩
  | cons hr _ ih =>
    obtain ⟨s, hs, hn⟩ := hr.exists_short_sequence
    obtain ⟨t, ht, hm⟩ := ih
    refine ⟨_, hs.append ht, ?_⟩
    rw [List.length_append, Nat.succ_mul, add_comm s.length]
    exact Nat.add_le_add hm hn

------------------------------------------------------------
-- General Shannon-Flow Inequalities
------------------------------------------------------------

/--
Superimposing the integral proofs gives the same bound on the number
of rounds for arbitrary real weights, provided the empty set is not a target.
-/
public theorem IsShannonFlowInequality.exists_proofRounds {lam : Finset V → ℝ}
    (h : IsShannonFlowInequality lam w) (h0 : lam ∅ = 0) :
    ∃ v, ProofRounds (18 * Fintype.card V ^ 2 * 2 ^ Fintype.card V + 2) w v ∧
      ∀ B, lam B ≤ v ∅ B := by
  obtain ⟨n, c, a, b, μ, σ, hc, hi, ha, hb⟩ := h.exists_conic_decomposition
  have hz : ∀ i, a i ∅ = 0 := by
    intro i
    have he := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hc j).le (Nat.cast_nonneg (a j ∅)))).mp ((ha ∅).symm.trans h0) i
        (Finset.mem_univ i)
    exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (hc i).ne')
  rw [show w = fun X Y => ∑ j, c j * b j X Y from funext fun X => funext (hb X)]
  simp only [ha]
  exact ProofRounds.conic_combination (a := fun j X Y => (b j X Y : ℝ))
    (lam := fun j B => (a j B : ℝ)) (fun j => (hc j).le)
    fun j => ⟨_, le_rfl, (hi j).exists_proofRounds (hz j)⟩

/--
Sparsifying each round separately gives a weighted proof sequence of
length at most 36 n² 8ⁿ + 4 · 4ⁿ for every Shannon-flow inequality
on n variables with no empty target.
-/
public theorem IsShannonFlowInequality.exists_weightedProves_by_round {lam : Finset V → ℝ}
    (h : IsShannonFlowInequality lam w) (h0 : lam ∅ = 0) :
    ∃ steps, WeightedProves steps w lam ∧
      steps.length ≤ 36 * Fintype.card V ^ 2 * 8 ^ Fintype.card V + 4 * 4 ^ Fintype.card V := by
  obtain ⟨_, hr, hz⟩ := h.exists_proofRounds h0
  obtain ⟨steps, hs, hn⟩ := hr.exists_short_sequence
  refine ⟨steps, ⟨_, hs, hz⟩, hn.trans_eq ?_⟩
  rw [show (8 : ℕ) = 2 * 4 by decide, mul_pow]
  ring

end Polymatroid
