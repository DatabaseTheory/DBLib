/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.IdentityForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Integral Shannon-flow inequalities are exactly the ones that
have a proof sequence. Sources and targets are given as bags,
and the weight of a term is the number of times it occurs.

A proof sequence is built from a witness in rounds. Each round
uses up one term of the identity, takes one or two steps, and
leaves an integral inequality with a smaller witness. This also
bounds the number of steps.
Conversely, each step of a proof sequence loses a sum of
monotonicity and submodularity terms, and these losses add up to
a witness.

The empty set cannot be a target in the first direction. The
flow balance equations do not mention it, while a proof sequence
cannot produce `h(∅)` from an empty bag of sources.

Key declarations:

* `Polymatroid.IsIntegralShannonFlow.exists_round`
* `Polymatroid.IsIntegralShannonFlow.exists_proves`
* `Polymatroid.Proves.exists_isIntegralShannonFlow`
* `Polymatroid.exists_isIntegralShannonFlow_iff_exists_proves`
* `Polymatroid.isShannonFlowInequality_iff_exists_proves`
-/

namespace Polymatroid

section

variable {V : Type*} [DecidableEq V]

------------------------------------------------------------
-- From Proof Sequences to Witnesses
------------------------------------------------------------

/- What a step loses is a sum of basic inequalities. -/
private theorem ProofStep.exists_loss (s : ProofStep V) :
    ∃ M S : Multiset (Finset V × Finset V), ∀ g : Finset V → ℝ, g ∅ = 0 →
      (s.consumes.map (condVal g)).sum = (s.produces.map (condVal g)).sum +
        (M.map (monoVal g)).sum + (S.map (subVal g)).sum := by
  cases s with
  | decomposition X Y =>
    refine ⟨0, 0, fun g hg => ?_⟩
    simp only [consumes, produces, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_zero,
      Multiset.sum_zero, condVal, Finset.empty_union, hg]
    ring
  | composition X Y =>
    refine ⟨0, 0, fun g hg => ?_⟩
    simp only [consumes, produces, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, Multiset.map_zero,
      Multiset.sum_zero, condVal, Finset.empty_union, hg]
    ring
  | monotonicity X Y =>
    refine ⟨{(X, Y)}, 0, fun g hg => ?_⟩
    simp only [consumes, produces, Multiset.map_singleton, Multiset.sum_singleton,
      Multiset.map_zero, Multiset.sum_zero, condVal, monoVal, Finset.empty_union, hg]
    ring
  | submodularity X Y Z =>
    refine ⟨{(X, Y ∩ Z)}, {(X ∪ Y, X ∪ Z)}, fun g _ => ?_⟩
    simp only [consumes, produces, Multiset.map_singleton, Multiset.sum_singleton, condVal,
      monoVal, subVal, ← Finset.union_inter_distrib_left]
    rw [show X ∪ Y ∪ (X ∪ Z) = X ∪ Z ∪ Y by
      rw [Finset.union_union_union_comm, Finset.union_self, Finset.union_comm Y Z,
        Finset.union_assoc]]
    ring

/- Collect the losses of all steps, and the terms that are left over. -/
private theorem Proves.exists_balanced {steps : List (ProofStep V)} {D : Multiset (CondTerm V)}
    {T : Multiset (Finset V)} (hProves : Proves steps D T) : ∃ M S, Balanced T D M S := by
  obtain ⟨D', hSeq, hT⟩ := hProves
  induction steps generalizing D with
  | nil =>
    obtain rfl : D = D' := hSeq
    refine ⟨(D - T.map fun B => (⟨∅, B⟩ : CondTerm V)).map fun t : CondTerm V =>
      (t.given, t.target), 0, fun g hg => ?_⟩
    have hSplit := congrArg (fun E => (E.map (condVal g)).sum) (tsub_add_cancel_of_le hT)
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def, condVal,
      Finset.empty_union, hg, sub_zero] at hSplit
    simp only [Multiset.map_map, Function.comp_def, monoVal, condVal, Multiset.map_zero,
      Multiset.sum_zero]
    linarith
  | cons s rest ih =>
    obtain ⟨hMem, hRest⟩ := hSeq
    obtain ⟨M, S, hBal⟩ := ih hRest
    obtain ⟨M', S', hLoss⟩ := s.exists_loss
    refine ⟨M + M', S + S', fun g hg => ?_⟩
    have h₁ := hBal g hg
    have h₂ := hLoss g hg
    have hSplit := congrArg (fun E => (E.map (condVal g)).sum) (tsub_add_cancel_of_le hMem)
    simp only [Multiset.map_add, Multiset.sum_add] at h₁ hSplit ⊢
    linarith

------------------------------------------------------------
-- From Witnesses to Proof Sequences
------------------------------------------------------------

/- Terms that no step touches can be added to the bag. -/
private theorem IsProofSequence.add_right {steps : List (ProofStep V)}
    {D D' : Multiset (CondTerm V)} (hSeq : IsProofSequence steps D D')
    (C : Multiset (CondTerm V)) : IsProofSequence steps (D + C) (D' + C) := by
  induction steps generalizing D with
  | nil => exact congrArg (· + C) hSeq
  | cons s rest ih =>
    obtain ⟨hMem, hRest⟩ := hSeq
    refine ⟨hMem.trans (Multiset.le_add_right D C), ?_⟩
    have h := ih hRest
    rwa [show D - s.consumes + s.produces + C = D + C - s.consumes + s.produces by
      rw [add_right_comm, tsub_add_eq_add_tsub hMem]] at h

/- Proof sequences can be joined. -/
private theorem IsProofSequence.append {steps steps' : List (ProofStep V)}
    {D D' D'' : Multiset (CondTerm V)} (hSeq : IsProofSequence steps D D')
    (hSeq' : IsProofSequence steps' D' D'') : IsProofSequence (steps ++ steps') D D'' := by
  induction steps generalizing D with
  | nil =>
    obtain rfl : D = D' := hSeq
    exact hSeq'
  | cons s rest ih => exact ⟨hSeq.1, ih hSeq.2⟩

/- A single step whose terms are in the bag. -/
private theorem ProofStep.isProofSequence (s : ProofStep V) (C : Multiset (CondTerm V)) :
    IsProofSequence [s] (C + s.consumes) (C + s.produces) := by
  refine ⟨Multiset.le_add_left _ _, ?_⟩
  rw [add_tsub_cancel_right]
  rfl

/-
One round, starting from an unconditional source `h(W)` that is
not a target. Something cancels `h(W)` in the identity, and it
tells which step to take:

* a source `h(Y | W)`: compose it with `h(W)`;
* a monotonicity term from `W` to `X`: replace `h(W)` by `h(X)`;
* a submodularity term of `W` and `J`: decompose `h(W)` into
  `h(W ∩ J) + h(W | W ∩ J)` and then condition on `J`.
-/
private theorem Balanced.exists_round_aux {T : Multiset (Finset V)} {D : Multiset (CondTerm V)}
    {M S : Multiset (Finset V × Finset V)} {W : Finset V}
    (hBal : Balanced T (⟨∅, W⟩ ::ₘ D) M S) (hW : W ≠ ∅) (hWT : W ∉ T) :
    ∃ steps D' M' S', steps ≠ [] ∧ steps.length ≤ 2 ∧
      IsProofSequence steps (⟨∅, W⟩ ::ₘ D) D' ∧ Balanced T D' M' S' ∧
      D'.card + M'.card + 3 * S'.card + steps.length ≤ D.card + 1 + M.card + 3 * S.card := by
  rcases hBal.cancel hW hWT with ⟨X, Y, M₁, rfl, hUnion⟩ | ⟨J, S₁, hSCard, hSVal⟩ | ⟨Y, D₁, rfl⟩
  · -- A monotonicity term cancels `h(W)`.
    refine ⟨[.monotonicity X Y], D + (ProofStep.monotonicity X Y).produces, M₁, S,
      List.cons_ne_nil _ _, Nat.le_succ 1, ?_, fun g hg => ?_, ?_⟩
    · have h := (ProofStep.monotonicity X Y).isProofSequence D
      rwa [ProofStep.consumes, hUnion, add_comm, Multiset.singleton_add] at h
    · have h := hBal g hg
      simp only [ProofStep.produces, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
        Multiset.sum_singleton, Multiset.map_cons, Multiset.sum_cons, condVal, monoVal,
        Finset.empty_union, hg, hUnion] at h ⊢
      linarith
    · simp only [ProofStep.produces, Multiset.card_add, Multiset.card_singleton,
        Multiset.card_cons, List.length_singleton]
      omega
  · -- A submodularity term of `W` and some `J` cancels `h(W)`.
    have hJ : W ∩ J ∪ J = J := Finset.union_eq_right.mpr Finset.inter_subset_right
    have hWJ : W ∩ J ∪ W = W := Finset.union_eq_right.mpr Finset.inter_subset_left
    let D₁ : Multiset (CondTerm V) := D + {⟨∅, W ∩ J⟩}
    refine ⟨[.decomposition (W ∩ J) W, .submodularity (W ∩ J) W J],
      D₁ + (ProofStep.submodularity (W ∩ J) W J).produces, M, S₁,
      List.cons_ne_nil _ _, le_rfl, ?_, fun g hg => ?_, ?_⟩
    · have h₁ := (ProofStep.decomposition (W ∩ J) W).isProofSequence D
      rw [ProofStep.consumes, hWJ, add_comm, Multiset.singleton_add] at h₁
      refine h₁.append (steps' := [.submodularity (W ∩ J) W J]) ?_
      have h₂ := (ProofStep.submodularity (W ∩ J) W J).isProofSequence D₁
      rwa [ProofStep.consumes, add_assoc] at h₂
    · have h := hBal g hg
      rw [hSVal] at h
      simp only [D₁, ProofStep.produces, Multiset.map_add, Multiset.sum_add,
        Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_cons, Multiset.sum_cons,
        condVal, subVal, Finset.empty_union, hg, hJ, Finset.union_comm J W] at h ⊢
      linarith
    · simp only [D₁, ProofStep.produces, Multiset.card_add, Multiset.card_singleton,
        List.length_cons, List.length_nil]
      omega
  · -- A conditional source `h(Y | W)` cancels `h(W)`.
    refine ⟨[.composition W Y], D₁ + (ProofStep.composition W Y).produces, M, S,
      List.cons_ne_nil _ _, Nat.le_succ 1, ?_, fun g hg => ?_, ?_⟩
    · have h := (ProofStep.composition W Y).isProofSequence D₁
      rwa [ProofStep.consumes, Multiset.insert_eq_cons, add_comm, Multiset.cons_add,
        Multiset.singleton_add] at h
    · have h := hBal g hg
      simp only [ProofStep.produces, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
        Multiset.sum_singleton, Multiset.map_cons, Multiset.sum_cons, condVal,
        Finset.empty_union, hg] at h ⊢
      linarith
    · simp only [ProofStep.produces, Multiset.card_add, Multiset.card_singleton,
        Multiset.card_cons, List.length_singleton]
      omega

/--
One round of the proof sequence construction, in identity form.
While some target is missing from the sources, there are one or
two next steps. They lead to new sources `D'` that balance the
same targets, and `|D| + |M| + 3 |S|` goes down by at least the
number of steps.
-/
public theorem Balanced.exists_round {T : Multiset (Finset V)} {D : Multiset (CondTerm V)}
    {M S : Multiset (Finset V × Finset V)} (hBal : Balanced T D M S) (hT : ∅ ∉ T)
    (hMissing : ¬ T.map (fun B => ⟨∅, B⟩) ≤ D) :
    ∃ steps D' M' S', steps ≠ [] ∧ steps.length ≤ 2 ∧ IsProofSequence steps D D' ∧
      Balanced T D' M' S' ∧
      D'.card + M'.card + 3 * S'.card + steps.length ≤ D.card + M.card + 3 * S.card := by
  -- Set aside the targets that are already among the sources.
  induction hn : T.card generalizing T D with
  | zero =>
    rw [Multiset.card_eq_zero.mp hn, Multiset.map_zero] at hMissing
    exact absurd (Multiset.zero_le D) hMissing
  | succ n ih =>
  by_cases hCommon : ∃ W ∈ T, (⟨∅, W⟩ : CondTerm V) ∈ D
  · obtain ⟨W, hWT, hWD⟩ := hCommon
    obtain ⟨T₁, rfl⟩ := Multiset.exists_cons_of_mem hWT
    obtain ⟨D₁, rfl⟩ := Multiset.exists_cons_of_mem hWD
    have hBal₁ : Balanced T₁ D₁ M S := fun g hg => by
      have h := hBal g hg
      simp only [Multiset.map_cons, Multiset.sum_cons, condVal, Finset.empty_union, hg] at h ⊢
      linarith
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at hMissing
    rw [Multiset.card_cons] at hn
    obtain ⟨steps, D', M', S', hNe, hLen, hSeq, hBal', hCard⟩ := ih hBal₁
      (fun h => hT (Multiset.mem_cons_of_mem h)) hMissing (Nat.succ_injective hn)
    refine ⟨steps, ⟨∅, W⟩ ::ₘ D', M', S', hNe, hLen, ?_, fun g hg => ?_, ?_⟩
    · have h := hSeq.add_right {⟨∅, W⟩}
      rwa [add_comm D₁, add_comm D', Multiset.singleton_add, Multiset.singleton_add] at h
    · have h := hBal' g hg
      simp only [Multiset.map_cons, Multiset.sum_cons, condVal, Finset.empty_union, hg] at h ⊢
      linarith
    · rw [Multiset.card_cons, Multiset.card_cons]
      omega
  · have hT₀ : T ≠ 0 := fun h => by
      rw [h, Multiset.card_zero] at hn
      exact Nat.succ_ne_zero n hn.symm
    obtain ⟨W, hW, hWD⟩ := hBal.exists_unconditional hT hT₀
    obtain ⟨D₁, rfl⟩ := Multiset.exists_cons_of_mem hWD
    rw [Multiset.card_cons]
    exact hBal.exists_round_aux hW fun h => hCommon ⟨W, h, hWD⟩

/- Repeat the rounds until every target is among the sources. -/
private theorem Balanced.exists_proves (n : ℕ) : ∀ {T : Multiset (Finset V)}
    {D : Multiset (CondTerm V)} {M S : Multiset (Finset V × Finset V)}, Balanced T D M S →
    ∅ ∉ T → D.card + M.card + 3 * S.card ≤ n →
    ∃ steps, Proves steps D T ∧ steps.length ≤ D.card + M.card + 3 * S.card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T D M S hBal hT hn
  by_cases hDone : T.map (fun B => (⟨∅, B⟩ : CondTerm V)) ≤ D
  · exact ⟨[], ⟨D, rfl, hDone⟩, Nat.zero_le _⟩
  obtain ⟨steps, D', M', S', hNe, _, hSeq, hBal', hCard⟩ := hBal.exists_round hT hDone
  have hPos := List.length_pos_of_ne_nil hNe
  obtain ⟨rest, ⟨D'', hRest, hLe⟩, hLen⟩ := ih _ (by omega) hBal' hT le_rfl
  refine ⟨steps ++ rest, ⟨D'', hSeq.append hRest, hLe⟩, ?_⟩
  rw [List.length_append]
  omega

end

------------------------------------------------------------
-- The Equivalence
------------------------------------------------------------

section

variable {V : Type*} [DecidableEq V] [Fintype V]

/--
One round of the proof sequence construction. Suppose that some
target is missing from the sources `D` of an integral
Shannon-flow inequality. Then there are one or two next steps,
and they lead to sources `D'` that form an integral Shannon-flow
inequality with the same targets. The number of sources and
monotonicity terms, plus three times the number of
submodularity terms, goes down by at least the number of steps.
-/
public theorem IsIntegralShannonFlow.exists_round {D : Multiset (CondTerm V)}
    {T : Multiset (Finset V)} {μ σ : Finset V → Finset V → ℕ} (hT : ∅ ∉ T)
    (hInt : IsIntegralShannonFlow (fun B => T.count B) (fun X Y => D.count ⟨X, Y⟩) μ σ)
    (hMissing : ¬ T.map (fun B => ⟨∅, B⟩) ≤ D) :
    ∃ (steps : List (ProofStep V)) (D' : Multiset (CondTerm V))
      (μ' σ' : Finset V → Finset V → ℕ),
      steps ≠ [] ∧ steps.length ≤ 2 ∧ IsProofSequence steps D D' ∧
      IsIntegralShannonFlow (fun B => T.count B) (fun X Y => D'.count ⟨X, Y⟩) μ' σ' ∧
      D'.card + ∑ X, ∑ Y, μ' X Y + 3 * ∑ X, ∑ Y, σ' X Y + steps.length ≤
        D.card + ∑ X, ∑ Y, μ X Y + 3 * ∑ X, ∑ Y, σ X Y := by
  obtain ⟨M, S, hBal, hM, hS⟩ := hInt.exists_balanced
  obtain ⟨steps, D', M', S', hNe, hLen, hSeq, hBal', hCard⟩ := hBal.exists_round hT hMissing
  have hT₀ : T ≠ 0 := by
    rintro rfl
    rw [Multiset.map_zero] at hMissing
    exact hMissing (Multiset.zero_le D)
  refine ⟨steps, D', fun X Y => M'.count (X, Y), fun X Y => S'.count (X, Y), hNe, hLen, hSeq,
    hBal'.isIntegralShannonFlow hT₀, ?_⟩
  rw [sum_count_pair, sum_count_pair, ← hM, ← hS]
  exact hCard

/--
Every integral Shannon-flow inequality has a proof sequence. The
bags `D` and `T` list the sources and the targets, and the empty
set is not a target. The number of steps is at most the number
of sources and monotonicity terms, plus three times the number
of submodularity terms.
-/
public theorem IsIntegralShannonFlow.exists_proves {D : Multiset (CondTerm V)}
    {T : Multiset (Finset V)} {μ σ : Finset V → Finset V → ℕ} (hT : ∅ ∉ T)
    (hInt : IsIntegralShannonFlow (fun B => T.count B) (fun X Y => D.count ⟨X, Y⟩) μ σ) :
    ∃ steps, Proves steps D T ∧
      steps.length ≤ D.card + ∑ X, ∑ Y, μ X Y + 3 * ∑ X, ∑ Y, σ X Y := by
  obtain ⟨M, S, hBal, hM, hS⟩ := hInt.exists_balanced
  have h := Balanced.exists_proves _ hBal hT le_rfl
  rwa [hM, hS] at h

/--
Every proof sequence comes from an integral Shannon-flow
inequality: the steps determine natural-number weights `μ` and
`σ` that balance the flow. There must be at least one target.
-/
public theorem Proves.exists_isIntegralShannonFlow {steps : List (ProofStep V)}
    {D : Multiset (CondTerm V)} {T : Multiset (Finset V)} (hT : T ≠ 0)
    (hProves : Proves steps D T) :
    ∃ μ σ, IsIntegralShannonFlow (fun B => T.count B) (fun X Y => D.count ⟨X, Y⟩) μ σ := by
  obtain ⟨M, S, hBal⟩ := hProves.exists_balanced
  exact ⟨_, _, hBal.isIntegralShannonFlow hT⟩

/--
For sources `D` and nonempty targets `T`, integral witnesses and
proof sequences exist together.
-/
public theorem exists_isIntegralShannonFlow_iff_exists_proves {D : Multiset (CondTerm V)}
    {T : Multiset (Finset V)} (hT₀ : T ≠ 0) (hT : ∅ ∉ T) :
    (∃ μ σ, IsIntegralShannonFlow (fun B => T.count B) (fun X Y => D.count ⟨X, Y⟩) μ σ) ↔
      ∃ steps, Proves steps D T := by
  constructor
  · rintro ⟨μ, σ, hInt⟩
    obtain ⟨steps, hSteps, _⟩ := hInt.exists_proves hT
    exact ⟨steps, hSteps⟩
  · rintro ⟨steps, hSteps⟩
    exact hSteps.exists_isIntegralShannonFlow hT₀

/--
Rational weights `lam` and `w`, with `lam` adding up to one and
`lam ∅ = 0`, give a Shannon-flow inequality exactly when some
positive multiple `N` of it has a proof sequence. The bags `D`
and `T` contain each source and each target as often as the
multiplied weights say.
-/
public theorem isShannonFlowInequality_iff_exists_proves {lam : Finset V → ℚ}
    {w : Finset V → Finset V → ℚ} (hlam : ∀ B, 0 ≤ lam B) (hsum : ∑ B, lam B = 1)
    (hw : ∀ X Y, 0 ≤ w X Y) (hEmpty : lam ∅ = 0) :
    IsShannonFlowInequality (fun B => (lam B : ℝ)) (fun X Y => (w X Y : ℝ)) ↔
      ∃ (N : ℕ) (D : Multiset (CondTerm V)) (T : Multiset (Finset V)), 0 < N ∧
        (∀ B, (T.count B : ℚ) = N * lam B) ∧ (∀ X Y, (D.count ⟨X, Y⟩ : ℚ) = N * w X Y) ∧
        ∃ steps, Proves steps D T := by
  rw [isShannonFlowInequality_iff_exists_integral hlam hsum hw]
  constructor
  · rintro ⟨N, lam', w', μ', σ', hN, hlam', hw', hInt⟩
    obtain ⟨D, hD⟩ := exists_count_term_eq w'
    obtain ⟨T, hT, _⟩ := exists_count_eq lam'
    have hEmpty' : ∅ ∉ T := by
      rw [← Multiset.count_eq_zero, hT]
      have h := hlam' ∅
      rw [hEmpty, mul_zero] at h
      exact_mod_cast h
    obtain ⟨steps, hSteps, _⟩ := IsIntegralShannonFlow.exists_proves (D := D) (T := T)
      (μ := μ') (σ := σ') hEmpty' (by simpa only [hT, hD] using hInt)
    exact ⟨N, D, T, hN, fun B => by rw [hT, hlam'], fun X Y => by rw [hD, hw'], steps, hSteps⟩
  · rintro ⟨N, D, T, hN, hT, hD, steps, hSteps⟩
    have hT₀ : T ≠ 0 := by
      rintro rfl
      have h := sum_targets_eq hsum hT
      simp only [Multiset.count_zero, Finset.sum_const_zero] at h
      exact hN.ne h
    obtain ⟨μ, σ, hInt⟩ := hSteps.exists_isIntegralShannonFlow hT₀
    exact ⟨N, fun B => T.count B, fun X Y => D.count ⟨X, Y⟩, μ, σ, hN, hT, hD, hInt⟩

end

end Polymatroid
