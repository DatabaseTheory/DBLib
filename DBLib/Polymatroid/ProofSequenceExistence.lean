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

A proof sequence is built from a witness by using up one term of
the identity at a time, which also bounds the number of steps.
Conversely, each step of a proof sequence loses a sum of
monotonicity and submodularity terms, and these losses add up to
a witness.

The empty set cannot be a target in the first direction. The
flow balance equations do not mention it, while a proof sequence
cannot produce `h(∅)` from an empty bag of sources.

Key declarations:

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

/- Put a step in front of a proof. -/
private theorem Proves.cons (s : ProofStep V) {rest : List (ProofStep V)}
    {C : Multiset (CondTerm V)} {T : Multiset (Finset V)}
    (h : Proves rest (C + s.produces) T) : Proves (s :: rest) (C + s.consumes) T := by
  obtain ⟨D', hSeq, hT⟩ := h
  refine ⟨D', ⟨Multiset.le_add_left _ _, ?_⟩, hT⟩
  rwa [add_tsub_cancel_right]

/-
The construction. Pick an unconditional source `h(W)`. If `W` is
a target, remove it from both sides. Otherwise something cancels
`h(W)` in the identity, and it tells which step to take:

* a source `h(Y | W)`: compose it with `h(W)`;
* a monotonicity term from `W` to `X`: replace `h(W)` by `h(X)`;
* a submodularity term of `W` and `J`: decompose `h(W)` into
  `h(W ∩ J) + h(W | W ∩ J)` and then condition on `J`.

Each round lowers `|D| + |M| + 3 |S|` by at least the number of
steps that it takes.
-/
private theorem Balanced.exists_proves (n : ℕ) : ∀ {T : Multiset (Finset V)}
    {D : Multiset (CondTerm V)} {M S : Multiset (Finset V × Finset V)}, Balanced T D M S →
    ∅ ∉ T → D.card + M.card + 3 * S.card ≤ n →
    ∃ steps, Proves steps D T ∧ steps.length ≤ D.card + M.card + 3 * S.card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T D M S hBal hT hn
  by_cases hT₀ : T = 0
  · exact ⟨[], ⟨D, rfl, by rw [hT₀, Multiset.map_zero]; exact Multiset.zero_le D⟩, Nat.zero_le _⟩
  obtain ⟨W, hW, hWD⟩ := hBal.exists_unconditional hT hT₀
  obtain ⟨D₁, rfl⟩ := Multiset.exists_cons_of_mem hWD
  by_cases hWT : W ∈ T
  · -- `W` is a target.
    obtain ⟨T₁, rfl⟩ := Multiset.exists_cons_of_mem hWT
    have hBal₁ : Balanced T₁ D₁ M S := fun g hg => by
      have h := hBal g hg
      simp only [Multiset.map_cons, Multiset.sum_cons, condVal, Finset.empty_union, hg] at h ⊢
      linarith
    rw [Multiset.card_cons] at hn ⊢
    obtain ⟨steps, ⟨D', hSeq, hLe⟩, hLen⟩ := ih (D₁.card + M.card + 3 * S.card) (by omega) hBal₁
      (fun h => hT (Multiset.mem_cons_of_mem h)) le_rfl
    refine ⟨steps, ⟨⟨∅, W⟩ ::ₘ D', ?_, ?_⟩, by omega⟩
    · have h := hSeq.add_right {⟨∅, W⟩}
      rwa [add_comm D₁, add_comm D', Multiset.singleton_add, Multiset.singleton_add] at h
    · rw [Multiset.map_cons]
      exact Multiset.cons_le_cons _ hLe
  rw [Multiset.card_cons] at hn ⊢
  rcases hBal.cancel hW hWT with ⟨X, Y, M₁, rfl, hUnion⟩ | ⟨J, S₁, hSCard, hSVal⟩ | ⟨Y, D₂, rfl⟩
  · -- A monotonicity term cancels `h(W)`.
    have hBal₁ : Balanced T (D₁ + (ProofStep.monotonicity X Y).produces) M₁ S := fun g' hg' => by
      have h := hBal g' hg'
      simp only [ProofStep.produces, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
        Multiset.sum_singleton, Multiset.map_cons, Multiset.sum_cons, condVal, monoVal,
        Finset.empty_union, hg', hUnion] at h ⊢
      linarith
    have hCard : (D₁ + (ProofStep.monotonicity X Y).produces).card = D₁.card + 1 := by
      rw [Multiset.card_add]; rfl
    rw [Multiset.card_cons] at hn ⊢
    obtain ⟨steps, hSteps, hLen⟩ := ih _ (by omega) hBal₁ hT le_rfl
    refine ⟨.monotonicity X Y :: steps, ?_, by rw [List.length_cons]; omega⟩
    have h := Proves.cons (.monotonicity X Y) hSteps
    rwa [ProofStep.consumes, hUnion, add_comm, Multiset.singleton_add] at h
  · -- A submodularity term of `W` and some `J` cancels `h(W)`.
    have hJ : W ∩ J ∪ J = J := Finset.union_eq_right.mpr Finset.inter_subset_right
    have hWJ : W ∩ J ∪ W = W := Finset.union_eq_right.mpr Finset.inter_subset_left
    let D₂ : Multiset (CondTerm V) := D₁ + {⟨∅, W ∩ J⟩}
    have hBal₁ : Balanced T (D₂ + (ProofStep.submodularity (W ∩ J) W J).produces) M S₁ :=
      fun g' hg' => by
        have h := hBal g' hg'
        rw [hSVal] at h
        simp only [D₂, ProofStep.produces, Multiset.map_add, Multiset.sum_add,
          Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_cons, Multiset.sum_cons,
          condVal, subVal, Finset.empty_union, hg', hJ, Finset.union_comm J W] at h ⊢
        linarith
    have hCard : (D₂ + (ProofStep.submodularity (W ∩ J) W J).produces).card = D₁.card + 2 := by
      rw [Multiset.card_add, Multiset.card_add]; rfl
    obtain ⟨steps, hSteps, hLen⟩ := ih _ (by omega) hBal₁ hT le_rfl
    refine ⟨.decomposition (W ∩ J) W :: .submodularity (W ∩ J) W J :: steps, ?_, by
      rw [List.length_cons, List.length_cons]; omega⟩
    have h₁ := Proves.cons (.submodularity (W ∩ J) W J) hSteps
    have h₂ : Proves (.submodularity (W ∩ J) W J :: steps)
        (D₁ + (ProofStep.decomposition (W ∩ J) W).produces) T := by
      rwa [ProofStep.consumes, add_assoc] at h₁
    have h := Proves.cons (.decomposition (W ∩ J) W) h₂
    rwa [ProofStep.consumes, hWJ, add_comm, Multiset.singleton_add] at h
  · -- A conditional source `h(Y | W)` cancels `h(W)`.
    have hBal₁ : Balanced T (D₂ + (ProofStep.composition W Y).produces) M S := fun g' hg' => by
      have h := hBal g' hg'
      simp only [ProofStep.produces, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
        Multiset.sum_singleton, Multiset.map_cons, Multiset.sum_cons, condVal,
        Finset.empty_union, hg'] at h ⊢
      linarith
    have hCard : (D₂ + (ProofStep.composition W Y).produces).card = D₂.card + 1 := by
      rw [Multiset.card_add]; rfl
    rw [Multiset.card_cons] at hn ⊢
    obtain ⟨steps, hSteps, hLen⟩ := ih _ (by omega) hBal₁ hT le_rfl
    refine ⟨.composition W Y :: steps, ?_, by rw [List.length_cons]; omega⟩
    have h := Proves.cons (.composition W Y) hSteps
    rwa [ProofStep.consumes, Multiset.insert_eq_cons, add_comm, Multiset.cons_add,
      Multiset.singleton_add] at h

end

------------------------------------------------------------
-- The Equivalence
------------------------------------------------------------

section

variable {V : Type*} [DecidableEq V] [Fintype V]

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
