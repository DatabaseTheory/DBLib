/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.IntegralFlow
public import DBLib.Polymatroid.ProofSequence
import Mathlib.Data.Fintype.BigOperators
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

open ShannonFlow

------------------------------------------------------------
-- Balanced Bags
------------------------------------------------------------

section

variable {V : Type*} [DecidableEq V]

/- The value of a conditional term, for an arbitrary set function `g`. -/
private def condVal (g : Finset V → ℝ) (t : CondTerm V) : ℝ := g (t.given ∪ t.target) - g t.given

/- The value of the monotonicity inequality `g(X ∪ Y) ≥ g(X)`. -/
private def monoVal (g : Finset V → ℝ) (p : Finset V × Finset V) : ℝ := g (p.1 ∪ p.2) - g p.1

/- The value of the submodularity inequality of `X` and `Y`. -/
private def subVal (g : Finset V → ℝ) (p : Finset V × Finset V) : ℝ :=
  g p.1 + g p.2 - g (p.1 ∪ p.2) - g (p.1 ∩ p.2)

/-
The identity form of an integral inequality, with the witness
given by the bags `M` and `S`: the sources are the targets plus
the monotonicity and submodularity terms.
-/
private def Balanced (T : Multiset (Finset V)) (D : Multiset (CondTerm V))
    (M S : Multiset (Finset V × Finset V)) : Prop :=
  ∀ g : Finset V → ℝ, g ∅ = 0 →
    (D.map (condVal g)).sum = (T.map g).sum + (M.map (monoVal g)).sum + (S.map (subVal g)).sum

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

/- Some member of a bag with positive sum has a positive value. -/
private theorem exists_pos_of_sum_pos {α : Type*} {s : Multiset α} {f : α → ℝ}
    (h : 0 < (s.map f).sum) : ∃ a ∈ s, 0 < f a := by
  by_contra hNone
  simp only [not_exists, not_and, not_lt] at hNone
  have hLe := Multiset.sum_le_card_nsmul (s.map f) 0 fun r hr => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hr
    exact hNone a ha
  rw [smul_zero] at hLe
  exact absurd h (not_lt.mpr hLe)

/- While a target remains, some source `h(W)` is unconditional. -/
private theorem Balanced.exists_unconditional {T : Multiset (Finset V)}
    {D : Multiset (CondTerm V)} {M S : Multiset (Finset V × Finset V)}
    (hBal : Balanced T D M S) (hT : ∅ ∉ T) (hT₀ : T ≠ 0) :
    ∃ W, W ≠ ∅ ∧ (⟨∅, W⟩ : CondTerm V) ∈ D := by
  -- Evaluate the identity at the function that is one on every nonempty set.
  let g : Finset V → ℝ := fun X => if X = ∅ then 0 else 1
  have hg := hBal g (if_pos rfl)
  have hTarget : (T.map g).sum = T.card := by
    rw [Multiset.map_congr rfl fun B hB => if_neg fun h : B = ∅ => hT (h ▸ hB), Multiset.map_const',
      Multiset.sum_replicate, nsmul_eq_mul, mul_one]
  have hCard : (0 : ℝ) < T.card := Nat.cast_pos.mpr (Multiset.card_pos.mpr hT₀)
  have hMono : 0 ≤ (M.map (monoVal g)).sum := by
    refine Multiset.sum_nonneg fun r hr => ?_
    obtain ⟨⟨X, Y⟩, _, rfl⟩ := Multiset.mem_map.mp hr
    simp only [monoVal, g, Finset.union_eq_empty]
    split_ifs with h₁ h₂ h₂
    · exact (sub_self _).ge
    · exact absurd h₁.1 h₂
    · linarith
    · exact (sub_self _).ge
  have hSub : 0 ≤ (S.map (subVal g)).sum := by
    refine Multiset.sum_nonneg fun r hr => ?_
    obtain ⟨⟨X, Y⟩, _, rfl⟩ := Multiset.mem_map.mp hr
    simp only [subVal, g, Finset.union_eq_empty]
    by_cases hX : X = ∅
    · by_cases hY : Y = ∅
      · simp only [hX, hY, Finset.empty_inter, and_self, if_true]
        linarith
      · simp only [hX, hY, Finset.empty_inter, and_false, if_true, if_false]
        linarith
    · by_cases hY : Y = ∅
      · simp only [hX, hY, Finset.inter_empty, and_true, if_true, if_false]
        linarith
      · simp only [hX, hY, and_false, if_false]
        split_ifs <;> linarith
  obtain ⟨⟨X, Y⟩, hMem, hPos⟩ := exists_pos_of_sum_pos (s := D) (f := condVal g) (by linarith)
  simp only [condVal, g, Finset.union_eq_empty] at hPos
  by_cases hX : X = ∅
  · subst hX
    refine ⟨Y, fun hY => ?_, hMem⟩
    simp only [hY, and_self, if_true, sub_self, lt_self_iff_false] at hPos
  · simp only [hX, false_and, if_false, sub_self, lt_self_iff_false] at hPos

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
  -- Compare the coefficients of `h(W)`.
  let g : Finset V → ℝ := Pi.single W 1
  have hgW : g W = 1 := Pi.single_eq_same W 1
  have hgne : ∀ {X}, X ≠ W → g X = 0 := fun h => Pi.single_eq_of_ne h 1
  have hgnn : ∀ X, 0 ≤ g X := fun X => by
    by_cases h : X = W
    · rw [h, hgW]; exact zero_le_one
    · rw [hgne h]
  have hg₀ : g ∅ = 0 := hgne hW.symm
  have hCoeff := hBal g hg₀
  have hTarget : (T.map g).sum = 0 :=
    Multiset.sum_eq_zero fun r hr => by
      obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hr
      exact hgne fun h => hWT (h ▸ hB)
  rw [hTarget, Multiset.map_cons, Multiset.sum_cons, condVal, Finset.empty_union, hgW, hg₀]
    at hCoeff
  rw [Multiset.card_cons] at hn ⊢
  by_cases hM : 0 < (M.map (monoVal g)).sum
  · -- A monotonicity term cancels `h(W)`.
    obtain ⟨⟨X, Y⟩, hXY, hPos⟩ := exists_pos_of_sum_pos hM
    obtain ⟨M₁, rfl⟩ := Multiset.exists_cons_of_mem hXY
    have hUnion : X ∪ Y = W := by
      by_contra h
      rw [monoVal, hgne h] at hPos
      linarith [hgnn X]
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
  by_cases hS : 0 < (S.map (subVal g)).sum
  · -- A submodularity term of `W` and some `J` cancels `h(W)`.
    obtain ⟨J, S₁, hSCard, hSVal⟩ : ∃ (J : Finset V) (S₁ : Multiset (Finset V × Finset V)),
        S.card = S₁.card + 1 ∧ ∀ g' : Finset V → ℝ,
        (S.map (subVal g')).sum = subVal g' (W, J) + (S₁.map (subVal g')).sum := by
      obtain ⟨⟨X, Y⟩, hXY, hPos⟩ := exists_pos_of_sum_pos hS
      obtain ⟨S₁, rfl⟩ := Multiset.exists_cons_of_mem hXY
      by_cases hX : X = W
      · exact ⟨Y, S₁, Multiset.card_cons _ _, fun g' => by
          rw [Multiset.map_cons, Multiset.sum_cons, hX]⟩
      by_cases hY : Y = W
      · refine ⟨X, S₁, Multiset.card_cons _ _, fun g' => ?_⟩
        rw [Multiset.map_cons, Multiset.sum_cons, hY]
        simp only [subVal, Finset.union_comm X W, Finset.inter_comm X W]
        ring
      · rw [subVal, hgne hX, hgne hY] at hPos
        linarith [hgnn (X ∪ Y), hgnn (X ∩ Y)]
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
    have hNeg : 0 < (D₁.map fun t => -condVal g t).sum := by
      rw [Multiset.sum_map_neg]
      linarith
    obtain ⟨⟨X, Y⟩, hXY, hPos⟩ := exists_pos_of_sum_pos hNeg
    obtain ⟨D₂, rfl⟩ := Multiset.exists_cons_of_mem hXY
    obtain rfl : X = W := by
      by_contra h
      rw [condVal, hgne h] at hPos
      linarith [hgnn (X ∪ Y)]
    have hBal₁ : Balanced T (D₂ + (ProofStep.composition X Y).produces) M S := fun g' hg' => by
      have h := hBal g' hg'
      simp only [ProofStep.produces, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
        Multiset.sum_singleton, Multiset.map_cons, Multiset.sum_cons, condVal,
        Finset.empty_union, hg'] at h ⊢
      linarith
    have hCard : (D₂ + (ProofStep.composition X Y).produces).card = D₂.card + 1 := by
      rw [Multiset.card_add]; rfl
    rw [Multiset.card_cons] at hn ⊢
    obtain ⟨steps, hSteps, hLen⟩ := ih _ (by omega) hBal₁ hT le_rfl
    refine ⟨.composition X Y :: steps, ?_, by rw [List.length_cons]; omega⟩
    have h := Proves.cons (.composition X Y) hSteps
    rwa [ProofStep.consumes, Multiset.insert_eq_cons, add_comm, Multiset.cons_add,
      Multiset.singleton_add] at h

end

------------------------------------------------------------
-- Bags and Weights
------------------------------------------------------------

/- A sum over a bag, grouped by its members. -/
private theorem sum_count_mul {α : Type*} [DecidableEq α] [Fintype α] (s : Multiset α)
    (f : α → ℝ) : ∑ a, (s.count a : ℝ) * f a = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.count_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
      Multiset.map_zero, Multiset.sum_zero]
  | cons b s ih =>
    simp only [Multiset.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih,
      Multiset.map_cons, Multiset.sum_cons, apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_one,
      Nat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact add_comm _ _

/- The bag in which each `a` occurs `f a` times. -/
private def bag {α : Type*} [Fintype α] (f : α → ℕ) : Multiset α :=
  ∑ a, Multiset.replicate (f a) a

private theorem count_bag {α : Type*} [DecidableEq α] [Fintype α] (f : α → ℕ) (a : α) :
    (bag f).count a = f a := by
  simp only [bag, Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

private theorem card_bag {α : Type*} [Fintype α] (f : α → ℕ) : (bag f).card = ∑ a, f a := by
  simp only [bag, Multiset.card_sum, Multiset.card_replicate]

section

variable {V : Type*} [DecidableEq V]

/- A term as a pair of sets. -/
private theorem count_map_pair (D : Multiset (CondTerm V)) (X Y : Finset V) :
    (D.map fun t => (t.given, t.target)).count (X, Y) = D.count ⟨X, Y⟩ := by
  refine Multiset.count_map_eq_count' (fun t : CondTerm V => (t.given, t.target)) D ?_ ⟨X, Y⟩
  intro s t h
  cases s
  cases t
  cases h
  rfl

variable [Fintype V]

private theorem sum_count_pair_mul (M : Multiset (Finset V × Finset V))
    (f : Finset V → Finset V → ℝ) :
    ∑ X, ∑ Y, (M.count (X, Y) : ℝ) * f X Y = (M.map fun p => f p.1 p.2).sum := by
  rw [← sum_count_mul, Fintype.sum_prod_type]

private theorem sum_count_term_mul (D : Multiset (CondTerm V)) (f : Finset V → Finset V → ℝ) :
    ∑ X, ∑ Y, (D.count ⟨X, Y⟩ : ℝ) * f X Y = (D.map fun t => f t.given t.target).sum := by
  simp only [← count_map_pair, sum_count_pair_mul, Multiset.map_map, Function.comp_def]

/- The identity between bags is the flow balance of their counts. -/
private theorem balanced_iff {T : Multiset (Finset V)} {D : Multiset (CondTerm V)}
    {M S : Multiset (Finset V × Finset V)} :
    Balanced T D M S ↔ ∀ Z, Z ≠ ∅ → excess (fun X Y => (D.count ⟨X, Y⟩ : ℝ))
      (fun X Y => (M.count (X, Y) : ℝ)) (fun X Y => (S.count (X, Y) : ℝ)) Z = T.count Z := by
  rw [excess_eq_iff (lam := fun Z => (T.count Z : ℝ))]
  simp only [sum_count_mul, sum_count_pair_mul, sum_count_term_mul]
  refine forall₂_congr fun g _ => ?_
  change (D.map (condVal g)).sum = _ ↔
    _ = (D.map (condVal g)).sum - (M.map (monoVal g)).sum - (S.map (subVal g)).sum
  constructor <;> intro h <;> linarith

------------------------------------------------------------
-- The Equivalence
------------------------------------------------------------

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
  have hBal : Balanced T D (bag fun p => μ p.1 p.2) (bag fun p => σ p.1 p.2) :=
    balanced_iff.mpr (by simpa only [count_bag] using hInt.excess_eq)
  have h := Balanced.exists_proves _ hBal hT le_rfl
  simpa only [card_bag, Fintype.sum_prod_type] using h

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
  refine ⟨fun X Y => M.count (X, Y), fun X Y => S.count (X, Y), ?_, balanced_iff.mp hBal⟩
  obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero hT
  exact (Multiset.count_pos.mpr hB).trans_le
    (Finset.single_le_sum (f := fun B => T.count B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ B))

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
    let D : Multiset (CondTerm V) := (bag fun p : Finset V × Finset V => w' p.1 p.2).map
      fun p => ⟨p.1, p.2⟩
    have hD : ∀ X Y, D.count ⟨X, Y⟩ = w' X Y := fun X Y => by
      rw [← count_map_pair, Multiset.map_map]
      simp only [Function.comp_def, Multiset.map_id', count_bag]
    have hT : ∅ ∉ bag lam' := by
      rw [← Multiset.count_eq_zero, count_bag]
      have h := hlam' ∅
      rw [hEmpty, mul_zero] at h
      exact_mod_cast h
    obtain ⟨steps, hSteps, _⟩ := IsIntegralShannonFlow.exists_proves (D := D) (T := bag lam')
      (μ := μ') (σ := σ') hT (by simpa only [count_bag, hD] using hInt)
    exact ⟨N, D, bag lam', hN, fun B => by rw [count_bag, hlam'],
      fun X Y => by rw [hD, hw'], steps, hSteps⟩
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
