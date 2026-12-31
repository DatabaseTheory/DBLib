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
Integral Shannon-flow inequalities are exactly the ones that have
a proof sequence. Source terms and target terms are given as bags, and
the weight of a term is the number of times it occurs.

A proof sequence is built from a witness in rounds. Each round
uses up one term of the identity, takes one or two steps, and
leaves an integral inequality with a smaller witness. This also
bounds the number of steps.
Conversely, each step of a proof sequence loses a sum of
monotonicity and submodularity terms, and these losses add up to
a witness.

The empty set cannot be a target in the first direction. The flow
balance equations do not mention it, while a proof sequence cannot
produce `h(∅)` from an empty bag of source terms.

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
    ∃ ℳ 𝒮 : Multiset (Finset V × Finset V), ∀ g : Finset V → ℝ, g ∅ = 0 →
      (s.consumes.map (condVal g)).sum = (s.produces.map (condVal g)).sum +
        (ℳ.map (monoVal g)).sum + (𝒮.map (subVal g)).sum := by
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
private theorem Proves.exists_balanced {steps : List (ProofStep V)} {𝒟 : Multiset (CondTerm V)}
    {𝒵 : Multiset (Finset V)} (hProves : Proves steps 𝒟 𝒵) : ∃ ℳ 𝒮, Balanced 𝒵 𝒟 ℳ 𝒮 := by
  obtain ⟨𝒟', hSeq, h𝒵⟩ := hProves
  induction steps generalizing 𝒟 with
  | nil =>
    obtain rfl : 𝒟 = 𝒟' := hSeq
    refine ⟨(𝒟 - 𝒵.map fun B => (⟨∅, B⟩ : CondTerm V)).map fun t : CondTerm V =>
      (t.given, t.target), 0, fun g hg => ?_⟩
    have hSplit := congrArg (fun E => (E.map (condVal g)).sum) (tsub_add_cancel_of_le h𝒵)
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def, condVal,
      Finset.empty_union, hg, sub_zero] at hSplit
    have hVal : (fun t : CondTerm V => monoVal g (t.given, t.target)) = condVal g := rfl
    simp only [Multiset.map_map, Function.comp_def, hVal, Multiset.map_zero, Multiset.sum_zero]
    linarith
  | cons s rest ih =>
    obtain ⟨hMem, hRest⟩ := hSeq
    obtain ⟨ℳ, 𝒮, hBal⟩ := ih hRest
    obtain ⟨ℳ', 𝒮', hLoss⟩ := s.exists_loss
    refine ⟨ℳ + ℳ', 𝒮 + 𝒮', fun g hg => ?_⟩
    have h₁ := hBal g hg
    have h₂ := hLoss g hg
    have hSplit := congrArg (fun E => (E.map (condVal g)).sum) (tsub_add_cancel_of_le hMem)
    simp only [Multiset.map_add, Multiset.sum_add] at h₁ hSplit ⊢
    linarith

------------------------------------------------------------
-- From Witnesses to Proof Sequences
------------------------------------------------------------

/-- Terms that no step touches can be added to the bag. -/
public theorem IsProofSequence.add_right {steps : List (ProofStep V)}
    {𝒟 𝒟' : Multiset (CondTerm V)} (hSeq : IsProofSequence steps 𝒟 𝒟')
    (C : Multiset (CondTerm V)) : IsProofSequence steps (𝒟 + C) (𝒟' + C) := by
  induction steps generalizing 𝒟 with
  | nil => exact congrArg (· + C) hSeq
  | cons s rest ih =>
    obtain ⟨hMem, hRest⟩ := hSeq
    refine ⟨hMem.trans (Multiset.le_add_right 𝒟 C), ?_⟩
    have h := ih hRest
    rwa [show 𝒟 - s.consumes + s.produces + C = 𝒟 + C - s.consumes + s.produces by
      rw [add_right_comm, tsub_add_eq_add_tsub hMem]] at h

/-- Proof sequences can be joined. -/
public theorem IsProofSequence.append {steps steps' : List (ProofStep V)}
    {𝒟 𝒟' 𝒟'' : Multiset (CondTerm V)} (hSeq : IsProofSequence steps 𝒟 𝒟')
    (hSeq' : IsProofSequence steps' 𝒟' 𝒟'') : IsProofSequence (steps ++ steps') 𝒟 𝒟'' := by
  induction steps generalizing 𝒟 with
  | nil =>
    obtain rfl : 𝒟 = 𝒟' := hSeq
    exact hSeq'
  | cons s rest ih => exact ⟨hSeq.1, ih hSeq.2⟩

/-- Proof sequences can be joined when the bags in the middle are equal. -/
public theorem IsProofSequence.append_of_eq {steps steps' : List (ProofStep V)}
    {𝒟 𝒟₁ 𝒟₂ 𝒟' : Multiset (CondTerm V)} (hSeq : IsProofSequence steps 𝒟 𝒟₁)
    (hSeq' : IsProofSequence steps' 𝒟₂ 𝒟') (hEq : 𝒟₁ = 𝒟₂) :
    IsProofSequence (steps ++ steps') 𝒟 𝒟' :=
  hSeq.append (hEq ▸ hSeq')

/-- A single step whose terms are in the bag. -/
public theorem ProofStep.isProofSequence (s : ProofStep V) (C : Multiset (CondTerm V)) :
    IsProofSequence [s] (C + s.consumes) (C + s.produces) := by
  refine ⟨Multiset.le_add_left _ _, ?_⟩
  rw [add_tsub_cancel_right]
  rfl

/-
One round, starting from an unconditional source term `h(W)` that
is not a target. Something cancels `h(W)` in the identity, and it
tells which step to take:

* a source term `h(Y | W)`: compose it with `h(W)`;
* a monotonicity term from `W` to `X`: replace `h(W)` by `h(X)`;
* a submodularity term of `W` and `J`: decompose `h(W)` into
  `h(W ∩ J) + h(W | W ∩ J)` and then condition on `J`.
-/
private theorem Balanced.exists_round_aux {𝒵 : Multiset (Finset V)} {𝒟 : Multiset (CondTerm V)}
    {ℳ 𝒮 : Multiset (Finset V × Finset V)} {W : Finset V}
    (hBal : Balanced 𝒵 (⟨∅, W⟩ ::ₘ 𝒟) ℳ 𝒮) (hW : W ≠ ∅) (hW𝒵 : W ∉ 𝒵) :
    ∃ steps 𝒟' ℳ' 𝒮', steps ≠ [] ∧ steps.length ≤ 2 ∧
      IsProofSequence steps (⟨∅, W⟩ ::ₘ 𝒟) 𝒟' ∧ Balanced 𝒵 𝒟' ℳ' 𝒮' ∧
      𝒟'.card + ℳ'.card + 3 * 𝒮'.card + steps.length ≤ 𝒟.card + 1 + ℳ.card + 3 * 𝒮.card := by
  rcases hBal.cancel hW hW𝒵 with ⟨X, Y, ℳ₁, rfl, hUnion⟩ | ⟨J, 𝒮₁, h𝒮Card, h𝒮Val, _⟩ | ⟨Y, 𝒟₁, rfl⟩
  · -- A monotonicity term cancels `h(W)`.
    refine ⟨[.monotonicity X Y], 𝒟 + (ProofStep.monotonicity X Y).produces, ℳ₁, 𝒮,
      List.cons_ne_nil _ _, Nat.le_succ 1, ?_, fun g hg => ?_, ?_⟩
    · have h := (ProofStep.monotonicity X Y).isProofSequence 𝒟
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
    let 𝒟₁ : Multiset (CondTerm V) := 𝒟 + {⟨∅, W ∩ J⟩}
    refine ⟨[.decomposition (W ∩ J) W, .submodularity (W ∩ J) W J],
      𝒟₁ + (ProofStep.submodularity (W ∩ J) W J).produces, ℳ, 𝒮₁,
      List.cons_ne_nil _ _, le_rfl, ?_, fun g hg => ?_, ?_⟩
    · have h₁ := (ProofStep.decomposition (W ∩ J) W).isProofSequence 𝒟
      rw [ProofStep.consumes, hWJ, add_comm, Multiset.singleton_add] at h₁
      refine h₁.append (steps' := [.submodularity (W ∩ J) W J]) ?_
      have h₂ := (ProofStep.submodularity (W ∩ J) W J).isProofSequence 𝒟₁
      rwa [ProofStep.consumes, add_assoc] at h₂
    · have h := hBal g hg
      rw [h𝒮Val] at h
      simp only [𝒟₁, ProofStep.produces, Multiset.map_add, Multiset.sum_add,
        Multiset.map_singleton, Multiset.sum_singleton, Multiset.map_cons, Multiset.sum_cons,
        condVal, subVal, Finset.empty_union, hg, hJ, Finset.union_comm J W] at h ⊢
      linarith
    · simp only [𝒟₁, ProofStep.produces, Multiset.card_add, Multiset.card_singleton,
        List.length_cons, List.length_nil]
      omega
  · -- A conditional source term `h(Y | W)` cancels `h(W)`.
    refine ⟨[.composition W Y], 𝒟₁ + (ProofStep.composition W Y).produces, ℳ, 𝒮,
      List.cons_ne_nil _ _, Nat.le_succ 1, ?_, fun g hg => ?_, ?_⟩
    · have h := (ProofStep.composition W Y).isProofSequence 𝒟₁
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
While some target is missing from the source terms, there are one
or two next steps. They lead to new source terms `𝒟'` that balance
the same targets. The quantity `|𝒟| + |ℳ| + 3 |𝒮|` goes down by at
least one if there is one step, and by at least two if there are
two.
-/
public theorem Balanced.exists_round {𝒵 : Multiset (Finset V)} {𝒟 : Multiset (CondTerm V)}
    {ℳ 𝒮 : Multiset (Finset V × Finset V)} (hBal : Balanced 𝒵 𝒟 ℳ 𝒮) (h𝒵 : ∅ ∉ 𝒵)
    (hMissing : ¬ 𝒵.map (fun B => ⟨∅, B⟩) ≤ 𝒟) :
    ∃ steps 𝒟' ℳ' 𝒮', steps ≠ [] ∧ steps.length ≤ 2 ∧ IsProofSequence steps 𝒟 𝒟' ∧
      Balanced 𝒵 𝒟' ℳ' 𝒮' ∧
      𝒟'.card + ℳ'.card + 3 * 𝒮'.card + steps.length ≤ 𝒟.card + ℳ.card + 3 * 𝒮.card := by
  -- Set aside the targets that are already among the source terms.
  induction hn : 𝒵.card generalizing 𝒵 𝒟 with
  | zero =>
    rw [Multiset.card_eq_zero.mp hn, Multiset.map_zero] at hMissing
    exact absurd (Multiset.zero_le 𝒟) hMissing
  | succ n ih =>
  by_cases hCommon : ∃ W ∈ 𝒵, (⟨∅, W⟩ : CondTerm V) ∈ 𝒟
  · obtain ⟨W, hW𝒵, hW𝒟⟩ := hCommon
    obtain ⟨𝒵₁, rfl⟩ := Multiset.exists_cons_of_mem hW𝒵
    obtain ⟨𝒟₁, rfl⟩ := Multiset.exists_cons_of_mem hW𝒟
    have hBal₁ : Balanced 𝒵₁ 𝒟₁ ℳ 𝒮 := fun g hg => by
      have h := hBal g hg
      simp only [Multiset.map_cons, Multiset.sum_cons, condVal, Finset.empty_union, hg] at h ⊢
      linarith
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at hMissing
    rw [Multiset.card_cons] at hn
    obtain ⟨steps, 𝒟', ℳ', 𝒮', hNe, hLen, hSeq, hBal', hCard⟩ := ih hBal₁
      (fun h => h𝒵 (Multiset.mem_cons_of_mem h)) hMissing (Nat.succ_injective hn)
    refine ⟨steps, ⟨∅, W⟩ ::ₘ 𝒟', ℳ', 𝒮', hNe, hLen, ?_, fun g hg => ?_, ?_⟩
    · have h := hSeq.add_right {⟨∅, W⟩}
      rwa [add_comm 𝒟₁, add_comm 𝒟', Multiset.singleton_add, Multiset.singleton_add] at h
    · have h := hBal' g hg
      simp only [Multiset.map_cons, Multiset.sum_cons, condVal, Finset.empty_union, hg] at h ⊢
      linarith
    · rw [Multiset.card_cons, Multiset.card_cons]
      omega
  · have h𝒵₀ : 𝒵 ≠ 0 := fun h => by
      rw [h, Multiset.card_zero] at hn
      exact Nat.succ_ne_zero n hn.symm
    obtain ⟨W, hW, hW𝒟⟩ := hBal.exists_unconditional h𝒵 h𝒵₀
    obtain ⟨𝒟₁, rfl⟩ := Multiset.exists_cons_of_mem hW𝒟
    rw [Multiset.card_cons]
    exact hBal.exists_round_aux hW fun h => hCommon ⟨W, h, hW𝒟⟩

/- Repeat the rounds until every target is among the source terms. -/
private theorem Balanced.exists_proves (n : ℕ) : ∀ {𝒵 : Multiset (Finset V)}
    {𝒟 : Multiset (CondTerm V)} {ℳ 𝒮 : Multiset (Finset V × Finset V)}, Balanced 𝒵 𝒟 ℳ 𝒮 →
    ∅ ∉ 𝒵 → 𝒟.card + ℳ.card + 3 * 𝒮.card ≤ n →
    ∃ steps, Proves steps 𝒟 𝒵 ∧ steps.length ≤ 𝒟.card + ℳ.card + 3 * 𝒮.card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro 𝒵 𝒟 ℳ 𝒮 hBal h𝒵 hn
  by_cases hDone : 𝒵.map (fun B => (⟨∅, B⟩ : CondTerm V)) ≤ 𝒟
  · exact ⟨[], ⟨𝒟, rfl, hDone⟩, Nat.zero_le _⟩
  obtain ⟨steps, 𝒟', ℳ', 𝒮', hNe, _, hSeq, hBal', hCard⟩ := hBal.exists_round h𝒵 hDone
  have hPos := List.length_pos_of_ne_nil hNe
  obtain ⟨rest, ⟨𝒟'', hRest, hLe⟩, hLen⟩ := ih _ (by omega) hBal' h𝒵 le_rfl
  refine ⟨steps ++ rest, ⟨𝒟'', hSeq.append hRest, hLe⟩, ?_⟩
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
target is missing from the source terms `𝒟` of an integral
Shannon-flow inequality. Then there are one or two next steps, and
they lead to source terms `𝒟'` that form an integral Shannon-flow
inequality with the same targets. The number of source terms and
monotonicity terms, plus three times the number of submodularity
terms, goes down by at least one if there is one step, and by at
least two if there are two.
-/
public theorem IsIntegralShannonFlow.exists_round {𝒟 : Multiset (CondTerm V)}
    {𝒵 : Multiset (Finset V)} {μ σ : Finset V → Finset V → ℕ} (h𝒵 : ∅ ∉ 𝒵)
    (hInt : IsIntegralShannonFlow (fun B => 𝒵.count B) (fun X Y => 𝒟.count ⟨X, Y⟩) μ σ)
    (hMissing : ¬ 𝒵.map (fun B => ⟨∅, B⟩) ≤ 𝒟) :
    ∃ (steps : List (ProofStep V)) (𝒟' : Multiset (CondTerm V))
      (μ' σ' : Finset V → Finset V → ℕ),
      steps ≠ [] ∧ steps.length ≤ 2 ∧ IsProofSequence steps 𝒟 𝒟' ∧
      IsIntegralShannonFlow (fun B => 𝒵.count B) (fun X Y => 𝒟'.count ⟨X, Y⟩) μ' σ' ∧
      𝒟'.card + ∑ X, ∑ Y, μ' X Y + 3 * ∑ X, ∑ Y, σ' X Y + steps.length ≤
        𝒟.card + ∑ X, ∑ Y, μ X Y + 3 * ∑ X, ∑ Y, σ X Y := by
  obtain ⟨ℳ, 𝒮, hBal, hℳ, h𝒮⟩ := hInt.exists_balanced
  obtain ⟨steps, 𝒟', ℳ', 𝒮', hNe, hLen, hSeq, hBal', hCard⟩ := hBal.exists_round h𝒵 hMissing
  have h𝒵₀ : 𝒵 ≠ 0 := by
    rintro rfl
    rw [Multiset.map_zero] at hMissing
    exact hMissing (Multiset.zero_le 𝒟)
  obtain ⟨μ', σ', hInt', _, hμ, hσ⟩ := hBal'.isIntegralShannonFlow h𝒵₀
  exact ⟨steps, 𝒟', μ', σ', hNe, hLen, hSeq, hInt', by omega⟩

/--
Every integral Shannon-flow inequality has a proof sequence. The
bags `𝒟` and `𝒵` list the source terms and the targets, and the
empty set is not a target. The number of steps is at most the
number of source terms and monotonicity terms, plus three times
the number of submodularity terms.
-/
public theorem IsIntegralShannonFlow.exists_proves {𝒟 : Multiset (CondTerm V)}
    {𝒵 : Multiset (Finset V)} {μ σ : Finset V → Finset V → ℕ} (h𝒵 : ∅ ∉ 𝒵)
    (hInt : IsIntegralShannonFlow (fun B => 𝒵.count B) (fun X Y => 𝒟.count ⟨X, Y⟩) μ σ) :
    ∃ steps, Proves steps 𝒟 𝒵 ∧
      steps.length ≤ 𝒟.card + ∑ X, ∑ Y, μ X Y + 3 * ∑ X, ∑ Y, σ X Y := by
  obtain ⟨ℳ, 𝒮, hBal, hℳ, h𝒮⟩ := hInt.exists_balanced
  have h := Balanced.exists_proves _ hBal h𝒵 le_rfl
  rwa [hℳ, h𝒮] at h

/--
Every proof sequence comes from an integral Shannon-flow
inequality: the steps determine natural-number weights `μ` and
`σ` that balance the flow. There must be at least one target.
-/
public theorem Proves.exists_isIntegralShannonFlow {steps : List (ProofStep V)}
    {𝒟 : Multiset (CondTerm V)} {𝒵 : Multiset (Finset V)} (h𝒵 : 𝒵 ≠ 0)
    (hProves : Proves steps 𝒟 𝒵) :
    ∃ μ σ, IsIntegralShannonFlow (fun B => 𝒵.count B) (fun X Y => 𝒟.count ⟨X, Y⟩) μ σ := by
  obtain ⟨ℳ, 𝒮, hBal⟩ := hProves.exists_balanced
  obtain ⟨μ, σ, hInt, _⟩ := hBal.isIntegralShannonFlow h𝒵
  exact ⟨μ, σ, hInt⟩

/--
For source terms `𝒟` and nonempty targets `𝒵`, integral witnesses
and proof sequences exist together.
-/
public theorem exists_isIntegralShannonFlow_iff_exists_proves {𝒟 : Multiset (CondTerm V)}
    {𝒵 : Multiset (Finset V)} (h𝒵₀ : 𝒵 ≠ 0) (h𝒵 : ∅ ∉ 𝒵) :
    (∃ μ σ, IsIntegralShannonFlow (fun B => 𝒵.count B) (fun X Y => 𝒟.count ⟨X, Y⟩) μ σ) ↔
      ∃ steps, Proves steps 𝒟 𝒵 := by
  constructor
  · rintro ⟨μ, σ, hInt⟩
    obtain ⟨steps, hSteps, _⟩ := hInt.exists_proves h𝒵
    exact ⟨steps, hSteps⟩
  · rintro ⟨steps, hSteps⟩
    exact hSteps.exists_isIntegralShannonFlow h𝒵₀

/--
Rational weights `lam` and `w`, with `lam` adding up to one and
`lam ∅ = 0`, give a Shannon-flow inequality exactly when some
positive multiple `N` of it has a proof sequence. The bags `𝒟` and
`𝒵` contain each source term and each target as often as the
multiplied weights say.
-/
public theorem isShannonFlowInequality_iff_exists_proves {lam : Finset V → ℚ}
    {w : Finset V → Finset V → ℚ} (hlam : ∀ B, 0 ≤ lam B) (hsum : ∑ B, lam B = 1)
    (hw : ∀ X Y, 0 ≤ w X Y) (hEmpty : lam ∅ = 0) :
    IsShannonFlowInequality (fun B => (lam B : ℝ)) (fun X Y => (w X Y : ℝ)) ↔
      ∃ (N : ℕ) (𝒟 : Multiset (CondTerm V)) (𝒵 : Multiset (Finset V)), 0 < N ∧
        (∀ B, (𝒵.count B : ℚ) = N * lam B) ∧ (∀ X Y, (𝒟.count ⟨X, Y⟩ : ℚ) = N * w X Y) ∧
        ∃ steps, Proves steps 𝒟 𝒵 := by
  rw [isShannonFlowInequality_iff_exists_integral hlam hsum hw]
  constructor
  · rintro ⟨N, lam', w', μ', σ', hN, hlam', hw', hInt⟩
    obtain ⟨𝒟, h𝒟⟩ := exists_count_term_eq w'
    obtain ⟨𝒵, h𝒵, _⟩ := exists_count_eq lam'
    have hEmpty' : ∅ ∉ 𝒵 := by
      rw [← Multiset.count_eq_zero, h𝒵]
      have h := hlam' ∅
      rw [hEmpty, mul_zero] at h
      exact_mod_cast h
    obtain ⟨steps, hSteps, _⟩ := IsIntegralShannonFlow.exists_proves (𝒟 := 𝒟) (𝒵 := 𝒵)
      (μ := μ') (σ := σ') hEmpty' (by simpa only [h𝒵, h𝒟] using hInt)
    exact ⟨N, 𝒟, 𝒵, hN, fun B => by rw [h𝒵, hlam'], fun X Y => by rw [h𝒟, hw'], steps, hSteps⟩
  · rintro ⟨N, 𝒟, 𝒵, hN, h𝒵, h𝒟, steps, hSteps⟩
    have h𝒵₀ : 𝒵 ≠ 0 := by
      rintro rfl
      have h := sum_targets_eq hsum h𝒵
      simp only [Multiset.count_zero, Finset.sum_const_zero] at h
      exact hN.ne h
    obtain ⟨μ, σ, hInt⟩ := hSteps.exists_isIntegralShannonFlow h𝒵₀
    exact ⟨N, fun B => 𝒵.count B, fun X Y => 𝒟.count ⟨X, Y⟩, μ, σ, hN, h𝒵, h𝒟, hInt⟩

end

end Polymatroid
