/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.ProofSequence
public import DBLib.Polymatroid.ShannonFlow
import DBLib.Polymatroid.ProofSequenceExistence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Weighted proof sequences. The state is a weight `w X Y` for each
term `h(Y | X)`, as in a Shannon-flow inequality, instead of a
bag of terms. A weighted step applies a proof step with a
nonnegative weight `c`: it takes weight `c` from each term that
the step consumes and gives weight `c` to each term that it
produces.

Weighted proof sequences can be scaled and added, and an ordinary
proof sequence is one in which every step has unit weight. So the
Shannon-flow inequalities with rational weights are exactly the
ones with a weighted proof sequence. No common denominator is
needed to say this.

Key declarations:

* `Polymatroid.WeightedStep`
* `Polymatroid.WeightedStep.apply`
* `Polymatroid.IsWeightedProofSequence`
* `Polymatroid.WeightedProves`
* `Polymatroid.WeightedProves.sum_le`
* `Polymatroid.WeightedProves.scale`
* `Polymatroid.WeightedProves.add`
* `Polymatroid.Proves.weightedProves`
* `Polymatroid.isShannonFlowInequality_iff_exists_weightedProves`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

------------------------------------------------------------
-- Weighted Steps
------------------------------------------------------------

/-- A proof step together with the weight that it moves. -/
public structure WeightedStep (V : Type*) where
  /-- The weight `c`. -/
  weight : ℝ
  /-- The proof step. -/
  step : ProofStep V

/--
The weights after the step. A term loses the weight `c` of the
step each time that it is consumed and gains `c` each time that
it is produced.
-/
@[expose] public def WeightedStep.apply (s : WeightedStep V) (w : Finset V → Finset V → ℝ) :
    Finset V → Finset V → ℝ :=
  fun X Y => w X Y - s.weight * s.step.consumes.count ⟨X, Y⟩
    + s.weight * s.step.produces.count ⟨X, Y⟩

------------------------------------------------------------
-- Weighted Proof Sequences
------------------------------------------------------------

/--
The list of weighted steps turns the weights `w` into the weights
`w'`. Each step has a nonnegative weight, and the current weights
are large enough to cover what it consumes.
-/
@[expose] public def IsWeightedProofSequence :
    List (WeightedStep V) → (Finset V → Finset V → ℝ) → (Finset V → Finset V → ℝ) → Prop
  | [], w, w' => w = w'
  | s :: rest, w, w' =>
      0 ≤ s.weight ∧ (∀ X Y, s.weight * s.step.consumes.count ⟨X, Y⟩ ≤ w X Y) ∧
        IsWeightedProofSequence rest (s.apply w) w'

/--
The weighted steps prove the inequality with source-term weights
`w` and target weights `lam`: they turn `w` into weights that give
at least `lam B` to the term `h(B)`, for every `B`.
-/
@[expose] public def WeightedProves (steps : List (WeightedStep V))
    (w : Finset V → Finset V → ℝ) (lam : Finset V → ℝ) : Prop :=
  ∃ w', IsWeightedProofSequence steps w w' ∧ ∀ B, lam B ≤ w' ∅ B

------------------------------------------------------------
-- Soundness
------------------------------------------------------------

/-- A step that is covered by nonnegative weights leaves nonnegative weights. -/
public theorem WeightedStep.apply_nonneg {s : WeightedStep V} {w : Finset V → Finset V → ℝ}
    (hs : 0 ≤ s.weight) (hCover : ∀ X Y, s.weight * s.step.consumes.count ⟨X, Y⟩ ≤ w X Y)
    (X Y : Finset V) : 0 ≤ s.apply w X Y :=
  add_nonneg (sub_nonneg.mpr (hCover X Y)) (mul_nonneg hs (Nat.cast_nonneg _))

/-- A weighted proof sequence keeps nonnegative weights nonnegative. -/
public theorem IsWeightedProofSequence.nonneg {steps : List (WeightedStep V)}
    {w w' : Finset V → Finset V → ℝ} (hSeq : IsWeightedProofSequence steps w w')
    (hw : ∀ X Y, 0 ≤ w X Y) : ∀ X Y, 0 ≤ w' X Y := by
  induction steps generalizing w with
  | nil => exact hSeq ▸ hw
  | cons s rest ih => exact ih hSeq.2.2 (WeightedStep.apply_nonneg hSeq.1 hSeq.2.1)

/-- A weighted step does not increase the total value. -/
public theorem WeightedStep.sum_apply_le [Fintype V] {s : WeightedStep V} (hs : 0 ≤ s.weight)
    (w : Finset V → Finset V → ℝ) (h : Polymatroid V) :
    ∑ X, ∑ Y, s.apply w X Y * h.cond Y X ≤ ∑ X, ∑ Y, w X Y * h.cond Y X := by
  have hLe := mul_le_mul_of_nonneg_left (s.step.sum_produces_le h) hs
  have hExpand : ∑ X, ∑ Y, s.apply w X Y * h.cond Y X = ∑ X, ∑ Y, w X Y * h.cond Y X
      - s.weight * (s.step.consumes.map (CondTerm.value h)).sum
      + s.weight * (s.step.produces.map (CondTerm.value h)).sum := by
    change _ = _ - s.weight * (s.step.consumes.map fun t => h.cond t.target t.given).sum
      + s.weight * (s.step.produces.map fun t => h.cond t.target t.given).sum
    rw [← sum_count_term_mul _ fun X Y => h.cond Y X, ← sum_count_term_mul _ fun X Y => h.cond Y X]
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, apply]
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
    ring
  linarith

/-- A weighted proof sequence does not increase the total value. -/
public theorem IsWeightedProofSequence.sum_le [Fintype V] {steps : List (WeightedStep V)}
    {w w' : Finset V → Finset V → ℝ} (hSeq : IsWeightedProofSequence steps w w')
    (h : Polymatroid V) :
    ∑ X, ∑ Y, w' X Y * h.cond Y X ≤ ∑ X, ∑ Y, w X Y * h.cond Y X := by
  induction steps generalizing w with
  | nil => exact hSeq ▸ le_rfl
  | cons s rest ih => exact (ih hSeq.2.2).trans (WeightedStep.sum_apply_le hSeq.1 w h)

/--
Soundness. If weighted steps prove an inequality with nonnegative
source-term weights, then every polymatroid satisfies it.
-/
public theorem WeightedProves.sum_le [Fintype V] {steps : List (WeightedStep V)}
    {w : Finset V → Finset V → ℝ} {lam : Finset V → ℝ} (hProves : WeightedProves steps w lam)
    (hw : ∀ X Y, 0 ≤ w X Y) (h : Polymatroid V) :
    ∑ B, lam B * h B ≤ ∑ X, ∑ Y, w X Y * h.cond Y X := by
  obtain ⟨w', hSeq, hlam⟩ := hProves
  calc ∑ B, lam B * h B
      ≤ ∑ B, w' ∅ B * h.cond B ∅ := Finset.sum_le_sum fun B _ => by
        rw [h.cond_empty]
        exact mul_le_mul_of_nonneg_right (hlam B) (h.nonneg B)
    -- The terms with a nonempty condition have nonnegative values.
    _ ≤ ∑ X, ∑ Y, w' X Y * h.cond Y X :=
        Finset.single_le_sum (f := fun X => ∑ Y, w' X Y * h.cond Y X)
          (fun X _ => Finset.sum_nonneg fun Y _ =>
            mul_nonneg (hSeq.nonneg hw X Y) (h.cond_nonneg Y X)) (Finset.mem_univ ∅)
    _ ≤ ∑ X, ∑ Y, w X Y * h.cond Y X := hSeq.sum_le h

------------------------------------------------------------
-- Scaling and Adding
------------------------------------------------------------

/-- Multiplying all step weights by `c ≥ 0` multiplies all weights by `c`. -/
public theorem IsWeightedProofSequence.scale {steps : List (WeightedStep V)}
    {w w' : Finset V → Finset V → ℝ} (hSeq : IsWeightedProofSequence steps w w')
    {c : ℝ} (hc : 0 ≤ c) :
    IsWeightedProofSequence (steps.map fun s => ⟨c * s.weight, s.step⟩)
      (fun X Y => c * w X Y) (fun X Y => c * w' X Y) := by
  induction steps generalizing w with
  | nil => exact congrArg (fun v X Y => c * v X Y) hSeq
  | cons s rest ih =>
    obtain ⟨hs, hCover, hRest⟩ := hSeq
    refine ⟨mul_nonneg hc hs, fun X Y => ?_, ?_⟩
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hCover X Y) hc
    · have hApply : WeightedStep.apply ⟨c * s.weight, s.step⟩ (fun X Y => c * w X Y) =
          fun X Y => c * s.apply w X Y := by
        funext X Y
        simp only [WeightedStep.apply]
        ring
      rw [hApply]
      exact ih hRest

/-- Extra weights `u ≥ 0` that no step uses stay as they are. -/
public theorem IsWeightedProofSequence.add_right {steps : List (WeightedStep V)}
    {w w' : Finset V → Finset V → ℝ} (hSeq : IsWeightedProofSequence steps w w')
    {u : Finset V → Finset V → ℝ} (hu : ∀ X Y, 0 ≤ u X Y) :
    IsWeightedProofSequence steps (fun X Y => w X Y + u X Y) (fun X Y => w' X Y + u X Y) := by
  induction steps generalizing w with
  | nil => exact congrArg (fun v X Y => v X Y + u X Y) hSeq
  | cons s rest ih =>
    obtain ⟨hs, hCover, hRest⟩ := hSeq
    refine ⟨hs, fun X Y => (hCover X Y).trans (le_add_of_nonneg_right (hu X Y)), ?_⟩
    have hApply : s.apply (fun X Y => w X Y + u X Y) = fun X Y => s.apply w X Y + u X Y := by
      funext X Y
      simp only [WeightedStep.apply]
      ring
    rw [hApply]
    exact ih hRest

/-- Two weighted proof sequences can be run one after the other. -/
public theorem IsWeightedProofSequence.append {steps₁ steps₂ : List (WeightedStep V)}
    {w w' w'' : Finset V → Finset V → ℝ} (h₁ : IsWeightedProofSequence steps₁ w w')
    (h₂ : IsWeightedProofSequence steps₂ w' w'') :
    IsWeightedProofSequence (steps₁ ++ steps₂) w w'' := by
  induction steps₁ generalizing w with
  | nil =>
    obtain rfl : w = w' := h₁
    exact h₂
  | cons s rest ih => exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩

/-- Two weighted proof sequences can be added: the second one runs after the first one. -/
public theorem IsWeightedProofSequence.add {steps₁ steps₂ : List (WeightedStep V)}
    {w₁ w₁' w₂ w₂' : Finset V → Finset V → ℝ} (h₁ : IsWeightedProofSequence steps₁ w₁ w₁')
    (h₂ : IsWeightedProofSequence steps₂ w₂ w₂') (hw₁ : ∀ X Y, 0 ≤ w₁ X Y)
    (hw₂ : ∀ X Y, 0 ≤ w₂ X Y) :
    IsWeightedProofSequence (steps₁ ++ steps₂) (fun X Y => w₁ X Y + w₂ X Y)
      (fun X Y => w₁' X Y + w₂' X Y) := by
  -- The second list runs next to what the first one has produced.
  have h₂' := h₂.add_right (h₁.nonneg hw₁)
  simp only [add_comm _ (w₁' _ _)] at h₂'
  exact (h₁.add_right hw₂).append h₂'

/-- Multiplying all step weights by `c ≥ 0` proves `c` times the inequality. -/
public theorem WeightedProves.scale {steps : List (WeightedStep V)}
    {w : Finset V → Finset V → ℝ} {lam : Finset V → ℝ} (hProves : WeightedProves steps w lam)
    {c : ℝ} (hc : 0 ≤ c) :
    WeightedProves (steps.map fun s => ⟨c * s.weight, s.step⟩)
      (fun X Y => c * w X Y) (fun B => c * lam B) := by
  obtain ⟨w', hSeq, hlam⟩ := hProves
  exact ⟨_, hSeq.scale hc, fun B => mul_le_mul_of_nonneg_left (hlam B) hc⟩

/-- Running the steps of two inequalities one after the other proves their sum. -/
public theorem WeightedProves.add {steps₁ steps₂ : List (WeightedStep V)}
    {w₁ w₂ : Finset V → Finset V → ℝ} {lam₁ lam₂ : Finset V → ℝ}
    (h₁ : WeightedProves steps₁ w₁ lam₁) (h₂ : WeightedProves steps₂ w₂ lam₂)
    (hw₁ : ∀ X Y, 0 ≤ w₁ X Y) (hw₂ : ∀ X Y, 0 ≤ w₂ X Y) :
    WeightedProves (steps₁ ++ steps₂) (fun X Y => w₁ X Y + w₂ X Y)
      (fun B => lam₁ B + lam₂ B) := by
  obtain ⟨w₁', hSeq₁, hlam₁⟩ := h₁
  obtain ⟨w₂', hSeq₂, hlam₂⟩ := h₂
  exact ⟨_, hSeq₁.add hSeq₂ hw₁ hw₂, fun B => add_le_add (hlam₁ B) (hlam₂ B)⟩

------------------------------------------------------------
-- From Bags to Weights
------------------------------------------------------------

/-- A proof sequence on bags is a weighted one whose steps have unit weight. -/
public theorem IsProofSequence.isWeightedProofSequence {steps : List (ProofStep V)}
    {𝒟 𝒟' : Multiset (CondTerm V)} (hSeq : IsProofSequence steps 𝒟 𝒟') :
    IsWeightedProofSequence (steps.map fun s => ⟨1, s⟩)
      (fun X Y => 𝒟.count ⟨X, Y⟩) (fun X Y => 𝒟'.count ⟨X, Y⟩) := by
  induction steps generalizing 𝒟 with
  | nil => exact congrArg (fun (E : Multiset (CondTerm V)) X Y => (E.count ⟨X, Y⟩ : ℝ)) hSeq
  | cons s rest ih =>
    obtain ⟨hMem, hRest⟩ := hSeq
    refine ⟨zero_le_one, fun X Y => ?_, ?_⟩
    · rw [one_mul]
      exact Nat.cast_le.mpr (Multiset.count_le_of_le _ hMem)
    · have hApply : WeightedStep.apply ⟨1, s⟩ (fun X Y => (𝒟.count ⟨X, Y⟩ : ℝ)) =
          fun X Y => ((𝒟 - s.consumes + s.produces).count ⟨X, Y⟩ : ℝ) := by
        funext X Y
        simp only [WeightedStep.apply, one_mul, Multiset.count_add, Multiset.count_sub,
          Nat.cast_add, Nat.cast_sub (Multiset.count_le_of_le _ hMem)]
      rw [hApply]
      exact ih hRest

/-- Steps that prove an inequality between bags prove it with unit weight each. -/
public theorem Proves.weightedProves {steps : List (ProofStep V)} {𝒟 : Multiset (CondTerm V)}
    {𝒵 : Multiset (Finset V)} (hProves : Proves steps 𝒟 𝒵) :
    WeightedProves (steps.map fun s => ⟨1, s⟩) (fun X Y => 𝒟.count ⟨X, Y⟩)
      (fun B => 𝒵.count B) := by
  obtain ⟨𝒟', hSeq, h𝒵⟩ := hProves
  refine ⟨_, hSeq.isWeightedProofSequence, fun B => Nat.cast_le.mpr ?_⟩
  have hInj : Function.Injective fun B : Finset V => (⟨∅, B⟩ : CondTerm V) :=
    fun _ _ h => congrArg CondTerm.target h
  rw [← Multiset.count_map_eq_count' _ 𝒵 hInj B]
  exact Multiset.count_le_of_le _ h𝒵

/--
Rational weights `lam` and `w`, with `lam` adding up to one and
`lam ∅ = 0`, give a Shannon-flow inequality exactly when it has a
weighted proof sequence.
-/
public theorem isShannonFlowInequality_iff_exists_weightedProves [Fintype V] {lam : Finset V → ℚ}
    {w : Finset V → Finset V → ℚ} (hlam : ∀ B, 0 ≤ lam B) (hsum : ∑ B, lam B = 1)
    (hw : ∀ X Y, 0 ≤ w X Y) (hEmpty : lam ∅ = 0) :
    IsShannonFlowInequality (fun B => (lam B : ℝ)) (fun X Y => (w X Y : ℝ)) ↔
      ∃ steps, WeightedProves steps (fun X Y => (w X Y : ℝ)) (fun B => (lam B : ℝ)) := by
  constructor
  · intro hSF
    obtain ⟨N, 𝒟, 𝒵, hN, h𝒵, h𝒟, steps, hSteps⟩ :=
      (isShannonFlowInequality_iff_exists_proves hlam hsum hw hEmpty).mp hSF
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    -- Give every step the weight `1 / N`.
    have h := hSteps.weightedProves.scale (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) N))
    have h𝒵' : ∀ B, (N : ℝ)⁻¹ * 𝒵.count B = lam B := fun B => by
      rw [inv_mul_eq_iff_eq_mul₀ hN']
      exact_mod_cast h𝒵 B
    have h𝒟' : ∀ X Y, (N : ℝ)⁻¹ * 𝒟.count ⟨X, Y⟩ = w X Y := fun X Y => by
      rw [inv_mul_eq_iff_eq_mul₀ hN']
      exact_mod_cast h𝒟 X Y
    simp only [h𝒵', h𝒟'] at h
    exact ⟨_, h⟩
  · rintro ⟨steps, hSteps⟩
    have hw' : ∀ X Y, (0 : ℝ) ≤ w X Y := fun X Y => Rat.cast_nonneg.mpr (hw X Y)
    refine ⟨fun B => Rat.cast_nonneg.mpr (hlam B), ?_, hw', hSteps.sum_le hw'⟩
    rw [← Rat.cast_sum, hsum, Rat.cast_one]

end Polymatroid
