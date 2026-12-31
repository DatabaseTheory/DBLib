/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.ShannonFlow
import DBLib.Polymatroid.RationalWitness
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
Integral Shannon-flow inequalities. All weights are natural
numbers, and the weight of a term says how often it occurs. The
monotonicity weights `μ` and the submodularity weights `σ`
balance the flow, so that the targets are the conditional terms
minus the monotonicity and submodularity terms. The pair
`(μ, σ)` is the witness that the inequality holds. An inequality
can have several witnesses, so the definition names one.

An integral inequality is obtained from a rational one by
multiplying with a common denominator of all four families
`lam`, `w`, `μ` and `σ`. A common denominator of `lam` and `w`
alone could leave a fractional witness. The witness is therefore
chosen first, with rational weights. Dividing by the number of
targets leads back to the rational inequality.

Key declarations:

* `Polymatroid.IsIntegralShannonFlow`
* `Polymatroid.IsIntegralShannonFlow.sum_le`
* `Polymatroid.IsIntegralShannonFlow.isShannonFlowInequality`
* `Polymatroid.isShannonFlowInequality_iff_exists_integral`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V] [Fintype V]

open ShannonFlow

/--
Natural-number weights `lam` on targets, `w` on conditional
terms, `μ` on monotonicity inequalities and `σ` on submodularity
inequalities that balance the flow. They describe the integral
Shannon-flow inequality
`∑ B, lam B * h(B) ≤ ∑ X, ∑ Y, w X Y * h(Y | X)`
together with the witness `(μ, σ)`.
-/
public structure IsIntegralShannonFlow (lam : Finset V → ℕ) (w μ σ : Finset V → Finset V → ℕ) :
    Prop where
  /-- There is at least one target. -/
  target_pos : 0 < ∑ B, lam B
  /-- The pairs in the witness are the ones for which the inequalities are not trivial. -/
  witness : IsWitnessWeights μ σ
  /-- The excess of every nonempty set is its number of occurrences as a target. -/
  excess_eq : ∀ Z, Z ≠ ∅ → excess (fun X Y => (w X Y : ℝ)) (fun X Y => (μ X Y : ℝ))
    (fun X Y => (σ X Y : ℝ)) Z = lam Z

------------------------------------------------------------
-- From Integral to Normalized Weights
------------------------------------------------------------

/-- Every polymatroid satisfies an integral Shannon-flow inequality. -/
public theorem IsIntegralShannonFlow.sum_le {lam : Finset V → ℕ} {w μ σ : Finset V → Finset V → ℕ}
    (hInt : IsIntegralShannonFlow lam w μ σ) (h : Polymatroid V) :
    ∑ B, (lam B : ℝ) * h B ≤ ∑ X, ∑ Y, (w X Y : ℝ) * h.cond Y X :=
  sum_le_of_le_excess (hInt.witness.map Nat.cast_zero Nat.mono_cast)
    (fun Z hZ => (hInt.excess_eq Z hZ).ge) h

/--
Dividing an integral Shannon-flow inequality by its number of
targets gives a Shannon-flow inequality, whose target weights
add up to one.
-/
public theorem IsIntegralShannonFlow.isShannonFlowInequality {lam : Finset V → ℕ}
    {w μ σ : Finset V → Finset V → ℕ} (hInt : IsIntegralShannonFlow lam w μ σ) :
    IsShannonFlowInequality (fun B => (lam B : ℝ) / ((∑ A, lam A : ℕ) : ℝ))
      (fun X Y => (w X Y : ℝ) / ((∑ A, lam A : ℕ) : ℝ)) := by
  have hN : (0 : ℝ) < ((∑ A, lam A : ℕ) : ℝ) := Nat.cast_pos.mpr hInt.target_pos
  refine ⟨fun B => div_nonneg (Nat.cast_nonneg _) hN.le, ?_,
    fun X Y => div_nonneg (Nat.cast_nonneg _) hN.le, fun h => ?_⟩
  · rw [← Finset.sum_div, ← Nat.cast_sum, div_self hN.ne']
  · simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hInt.sum_le h) hN.le

------------------------------------------------------------
-- From Rational to Integral Weights
------------------------------------------------------------

/- Finitely many nonnegative rationals have a common denominator. -/
private theorem exists_common_denominator {ι : Type*} (s : Finset ι) {q : ι → ℚ}
    (hq : ∀ i, 0 ≤ q i) : ∃ N : ℕ, 0 < N ∧ ∀ i ∈ s, ∃ n : ℕ, (n : ℚ) = N * q i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert j s _ ih =>
    obtain ⟨N, hN, hs⟩ := ih
    refine ⟨N * (q j).den, Nat.mul_pos hN (q j).den_pos, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · refine ⟨N * (q i).num.toNat, ?_⟩
      have hnum : (((q i).num.toNat : ℕ) : ℚ) = (q i).num := by
        exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hq i))
      rw [Nat.cast_mul, Nat.cast_mul, hnum, mul_assoc, Rat.den_mul_eq_num]
    · obtain ⟨n, hn⟩ := hs i hi
      refine ⟨n * (q j).den, ?_⟩
      rw [Nat.cast_mul, Nat.cast_mul, hn]
      ring

omit [DecidableEq V] in
/--
If the target weights `lam` add up to one, then the multiplier
`N` that makes them integral is the size of the bag of targets,
that is, the number of targets counted with repetition.
-/
public theorem sum_targets_eq {lam : Finset V → ℚ} (hsum : ∑ B, lam B = 1) {N : ℕ}
    {lam' : Finset V → ℕ} (hlam' : ∀ B, (lam' B : ℚ) = N * lam B) : ∑ B, lam' B = N := by
  have h : ((∑ B, lam' B : ℕ) : ℚ) = N := by
    rw [Nat.cast_sum, Finset.sum_congr rfl fun B _ => hlam' B, ← Finset.mul_sum, hsum, mul_one]
  exact_mod_cast h

/--
Rational weights `lam` and `w`, with `lam` adding up to one, give
a Shannon-flow inequality exactly when some positive multiple
`N` of them is an integral Shannon-flow inequality. The number
`N` is a common denominator of `lam`, `w` and the witness.
-/
public theorem isShannonFlowInequality_iff_exists_integral {lam : Finset V → ℚ}
    {w : Finset V → Finset V → ℚ} (hlam : ∀ B, 0 ≤ lam B) (hsum : ∑ B, lam B = 1)
    (hw : ∀ X Y, 0 ≤ w X Y) :
    IsShannonFlowInequality (fun B => (lam B : ℝ)) (fun X Y => (w X Y : ℝ)) ↔
      ∃ (N : ℕ) (lam' : Finset V → ℕ) (w' μ' σ' : Finset V → Finset V → ℕ), 0 < N ∧
        (∀ B, (lam' B : ℚ) = N * lam B) ∧ (∀ X Y, (w' X Y : ℚ) = N * w X Y) ∧
        IsIntegralShannonFlow lam' w' μ' σ' := by
  constructor
  · intro hSF
    -- Choose the rational witness before the denominator.
    obtain ⟨μ, σ, hW, hbal⟩ :=
      (isShannonFlowInequality_iff_exists_rat_excess_eq hlam hsum hw).mp hSF
    -- Collect the values of all four families.
    let P := Finset V × Finset V
    let q : Finset V ⊕ P ⊕ P ⊕ P → ℚ :=
      Sum.elim lam (Sum.elim (fun p => w p.1 p.2)
        (Sum.elim (fun p => μ p.1 p.2) (fun p => σ p.1 p.2)))
    have hq : ∀ i, 0 ≤ q i := by
      rintro (B | p | p | p)
      exacts [hlam B, hw p.1 p.2, hW.nonneg_mono p.1 p.2, hW.nonneg_sub p.1 p.2]
    obtain ⟨N, hN, hmul⟩ := exists_common_denominator Finset.univ hq
    choose n hn using fun i => hmul i (Finset.mem_univ i)
    have hlam' : ∀ B, (n (.inl B) : ℚ) = N * lam B := fun B => hn (.inl B)
    have hw' : ∀ X Y, (n (.inr (.inl (X, Y))) : ℚ) = N * w X Y := fun X Y =>
      hn (.inr (.inl (X, Y)))
    have hμ' : ∀ X Y, (n (.inr (.inr (.inl (X, Y)))) : ℚ) = N * μ X Y := fun X Y =>
      hn (.inr (.inr (.inl (X, Y))))
    have hσ' : ∀ X Y, (n (.inr (.inr (.inr (X, Y)))) : ℚ) = N * σ X Y := fun X Y =>
      hn (.inr (.inr (.inr (X, Y))))
    -- The same equations between real numbers.
    have cast : ∀ {m : ℕ} {r : ℚ}, (m : ℚ) = N * r → (m : ℝ) = N * r := fun h => by
      exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) h
    refine ⟨N, fun B => n (.inl B), fun X Y => n (.inr (.inl (X, Y))),
      fun X Y => n (.inr (.inr (.inl (X, Y)))), fun X Y => n (.inr (.inr (.inr (X, Y)))),
      hN, hlam', hw', ?_, ?_, fun Z hZ => ?_⟩
    · rw [sum_targets_eq hsum hlam']
      exact hN
    · -- A weight that is zero stays zero.
      have hZero : ∀ {m : ℕ} {r : ℚ}, (m : ℚ) = N * r → m ≠ 0 → r ≠ 0 := fun h hm hr =>
        hm (by rw [hr, mul_zero] at h; exact_mod_cast h)
      exact ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
        fun X Y h => hW.ssubset X Y (hZero (hμ' X Y) h),
        fun X Y h => hW.incomparable X Y (hZero (hσ' X Y) h)⟩
    · simp only [fun B => cast (hlam' B), fun X Y => cast (hw' X Y), fun X Y => cast (hμ' X Y),
        fun X Y => cast (hσ' X Y)]
      rw [excess_mul, hbal Z hZ]
  · rintro ⟨N, lam', w', μ', σ', hN, hlam', hw', hInt⟩
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have h := hInt.isShannonFlowInequality
    rw [sum_targets_eq hsum hlam'] at h
    have cast : ∀ {m : ℕ} {r : ℚ}, (m : ℚ) = N * r → (m : ℝ) / N = r := fun {m r} h => by
      have hr : (m : ℝ) = N * r := by exact_mod_cast congrArg (Rat.cast : ℚ → ℝ) h
      rw [hr, mul_div_cancel_left₀ _ hN']
    simpa only [fun B => cast (hlam' B), fun X Y => cast (hw' X Y)] using h

end Polymatroid
