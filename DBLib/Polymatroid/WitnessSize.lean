/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.ProofSequenceExistence
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The size of a witness. Every Shannon-flow inequality has a
witness `(μ, σ)` whose total weight is at most `n + 1` choose `2`
times the total weight of the conditional terms, where `n` is the
size of the ground set. In fact this holds for every witness, if
terms that are zero for every set function are not counted.

The proof evaluates the flow balance equations at one set
function, `g(X) = k (2 n + 1 - k) / 2` with `k = |X|`. It grows by
at least one from a set to a larger one, and submodularity of
two incomparable sets holds with a gap of at least one. So each
unit of weight in the witness uses up at least one unit of the
sources, and a source provides at most `g(V)`, which is `n + 1`
choose `2`.

As a consequence, the length of a proof sequence can be bounded
without mentioning the witness.

Key declarations:

* `Polymatroid.ShannonFlow.sum_witness_le`
* `Polymatroid.IsShannonFlowInequality.exists_small_witness`
* `Polymatroid.IsIntegralShannonFlow.exists_small_witness`
* `Polymatroid.IsIntegralShannonFlow.exists_short_proof`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V] [Fintype V]

open ShannonFlow

------------------------------------------------------------
-- The Set Function
------------------------------------------------------------

/- The set function at which the flow balance equations are evaluated. -/
private noncomputable def quadratic (X : Finset V) : ℝ :=
  X.card * (2 * Fintype.card V + 1 - X.card) / 2

omit [DecidableEq V] in
private theorem quadratic_nonneg (X : Finset V) : 0 ≤ quadratic X := by
  have hX : (X.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr X.card_le_univ
  have h₀ : (0 : ℝ) ≤ X.card := Nat.cast_nonneg _
  exact div_nonneg (mul_nonneg h₀ (by linarith)) zero_le_two

omit [DecidableEq V] in
/- No value is larger than the value of the ground set. -/
private theorem quadratic_le (X : Finset V) :
    quadratic X ≤ (Fintype.card V + 1).choose 2 := by
  have hX : (X.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr X.card_le_univ
  have h := mul_nonneg (sub_nonneg.mpr hX) (by linarith : (0 : ℝ) ≤ Fintype.card V + 1 - X.card)
  rw [Nat.cast_choose_two, Nat.cast_add, Nat.cast_one, quadratic]
  linarith

/- The value grows by at least one when an element is added. -/
private theorem one_le_monoVal_quadratic {X Y : Finset V} (h : ¬ Y ⊆ X) :
    1 ≤ quadratic (X ∪ Y) - quadratic X := by
  have hLt : X.card < (X ∪ Y).card := Finset.card_lt_card
    ⟨Finset.subset_union_left, fun hSub => h (Finset.subset_union_right.trans hSub)⟩
  have h₁ : (X.card : ℝ) + 1 ≤ (X ∪ Y).card := by exact_mod_cast hLt
  have h₂ : ((X ∪ Y).card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (X ∪ Y).card_le_univ
  -- With `k < l ≤ n`, twice the difference is `(l - k) (2 n + 1 - k - l)`.
  have h₃ := mul_le_mul (by linarith : (1 : ℝ) ≤ (X ∪ Y).card - X.card)
    (by linarith : (2 : ℝ) ≤ 2 * Fintype.card V + 1 - X.card - (X ∪ Y).card) zero_le_two
    (by linarith)
  unfold quadratic
  linarith

/- The submodularity gap of incomparable sets is `|X \ Y| * |Y \ X|`. -/
private theorem one_le_subVal_quadratic {X Y : Finset V} (hXY : ¬ X ⊆ Y) (hYX : ¬ Y ⊆ X) :
    1 ≤ quadratic X + quadratic Y - quadratic (X ∪ Y) - quadratic (X ∩ Y) := by
  have hLt : ∀ {A B : Finset V}, ¬ A ⊆ B → ((A ∩ B).card : ℝ) + 1 ≤ A.card := fun {A B} h => by
    have hCard : (A ∩ B).card < A.card := Finset.card_lt_card
      ⟨Finset.inter_subset_left, fun hSub => h (hSub.trans Finset.inter_subset_right)⟩
    exact_mod_cast hCard
  have h₁ := hLt hXY
  have h₂ := hLt hYX
  rw [Finset.inter_comm] at h₂
  have hCard : ((X ∪ Y).card : ℝ) = X.card + Y.card - (X ∩ Y).card := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast Finset.card_union_add_card_inter X Y
  have h₃ := mul_le_mul (by linarith : (1 : ℝ) ≤ X.card - (X ∩ Y).card)
    (by linarith : (1 : ℝ) ≤ Y.card - (X ∩ Y).card) zero_le_one (by linarith)
  unfold quadratic
  rw [hCard]
  linarith

------------------------------------------------------------
-- Total Weight
------------------------------------------------------------

omit [Fintype V] in
/- Submodularity of comparable sets is an equation. -/
private theorem gap_eq_zero (g : Finset V → ℝ) {X Y : Finset V} (h : ¬ (¬ X ⊆ Y ∧ ¬ Y ⊆ X)) :
    g X + g Y - g (X ∪ Y) - g (X ∩ Y) = 0 := by
  by_cases hXY : X ⊆ Y
  · rw [Finset.union_eq_right.mpr hXY, Finset.inter_eq_left.mpr hXY]
    ring
  · have hYX : Y ⊆ X := by
      by_contra hYX
      exact h ⟨hXY, hYX⟩
    rw [Finset.union_eq_left.mpr hYX, Finset.inter_eq_right.mpr hYX]
    ring

/--
The total weight of a witness. Suppose that the weights `μ` and
`σ` leave every nonempty set with nonnegative excess, as every
witness of a Shannon-flow inequality does. Then the total weight
of `μ` and `σ` is at most `n + 1` choose `2` times the total
weight of the conditional terms, where `n` is the size of `V`.

The sums leave out the pairs whose inequality is trivial, since
their weights are arbitrary. These are the monotonicities with
`Y ⊆ X` and the submodularities of comparable sets.
-/
public theorem ShannonFlow.sum_witness_le {w μ σ : Finset V → Finset V → ℝ}
    (hw : ∀ X Y, 0 ≤ w X Y) (hμ : ∀ X Y, 0 ≤ μ X Y) (hσ : ∀ X Y, 0 ≤ σ X Y)
    (hbal : ∀ Z, Z ≠ ∅ → 0 ≤ excess w μ σ Z) :
    ∑ X, ∑ Y with ¬ Y ⊆ X, μ X Y + ∑ X, ∑ Y with ¬ X ⊆ Y ∧ ¬ Y ⊆ X, σ X Y ≤
      (Fintype.card V + 1).choose 2 * ∑ X, ∑ Y, w X Y := by
  have hEmpty : quadratic (∅ : Finset V) = 0 := by
    rw [quadratic, Finset.card_empty, Nat.cast_zero, zero_mul, zero_div]
  have hExcess : 0 ≤ ∑ Z, excess w μ σ Z * quadratic Z := Finset.sum_nonneg fun Z _ => by
    by_cases hZ : Z = ∅
    · rw [hZ, hEmpty, mul_zero]
    · exact mul_nonneg (hbal Z hZ) (quadratic_nonneg Z)
  rw [sum_excess_mul] at hExcess
  have hSources : ∑ X, ∑ Y, w X Y * (quadratic (X ∪ Y) - quadratic X) ≤
      (Fintype.card V + 1).choose 2 * ∑ X, ∑ Y, w X Y := by
    simp only [Finset.mul_sum]
    refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun Y _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (by linarith [quadratic_le (X ∪ Y), quadratic_nonneg X]) (hw X Y)
  have hMono : ∑ X, ∑ Y with ¬ Y ⊆ X, μ X Y ≤
      ∑ X, ∑ Y, μ X Y * (quadratic (X ∪ Y) - quadratic X) := by
    refine Finset.sum_le_sum fun X _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun Y _ => ?_
    split_ifs with h
    · rw [Finset.union_eq_left.mpr h, sub_self, mul_zero]
    · exact le_mul_of_one_le_right (hμ X Y) (one_le_monoVal_quadratic h)
  have hSub : ∑ X, ∑ Y with ¬ X ⊆ Y ∧ ¬ Y ⊆ X, σ X Y ≤
      ∑ X, ∑ Y, σ X Y * (quadratic X + quadratic Y - quadratic (X ∪ Y) - quadratic (X ∩ Y)) := by
    refine Finset.sum_le_sum fun X _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun Y _ => ?_
    split_ifs with h
    · exact le_mul_of_one_le_right (hσ X Y) (one_le_subVal_quadratic h.1 h.2)
    · rw [gap_eq_zero quadratic h, mul_zero]
  linarith

/- Dropping the trivial terms does not change the excess of a nonempty set. -/
private theorem excess_drop_trivial (w μ σ : Finset V → Finset V → ℝ) {Z : Finset V}
    (hZ : Z ≠ ∅) :
    excess w (fun X Y => if ¬ Y ⊆ X then μ X Y else 0)
      (fun X Y => if ¬ X ⊆ Y ∧ ¬ Y ⊆ X then σ X Y else 0) Z = excess w μ σ Z := by
  refine (excess_eq_iff (lam := excess w μ σ)).mpr (fun g hg => ?_) Z hZ
  rw [sum_excess_mul]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
    split_ifs with h
    · rw [Finset.union_eq_left.mpr h, sub_self, mul_zero, mul_zero]
    · rfl
  · refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
    split_ifs with h
    · rfl
    · rw [gap_eq_zero g h, mul_zero, mul_zero]

/--
Every Shannon-flow inequality has a witness whose total weight is
at most `n + 1` choose `2` times the total weight of the
conditional terms, where `n` is the size of `V`.
-/
public theorem IsShannonFlowInequality.exists_small_witness {lam : Finset V → ℝ}
    {w : Finset V → Finset V → ℝ} (hSF : IsShannonFlowInequality lam w) :
    ∃ μ σ : Finset V → Finset V → ℝ, (∀ X Y, 0 ≤ μ X Y) ∧ (∀ X Y, 0 ≤ σ X Y) ∧
      (∀ Z, Z ≠ ∅ → excess w μ σ Z = lam Z) ∧
      ∑ X, ∑ Y, μ X Y + ∑ X, ∑ Y, σ X Y ≤
        (Fintype.card V + 1).choose 2 * ∑ X, ∑ Y, w X Y := by
  obtain ⟨μ, σ, hμ, hσ, hbal⟩ := (isShannonFlowInequality_iff_excess_eq hSF.target_nonneg
    hSF.target_sum hSF.cond_nonneg).mp hSF
  refine ⟨fun X Y => if ¬ Y ⊆ X then μ X Y else 0,
    fun X Y => if ¬ X ⊆ Y ∧ ¬ Y ⊆ X then σ X Y else 0, fun X Y => ?_, fun X Y => ?_,
    fun Z hZ => (excess_drop_trivial w μ σ hZ).trans (hbal Z hZ), ?_⟩
  · dsimp only
    split_ifs
    · exact le_rfl
    · exact hμ X Y
  · dsimp only
    split_ifs
    · exact hσ X Y
    · exact le_rfl
  · simp only [← Finset.sum_filter]
    exact sum_witness_le hSF.cond_nonneg hμ hσ fun Z hZ =>
      (hSF.target_nonneg Z).trans (hbal Z hZ).ge

/--
Every integral Shannon-flow inequality has a witness whose total
weight is at most `n + 1` choose `2` times the number of sources,
where `n` is the size of `V`. It is obtained from the given
witness by dropping trivial terms.
-/
public theorem IsIntegralShannonFlow.exists_small_witness {lam : Finset V → ℕ}
    {w μ σ : Finset V → Finset V → ℕ} (hInt : IsIntegralShannonFlow lam w μ σ) :
    ∃ μ' σ', IsIntegralShannonFlow lam w μ' σ' ∧
      ∑ X, ∑ Y, μ' X Y + ∑ X, ∑ Y, σ' X Y ≤
        (Fintype.card V + 1).choose 2 * ∑ X, ∑ Y, w X Y := by
  refine ⟨fun X Y => if ¬ Y ⊆ X then μ X Y else 0,
    fun X Y => if ¬ X ⊆ Y ∧ ¬ Y ⊆ X then σ X Y else 0, ⟨hInt.target_pos, fun Z hZ => ?_⟩, ?_⟩
  · simp only [apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_zero]
    rw [excess_drop_trivial _ _ _ hZ]
    exact hInt.excess_eq Z hZ
  · have h := sum_witness_le (fun X Y => Nat.cast_nonneg (w X Y))
      (fun X Y => Nat.cast_nonneg (μ X Y)) (fun X Y => Nat.cast_nonneg (σ X Y))
      fun Z hZ => (Nat.cast_nonneg (lam Z)).trans (hInt.excess_eq Z hZ).ge
    simp only [← Finset.sum_filter]
    exact_mod_cast h

/--
Every integral Shannon-flow inequality has a proof sequence whose
length depends only on the number of sources and on the size `n`
of `V`. The number of steps per source is at most one plus three
times `n + 1` choose `2`.
-/
public theorem IsIntegralShannonFlow.exists_short_proof {𝒟 : Multiset (CondTerm V)}
    {𝒵 : Multiset (Finset V)} {μ σ : Finset V → Finset V → ℕ} (h𝒵 : ∅ ∉ 𝒵)
    (hInt : IsIntegralShannonFlow (fun B => 𝒵.count B) (fun X Y => 𝒟.count ⟨X, Y⟩) μ σ) :
    ∃ steps, Proves steps 𝒟 𝒵 ∧
      steps.length ≤ (1 + 3 * (Fintype.card V + 1).choose 2) * 𝒟.card := by
  obtain ⟨μ', σ', hInt', hSize⟩ := hInt.exists_small_witness
  obtain ⟨steps, hSteps, hLen⟩ := hInt'.exists_proves h𝒵
  refine ⟨steps, hSteps, hLen.trans ?_⟩
  rw [sum_count_term] at hSize
  rw [add_mul, one_mul, mul_assoc]
  omega

end Polymatroid
