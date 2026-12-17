/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.ProofSequenceExistence
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
import DBLib.Polymatroid.IntegralSolution
import DBLib.Polymatroid.RationalWitness
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The size of a witness. Every witness `(μ, σ)` of a Shannon-flow
inequality has total weight at most `n + 1` choose `2` times the
total weight of the conditional terms, where `n` is the size of
the ground set.

The proof evaluates the flow balance equations at one set
function, `g(X) = k (2 n + 1 - k) / 2` with `k = |X|`. It grows by
at least one from a set to a larger one, and submodularity of two
incomparable sets holds with a gap of at least one. So each unit
of weight in the witness uses up at least one unit of the source
terms, and a source term provides at most `g(V)`, which is `n + 1`
choose `2`.

As a consequence, the length of a proof sequence can be bounded
without mentioning the witness.

For rational weights with common denominator `N₀`, the number
that makes them and some witness integral is at most
`N₀ * (2 ^ n - 1)!`. The flow balance equations have one row for
each nonempty set, and their coefficients are `-1`, `0` and `1`.
So `exists_nat_solution` applies, which uses Cramer's rule.

Key declarations:

* `Polymatroid.ShannonFlow.sum_witness_le`
* `Polymatroid.IsIntegralShannonFlow.sum_witness_le`
* `Polymatroid.IsIntegralShannonFlow.exists_short_proof`
* `Polymatroid.IsShannonFlowInequality.exists_small_integral`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V] [Fintype V]

open ShannonFlow

open scoped Nat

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

omit [DecidableEq V] in
/- The value grows by at least one when a variable is added. -/
private theorem one_le_quadratic_sub {X Y : Finset V} (h : X ⊂ Y) :
    1 ≤ quadratic Y - quadratic X := by
  have h₁ : (X.card : ℝ) + 1 ≤ Y.card := by exact_mod_cast Finset.card_lt_card h
  have h₂ : (Y.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr Y.card_le_univ
  -- With `k < l ≤ n`, twice the difference is `(l - k) (2 n + 1 - k - l)`.
  have h₃ := mul_le_mul (by linarith : (1 : ℝ) ≤ Y.card - X.card)
    (by linarith : (2 : ℝ) ≤ 2 * Fintype.card V + 1 - X.card - Y.card) zero_le_two
    (by linarith)
  unfold quadratic
  linarith

/- The submodularity gap of incomparable sets is `|X \ Y| * |Y \ X|`. -/
private theorem one_le_quadratic_gap {X Y : Finset V} (hXY : ¬ X ⊆ Y) (hYX : ¬ Y ⊆ X) :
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

/--
The total weight of a witness. Suppose that the weights `μ` and
`σ` leave every nonempty set with nonnegative excess, as every
witness of a Shannon-flow inequality does. Then the total weight
of `μ` and `σ` is at most `n + 1` choose `2` times the total
weight of the conditional terms, where `n` is the size of `V`.
-/
public theorem ShannonFlow.sum_witness_le {w μ σ : Finset V → Finset V → ℝ}
    (hw : ∀ X Y, 0 ≤ w X Y) (hW : IsWitnessWeights μ σ)
    (hbal : ∀ Z, Z ≠ ∅ → 0 ≤ excess w μ σ Z) :
    ∑ X, ∑ Y, μ X Y + ∑ X, ∑ Y, σ X Y ≤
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
  have hMono : ∑ X, ∑ Y, μ X Y ≤ ∑ X, ∑ Y, μ X Y * (quadratic Y - quadratic X) := by
    refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun Y _ => ?_
    by_cases h : μ X Y = 0
    · rw [h, zero_mul]
    · exact le_mul_of_one_le_right (hW.nonneg_mono X Y) (one_le_quadratic_sub (hW.ssubset X Y h))
  have hSub : ∑ X, ∑ Y, σ X Y ≤
      ∑ X, ∑ Y, σ X Y * (quadratic X + quadratic Y - quadratic (X ∪ Y) - quadratic (X ∩ Y)) := by
    refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun Y _ => ?_
    by_cases h : σ X Y = 0
    · rw [h, zero_mul]
    · exact le_mul_of_one_le_right (hW.nonneg_sub X Y)
        (one_le_quadratic_gap (hW.incomparable X Y h).1 (hW.incomparable X Y h).2)
  linarith

/--
The witness of an integral Shannon-flow inequality has total
weight at most `n + 1` choose `2` times the number of source
terms, where `n` is the size of `V`.
-/
public theorem IsIntegralShannonFlow.sum_witness_le {lam : Finset V → ℕ}
    {w μ σ : Finset V → Finset V → ℕ} (hInt : IsIntegralShannonFlow lam w μ σ) :
    ∑ X, ∑ Y, μ X Y + ∑ X, ∑ Y, σ X Y ≤
      (Fintype.card V + 1).choose 2 * ∑ X, ∑ Y, w X Y := by
  have h := ShannonFlow.sum_witness_le (fun X Y => Nat.cast_nonneg (w X Y))
    (hInt.witness.map Nat.cast_zero Nat.mono_cast)
    fun Z hZ => (Nat.cast_nonneg (lam Z)).trans (hInt.excess_eq Z hZ).ge
  exact_mod_cast h

/--
Every integral Shannon-flow inequality has a proof sequence whose
length depends only on the number of source terms and on the size
`n` of `V`. The number of steps per source term is at most one
plus three times `n + 1` choose `2`.
-/
public theorem IsIntegralShannonFlow.exists_short_proof {𝒟 : Multiset (CondTerm V)}
    {𝒵 : Multiset (Finset V)} {μ σ : Finset V → Finset V → ℕ} (h𝒵 : ∅ ∉ 𝒵)
    (hInt : IsIntegralShannonFlow (fun B => 𝒵.count B) (fun X Y => 𝒟.count ⟨X, Y⟩) μ σ) :
    ∃ steps, Proves steps 𝒟 𝒵 ∧
      steps.length ≤ (1 + 3 * (Fintype.card V + 1).choose 2) * 𝒟.card := by
  have hSize := hInt.sum_witness_le
  obtain ⟨steps, hSteps, hLen⟩ := hInt.exists_proves h𝒵
  refine ⟨steps, hSteps, hLen.trans ?_⟩
  rw [sum_count_term] at hSize
  rw [add_mul, one_mul, mul_assoc]
  omega

------------------------------------------------------------
-- Common Denominator
------------------------------------------------------------

omit [Fintype V] in
/-- One if the two sets are equal, and zero otherwise. -/
@[expose] public def ShannonFlow.indicator (Z W : Finset V) : ℤ := if W = Z then 1 else 0

/-- The excess of `Z` as a linear function of the weights. -/
public theorem ShannonFlow.excess_eq_sum (w μ σ : Finset V → Finset V → ℝ) (Z : Finset V) :
    excess w μ σ Z =
      ∑ X, ∑ Y, w X Y * ((indicator Z (X ∪ Y) : ℝ) - indicator Z X) -
      ∑ X, ∑ Y, μ X Y * ((indicator Z Y : ℝ) - indicator Z X) -
      ∑ X, ∑ Y, σ X Y * ((indicator Z X : ℝ) + indicator Z Y - indicator Z (X ∪ Y) -
        indicator Z (X ∩ Y)) := by
  rw [← sum_excess_mul w μ σ fun W => (indicator Z W : ℝ)]
  simp only [indicator, apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype V] in
/--
The matrix of the flow balance equations. It has one row for each
set. The columns are the monotonicities, followed by the
submodularities.
-/
@[expose] public def ShannonFlow.balanceMatrix :
    Matrix (Finset V) ((Finset V × Finset V) ⊕ (Finset V × Finset V)) ℤ := fun Z =>
  Sum.elim (fun p => indicator Z p.1 - indicator Z p.2)
    fun p => indicator Z (p.1 ∪ p.2) + indicator Z (p.1 ∩ p.2) - indicator Z p.1 - indicator Z p.2

omit [Fintype V] in
/-- Every entry of the matrix is `-1`, `0` or `1`. -/
public theorem ShannonFlow.abs_balanceMatrix_le (Z : Finset V)
    (j : (Finset V × Finset V) ⊕ (Finset V × Finset V)) : |balanceMatrix Z j| ≤ 1 := by
  rcases j with ⟨X, Y⟩ | ⟨X, Y⟩
  · simp only [balanceMatrix, Sum.elim_inl, indicator]
    split_ifs <;> decide
  · simp only [balanceMatrix, Sum.elim_inr, indicator]
    by_cases hXY : X = Y
    · subst hXY
      simp only [Finset.union_self, Finset.inter_self]
      split_ifs <;> decide
    · -- The union and the intersection differ, so each sign occurs at most once.
      have h : ¬ (X ∪ Y = Z ∧ X ∩ Y = Z) := fun h => hXY <| by
        have hSub : X ∪ Y ⊆ X ∩ Y := (h.1.trans h.2.symm).subset
        exact ((Finset.subset_union_left.trans hSub).trans Finset.inter_subset_right).antisymm
          ((Finset.subset_union_right.trans hSub).trans Finset.inter_subset_left)
      have h' : ¬ (X = Z ∧ Y = Z) := fun h => hXY (h.1.trans h.2.symm)
      split_ifs <;> first | decide | exact absurd ⟨‹_›, ‹_›⟩ h | exact absurd ⟨‹_›, ‹_›⟩ h'

/--
The size of an integral form. Let `lam` and `w` be rational
weights that give a Shannon-flow inequality, and let `N₀` be a
common denominator of them. Multiplying by some
`N ≤ N₀ * (2 ^ n - 1)!` gives an integral Shannon-flow inequality,
where `n` is the size of `V`. Its witness has at most `2 ^ n - 1`
nonzero weights, and their total is at most `n + 1` choose `2`
times the number of source terms.
-/
public theorem IsShannonFlowInequality.exists_small_integral {lam : Finset V → ℚ}
    {w : Finset V → Finset V → ℚ}
    (hSF : IsShannonFlowInequality (fun B => (lam B : ℝ)) (fun X Y => (w X Y : ℝ)))
    {N₀ : ℕ} (hN₀ : 0 < N₀) (hlam : ∀ B, ∃ k : ℕ, (k : ℚ) = N₀ * lam B)
    (hw : ∀ X Y, ∃ k : ℕ, (k : ℚ) = N₀ * w X Y) :
    ∃ (N : ℕ) (lam' : Finset V → ℕ) (w' μ' σ' : Finset V → Finset V → ℕ),
      0 < N ∧ N ≤ N₀ * (2 ^ Fintype.card V - 1)! ∧
      (∀ B, (lam' B : ℚ) = N * lam B) ∧ (∀ X Y, (w' X Y : ℚ) = N * w X Y) ∧
      IsIntegralShannonFlow lam' w' μ' σ' ∧
      (Finset.univ.filter fun p : Finset V × Finset V => μ' p.1 p.2 ≠ 0).card +
        (Finset.univ.filter fun p : Finset V × Finset V => σ' p.1 p.2 ≠ 0).card ≤
          2 ^ Fintype.card V - 1 ∧
      ∑ X, ∑ Y, μ' X Y + ∑ X, ∑ Y, σ' X Y ≤
        (Fintype.card V + 1).choose 2 * ∑ X, ∑ Y, w' X Y := by
  choose lam₀ hlam₀ using hlam
  choose w₀ hw₀ using hw
  have hsum : ∑ B, lam B = 1 := by exact_mod_cast hSF.target_sum
  obtain ⟨μ, σ, hW, hbal⟩ := (isShannonFlowInequality_iff_exists_rat_excess_eq
    (fun B => Rat.cast_nonneg.mp (hSF.target_nonneg B)) hsum
    fun X Y => Rat.cast_nonneg.mp (hSF.cond_nonneg X Y)).mp hSF
  -- The balance equations, multiplied by `N₀`, have integer data.
  let x : (Finset V × Finset V) ⊕ (Finset V × Finset V) → ℚ :=
    Sum.elim (fun p => N₀ * μ p.1 p.2) fun p => N₀ * σ p.1 p.2
  let b : {Z : Finset V // Z ≠ ∅} → ℤ := fun Z =>
    lam₀ Z.val - ∑ X, ∑ Y, (w₀ X Y : ℤ) * (indicator Z.val (X ∪ Y) - indicator Z.val X)
  have hx : ∀ j, 0 ≤ x j := by
    rintro (p | p)
    · exact mul_nonneg (Nat.cast_nonneg _) (hW.nonneg_mono p.1 p.2)
    · exact mul_nonneg (Nat.cast_nonneg _) (hW.nonneg_sub p.1 p.2)
  have hAx : ∀ Z, ∑ j, (balanceMatrix Z.val j : ℚ) * x j = b Z := fun Z => by
    have h := hbal Z.val Z.property
    rw [excess_eq_sum] at h
    have h' : ∑ X, ∑ Y, w X Y * ((indicator Z.val (X ∪ Y) : ℚ) - indicator Z.val X) -
        ∑ X, ∑ Y, μ X Y * ((indicator Z.val Y : ℚ) - indicator Z.val X) -
        ∑ X, ∑ Y, σ X Y * ((indicator Z.val X : ℚ) + indicator Z.val Y - indicator Z.val (X ∪ Y) -
          indicator Z.val (X ∩ Y)) = lam Z.val := by exact_mod_cast h
    simp only [b, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hlam₀, hw₀, ← h',
      Fintype.sum_sum_type, Fintype.sum_prod_type, balanceMatrix, x, Sum.elim_inl, Sum.elim_inr,
      Int.cast_add, mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => by ring
  obtain ⟨d, y, hd, hdLe, hAy, hCount, hyx⟩ :=
    exists_nat_solution (A := fun Z : {Z : Finset V // Z ≠ ∅} => balanceMatrix Z.val) (b := b)
      (fun Z => abs_balanceMatrix_le Z.val) hx hAx
  have hRows : Fintype.card {Z : Finset V // Z ≠ ∅} = 2 ^ Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_finset, Fintype.card_subtype_eq]
  rw [hRows] at hdLe hCount
  have hN : ∀ B, ((d * lam₀ B : ℕ) : ℚ) = (N₀ * d : ℕ) * lam B := fun B => by
    rw [Nat.cast_mul, hlam₀, Nat.cast_mul]
    ring
  have hInt : IsIntegralShannonFlow (fun B => d * lam₀ B) (fun X Y => d * w₀ X Y)
      (fun X Y => y (Sum.inl (X, Y))) (fun X Y => y (Sum.inr (X, Y))) := by
    refine ⟨?_, ⟨fun _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _, fun X Y h => ?_,
      fun X Y h => ?_⟩, fun Z hZ => ?_⟩
    · rw [sum_targets_eq hsum hN]
      exact Nat.mul_pos hN₀ hd
    · refine hW.ssubset X Y fun h₀ => h (hyx _ ?_)
      simp only [x, Sum.elim_inl, h₀, mul_zero]
    · refine hW.incomparable X Y fun h₀ => h (hyx _ ?_)
      simp only [x, Sum.elim_inr, h₀, mul_zero]
    · have h := hAy ⟨Z, hZ⟩
      rw [excess_eq_sum]
      have h' : ∑ X, ∑ Y, ((d * w₀ X Y : ℕ) : ℤ) * (indicator Z (X ∪ Y) - indicator Z X) -
          ∑ X, ∑ Y, (y (Sum.inl (X, Y)) : ℤ) * (indicator Z Y - indicator Z X) -
          ∑ X, ∑ Y, (y (Sum.inr (X, Y)) : ℤ) * (indicator Z X + indicator Z Y -
            indicator Z (X ∪ Y) - indicator Z (X ∩ Y)) = ((d * lam₀ Z : ℕ) : ℤ) := by
        simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, balanceMatrix, Sum.elim_inl,
          Sum.elim_inr, b] at h
        have h₁ : ∑ X, ∑ Y, ((d * w₀ X Y : ℕ) : ℤ) * (indicator Z (X ∪ Y) - indicator Z X) =
            d * ∑ X, ∑ Y, (w₀ X Y : ℤ) * (indicator Z (X ∪ Y) - indicator Z X) := by
          simp only [Nat.cast_mul, mul_assoc, Finset.mul_sum]
        have h₂ : ∑ X, ∑ Y, (indicator Z X - indicator Z Y) * (y (Sum.inl (X, Y)) : ℤ) =
            -∑ X, ∑ Y, (y (Sum.inl (X, Y)) : ℤ) * (indicator Z Y - indicator Z X) := by
          simp only [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => by ring
        have h₃ : ∑ X, ∑ Y, (indicator Z (X ∪ Y) + indicator Z (X ∩ Y) - indicator Z X -
              indicator Z Y) * (y (Sum.inr (X, Y)) : ℤ) =
            -∑ X, ∑ Y, (y (Sum.inr (X, Y)) : ℤ) * (indicator Z X + indicator Z Y -
              indicator Z (X ∪ Y) - indicator Z (X ∩ Y)) := by
          simp only [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => by ring
        rw [h₂, h₃, mul_sub] at h
        rw [h₁, Nat.cast_mul]
        linarith
      exact_mod_cast h'
  refine ⟨N₀ * d, _, _, _, _, Nat.mul_pos hN₀ hd, Nat.mul_le_mul_left N₀ hdLe, hN,
    fun X Y => ?_, hInt, ?_, hInt.sum_witness_le⟩
  · rw [Nat.cast_mul, hw₀, Nat.cast_mul]
    ring
  · simpa only [Finset.card_filter, Fintype.sum_sum_type] using hCount

end Polymatroid
