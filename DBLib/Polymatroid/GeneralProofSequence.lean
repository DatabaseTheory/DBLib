/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.ShannonFlow
public import DBLib.Polymatroid.WeightedProofSequence
public import Mathlib.Data.Matrix.Mul
import DBLib.Polymatroid.IntegralSolution
import DBLib.Polymatroid.ScalingProofSequence
import DBLib.Polymatroid.WitnessSize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Short proof sequences for all Shannon-flow inequalities. The
weights are arbitrary nonnegative real numbers, and the number of
steps depends only on the size of the ground set.

An inequality and its witness form a nonnegative solution of a
linear system whose coefficients are `-1`, `0` and `1`. By
Cramer's rule, this solution contains a multiple of an integral
inequality with at most `(2 ^ n)!` targets. Subtracting as much of
it as possible leaves fewer nonzero weights, so few integral
inequalities add up to the given one. Each of them has a short
proof sequence, where the logarithm of the number of targets is
at most `n * 2 ^ n`.

Key declarations:

* `Polymatroid.IsShannonFlowInequality.exists_short_weightedProves`
* `Polymatroid.isShannonFlowInequality_iff_exists_short_weightedProves`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V] [Fintype V]

open ShannonFlow

open scoped Nat

------------------------------------------------------------
-- The Linear System
------------------------------------------------------------

/- The index of a weight: a target, a source term, a monotonicity or a submodularity. -/
private abbrev Index (V : Type*) : Type _ :=
  Finset V ⊕ (Finset V × Finset V) ⊕ (Finset V × Finset V) ⊕ (Finset V × Finset V)

/- The four families of weights. -/
private def targetPart {K : Type*} (x : Index V → K) (B : Finset V) : K := x (.inl B)

private def sourcePart {K : Type*} (x : Index V → K) (X Y : Finset V) : K := x (.inr (.inl (X, Y)))

private def monoPart {K : Type*} (x : Index V → K) (X Y : Finset V) : K :=
  x (.inr (.inr (.inl (X, Y))))

private def subPart {K : Type*} (x : Index V → K) (X Y : Finset V) : K :=
  x (.inr (.inr (.inr (X, Y))))

omit [DecidableEq V] [Fintype V] in
/- Weights that are zero wherever those of a witness are zero again form a witness. -/
private theorem witness_of_zero {K : Type*} [Zero K] [LE K] {x : Index V → ℝ} {y : Index V → K}
    (hW : IsWitnessWeights (monoPart x) (subPart x)) (hy : ∀ j, 0 ≤ y j)
    (hxy : ∀ j, x j = 0 → y j = 0) : IsWitnessWeights (monoPart y) (subPart y) :=
  ⟨fun _ _ => hy _, fun _ _ => hy _, fun X Y h => hW.ssubset X Y fun h₀ => h (hxy _ h₀),
    fun X Y h => hW.incomparable X Y fun h₀ => h (hxy _ h₀)⟩

/- Row `Z` is the excess of `Z` minus its weight as a target. -/
private def flowMatrix : Matrix (Finset V) (Index V) ℤ := fun Z =>
  Sum.elim (fun B => -indicator Z B)
    (Sum.elim (fun p => indicator Z (p.1 ∪ p.2) - indicator Z p.1) (balanceMatrix Z))

/- The right-hand side. The empty set gives away the weight that the targets receive. -/
private def demand (Z : Finset V) : ℤ := if Z = ∅ then -1 else 0

omit [Fintype V] in
private theorem abs_flowMatrix_le (Z : Finset V) (j : Index V) : |flowMatrix Z j| ≤ 1 := by
  rcases j with B | p | p
  · simp only [flowMatrix, Sum.elim_inl, indicator]
    split_ifs <;> decide
  · simp only [flowMatrix, Sum.elim_inl, Sum.elim_inr, indicator]
    split_ifs <;> decide
  · exact abs_balanceMatrix_le Z _

private theorem sum_flowMatrix (x : Index V → ℝ) (Z : Finset V) :
    ∑ j, (flowMatrix Z j : ℝ) * x j =
      excess (sourcePart x) (monoPart x) (subPart x) Z - targetPart x Z := by
  have h : ∑ B, (indicator Z B : ℝ) * x (.inl B) = x (.inl Z) := by
    simp only [indicator, apply_ite (Int.cast : ℤ → ℝ), Int.cast_one, Int.cast_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [excess_eq_sum, targetPart, ← h]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, flowMatrix, balanceMatrix, Sum.elim_inl,
    Sum.elim_inr, sourcePart, monoPart, subPart, Int.cast_neg, Int.cast_sub, Int.cast_add, neg_mul,
    Finset.sum_neg_distrib, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_comm (x _)]
  ring

/- In a solution, the targets have total weight `s`. -/
private theorem sum_target {x : Index V → ℝ} {s : ℝ}
    (hx : ∀ Z, ∑ j, (flowMatrix Z j : ℝ) * x j = s * demand Z) : ∑ B, targetPart x B = s := by
  have h := Finset.sum_congr (rfl : Finset.univ = Finset.univ) fun Z _ =>
    (sum_flowMatrix x Z).symm.trans (hx Z)
  rw [Finset.sum_sub_distrib, sum_excess, ← Finset.mul_sum] at h
  simp only [demand, apply_ite (Int.cast : ℤ → ℝ), Int.cast_neg, Int.cast_one, Int.cast_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  linarith

------------------------------------------------------------
-- Taking Out Integral Inequalities
------------------------------------------------------------

/- The logarithm of the number of targets. -/
private theorem log_le {d n : ℕ} (hd : d ≤ (2 ^ n)!) : Nat.log 2 d ≤ n * 2 ^ n := by
  refine (Nat.log_mono_right (hd.trans (Nat.factorial_le_pow _))).trans ?_
  rw [← pow_mul, Nat.log_pow one_lt_two]

/- An integral solution has a short proof sequence. -/
private theorem exists_integral_proof {y : Index V → ℕ} {d : ℕ} (hd : 0 < d)
    (hdLe : d ≤ (2 ^ Fintype.card V)!) (hEmpty : targetPart y ∅ = 0)
    (hW : IsWitnessWeights (monoPart y) (subPart y))
    (hy : ∀ Z, ∑ j, flowMatrix Z j * (y j : ℤ) = d * demand Z) :
    ∃ steps, WeightedProves steps (sourcePart fun j => (y j : ℝ)) (targetPart fun j => (y j : ℝ)) ∧
      steps.length ≤ 72 * Fintype.card V ^ 4 * 8 ^ Fintype.card V *
        (1 + Fintype.card V * 2 ^ Fintype.card V) := by
  have hy' : ∀ Z, ∑ j, (flowMatrix Z j : ℝ) * (y j : ℝ) = (d : ℝ) * demand Z := fun Z => by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (hy Z)
  have hSum : ∑ B, targetPart y B = d := by
    have h := sum_target hy'
    simp only [targetPart] at h ⊢
    exact_mod_cast h
  have hInt : IsIntegralShannonFlow (targetPart y) (sourcePart y) (monoPart y) (subPart y) := by
    refine ⟨hSum ▸ hd, hW, fun Z hZ => ?_⟩
    have h := (sum_flowMatrix _ Z).symm.trans (hy' Z)
    rw [demand, ite_eq_right hZ, Int.cast_zero, mul_zero] at h
    exact sub_eq_zero.mp h
  obtain ⟨steps, hSteps, hLen⟩ := hInt.exists_weightedProves hEmpty
  rw [hSum] at hLen
  exact ⟨steps, hSteps, hLen.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (log_le hdLe) 1))⟩

/- Integral inequalities are taken out until no target is left. -/
private theorem exists_steps {x : Index V → ℝ} (hx : ∀ j, 0 ≤ x j) (hEmpty : targetPart x ∅ = 0)
    (hW : IsWitnessWeights (monoPart x) (subPart x)) {s : ℝ}
    (hBal : ∀ Z, ∑ j, (flowMatrix Z j : ℝ) * x j = s * demand Z) :
    ∃ steps, WeightedProves steps (sourcePart x) (targetPart x) ∧
      steps.length ≤ (Finset.univ.filter fun j => x j ≠ 0).card *
        (72 * Fintype.card V ^ 4 * 8 ^ Fintype.card V *
          (1 + Fintype.card V * 2 ^ Fintype.card V)) := by
  classical
  induction hk : (Finset.univ.filter fun j => x j ≠ 0).card using Nat.strong_induction_on
    generalizing x s with
  | _ k ih =>
  have hSum := sum_target hBal
  rcases (hSum ▸ Finset.sum_nonneg fun B _ => hx _ : 0 ≤ s).eq_or_lt with rfl | hs
  · -- All target weights are zero, so there is nothing to prove.
    refine ⟨[], ⟨_, rfl, fun B => ?_⟩, Nat.zero_le _⟩
    exact ((Finset.sum_eq_zero_iff_of_nonneg fun B _ => hx _).mp hSum B
      (Finset.mem_univ B)).trans_le (hx _)
  · have hDemand : (demand : Finset V → ℤ) ≠ 0 := fun h => by
      have h' := congrFun h ∅
      rw [demand, ite_eq_left rfl, Pi.zero_apply] at h'
      exact absurd h' (by decide)
    obtain ⟨d, y, c, hd, hdLe, hy, hc, hLe, hCard⟩ :=
      exists_nat_part abs_flowMatrix_le hDemand hx hs hBal
    rw [Fintype.card_finset] at hdLe
    have hxy : ∀ j, x j = 0 → y j = 0 := fun j hj => by
      have h := hLe j
      rw [hj] at h
      have h' := nonpos_of_mul_nonpos_right h hc
      exact_mod_cast h'.antisymm (Nat.cast_nonneg _)
    have hEmpty' : targetPart y ∅ = 0 := hxy _ hEmpty
    obtain ⟨steps₁, hSteps₁, hLen₁⟩ := exists_integral_proof hd hdLe hEmpty'
      (witness_of_zero hW (fun _ => Nat.zero_le _) hxy) hy
    obtain ⟨steps₂, hSteps₂, hLen₂⟩ := ih _ (hk ▸ hCard) (x := fun j => x j - c * y j)
      (s := s - c * d) (fun j => sub_nonneg.mpr (hLe j))
      (by simp only [targetPart] at hEmpty hEmpty' ⊢
          rw [hEmpty, hEmpty', Nat.cast_zero, mul_zero, sub_zero])
      (witness_of_zero hW (fun j => sub_nonneg.mpr (hLe j)) fun j hj => by
        rw [hj, hxy j hj, Nat.cast_zero, mul_zero, sub_zero])
      (fun Z => by
        have hy' : ∑ j, (flowMatrix Z j : ℝ) * (y j : ℝ) = (d : ℝ) * demand Z := by
          exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (hy Z)
        simp only [mul_sub, mul_left_comm _ c, Finset.sum_sub_distrib, ← Finset.mul_sum, hBal, hy']
        ring) rfl
    have h := (hSteps₁.scale hc.le).add hSteps₂
      (fun X Y => mul_nonneg hc.le (Nat.cast_nonneg _)) fun X Y => sub_nonneg.mpr (hLe _)
    refine ⟨steps₁.map (fun s => ⟨c * s.weight, s.step⟩) ++ steps₂, ?_, ?_⟩
    · convert h using 1
      · funext X Y
        exact (add_sub_cancel _ _).symm
      · funext B
        exact (add_sub_cancel _ _).symm
    · rw [List.length_append, List.length_map]
      refine (Nat.add_le_add hLen₁ hLen₂).trans ?_
      rw [add_comm, ← Nat.succ_mul, ← hk]
      exact Nat.mul_le_mul_right _ hCard

------------------------------------------------------------
-- The Theorem
------------------------------------------------------------

/--
Short proof sequences. Every Shannon-flow inequality, with
arbitrary real weights, has a weighted proof sequence with at most
`576 * n ^ 5 * 64 ^ n` steps, where `n` is the size of `V`. The
number of steps does not depend on the weights.
-/
public theorem IsShannonFlowInequality.exists_short_weightedProves {lam : Finset V → ℝ}
    {w : Finset V → Finset V → ℝ} (hSF : IsShannonFlowInequality lam w) (hEmpty : lam ∅ = 0) :
    ∃ steps, WeightedProves steps w lam ∧
      steps.length ≤ 576 * Fintype.card V ^ 5 * 64 ^ Fintype.card V := by
  obtain ⟨μ, σ, hW, hbal⟩ := (isShannonFlowInequality_iff_excess_eq hSF.target_nonneg
    hSF.target_sum hSF.cond_nonneg).mp hSF
  let x : Index V → ℝ := Sum.elim lam (Sum.elim (fun p => w p.1 p.2)
    (Sum.elim (fun p => μ p.1 p.2) fun p => σ p.1 p.2))
  have hx : ∀ j, 0 ≤ x j := by
    rintro (B | p | p | p)
    exacts [hSF.target_nonneg B, hSF.cond_nonneg p.1 p.2, hW.nonneg_mono p.1 p.2,
      hW.nonneg_sub p.1 p.2]
  have hBal : ∀ Z, ∑ j, (flowMatrix Z j : ℝ) * x j = 1 * demand Z := fun Z => by
    rw [sum_flowMatrix, one_mul, demand]
    change excess w μ σ Z - lam Z = _
    by_cases hZ : Z = ∅
    · -- The excesses add up to zero, and the other sets receive one in total.
      have h₁ := sum_excess w μ σ
      have h₂ := hSF.target_sum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at h₁ h₂
      rw [Finset.sum_congr rfl fun Z hZ => hbal Z (Finset.ne_of_mem_erase hZ)] at h₁
      rw [hZ, ite_eq_left rfl, Int.cast_neg, Int.cast_one]
      linarith
    · rw [ite_eq_right hZ, hbal Z hZ, sub_self, Int.cast_zero]
  obtain ⟨steps, hSteps, hLen⟩ := exists_steps hx hEmpty hW hBal
  refine ⟨steps, hSteps, hLen.trans ?_⟩
  set n := Fintype.card V
  have hCard : (Finset.univ.filter fun j => x j ≠ 0).card ≤ 4 * 4 ^ n := by
    refine (Finset.card_le_univ _).trans ?_
    have h : 2 ^ n * 2 ^ n = 4 ^ n := by
      rw [← mul_pow]
      norm_num only
    have h' : 2 ^ n ≤ 2 ^ n * 2 ^ n := Nat.le_mul_self _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_finset]
    change 2 ^ n + (2 ^ n * 2 ^ n + (2 ^ n * 2 ^ n + 2 ^ n * 2 ^ n)) ≤ _
    omega
  have hLog : n ^ 4 * (1 + n * 2 ^ n) ≤ 2 * n ^ 5 * 2 ^ n := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · rw [hn]
      decide
    · have h : 1 ≤ n * 2 ^ n := Nat.mul_pos hn (pow_pos two_pos n)
      calc n ^ 4 * (1 + n * 2 ^ n) ≤ n ^ 4 * (2 * (n * 2 ^ n)) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 2 * n ^ 5 * 2 ^ n := by ring
  have hPow : (64 : ℕ) ^ n = 4 ^ n * 8 ^ n * 2 ^ n := by
    rw [← mul_pow, ← mul_pow]
    norm_num only
  calc _ ≤ 4 * 4 ^ n * (72 * n ^ 4 * 8 ^ n * (1 + n * 2 ^ n)) := Nat.mul_le_mul_right _ hCard
    _ = 288 * 4 ^ n * 8 ^ n * (n ^ 4 * (1 + n * 2 ^ n)) := by ring
    _ ≤ 288 * 4 ^ n * 8 ^ n * (2 * n ^ 5 * 2 ^ n) := Nat.mul_le_mul_left _ hLog
    _ = 576 * n ^ 5 * 64 ^ n := by rw [hPow]; ring

/--
Nonnegative real weights `lam` and `w`, with `lam` adding up to
one and `lam ∅ = 0`, give a Shannon-flow inequality exactly when
it has a weighted proof sequence of bounded length.
-/
public theorem isShannonFlowInequality_iff_exists_short_weightedProves {lam : Finset V → ℝ}
    {w : Finset V → Finset V → ℝ} (hlam : ∀ B, 0 ≤ lam B) (hsum : ∑ B, lam B = 1)
    (hw : ∀ X Y, 0 ≤ w X Y) (hEmpty : lam ∅ = 0) :
    IsShannonFlowInequality lam w ↔ ∃ steps, WeightedProves steps w lam ∧
      steps.length ≤ 576 * Fintype.card V ^ 5 * 64 ^ Fintype.card V :=
  ⟨fun hSF => hSF.exists_short_weightedProves hEmpty,
    fun ⟨_, hSteps, _⟩ => ⟨hlam, hsum, hw, hSteps.sum_le hw⟩⟩

end Polymatroid
