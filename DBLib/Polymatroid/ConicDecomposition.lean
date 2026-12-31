/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.IntegralFlow
import DBLib.Polymatroid.IntegralSolution
import DBLib.Polymatroid.WitnessSize
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Conic decompositions of Shannon-flow inequalities. A real
inequality and its witness solve a linear system with integer
data. Repeatedly subtracting a positive multiple of an integral
solution reduces the number of nonzero coordinates.

An integral Shannon-flow inequality must have a target. We add
a slack variable so that the total of all coordinates is a fixed
integer times the target weight. Thus when the last target is
removed, all the source and witness weights are exhausted too.

Key declarations:

* `Polymatroid.IsShannonFlowInequality.exists_conic_decomposition`
* `Polymatroid.IsIntegralShannonFlow.exists_bounded_decomposition`
-/

namespace Polymatroid

------------------------------------------------------------
-- Decomposing a Nonnegative Solution
------------------------------------------------------------

/- A row of ones ensures that every nonzero remainder has positive scale. -/
private theorem decompose_of_sum_row {m ι : Type*} [Fintype m] [Fintype ι]
    {A : Matrix m ι ℤ} {b : m → ℤ} (hA : ∀ i j, |A i j| ≤ 1)
    (r : m) (hr : ∀ j, A r j = 1) (hb : 0 < b r)
    {x : ι → ℝ} {s : ℝ} (hx : ∀ j, 0 ≤ x j)
    (hAx : ∀ i, ∑ j, (A i j : ℝ) * x j = s * b i) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (y : Fin n → ι → ℕ),
      (∀ l, 0 < c l) ∧
      (∀ l, ∃ d : ℕ, 0 < d ∧
        (∀ L : ℕ, 1 ≤ L → (∀ j, ∑ i, |A i j| ≤ (L : ℤ)) → d ≤ L ^ Fintype.card m) ∧
        ∀ i, ∑ j, (A i j : ℝ) * y l j = (d : ℝ) * b i) ∧
      ∀ j, x j = ∑ l, c l * y l j := by
  classical
  induction hk : (Finset.univ.filter fun j => x j ≠ 0).card using Nat.strong_induction_on
      generalizing x s with
  | _ k ih =>
  by_cases hzero : ∀ j, x j = 0
  · exact ⟨0, Fin.elim0, Fin.elim0, fun l => l.elim0, fun l => l.elim0,
      fun j => by simp [hzero]⟩
  obtain ⟨j, hj⟩ := not_forall.mp hzero
  have hsum := hAx r
  simp only [hr, Int.cast_one, one_mul] at hsum
  have hpos : 0 < s * (b r : ℝ) := ((hx j).lt_of_ne' hj).trans_le
    ((Finset.single_le_sum (f := x) (fun i _ => hx i) (Finset.mem_univ j)).trans_eq hsum)
  have hs : 0 < s := pos_of_mul_pos_left hpos (by exact_mod_cast hb.le)
  have hb0 : b ≠ 0 := fun h => hb.ne' (congrFun h r)
  obtain ⟨d, u, a, hd, _, hcol, hu, ha, hle, hcard⟩ :=
    exists_nat_part_of_column_bound hA hb0 hx hs hAx
  have hu' : ∀ i, ∑ j, (A i j : ℝ) * u j = (d : ℝ) * b i := fun i => by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) (hu i)
  obtain ⟨n, c, y, hc, hy, heq⟩ := ih _ (hk ▸ hcard)
    (x := fun j => x j - a * u j) (s := s - a * d) (fun j => sub_nonneg.mpr (hle j))
    (fun i => by
      simp only [mul_sub, mul_left_comm _ a, Finset.sum_sub_distrib, ← Finset.mul_sum, hAx, hu']
      ring) rfl
  refine ⟨n + 1, Fin.cons a c, Fin.cons u y, ?_, ?_, fun j => ?_⟩
  · exact Fin.cases ha hc
  · exact Fin.cases ⟨d, hd, hcol, hu'⟩ hy
  · rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← heq]
    ring

/- Add one variable to bring the total up to a positive integer M.
The added equation is sum x + slack = M, with the same scale as Ax = b. -/
private theorem decompose_solution {m ι : Type*} [Finite m] [Fintype ι]
    {A : Matrix m ι ℤ} {b : m → ℤ} (hA : ∀ i j, |A i j| ≤ 1)
    {x : ι → ℝ} (hx : ∀ j, 0 ≤ x j) (hAx : ∀ i, ∑ j, (A i j : ℝ) * x j = b i) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (y : Fin n → ι → ℕ),
      (∀ l, 0 < c l) ∧
      (∀ l, ∃ d : ℕ, 0 < d ∧ ∀ i, ∑ j, (A i j : ℝ) * y l j = (d : ℝ) * b i) ∧
      ∀ j, x j = ∑ l, c l * y l j := by
  let := Fintype.ofFinite m
  obtain ⟨M, hM⟩ := exists_nat_gt (∑ j, x j)
  have hpos : (0 : ℝ) < M := (Finset.sum_nonneg (fun j _ => hx j)).trans_lt hM
  let B : Matrix (Option m) (Option ι) ℤ := fun i j =>
    i.elim 1 (fun i => j.elim 0 (A i))
  let b' : Option m → ℤ := fun i => i.elim M b
  let z : Option ι → ℝ := fun j => j.elim (M - ∑ l, x l) x
  have hB : ∀ i j, |B i j| ≤ 1 := by
    rintro (_ | i) (_ | j)
    · exact le_of_eq (abs_one)
    · exact le_of_eq (abs_one)
    · exact abs_zero.trans_le zero_le_one
    · exact hA i j
  have hb' : 0 < b' none := by
    change (0 : ℤ) < M
    exact_mod_cast hpos
  have hz : ∀ j, 0 ≤ z j := by
    rintro (_ | j)
    · exact sub_nonneg.mpr hM.le
    · exact hx j
  have hBz : ∀ i, ∑ j, (B i j : ℝ) * z j = 1 * b' i := by
    rintro (_ | i) <;> rw [Fintype.sum_option]
    · simp [B, z, b']
    · simpa [B, z, b'] using hAx i
  obtain ⟨n, c, y, hc, hy, heq⟩ := decompose_of_sum_row hB none (fun _ => rfl) hb' hz hBz
  refine ⟨n, c, fun l j => y l (some j), hc, fun l => ?_, fun j => heq (some j)⟩
  obtain ⟨d, hd, _, h⟩ := hy l
  refine ⟨d, hd, fun i => ?_⟩
  simpa [Fintype.sum_option, B, b'] using h (some i)

variable {V : Type*} [DecidableEq V] [Fintype V]

open ShannonFlow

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

/- Each integral solution has d targets, so the target bag is nonempty. -/
private theorem integral_of_solution {y : Index V → ℕ} {d : ℕ} (hd : 0 < d)
    (hW : IsWitnessWeights (monoPart y) (subPart y))
    (hy : ∀ Z, ∑ j, (flowMatrix Z j : ℝ) * y j = (d : ℝ) * demand Z) :
    IsIntegralShannonFlow (targetPart y) (sourcePart y) (monoPart y) (subPart y) := by
  have hSum : ∑ B, targetPart y B = d := by
    have h := sum_target (x := fun j => (y j : ℝ)) hy
    simp only [targetPart] at h ⊢
    exact_mod_cast h
  refine ⟨hSum ▸ hd, hW, fun Z hZ => ?_⟩
  have h := (sum_flowMatrix (fun j => (y j : ℝ)) Z).symm.trans (hy Z)
  rw [demand, ite_eq_right hZ, Int.cast_zero, mul_zero] at h
  exact sub_eq_zero.mp h

/--
Every Shannon-flow inequality with real weights is a finite conic
combination of integral Shannon-flow inequalities. Each summand has
a positive coefficient and its own integral witness. The same
coefficients recover all target and source weights exactly.
-/
public theorem IsShannonFlowInequality.exists_conic_decomposition {lam : Finset V → ℝ}
    {w : Finset V → Finset V → ℝ} (hSF : IsShannonFlowInequality lam w) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (lam' : Fin n → Finset V → ℕ)
      (w' μ σ : Fin n → Finset V → Finset V → ℕ),
      (∀ j, 0 < c j) ∧ (∀ j, IsIntegralShannonFlow (lam' j) (w' j) (μ j) (σ j)) ∧
      (∀ B, lam B = ∑ j, c j * lam' j B) ∧
      ∀ X Y, w X Y = ∑ j, c j * w' j X Y := by
  obtain ⟨μ, σ, hW, hbal⟩ := (isShannonFlowInequality_iff_excess_eq hSF.target_nonneg
    hSF.target_sum hSF.cond_nonneg).mp hSF
  let x : Index V → ℝ := Sum.elim lam (Sum.elim (fun p => w p.1 p.2)
    (Sum.elim (fun p => μ p.1 p.2) fun p => σ p.1 p.2))
  have hx : ∀ j, 0 ≤ x j := by
    rintro (B | p | p | p)
    exacts [hSF.target_nonneg B, hSF.cond_nonneg p.1 p.2, hW.nonneg_mono p.1 p.2,
      hW.nonneg_sub p.1 p.2]
  have hBal : ∀ Z, ∑ j, (flowMatrix Z j : ℝ) * x j = (demand Z : ℝ) := fun Z => by
    rw [sum_flowMatrix, demand]
    change excess w μ σ Z - lam Z = _
    by_cases hZ : Z = ∅
    · -- The excesses sum to zero and the target weights sum to one.
      have h₁ := sum_excess w μ σ
      have h₂ := hSF.target_sum
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ∅)] at h₁ h₂
      rw [Finset.sum_congr rfl fun Z hZ => hbal Z (Finset.ne_of_mem_erase hZ)] at h₁
      rw [hZ, ite_eq_left rfl, Int.cast_neg, Int.cast_one]
      linarith
    · rw [ite_eq_right hZ, hbal Z hZ, sub_self, Int.cast_zero]
  obtain ⟨n, c, y, hc, hy, heq⟩ := decompose_solution abs_flowMatrix_le hx hBal
  refine ⟨n, c, fun j => targetPart (y j), fun j => sourcePart (y j),
    fun j => monoPart (y j), fun j => subPart (y j), hc, fun j => ?_,
    fun B => heq (.inl B), fun X Y => heq (.inr (.inl (X, Y)))⟩
  obtain ⟨d, hd, hsol⟩ := hy j
  -- Positivity prevents any summand from introducing a forbidden witness term.
  have hzero : ∀ i, x i = 0 → y j i = 0 := by
    intro i hi
    have hsum := (heq i).symm.trans hi
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      mul_nonneg (hc l).le (Nat.cast_nonneg (y l i)))).mp hsum j (Finset.mem_univ j)
    exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hc j).ne')
  exact integral_of_solution hd
    (witness_of_zero (x := x) hW (fun _ => Nat.zero_le _) hzero) hsol


------------------------------------------------------------
-- Bounding the Size of Each Integral Part
------------------------------------------------------------

/- Replace the empty-set row by the total weight of all coordinates. -/
private def totalMatrix : Matrix (Finset V) (Index V) ℤ := fun Z j =>
  if Z = ∅ then 1 else flowMatrix Z j

omit [Fintype V] in
private theorem abs_totalMatrix_le (Z : Finset V) (j : Index V) : |totalMatrix Z j| ≤ 1 := by
  unfold totalMatrix
  split
  · exact abs_one.le
  · exact abs_flowMatrix_le Z j

/- Each column touches at most four sets and the total row. -/
private theorem totalMatrix_column (j : Index V) : ∑ Z, |totalMatrix Z j| ≤ (5 : ℤ) := by
  have h : ∃ S : Finset (Finset V), S.card ≤ 5 ∧ ∀ Z ∉ S, totalMatrix Z j = 0 := by
    rcases j with B | ⟨X, Y⟩ | ⟨X, Y⟩ | ⟨X, Y⟩
    · refine ⟨{∅, B}, (Finset.card_insert_le _ _).trans (by simp), ?_⟩
      simp [totalMatrix, flowMatrix, indicator]
      grind
    · refine ⟨{∅, X, X ∪ Y}, ?_, ?_⟩
      · repeat' refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        simp
      simp [totalMatrix, flowMatrix, indicator]
      grind
    · refine ⟨{∅, X, Y}, ?_, ?_⟩
      · repeat' refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        simp
      simp [totalMatrix, flowMatrix, balanceMatrix, indicator]
      grind
    · refine ⟨{∅, X, Y, X ∪ Y, X ∩ Y}, ?_, ?_⟩
      · repeat' refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
        simp
      simp [totalMatrix, flowMatrix, balanceMatrix, indicator]
      grind
  obtain ⟨S, hS, hz⟩ := h
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun Z _ hZ => by rw [hz Z hZ, abs_zero])]
  exact (Finset.sum_le_sum fun Z _ => abs_totalMatrix_le Z j).trans (by simpa using hS)

/--
Split an integral inequality into a conic combination with at most
`5 ^ (2 ^ n)` source occurrences per part. The total row bounds the
size even of parts with no targets, which need no proof steps.
-/
public theorem IsIntegralShannonFlow.exists_bounded_decomposition
    {lam : Finset V → ℕ} {w μ σ : Finset V → Finset V → ℕ}
    (hI : IsIntegralShannonFlow lam w μ σ) (h0 : lam ∅ = 0) :
    ∃ (n : ℕ) (c : Fin n → ℝ) (a : Fin n → Finset V → ℕ)
      (b : Fin n → Finset V → Finset V → ℕ),
      (∀ j, 0 < c j) ∧ (∀ j, a j ∅ = 0 ∧
        (∑ X, ∑ Y, b j X Y) ≤ 5 ^ (2 ^ Fintype.card V) ∧
        (0 < ∑ Z, a j Z → ∃ μ' σ', IsIntegralShannonFlow (a j) (b j) μ' σ')) ∧
      (∀ B, (lam B : ℝ) = ∑ j, c j * a j B) ∧
      ∀ X Y, (w X Y : ℝ) = ∑ j, c j * b j X Y := by
  let x : Index V → ℝ := Sum.elim (fun B => lam B) (Sum.elim (fun p => w p.1 p.2)
    (Sum.elim (fun p => μ p.1 p.2) fun p => σ p.1 p.2))
  have hx : ∀ j, 0 ≤ x j := by
    rintro (B | p | p | p) <;> exact Nat.cast_nonneg _
  have hAx : ∀ Z, ∑ j, (totalMatrix Z j : ℝ) * x j = (∑ j, x j) * indicator Z ∅ := by
    intro Z
    by_cases hz : Z = ∅
    · simp [hz, totalMatrix, indicator]
    simp only [totalMatrix, hz, ite_false, sum_flowMatrix, indicator, Ne.symm hz, Int.cast_zero,
      mul_zero]
    exact sub_eq_zero.mpr (hI.excess_eq Z hz)
  obtain ⟨n, c, y, hc, hy, heq⟩ := decompose_of_sum_row abs_totalMatrix_le ∅
    (fun _ => ite_eq_left rfl) (by simp [indicator]) hx hAx
  refine ⟨n, c, fun j => targetPart (y j), fun j => sourcePart (y j), hc, fun j => ?_,
    fun B => heq (.inl B), fun X Y => heq (.inr (.inl (X, Y)))⟩
  obtain ⟨d, _, hcol, hsol⟩ := hy j
  have hzero : ∀ i, x i = 0 → y j i = 0 := by
    intro i hi
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      mul_nonneg (hc l).le (Nat.cast_nonneg (y l i)))).mp ((heq i).symm.trans hi) j
        (Finset.mem_univ j)
    exact Nat.cast_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hc j).ne')
  refine ⟨hzero (.inl ∅) (by simp [x, h0]), ?_, fun hp => ?_⟩
  · have hsum := hsol ∅
    simp only [totalMatrix, indicator, ite_true, Int.cast_one, one_mul, mul_one,
      ← Nat.cast_sum] at hsum
    have hnat : ∑ i, y j i = d := by exact_mod_cast hsum
    have hd := hcol 5 (by decide) totalMatrix_column
    rw [Fintype.card_finset, ← hnat] at hd
    simp only [Index, Fintype.sum_sum_type, Fintype.sum_prod_type] at hd
    simp only [sourcePart]
    exact le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)) hd
  · have hw : IsWitnessWeights (monoPart x) (subPart x) :=
      hI.witness.map Nat.cast_zero Nat.mono_cast
    refine ⟨monoPart (y j), subPart (y j), hp,
      witness_of_zero hw (fun _ => Nat.zero_le _) hzero, fun Z hz => ?_⟩
    have h := hsol Z
    simp only [totalMatrix, hz, ite_false, indicator, Ne.symm hz, Int.cast_zero, mul_zero] at h
    exact sub_eq_zero.mp ((sum_flowMatrix (fun i => (y j i : ℝ)) Z).symm.trans h)

end Polymatroid
