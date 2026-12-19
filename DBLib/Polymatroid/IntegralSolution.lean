/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
Small integral solutions of linear systems. Let `A x = b` be a
system with integer data and `m` rows, and suppose that it has a
solution `x ≥ 0`. We look for a small multiple `d b` for which
there is a solution in natural numbers. The steps are as follows.

1. There is a solution `z ≥ 0` for which the columns of `A` with
   nonzero weight are linearly independent.
2. Such a solution has at most `m` nonzero entries.
3. If every entry of `A` is `-1`, `0` or `1`, then `d z` is
   integral for some positive `d ≤ m!`. This is Cramer's rule,
   where `d` is the absolute value of a determinant.
4. So `y = d z` is a solution of `A y = d b` in natural numbers,
   with at most `m` nonzero entries.

The factor `d` is needed. The equation `3 x₁ + 2 x₂ = 1` has a
solution `x ≥ 0`, but none in natural numbers. It also shows that
the bound `d ≤ m!` needs the assumption on the entries of `A`,
since here `m! = 1`.

A multiple of such an integral solution can be subtracted from
`x` until one more entry is zero. Repeating this writes `x` as a
combination of few integral solutions.

Key declarations:

* `Polymatroid.exists_basic_solution`
* `Polymatroid.card_support_le_of_linearIndepOn`
* `Polymatroid.exists_integral_multiple`
* `Polymatroid.exists_nat_solution`
* `Polymatroid.exists_nat_part`
* `Polymatroid.exists_nat_part_of_column_bound`
-/

namespace Polymatroid

open scoped Matrix Nat

/--
A nonnegative combination of finitely many vectors can be
rewritten so that the vectors with nonzero weight are linearly
independent. The weights stay nonnegative, and zero weights stay
zero. This is Carathéodory's theorem for cones.
-/
public theorem exists_basic_solution {K E ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [AddCommGroup E] [Module K E] [Fintype ι] (v : ι → E) {x : ι → K}
    (hx : ∀ j, 0 ≤ x j) :
    ∃ y : ι → K, (∀ j, 0 ≤ y j) ∧ ∑ j, y j • v j = ∑ j, x j • v j ∧
      LinearIndepOn K v {j | y j ≠ 0} ∧ ∀ j, x j = 0 → y j = 0 := by
  classical
  induction hn : (Finset.univ.filter fun j => x j ≠ 0).card using Nat.strong_induction_on
    generalizing x with
  | _ n ih =>
  by_cases hInd : LinearIndepOn K v {j | x j ≠ 0}
  · exact ⟨x, hx, rfl, hInd, fun _ hj => hj⟩
  -- Find a dependence `f` among the columns in use, with a positive entry.
  obtain ⟨f, hf, hfx, i, hi⟩ : ∃ f : ι → K, ∑ j, f j • v j = 0 ∧ (∀ j, x j = 0 → f j = 0) ∧
      ∃ i, 0 < f i := by
    rw [show {j | x j ≠ 0} = ((Finset.univ.filter fun j => x j ≠ 0 : Finset ι) : Set ι) by
      rw [Finset.coe_filter]; simp only [Finset.mem_univ, true_and],
      not_linearIndepOn_finset_iff] at hInd
    obtain ⟨f, hf, i, hiMem, hi⟩ := hInd
    have hSum : ∀ c : K, ∑ j, (if x j = 0 then 0 else c * f j) • v j = 0 := fun c => by
      have h := congrArg (c • ·) hf
      simp only [Finset.smul_sum, smul_zero, Finset.sum_filter] at h
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : x j = 0
      · rw [ite_eq_left hj, ite_eq_right (not_not.mpr hj), zero_smul, smul_zero]
      · rw [ite_eq_right hj, ite_eq_left hj, mul_smul]
    have hxi := (Finset.mem_filter.mp hiMem).2
    rcases lt_or_gt_of_ne hi with hNeg | hPos
    · exact ⟨_, hSum (-1), fun j hj => ite_eq_left hj, i, by rw [ite_eq_right hxi]; linarith⟩
    · exact ⟨_, hSum 1, fun j hj => ite_eq_left hj, i, by rwa [ite_eq_right hxi, one_mul]⟩
  -- Move against `f` until the first weight reaches zero.
  obtain ⟨k, hk, hMin⟩ := (Finset.univ.filter fun j => 0 < f j).exists_min_image
    (fun j => x j / f j) ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  have hfk : 0 < f k := (Finset.mem_filter.mp hk).2
  let y : ι → K := fun j => x j - x k / f k * f j
  have hy : ∀ j, 0 ≤ y j := fun j => by
    by_cases hj : 0 < f j
    · have h := (le_div_iff₀ hj).mp (hMin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
      exact sub_nonneg.mpr h
    · have h := mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hx k) hfk.le) (not_lt.mp hj)
      exact sub_nonneg.mpr (h.trans (hx j))
  have hyk : y k = 0 := by
    simp only [y, div_mul_cancel₀ _ hfk.ne', sub_self]
  have hCard : (Finset.univ.filter fun j => y j ≠ 0).card < n := by
    rw [← hn]
    refine Finset.card_lt_card ⟨fun j hj => ?_, fun hSub => ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hj₀ => (Finset.mem_filter.mp hj).2 ?_⟩
      simp only [y, hj₀, hfx j hj₀, mul_zero, sub_self]
    · have hxk : x k ≠ 0 := fun h => hfk.ne' (hfx k h)
      exact (Finset.mem_filter.mp (hSub (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hxk⟩))).2 hyk
  obtain ⟨z, hz, hzSum, hzInd, hzx⟩ := ih _ hCard hy rfl
  refine ⟨z, hz, hzSum.trans ?_, hzInd, fun j hj => hzx j ?_⟩
  swap
  · simp only [y, hj, hfx j hj, mul_zero, sub_self]
  simp only [y, sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hf, smul_zero,
    sub_zero]

/--
If the vectors with nonzero weight are linearly independent, then
at most `m` weights are nonzero, where `m` is the dimension.
-/
public theorem card_support_le_of_linearIndepOn {K m ι : Type*} [Field K] [DecidableEq K]
    [Fintype m] [Fintype ι] {v : ι → m → K} {z : ι → K}
    (hInd : LinearIndepOn K v {j | z j ≠ 0}) :
    (Finset.univ.filter fun j => z j ≠ 0).card ≤ Fintype.card m := by
  have h := LinearIndependent.fintype_card_le_finrank hInd
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype] at h

/- Bound a determinant by extending the sum over permutations to all functions.
Each column can then be summed independently. -/
private theorem det_column_bound {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix m m ℤ) {L : ℕ} (h : ∀ j, ∑ i, |B i j| ≤ (L : ℤ)) :
    B.det.natAbs ≤ L ^ Fintype.card m := by
  classical
  let a := (AbsoluteValue.abs : AbsoluteValue ℤ ℤ)
  let f := fun g : m → m => ∏ i, a (B (g i) i)
  have hle : a B.det ≤ (L : ℤ) ^ Fintype.card m := by
    calc
      a B.det ≤ ∑ σ : Equiv.Perm m, a (Equiv.Perm.sign σ • ∏ i, B (σ i) i) := by
        rw [Matrix.det_apply]
        exact a.sum_le _ _
      _ = ∑ σ : Equiv.Perm m, f σ := Finset.sum_congr rfl fun σ _ => by
        rw [a.map_units_int_smul, a.map_prod]
      _ ≤ ∑ g : m → m, f g := by
        rw [← Finset.sum_image (f := f) (g := fun σ : Equiv.Perm m => (σ : m → m))
          (fun _ _ _ _ e => Equiv.ext (congrFun e))]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun g _ _ => Finset.prod_nonneg fun i _ => a.nonneg _
      _ = ∏ j, ∑ i, a (B i j) := (Fintype.prod_sum fun j i => a (B i j)).symm
      _ ≤ ∏ _j : m, (L : ℤ) := Finset.prod_le_prod₀
        (fun _ _ => Finset.sum_nonneg fun _ _ => a.nonneg _) (fun j _ => h j)
      _ = _ := by simp
  change |B.det| ≤ _ at hle
  rw [Int.abs_eq_natAbs] at hle
  exact_mod_cast hle

private theorem exists_integral_multiple_aux {K m ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] [Fintype ι] {A : Matrix m ι ℤ}
    (hA : ∀ i j, |A i j| ≤ 1) {b : m → ℤ} {z : ι → K}
    (hAz : ∀ i, ∑ j, (A i j : K) * z j = b i)
    (hInd : LinearIndepOn K (fun j i => (A i j : K)) {j | z j ≠ 0}) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (Fintype.card m)! ∧
      (∀ L : ℕ, 1 ≤ L → (∀ j, ∑ i, |A i j| ≤ (L : ℤ)) → d ≤ L ^ Fintype.card m) ∧
      ∀ j, ∃ k : ℤ, (k : K) = d * z j := by
  classical
  -- Complete the columns in use to a basis by unit vectors.
  let C : m → ι ⊕ m → ℤ := fun i => Sum.elim (A i) fun k => if i = k then 1 else 0
  let u : ι ⊕ m → m → K := fun p i => C i p
  obtain ⟨s, -, hsub, hspan, hs⟩ := exists_linearIndepOn_extension
    (LinearIndepOn.image_of_comp Sum.inl u hInd) (Set.subset_univ _)
  have hTop : ⊤ ≤ Submodule.span K (Set.range fun p : s => u p) := by
    rw [← (Pi.basisFun K m).span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have h := hspan ⟨Sum.inr k, Set.mem_univ _, rfl⟩
    rw [Set.image_eq_range] at h
    convert h using 1
    ext i
    simp only [Pi.basisFun_apply, Pi.single_apply, u, C, Sum.elim_inr,
      apply_ite (Int.cast : ℤ → K), Int.cast_one, Int.cast_zero]
  have hCard : Fintype.card m = Fintype.card s := by
    rw [← Module.finrank_eq_card_basis (Module.Basis.mk hs.linearIndependent hTop),
      Module.finrank_fintype_fun_eq_card]
  let e : m ≃ s := Fintype.equivOfCardEq hCard
  let B : Matrix m m ℤ := fun i k => C i (e k)
  have hDet : B.det ≠ 0 := fun h => by
    have hUnit : IsUnit (B.map (Int.castRingHom K)) :=
      Matrix.linearIndependent_col_iff_isUnit.mp (hs.linearIndependent.comp e e.injective)
    have hDetUnit := (Matrix.isUnit_iff_isUnit_det _).mp hUnit
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, h, map_zero] at hDetUnit
    exact not_isUnit_zero hDetUnit
  -- The solution, as a vector indexed by the basis.
  let t : m → K := fun k => Sum.elim z 0 (e k : ι ⊕ m)
  have hBt : B.map (Int.castRingHom K) *ᵥ t = fun i => (b i : K) := by
    funext i
    let F : ι ⊕ m → K := fun p => (C i p : K) * Sum.elim z 0 p
    change ∑ k, F (e k) = _
    rw [e.sum_comp fun p => F p, Finset.sum_set_coe,
      Finset.sum_subset (Finset.subset_univ s.toFinset) fun p _ hp => ?_, Fintype.sum_sum_type]
    · simp only [F, C, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
      exact hAz i
    · rcases p with j | k
      · have hj : z j = 0 := by
          by_contra hj
          exact hp (Set.mem_toFinset.mpr (hsub ⟨j, hj, rfl⟩))
        simp only [F, Sum.elim_inl, hj, mul_zero]
      · simp only [F, Sum.elim_inr, Pi.zero_apply, mul_zero]
  -- Cramer's rule: the determinant clears all denominators.
  have hCramer : ∀ k, (((B.adjugate *ᵥ b) k : ℤ) : K) = B.det * t k := fun k => by
    have h := congrArg (fun q => ((B.map (Int.castRingHom K)).adjugate *ᵥ q) k) hBt
    simp only [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul] at h
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, ← RingHom.map_adjugate] at h
    refine Eq.trans ?_ h.symm
    simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, RingHom.mapMatrix_apply,
      Matrix.map_apply, eq_intCast]
  refine ⟨B.det.natAbs, Int.natAbs_pos.mpr hDet, ?_, ?_, fun j => ?_⟩
  · have hB : ∀ i k, AbsoluteValue.abs (B i k) ≤ 1 := fun i k => by
      change |C i (e k)| ≤ 1
      rcases (e k : ι ⊕ m) with j | l
      · exact hA i j
      · simp only [C, Sum.elim_inr]
        split_ifs
        · exact abs_one.le
        · exact abs_zero.trans_le zero_le_one
    have h := Matrix.det_le hB
    rw [one_pow, nsmul_eq_mul, mul_one, AbsoluteValue.abs_apply, Int.abs_eq_natAbs] at h
    exact_mod_cast h
  · intro L hL hCol
    apply det_column_bound
    intro k
    change ∑ i, |C i (e k)| ≤ _
    rcases (e k : ι ⊕ m) with j | l
    · exact hCol j
    · simpa [C, apply_ite abs] using (show (1 : ℤ) ≤ L by exact_mod_cast hL)
  · by_cases hj : z j = 0
    · exact ⟨0, by rw [hj, mul_zero, Int.cast_zero]⟩
    · let k := e.symm ⟨Sum.inl j, hsub ⟨j, hj, rfl⟩⟩
      have hk : t k = z j := by
        simp only [t, k, Equiv.apply_symm_apply, Sum.elim_inl]
      -- The determinant and its absolute value differ by a sign.
      refine ⟨B.det.sign * (B.adjugate *ᵥ b) k, ?_⟩
      rw [Int.cast_mul, hCramer, hk, ← mul_assoc, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs,
        Int.cast_natCast]

/--
Let `A z = b` be a system with integer data and `m` rows, and let
every entry of `A` be `-1`, `0` or `1`. If the columns of `A` with
nonzero weight in `z` are linearly independent, then `d z` is
integral for some positive `d ≤ m!`.
-/
public theorem exists_integral_multiple {K m ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] [Fintype ι] {A : Matrix m ι ℤ}
    (hA : ∀ i j, |A i j| ≤ 1) {b : m → ℤ} {z : ι → K}
    (hAz : ∀ i, ∑ j, (A i j : K) * z j = b i)
    (hInd : LinearIndepOn K (fun j i => (A i j : K)) {j | z j ≠ 0}) :
    ∃ d : ℕ, 0 < d ∧ d ≤ (Fintype.card m)! ∧ ∀ j, ∃ k : ℤ, (k : K) = d * z j := by
  obtain ⟨d, hd, hLe, _, h⟩ := exists_integral_multiple_aux hA hAz hInd
  exact ⟨d, hd, hLe, h⟩

private theorem exists_nat_solution_aux {K m ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] [Fintype ι] {A : Matrix m ι ℤ}
    (hA : ∀ i j, |A i j| ≤ 1) {b : m → ℤ} {x : ι → K} (hx : ∀ j, 0 ≤ x j)
    (hAx : ∀ i, ∑ j, (A i j : K) * x j = b i) :
    ∃ (d : ℕ) (y : ι → ℕ), 0 < d ∧ d ≤ (Fintype.card m)! ∧
      (∀ L : ℕ, 1 ≤ L → (∀ j, ∑ i, |A i j| ≤ (L : ℤ)) → d ≤ L ^ Fintype.card m) ∧
      (∀ i, ∑ j, A i j * (y j : ℤ) = d * b i) ∧
      (Finset.univ.filter fun j => y j ≠ 0).card ≤ Fintype.card m ∧ ∀ j, x j = 0 → y j = 0 := by
  obtain ⟨z, hz, hzSum, hzInd, hzx⟩ := exists_basic_solution (fun j i => (A i j : K)) hx
  have hAz : ∀ i, ∑ j, (A i j : K) * z j = b i := fun i => by
    have h := congrFun hzSum i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← hAx i, Finset.sum_congr rfl fun j _ => mul_comm (A i j : K) (z j), h]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨d, hd, hdLe, hCol, hInt⟩ := exists_integral_multiple_aux hA hAz hzInd
  -- The integers `d z` are nonnegative, so they are natural numbers.
  have hNat : ∀ j, ∃ n : ℕ, (n : K) = d * z j := fun j => by
    obtain ⟨k, hk⟩ := hInt j
    have hk₀ : 0 ≤ k := Int.cast_nonneg_iff.mp (hk ▸ mul_nonneg d.cast_nonneg (hz j))
    exact ⟨k.toNat, by rw [← hk, ← Int.cast_natCast, Int.toNat_of_nonneg hk₀]⟩
  choose y hy using hNat
  have hy₀ : ∀ j, z j = 0 → y j = 0 := fun j hj => by
    have h := hy j
    rw [hj, mul_zero] at h
    exact_mod_cast h
  refine ⟨d, y, hd, hdLe, hCol, fun i => ?_, ?_, fun j hj => hy₀ j (hzx j hj)⟩
  · have h : (∑ j, (A i j : K) * (y j : K)) = d * b i := by
      rw [← hAz i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hy]; ring
    refine Int.cast_injective (α := K) ?_
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    exact h
  · refine (Finset.card_le_card fun j hj => ?_).trans (card_support_le_of_linearIndepOn hzInd)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, fun h => (Finset.mem_filter.mp hj).2 (hy₀ j h)⟩

/--
Small integral solutions. Let `A x = b` be a system with integer
data and `m` rows, and let every entry of `A` be `-1`, `0` or
`1`. If it has a nonnegative solution `x`, then for some positive
`d ≤ m!` the system `A y = d b` has a solution in natural numbers
with at most `m` nonzero entries, which are nonzero in `x` too.
-/
public theorem exists_nat_solution {K m ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] [Fintype ι] {A : Matrix m ι ℤ}
    (hA : ∀ i j, |A i j| ≤ 1) {b : m → ℤ} {x : ι → K} (hx : ∀ j, 0 ≤ x j)
    (hAx : ∀ i, ∑ j, (A i j : K) * x j = b i) :
    ∃ (d : ℕ) (y : ι → ℕ), 0 < d ∧ d ≤ (Fintype.card m)! ∧
      (∀ i, ∑ j, A i j * (y j : ℤ) = d * b i) ∧
      (Finset.univ.filter fun j => y j ≠ 0).card ≤ Fintype.card m ∧ ∀ j, x j = 0 → y j = 0 := by
  obtain ⟨d, y, hd, hLe, _, h⟩ := exists_nat_solution_aux hA hx hAx
  exact ⟨d, y, hd, hLe, h⟩

/--
Extract an integral part as in `exists_nat_part`. If each column has sum
of absolute values at most `L ≥ 1`, the multiplier is also at most `L ^ m`.
-/
public theorem exists_nat_part_of_column_bound {K m ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] [Fintype ι] {A : Matrix m ι ℤ}
    (hA : ∀ i j, |A i j| ≤ 1) {b : m → ℤ} (hb : b ≠ 0) {x : ι → K} (hx : ∀ j, 0 ≤ x j)
    {s : K} (hs : 0 < s) (hAx : ∀ i, ∑ j, (A i j : K) * x j = s * b i) :
    ∃ (d : ℕ) (y : ι → ℕ) (c : K), 0 < d ∧ d ≤ (Fintype.card m)! ∧
      (∀ L : ℕ, 1 ≤ L → (∀ j, ∑ i, |A i j| ≤ (L : ℤ)) → d ≤ L ^ Fintype.card m) ∧
      (∀ i, ∑ j, A i j * (y j : ℤ) = d * b i) ∧ 0 < c ∧ (∀ j, c * y j ≤ x j) ∧
      (Finset.univ.filter fun j => x j - c * y j ≠ 0).card <
        (Finset.univ.filter fun j => x j ≠ 0).card := by
  obtain ⟨d, y, hd, hdLe, hCol, hAy, _, hxy⟩ := exists_nat_solution_aux hA
    (b := b) (x := fun j => x j / s)
    (fun j => div_nonneg (hx j) hs.le) fun i => by
      simp only [← mul_div_assoc, ← Finset.sum_div, hAx, mul_div_cancel_left₀ _ hs.ne']
  have hPos : ∀ j, 0 < y j → 0 < x j := fun j hj => (hx j).lt_of_ne fun h =>
    hj.ne' (hxy j (by rw [← h, zero_div]))
  -- Some entry of `y` is nonzero, since `d b` is.
  obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < y j := by
    by_contra h
    simp only [not_exists, not_lt, Nat.le_zero] at h
    refine hb (funext fun i => ?_)
    have hi := hAy i
    simp only [h, Nat.cast_zero, mul_zero, Finset.sum_const_zero] at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left (Nat.cast_ne_zero.mpr hd.ne')
  -- Subtract as much as possible, until the first entry reaches zero.
  obtain ⟨k, hk, hMin⟩ := (Finset.univ.filter fun j => 0 < y j).exists_min_image
    (fun j => x j / y j) ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  have hyk : 0 < y k := (Finset.mem_filter.mp hk).2
  have hyk' : (0 : K) < y k := Nat.cast_pos.mpr hyk
  refine ⟨d, y, x k / y k, hd, hdLe, hCol, hAy, div_pos (hPos k hyk) hyk', fun j => ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (y j) with hj | hj
    · rw [hj, Nat.cast_zero, mul_zero]
      exact hx j
    · exact (le_div_iff₀ (Nat.cast_pos.mpr hj)).mp
        (hMin j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))
  · refine Finset.card_lt_card ⟨fun j hj => ?_, fun hSub => ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun h => (Finset.mem_filter.mp hj).2 ?_⟩
      rw [h, hxy j (by rw [h, zero_div]), Nat.cast_zero, mul_zero, sub_zero]
    · refine (Finset.mem_filter.mp (hSub (Finset.mem_filter.mpr
        ⟨Finset.mem_univ k, (hPos k hyk).ne'⟩))).2 ?_
      rw [div_mul_cancel₀ _ hyk'.ne', sub_self]

/--
Taking out an integral part. Let `A` and `b` be as above, with
`b ≠ 0`, and let `x` be a nonnegative solution of `A x = s b` with
`s > 0`. Then some positive multiple `c y` of an integral solution
`y` can be subtracted from `x`, so that the rest is nonnegative
and has fewer nonzero entries. Here `A y = d b` with `d ≤ m!`.
-/
public theorem exists_nat_part {K m ι : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype m] [Fintype ι] {A : Matrix m ι ℤ}
    (hA : ∀ i j, |A i j| ≤ 1) {b : m → ℤ} (hb : b ≠ 0) {x : ι → K} (hx : ∀ j, 0 ≤ x j)
    {s : K} (hs : 0 < s) (hAx : ∀ i, ∑ j, (A i j : K) * x j = s * b i) :
    ∃ (d : ℕ) (y : ι → ℕ) (c : K), 0 < d ∧ d ≤ (Fintype.card m)! ∧
      (∀ i, ∑ j, A i j * (y j : ℤ) = d * b i) ∧ 0 < c ∧ (∀ j, c * y j ≤ x j) ∧
      (Finset.univ.filter fun j => x j - c * y j ≠ 0).card <
        (Finset.univ.filter fun j => x j ≠ 0).card := by
  obtain ⟨d, y, c, hd, hLe, _, h⟩ := exists_nat_part_of_column_bound hA hb hx hs hAx
  exact ⟨d, y, c, hd, hLe, h⟩

end Polymatroid
