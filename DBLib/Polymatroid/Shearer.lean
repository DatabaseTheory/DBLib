/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.ShannonFlow
import DBLib.Polymatroid.Instances
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Shearer's lemma, as a special case of Shannon-flow
inequalities. The only target is the whole ground set `V`, with
unit weight, and every term `h(F)` on the other side is
unconditional. The inequality `h(V) ≤ ∑ F, w F * h(F)` holds for
every polymatroid exactly when `w` is a fractional edge cover:
the sets containing any given variable have total weight at
least one.

For a fractional edge cover, the weights that balance the flow
are built by adding the variables of `V` one at a time.

Key declarations:

* `Polymatroid.IsFractionalEdgeCover`
* `Polymatroid.isShannonFlowInequality_iff_isFractionalEdgeCover`
* `Polymatroid.shearer`
* `Polymatroid.shearer_of_le_card`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V] [Fintype V]

/--
The sets containing any given variable have total weight at
least one. The edges are the sets with nonzero weight.
-/
@[expose] public def IsFractionalEdgeCover (w : Finset V → ℝ) : Prop :=
  ∀ v, 1 ≤ ∑ F with v ∈ F, w F

/- A double sum with a single nonzero weight. -/
private theorem sum_sum_single_mul (A B : Finset V) (t : ℝ) (G : Finset V → Finset V → ℝ) :
    ∑ X, ∑ Y, (if X = A then if Y = B then t else 0 else 0) * G X Y = t * G A B := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-
The witness for the sets `F ∩ S`, by induction on `S`. A new
variable `v` adds the following weights.

* Each `F` containing `v` gives weight `w F` to the
  submodularity inequality of `insert v (F ∩ S)` and `S`, unless
  `F` contains `S`.
* The surplus of the cover at `v` goes to the monotonicity
  inequality `h(insert v S) ≥ h(S)`.
-/
private theorem exists_cover_witness {w : Finset V → ℝ} (hw : ∀ F, 0 ≤ w F)
    (hCover : IsFractionalEdgeCover w) (S : Finset V) :
    ∃ μ σ : Finset V → Finset V → ℝ, IsWitnessWeights μ σ ∧
      ∀ g : Finset V → ℝ, g ∅ = 0 →
        ∑ F, w F * g (F ∩ S) - g S =
          ∑ X, ∑ Y, μ X Y * (g Y - g X) +
          ∑ X, ∑ Y, σ X Y * (g X + g Y - g (X ∪ Y) - g (X ∩ Y)) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, ⟨fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ h => absurd rfl h,
      fun _ _ h => absurd rfl h⟩, fun g hg => ?_⟩
    simp only [Finset.inter_empty, hg, mul_zero, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero, sub_zero, add_zero]
  | insert v S hv ih =>
    obtain ⟨μ, σ, hW, hid⟩ := ih
    let t : ℝ := ∑ F with v ∈ F, w F
    refine ⟨fun X Y => μ X Y + if X = S then if Y = insert v S then t - 1 else 0 else 0,
      fun X Y => σ X Y + ∑ F with v ∈ F,
        if X = insert v (F ∩ S) then if Y = S then if S ⊆ F then 0 else w F else 0 else 0,
      ⟨fun X Y => ?_, fun X Y => ?_, fun X Y h => ?_, fun X Y h => ?_⟩, fun g hg => ?_⟩
    · have ht : 0 ≤ t - 1 := sub_nonneg.mpr (hCover v)
      refine add_nonneg (hW.nonneg_mono X Y) ?_
      split_ifs <;> first | exact ht | exact le_rfl
    · refine add_nonneg (hW.nonneg_sub X Y) (Finset.sum_nonneg fun F _ => ?_)
      split_ifs <;> first | exact hw F | exact le_rfl
    · by_cases hμ : μ X Y = 0
      · by_cases hNew : X = S ∧ Y = insert v S
        · rw [hNew.1, hNew.2]
          exact Finset.ssubset_insert hv
        · refine absurd ?_ h
          rw [hμ, zero_add]
          by_cases hX : X = S
          · rw [ite_eq_left hX, ite_eq_right fun hY => hNew ⟨hX, hY⟩]
          · rw [ite_eq_right hX]
      · exact hW.ssubset X Y hμ
    · by_cases hσ : σ X Y = 0
      · rw [hσ, zero_add] at h
        obtain ⟨F, _, hF⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        split_ifs at hF with hX hY hSub <;> try exact absurd rfl hF
        rw [hX, hY]
        refine ⟨fun hLe => hv (hLe (Finset.mem_insert_self _ _)), fun hLe => hSub fun u hu => ?_⟩
        rcases Finset.mem_insert.mp (hLe hu) with rfl | hu'
        · exact absurd hu hv
        · exact (Finset.mem_inter.mp hu').1
      · exact hW.incomparable X Y hσ
    · have hNew : ∑ X, ∑ Y, (∑ F with v ∈ F,
          if X = insert v (F ∩ S) then if Y = S then if S ⊆ F then 0 else w F else 0 else 0) *
            (g X + g Y - g (X ∪ Y) - g (X ∩ Y)) =
          ∑ F with v ∈ F, w F *
            (g (insert v (F ∩ S)) + g S - g (insert v S) - g (F ∩ S)) := by
        simp only [Finset.sum_mul]
        simp only [Finset.sum_comm (t := Finset.univ.filter (v ∈ ·)), sum_sum_single_mul]
        refine Finset.sum_congr rfl fun F _ => ?_
        rw [Finset.insert_union, Finset.union_eq_right.mpr Finset.inter_subset_right,
          Finset.insert_inter_of_notMem hv, Finset.inter_assoc, Finset.inter_self]
        split_ifs with hSub
        · rw [Finset.inter_eq_right.mpr hSub]
          ring
        · rfl
      have hStep : ∑ F, w F * g (F ∩ insert v S) = ∑ F, w F * g (F ∩ S) +
          ∑ F with v ∈ F, w F * (g (insert v (F ∩ S)) - g (F ∩ S)) := by
        rw [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun F _ => ?_
        split_ifs with hF
        · rw [Finset.inter_insert_of_mem hF]
          ring
        · rw [Finset.inter_insert_of_notMem hF, add_zero]
      have hSplit : ∑ F with v ∈ F, w F *
            (g (insert v (F ∩ S)) + g S - g (insert v S) - g (F ∩ S)) =
          ∑ F with v ∈ F, w F * (g (insert v (F ∩ S)) - g (F ∩ S)) -
            t * (g (insert v S) - g S) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun F _ => by ring
      simp only [add_mul, Finset.sum_add_distrib, sum_sum_single_mul]
      rw [hNew, hSplit, hStep]
      linarith [hid g hg]

/- The conditional terms of Shearer's inequality. -/
private theorem sum_unconditional_mul (w : Finset V → ℝ) (G : Finset V → Finset V → ℝ) :
    ∑ X, ∑ Y, (if X = ∅ then w Y else 0) * G X Y = ∑ F, w F * G ∅ F := by
  simp only [ite_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/- The target term of Shearer's inequality. -/
private theorem sum_single_univ_mul (g : Finset V → ℝ) :
    ∑ B, (Pi.single Finset.univ 1 : Finset V → ℝ) B * g B = g Finset.univ := by
  simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/- The single target has unit weight. -/
private theorem sum_single_univ : ∑ B, (Pi.single Finset.univ 1 : Finset V → ℝ) B = 1 := by
  have h := sum_single_univ_mul (V := V) fun _ => 1
  simpa only [mul_one] using h

/--
The Shannon-flow inequalities with the single target `V` and
unconditional terms `w F * h(F)` are given by the fractional
edge covers `w`.
-/
public theorem isShannonFlowInequality_iff_isFractionalEdgeCover {w : Finset V → ℝ}
    (hw : ∀ F, 0 ≤ w F) :
    IsShannonFlowInequality (Pi.single Finset.univ 1) (fun X F => if X = ∅ then w F else 0) ↔
      IsFractionalEdgeCover w := by
  constructor
  · -- The Dirac polymatroid of `v` counts the sets containing `v`.
    intro hSF v
    have h := hSF.le (Polymatroid.dirac v)
    rw [sum_single_univ_mul, sum_unconditional_mul] at h
    simp only [Polymatroid.cond_empty, Polymatroid.dirac_apply, Finset.mem_univ, ite_true,
      mul_ite, mul_one, mul_zero] at h
    rwa [Finset.sum_filter]
  · -- The witness for `S = V` balances the flow.
    intro hCover
    obtain ⟨μ, σ, hW, hid⟩ := exists_cover_witness hw hCover Finset.univ
    refine (isShannonFlowInequality_iff_excess_eq (fun B => ?_) sum_single_univ (fun X F => ?_)).mpr
      ⟨μ, σ, hW, ShannonFlow.excess_eq_iff.mpr fun g hg => ?_⟩
    · rw [Pi.single_apply]
      split_ifs <;> first | exact zero_le_one | exact le_rfl
    · split_ifs <;> first | exact hw F | exact le_rfl
    · have h := hid g hg
      simp only [Finset.inter_univ] at h
      rw [sum_single_univ_mul, sum_unconditional_mul]
      simp only [Finset.empty_union, hg, sub_zero]
      linarith

/--
Shearer's lemma. For nonnegative weights `w`, the inequality
`h(V) ≤ ∑ F, w F * h(F)` holds for every polymatroid `h` exactly
when `w` is a fractional edge cover.
-/
public theorem shearer {w : Finset V → ℝ} (hw : ∀ F, 0 ≤ w F) :
    (∀ h : Polymatroid V, h Finset.univ ≤ ∑ F, w F * h F) ↔ IsFractionalEdgeCover w := by
  rw [← isShannonFlowInequality_iff_isFractionalEdgeCover hw]
  have key : ∀ h : Polymatroid V,
      (∑ B, (Pi.single Finset.univ 1 : Finset V → ℝ) B * h B ≤
        ∑ X, ∑ F, (if X = ∅ then w F else 0) * h.cond F X) ↔
      h Finset.univ ≤ ∑ F, w F * h F := fun h => by
    rw [sum_single_univ_mul, sum_unconditional_mul]
    simp only [Polymatroid.cond_empty]
  constructor
  · intro hLe
    refine ⟨fun B => ?_, sum_single_univ, fun X F => ?_, fun h => (key h).mpr (hLe h)⟩
    · rw [Pi.single_apply]
      split_ifs <;> first | exact zero_le_one | exact le_rfl
    · split_ifs <;> first | exact hw F | exact le_rfl
  · exact fun hSF h => (key h).mp (hSF.le h)

/--
The classical form of Shearer's lemma. If every variable lies in
at least `k` of the sets `F i`, then
`k * h(V) ≤ ∑ i ∈ I, h(F i)`. The sets may repeat.
-/
public theorem shearer_of_le_card {ι : Type*} {I : Finset ι} {F : ι → Finset V} {k : ℕ}
    (hk : ∀ v, k ≤ (I.filter fun i => v ∈ F i).card) (h : Polymatroid V) :
    k * h Finset.univ ≤ ∑ i ∈ I, h (F i) := by
  rcases Nat.eq_zero_or_pos k with rfl | hkPos
  · rw [Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun i _ => h.nonneg (F i)
  have hk₀ : (0 : ℝ) < k := Nat.cast_pos.mpr hkPos
  -- Each set has weight `1 / k` for every time that it occurs.
  let w : Finset V → ℝ := fun A => (I.filter fun i => F i = A).card / k
  have hSum : ∀ g : Finset V → ℝ, ∑ A, w A * g A = (∑ i ∈ I, g (F i)) / k := fun g => by
    rw [← Finset.sum_fiberwise I F, Finset.sum_div]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_congr rfl fun i hi => congrArg g (Finset.mem_filter.mp hi).2,
      Finset.sum_const, nsmul_eq_mul, div_mul_eq_mul_div]
  have hCover : IsFractionalEdgeCover w := fun v => by
    have hv := hSum fun A => if v ∈ A then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at hv
    rw [Finset.sum_filter, hv, Finset.sum_boole, one_le_div hk₀]
    exact Nat.cast_le.mpr (hk v)
  have hLe := (shearer fun A => div_nonneg (Nat.cast_nonneg _) hk₀.le).mpr hCover h
  rw [hSum, le_div_iff₀ hk₀] at hLe
  rwa [mul_comm]

end Polymatroid
