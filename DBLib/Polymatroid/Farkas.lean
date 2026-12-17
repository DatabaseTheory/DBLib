/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.ShannonInequality
public import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Farkas' lemma for finitely many linear inequalities, and its
consequence for Shannon inequalities on a finite ground set:
every Shannon inequality is a conic combination of
monotonicity and submodularity inequalities. The weights of
such a combination are called a witness.

Farkas' lemma is stated over any ordered field. Its proof is
an induction on the number of inequalities and uses no
topology.

Key declarations:

* `Polymatroid.farkas`
* `Polymatroid.IsWitnessWeights`
* `Polymatroid.exists_witness`
* `Polymatroid.isShannonInequality_iff_exists_witness`
-/

namespace Polymatroid

/- Extend the weights `w` on `s` by the weight `t` of a new index `j`. -/
private theorem exists_weights_insert {K E ι : Type*} [Field K] [LinearOrder K]
    [AddCommGroup E] [Module K E] [DecidableEq ι] {s : Finset ι} {j : ι} (hj : j ∉ s)
    {a : ι → E →ₗ[K] K} {c : E →ₗ[K] K} {w : ι → K} {t : K} (ht : 0 ≤ t)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ x, c x = t * a j x + ∑ i ∈ s, w i * a i x) :
    ∃ w' : ι → K, (∀ i ∈ insert j s, 0 ≤ w' i) ∧ ∀ x, c x = ∑ i ∈ insert j s, w' i * a i x := by
  have hne : ∀ i ∈ s, i ≠ j := fun i hi hij => hj (hij ▸ hi)
  refine ⟨Function.update w j t, fun i hi => ?_, fun x => ?_⟩
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Function.update_self]
      exact ht
    · rw [Function.update_of_ne (hne i hi)]
      exact hw i hi
  · rw [Finset.sum_insert hj, Function.update_self, hc x]
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    rw [Function.update_of_ne (hne i hi)]

/--
Farkas' lemma. Suppose `c x ≥ 0` at every point `x` where the
finitely many linear functions `a i` are all nonnegative. Then
`c` is a conic combination of the `a i`.
-/
public theorem farkas {K E ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup E] [Module K E] (s : Finset ι) (a : ι → E →ₗ[K] K) (c : E →ₗ[K] K)
    (h : ∀ x, (∀ i ∈ s, 0 ≤ a i x) → 0 ≤ c x) :
    ∃ w : ι → K, (∀ i ∈ s, 0 ≤ w i) ∧ ∀ x, c x = ∑ i ∈ s, w i * a i x := by
  classical
  induction s using Finset.induction_on generalizing a c with
  | empty =>
    refine ⟨0, fun _ _ => le_rfl, fun x => ?_⟩
    have h₁ := h x (fun i hi => absurd hi (Finset.notMem_empty i))
    have h₂ := h (-x) (fun i hi => absurd hi (Finset.notMem_empty i))
    rw [map_neg] at h₂
    rw [Finset.sum_empty]
    linarith
  | insert j s hj ih =>
    by_cases hs : ∀ x, (∀ i ∈ s, 0 ≤ a i x) → 0 ≤ c x
    · -- The new inequality is not needed, so it gets weight zero.
      obtain ⟨w, hw, hc⟩ := ih a c hs
      refine exists_weights_insert hj le_rfl hw fun x => ?_
      rw [zero_mul, zero_add, hc x]
    · -- Otherwise some `z` satisfies the old inequalities but has `c z < 0`.
      simp only [not_forall, exists_prop, not_le] at hs
      obtain ⟨z, hz, hcz⟩ := hs
      have hjz : a j z < 0 := by
        by_contra hjz
        refine absurd (h z fun i hi => ?_) (not_le.mpr hcz)
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact not_lt.mp hjz
        · exact hz i hi
      -- Move every point `x` along `z` onto the hyperplane `a j = 0`.
      let r : ι → K := fun i => a i z / a j z
      obtain ⟨w, hw, hc⟩ := ih (fun i => a i - r i • a j) (c - (c z / a j z) • a j) (by
        intro x hx
        have key : ∀ f : E →ₗ[K] K,
            (f - (f z / a j z) • a j) x = f (x - (a j x / a j z) • z) := by
          intro f
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul]
          ring
        rw [key c]
        refine h _ fun i hi => ?_
        rcases Finset.mem_insert.mp hi with rfl | hi
        · refine le_of_eq ?_
          rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hjz.ne, sub_self]
        · rw [← key (a i)]
          exact hx i hi)
      have hr : ∑ i ∈ s, w i * r i ≤ 0 := Finset.sum_nonpos fun i hi =>
        mul_nonpos_of_nonneg_of_nonpos (hw i hi)
          (div_nonpos_of_nonneg_of_nonpos (hz i hi) hjz.le)
      have hq : 0 < c z / a j z := div_pos_of_neg_of_neg hcz hjz
      refine exists_weights_insert hj (t := c z / a j z - ∑ i ∈ s, w i * r i)
        (by linarith) hw fun x => ?_
      have hx := hc x
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at hx
      linarith

section

variable {V : Type*} [DecidableEq V] [Fintype V]

/--
The weights that a witness can use. There is a weight `μ X Y ≥ 0`
for each monotonicity inequality `h(Y) ≥ h(X)` with `X ⊂ Y`, and a
weight `σ X Y ≥ 0` for each submodularity inequality of two sets
`X` and `Y` of which neither contains the other. All other weights
are zero. The inequalities left out say nothing, since they hold
with equality for every set function.
-/
public structure IsWitnessWeights {V K : Type*} [Zero K] [LE K]
    (μ σ : Finset V → Finset V → K) : Prop where
  /-- Monotonicity weights are nonnegative. -/
  nonneg_mono : ∀ X Y, 0 ≤ μ X Y
  /-- Submodularity weights are nonnegative. -/
  nonneg_sub : ∀ X Y, 0 ≤ σ X Y
  /-- Monotonicity compares a set with a larger one. -/
  ssubset : ∀ X Y, μ X Y ≠ 0 → X ⊂ Y
  /-- Submodularity is used for incomparable sets. -/
  incomparable : ∀ X Y, σ X Y ≠ 0 → ¬ X ⊆ Y ∧ ¬ Y ⊆ X

/--
Witnesses over an ordered field `K`. Suppose that the inequality
`∑ X, a X * g X ≥ 0` holds for every monotone and submodular
function `g` with values in `K` and `g ∅ = 0`. Then it is a
conic combination of monotonicity and submodularity
inequalities, with weights in `K`.
-/
public theorem exists_witness {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a : Finset V → K}
    (ha : ∀ g : Finset V → K, g ∅ = 0 → (∀ X Y, X ⊆ Y → g X ≤ g Y) →
      (∀ X Y, g (X ∪ Y) + g (X ∩ Y) ≤ g X + g Y) → 0 ≤ ∑ X, a X * g X) :
    ∃ μ σ : Finset V → Finset V → K, IsWitnessWeights μ σ ∧
      ∀ h : Finset V → K,
        ∑ X, a X * (h X - h ∅) =
          ∑ X, ∑ Y, μ X Y * (h Y - h X) +
          ∑ X, ∑ Y, σ X Y * (h X + h Y - h (X ∪ Y) - h (X ∩ Y)) := by
  classical
  -- The index of an inequality is a pair of sets, tagged by its kind.
  let e : Finset V → (Finset V → K) →ₗ[K] K := fun X => LinearMap.proj X
  let f : (Finset V × Finset V) ⊕ (Finset V × Finset V) → (Finset V → K) →ₗ[K] K :=
    Sum.elim (fun p => e p.2 - e p.1)
      (fun p => e p.1 + e p.2 - e (p.1 ∪ p.2) - e (p.1 ∩ p.2))
  let s : Finset ((Finset V × Finset V) ⊕ (Finset V × Finset V)) := Finset.univ.filter
    (Sum.elim (fun p => p.1 ⊂ p.2) fun p => ¬ p.1 ⊆ p.2 ∧ ¬ p.2 ⊆ p.1)
  obtain ⟨w, hw, hc⟩ := farkas s f (∑ X, a X • (e X - e ∅)) (by
    intro g hg
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    -- Subtracting the constant `g ∅` keeps the basic inequalities.
    refine ha (fun X => g X - g ∅) (sub_self _) (fun X Y hXY => ?_) (fun X Y => ?_)
    · rcases hXY.eq_or_ssubset with rfl | hXY
      · exact le_rfl
      · have h := hg (Sum.inl (X, Y)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXY⟩)
        change 0 ≤ g Y - g X at h
        linarith
    · by_cases hXY : X ⊆ Y
      · rw [Finset.union_eq_right.mpr hXY, Finset.inter_eq_left.mpr hXY, add_comm]
      by_cases hYX : Y ⊆ X
      · rw [Finset.union_eq_left.mpr hYX, Finset.inter_eq_right.mpr hYX]
      have h := hg (Sum.inr (X, Y)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXY, hYX⟩)
      change 0 ≤ g X + g Y - g (X ∪ Y) - g (X ∩ Y) at h
      linarith)
  refine ⟨fun X Y => if X ⊂ Y then w (Sum.inl (X, Y)) else 0,
    fun X Y => if ¬ X ⊆ Y ∧ ¬ Y ⊆ X then w (Sum.inr (X, Y)) else 0,
    ⟨fun X Y => ?_, fun X Y => ?_, fun X Y h => ?_, fun X Y h => ?_⟩, fun h => ?_⟩
  · dsimp only
    split_ifs with hXY
    · exact hw _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXY⟩)
    · exact le_rfl
  · dsimp only
    split_ifs with hXY
    · exact hw _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXY⟩)
    · exact le_rfl
  · by_contra hXY
    exact h (if_neg hXY)
  · by_contra hXY
    exact h (if_neg hXY)
  · have hh := hc h
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, s, Finset.sum_filter,
      Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr] at hh
    simp only [ite_mul, zero_mul]
    convert hh

/-- Applying a monotone function that keeps zero, such as a cast, to all weights. -/
public theorem IsWitnessWeights.map {V K L : Type*} [Zero K] [Preorder K] [Zero L]
    [Preorder L] {f : K → L} (hf₀ : f 0 = 0) (hf : Monotone f) {μ σ : Finset V → Finset V → K}
    (hW : IsWitnessWeights μ σ) :
    IsWitnessWeights (fun X Y => f (μ X Y)) fun X Y => f (σ X Y) where
  nonneg_mono X Y := hf₀.ge.trans (hf (hW.nonneg_mono X Y))
  nonneg_sub X Y := hf₀.ge.trans (hf (hW.nonneg_sub X Y))
  ssubset X Y h := hW.ssubset X Y fun h₀ => h (by rw [h₀, hf₀])
  incomparable X Y h := hW.incomparable X Y fun h₀ => h (by rw [h₀, hf₀])

omit [Fintype V] in
/-- A monotonicity inequality with its weight, at a polymatroid. -/
public theorem IsWitnessWeights.mono_term_nonneg {μ σ : Finset V → Finset V → ℝ}
    (hW : IsWitnessWeights μ σ) (h : Polymatroid V) (X Y : Finset V) :
    0 ≤ μ X Y * (h Y - h X) := by
  by_cases hμ : μ X Y = 0
  · rw [hμ, zero_mul]
  · exact mul_nonneg (hW.nonneg_mono X Y) (sub_nonneg.mpr (h.mono (hW.ssubset X Y hμ).subset))

omit [Fintype V] in
/-- A submodularity inequality with its weight, at a polymatroid. -/
public theorem IsWitnessWeights.sub_term_nonneg {μ σ : Finset V → Finset V → ℝ}
    (hW : IsWitnessWeights μ σ) (h : Polymatroid V) (X Y : Finset V) :
    0 ≤ σ X Y * (h X + h Y - h (X ∪ Y) - h (X ∩ Y)) :=
  mul_nonneg (hW.nonneg_sub X Y) (by linarith [h.submodular X Y])

/--
An inequality is a Shannon inequality exactly when it has a
witness: nonnegative weights `μ` on the monotonicity
inequalities and `σ` on the submodularity inequalities whose
weighted sum is the given inequality. The identity holds for
every set function `h`, not only for polymatroids. Subtracting
`h ∅` accounts for the condition `h ∅ = 0`.
-/
public theorem isShannonInequality_iff_exists_witness {a : Finset V → ℝ} :
    IsShannonInequality a ↔ ∃ μ σ : Finset V → Finset V → ℝ, IsWitnessWeights μ σ ∧
      ∀ h : Finset V → ℝ,
        ∑ X, a X * (h X - h ∅) =
          ∑ X, ∑ Y, μ X Y * (h Y - h X) +
          ∑ X, ∑ Y, σ X Y * (h X + h Y - h (X ∪ Y) - h (X ∩ Y)) := by
  constructor
  · intro ha
    exact exists_witness fun g hEmpty hMono hSub => ha
      { toFun := g, map_empty := hEmpty, mono := fun X Y => hMono X Y, submodular := hSub }
  · rintro ⟨μ, σ, hW, hid⟩ h
    have := hid h
    simp only [h.map_empty, sub_zero] at this
    rw [this]
    exact add_nonneg
      (Finset.sum_nonneg fun X _ => Finset.sum_nonneg fun Y _ => hW.mono_term_nonneg h X Y)
      (Finset.sum_nonneg fun X _ => Finset.sum_nonneg fun Y _ => hW.sub_term_nonneg h X Y)

end

end Polymatroid
