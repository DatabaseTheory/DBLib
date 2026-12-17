/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.Basic
public import Mathlib.Data.Fintype.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.SplitIfs

/-!
Well-known polymatroids.

The step function `s_W` of a finite set `W` is zero on the
subsets of `W` and one on every other set. The conic
combinations of step functions are the normal polymatroids.

A modular polymatroid sums nonnegative weights of variables.
On a finite ground set, these are the conic combinations of
Dirac polymatroids, and they are normal.

The hitting function `t_W` is one on the sets that meet `W`
and zero on every other set. On a finite ground set `V`, it
is the step function of `V \ W`, so the normal polymatroids
are also the conic combinations of hitting functions.

Modular, normal and general polymatroids differ. Some normal
polymatroid is not modular once `V` has two variables, and some
polymatroid is not normal once `V` has three.

Key declarations:

* `Polymatroid.step`
* `Polymatroid.IsNormal`
* `Polymatroid.IsModular`
* `Polymatroid.isModular_iff`
* `Polymatroid.IsModular.isNormal`
* `Polymatroid.hitting`
* `Polymatroid.isNormal_iff_hitting`
* `Polymatroid.uniform`
* `Polymatroid.exists_not_isNormal`
* `Polymatroid.exists_isNormal_not_isModular`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

------------------------------------------------------------
-- Step Functions
------------------------------------------------------------

/--
The step function `s_W`: `s_W(X) = 0` if `X ⊆ W`, and
`s_W(X) = 1` otherwise. The set `W` is usually required to
differ from `V`. Here `W = V` is allowed and gives zero.
-/
@[expose] public def step (W : Finset V) : Polymatroid V where
  toFun X := if X ⊆ W then 0 else 1
  map_empty := if_pos (Finset.empty_subset W)
  mono X Y hXY := by
    by_cases hY : Y ⊆ W
    · rw [if_pos hY, if_pos (hXY.trans hY)]
    · rw [if_neg hY]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  submodular X Y := by
    by_cases hX : X ⊆ W
    · have hInter : X ∩ Y ⊆ W := Finset.inter_subset_left.trans hX
      by_cases hY : Y ⊆ W
      · rw [if_pos hX, if_pos hY, if_pos hInter, if_pos (Finset.union_subset hX hY)]
      · rw [if_pos hX, if_neg hY, if_pos hInter]
        split_ifs <;> linarith
    · by_cases hY : Y ⊆ W
      · have hInter : X ∩ Y ⊆ W := Finset.inter_subset_right.trans hY
        rw [if_neg hX, if_pos hY, if_pos hInter]
        split_ifs <;> linarith
      · rw [if_neg hX, if_neg hY]
        split_ifs <;> linarith

/-- The value of a step function. -/
public theorem step_apply (W X : Finset V) : step W X = if X ⊆ W then 0 else 1 := by rfl

------------------------------------------------------------
-- Normal Polymatroids
------------------------------------------------------------

/--
A polymatroid is normal when it is a conic combination
`∑ W ∈ S, c W * s_W` of step functions.
-/
@[expose] public def IsNormal (h : Polymatroid V) : Prop :=
  ∃ (S : Finset (Finset V)) (c : Finset V → ℝ) (hc : ∀ W ∈ S, 0 ≤ c W), h = conic S c hc step

/-- Step functions are normal. -/
public theorem isNormal_step (W : Finset V) : (step W).IsNormal := by
  refine ⟨{W}, fun _ => 1, fun _ _ => zero_le_one, ?_⟩
  ext X
  rw [conic_apply, Finset.sum_singleton, one_mul]

/-- A conic combination of normal polymatroids is normal. -/
public theorem IsNormal.conic {ι : Type*} {s : Finset ι} {c : ι → ℝ} (hc : ∀ i ∈ s, 0 ≤ c i)
    {p : ι → Polymatroid V} (hp : ∀ i, (p i).IsNormal) : (conic s c hc p).IsNormal := by
  choose S d hd hEq using hp
  refine ⟨s.biUnion S, fun W => ∑ i ∈ s, c i * if W ∈ S i then d i W else 0, ?_, ?_⟩
  · intro W _
    refine Finset.sum_nonneg fun i hi => mul_nonneg (hc i hi) ?_
    split_ifs with hW
    · exact hd i W hW
    · exact le_rfl
  · ext X
    simp only [conic_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [mul_assoc, ← Finset.mul_sum, ite_mul, zero_mul]
    rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem S hi)]
    exact congrArg (c i * ·) ((congrArg (· X) (hEq i)).trans (conic_apply _ _ _ _ X))

------------------------------------------------------------
-- Modular Polymatroids
------------------------------------------------------------

/--
The modular polymatroid with nonnegative weights `w`:
`h(X) = ∑ i ∈ X, w i`.
-/
@[expose] public def modular (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) : Polymatroid V where
  toFun X := ∑ i ∈ X, w i
  map_empty := Finset.sum_empty
  mono _ _ hXY := Finset.sum_le_sum_of_subset_of_nonneg hXY fun i _ _ => hw i
  submodular _ _ := Finset.sum_union_inter.le

/-- The value of a modular polymatroid. -/
public theorem modular_apply (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (X : Finset V) :
    modular w hw X = ∑ i ∈ X, w i := by rfl

/-- A polymatroid is modular when it sums nonnegative weights. -/
@[expose] public def IsModular (h : Polymatroid V) : Prop :=
  ∃ (w : V → ℝ) (hw : ∀ i, 0 ≤ w i), h = modular w hw

/--
The Dirac polymatroid `δ_i`: `δ_i(X) = 1` if `i ∈ X`, and
`δ_i(X) = 0` otherwise.
-/
@[expose] public def dirac (i : V) : Polymatroid V where
  toFun X := if i ∈ X then 1 else 0
  map_empty := if_neg (Finset.notMem_empty i)
  mono X Y hXY := by
    by_cases hX : i ∈ X
    · rw [if_pos hX, if_pos (hXY hX)]
    · rw [if_neg hX]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  submodular X Y := by
    simp only [Finset.mem_union, Finset.mem_inter]
    by_cases hX : i ∈ X <;> by_cases hY : i ∈ Y <;>
      simp only [hX, hY, or_true, or_false, and_true, and_false, if_true, if_false,
        add_comm, le_refl]

/-- The value of a Dirac polymatroid. -/
public theorem dirac_apply (i : V) (X : Finset V) :
    dirac i X = if i ∈ X then 1 else 0 := by rfl

/-- On a finite ground set, `h(X) = ∑ i ∈ X, w i` is `∑ i, w i * δ_i`. -/
public theorem modular_eq_conic [Fintype V] (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) :
    modular w hw = conic Finset.univ w (fun i _ => hw i) dirac := by
  ext X
  simp only [modular_apply, conic_apply, dirac_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_mem, Finset.univ_inter]

/--
On a finite ground set, the modular polymatroids are the conic
combinations of Dirac polymatroids.
-/
public theorem isModular_iff [Finite V] {h : Polymatroid V} :
    h.IsModular ↔ ∃ (s : Finset V) (c : V → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i), h = conic s c hc dirac := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    cases nonempty_fintype V
    exact ⟨Finset.univ, w, fun i _ => hw i, modular_eq_conic w hw⟩
  · rintro ⟨s, c, hc, rfl⟩
    refine ⟨fun i => if i ∈ s then c i else 0, fun i => ?_, ?_⟩
    · dsimp only
      split_ifs with hi
      · exact hc i hi
      · exact le_rfl
    · ext X
      simp only [modular_apply, conic_apply, dirac_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_mem]
      rw [Finset.inter_comm]

/-- On a finite ground set, `δ_i` is the step function of `V \ {i}`. -/
public theorem dirac_eq_step [Fintype V] (i : V) : dirac i = step (Finset.univ.erase i) := by
  ext X
  rw [dirac_apply, step_apply]
  by_cases hi : i ∈ X
  · rw [if_pos hi, if_neg fun hSub => Finset.notMem_erase i _ (hSub hi)]
  · rw [if_neg hi, if_pos (Finset.subset_erase.mpr ⟨Finset.subset_univ X, hi⟩)]

/-- On a finite ground set, modular polymatroids are normal. -/
public theorem IsModular.isNormal [Finite V] {h : Polymatroid V} (hMod : h.IsModular) :
    h.IsNormal := by
  cases nonempty_fintype V
  obtain ⟨w, hw, rfl⟩ := hMod
  -- The coefficient of `V \ {i}` is the weight of its only missing variable.
  refine ⟨Finset.univ.image Finset.univ.erase, fun W => ∑ i ∈ Finset.univ \ W, w i,
    fun W _ => Finset.sum_nonneg fun i _ => hw i, ?_⟩
  ext X
  rw [modular_eq_conic, conic_apply, conic_apply, Finset.sum_image (Finset.erase_injOn _)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sdiff_erase_self hi, Finset.sum_singleton, dirac_eq_step]

------------------------------------------------------------
-- Hitting Functions
------------------------------------------------------------

/--
The hitting function `t_W`: `t_W(X) = 1` if `X ∩ W ≠ ∅`, and
`t_W(X) = 0` otherwise.
-/
@[expose] public def hitting (W : Finset V) : Polymatroid V where
  toFun X := if (X ∩ W).Nonempty then 1 else 0
  map_empty := if_neg (by rw [Finset.empty_inter]; exact Finset.not_nonempty_empty)
  mono X Y hXY := by
    by_cases hX : (X ∩ W).Nonempty
    · rw [if_pos hX, if_pos (hX.mono (Finset.inter_subset_inter_right hXY))]
    · rw [if_neg hX]
      split_ifs
      · exact zero_le_one
      · exact le_rfl
  submodular X Y := by
    simp only [Finset.union_inter_distrib_right, Finset.union_nonempty]
    by_cases hX : (X ∩ W).Nonempty
    · by_cases hY : (Y ∩ W).Nonempty
      · rw [if_pos (.inl hX), if_pos hX, if_pos hY]
        split_ifs <;> linarith
      · have hInter : ¬ (X ∩ Y ∩ W).Nonempty := fun hNe =>
          hY (hNe.mono (Finset.inter_subset_inter_right Finset.inter_subset_right))
        rw [if_pos (.inl hX), if_neg hInter, if_pos hX, if_neg hY]
    · have hInter : ¬ (X ∩ Y ∩ W).Nonempty := fun hNe =>
        hX (hNe.mono (Finset.inter_subset_inter_right Finset.inter_subset_left))
      rw [if_neg hInter, if_neg hX]
      by_cases hY : (Y ∩ W).Nonempty
      · rw [if_pos (.inr hY), if_pos hY, add_comm]
      · rw [if_neg (not_or.mpr ⟨hX, hY⟩), if_neg hY]

/-- The value of a hitting function. -/
public theorem hitting_apply (W X : Finset V) :
    hitting W X = if (X ∩ W).Nonempty then 1 else 0 := by rfl

/-- On a finite ground set, `t_W` is the step function of `V \ W`. -/
public theorem hitting_eq_step [Fintype V] (W : Finset V) :
    hitting W = step (Finset.univ \ W) := by
  ext X
  rw [hitting_apply, step_apply]
  by_cases hX : (X ∩ W).Nonempty
  · obtain ⟨i, hi⟩ := hX
    obtain ⟨hiX, hiW⟩ := Finset.mem_inter.mp hi
    rw [if_pos ⟨i, hi⟩, if_neg fun hSub => (Finset.mem_sdiff.mp (hSub hiX)).2 hiW]
  · have hSub : X ⊆ Finset.univ \ W := fun i hiX => Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ i, fun hiW => hX ⟨i, Finset.mem_inter.mpr ⟨hiX, hiW⟩⟩⟩
    rw [if_neg hX, if_pos hSub]

/-- The Dirac polymatroid `δ_i` is the hitting function of `{i}`. -/
public theorem dirac_eq_hitting (i : V) : dirac i = hitting {i} := by
  ext X
  rw [dirac_apply, hitting_apply]
  by_cases hi : i ∈ X
  · rw [if_pos hi, if_pos ⟨i, Finset.mem_inter.mpr ⟨hi, Finset.mem_singleton_self i⟩⟩]
  · rw [if_neg hi, if_neg]
    rintro ⟨j, hj⟩
    obtain ⟨hjX, hji⟩ := Finset.mem_inter.mp hj
    exact hi (Finset.mem_singleton.mp hji ▸ hjX)

/-- On a finite ground set, hitting functions are normal. -/
public theorem isNormal_hitting [Finite V] (W : Finset V) : (hitting W).IsNormal := by
  cases nonempty_fintype V
  rw [hitting_eq_step]
  exact isNormal_step _

/- Reindex a conic combination by complements. -/
private theorem conic_compl [Fintype V] {p q : Finset V → Polymatroid V}
    (hpq : ∀ W, p W = q (Finset.univ \ W)) (S : Finset (Finset V)) (c : Finset V → ℝ)
    (hc : ∀ W ∈ S, 0 ≤ c W) :
    ∃ (T : Finset (Finset V)) (d : Finset V → ℝ) (hd : ∀ W ∈ T, 0 ≤ d W),
      conic S c hc p = conic T d hd q := by
  have hTwice (W : Finset V) : Finset.univ \ (Finset.univ \ W) = W :=
    Finset.sdiff_sdiff_eq_self (Finset.subset_univ W)
  refine ⟨S.image (Finset.univ \ ·), fun W => c (Finset.univ \ W), ?_, ?_⟩
  · intro W hW
    obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hW
    dsimp only
    rw [hTwice]
    exact hc U hU
  · ext X
    rw [conic_apply, conic_apply, Finset.sum_image fun U _ W _ hEq => by
      rw [← hTwice U, ← hTwice W]
      exact congrArg (Finset.univ \ ·) hEq]
    exact Finset.sum_congr rfl fun W _ => by rw [hTwice, hpq]

/--
On a finite ground set, the normal polymatroids are the conic
combinations `∑ W ∈ S, c W * t_W` of hitting functions.
-/
public theorem isNormal_iff_hitting [Finite V] {h : Polymatroid V} :
    h.IsNormal ↔ ∃ (S : Finset (Finset V)) (c : Finset V → ℝ) (hc : ∀ W ∈ S, 0 ≤ c W),
      h = conic S c hc hitting := by
  cases nonempty_fintype V
  constructor
  · rintro ⟨S, c, hc, rfl⟩
    refine conic_compl (fun W => ?_) S c hc
    rw [hitting_eq_step, Finset.sdiff_sdiff_eq_self (Finset.subset_univ W)]
  · rintro ⟨S, c, hc, rfl⟩
    exact conic_compl hitting_eq_step S c hc

------------------------------------------------------------
-- Separations
------------------------------------------------------------

/--
The uniform polymatroid `X ↦ min |X| k`. It is the rank
function of the uniform matroid of rank `k`.
-/
@[expose] public def uniform (k : ℕ) : Polymatroid V where
  toFun X := (min X.card k : ℕ)
  map_empty := by rw [Finset.card_empty, Nat.zero_min, Nat.cast_zero]
  mono X Y hXY := Nat.cast_le.mpr (min_le_min_right k (Finset.card_le_card hXY))
  submodular X Y := by
    have hSum := Finset.card_union_add_card_inter X Y
    have hX := Finset.card_le_card (Finset.subset_union_left (s₁ := X) (s₂ := Y))
    have hY := Finset.card_le_card (Finset.subset_union_right (s₁ := X) (s₂ := Y))
    rw [← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]
    omega

/-- The value of a uniform polymatroid. -/
public theorem uniform_apply (k : ℕ) (X : Finset V) :
    uniform k X = (min X.card k : ℕ) := by rfl

/--
Every normal polymatroid satisfies
`h(A ∪ B) + h(A ∪ C) + h(B ∪ C) ≤ h(A) + h(B) + h(C) + h(A ∪ B ∪ C)`.
-/
public theorem IsNormal.union_add_union_add_union_le {h : Polymatroid V} (hNorm : h.IsNormal)
    (A B C : Finset V) :
    h (A ∪ B) + h (A ∪ C) + h (B ∪ C) ≤ h A + h B + h C + h (A ∪ B ∪ C) := by
  obtain ⟨S, c, hc, rfl⟩ := hNorm
  simp only [conic_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun W hW => ?_
  have hStep : step W (A ∪ B) + step W (A ∪ C) + step W (B ∪ C) ≤
      step W A + step W B + step W C + step W (A ∪ B ∪ C) := by
    simp only [step_apply, Finset.union_subset_iff]
    by_cases hA : A ⊆ W <;> by_cases hB : B ⊆ W <;> by_cases hC : C ⊆ W <;>
      simp only [hA, hB, hC, and_true, and_false, if_true, if_false] <;> linarith
  linarith [mul_le_mul_of_nonneg_left hStep (hc W hW)]

/--
With at least three variables, some polymatroid is not normal.
The proof uses `X ↦ min |X| 2`.
-/
public theorem exists_not_isNormal [Fintype V] (hV : 3 ≤ Fintype.card V) :
    ∃ h : Polymatroid V, ¬ h.IsNormal := by
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := Fintype.two_lt_card_iff.mp hV
  refine ⟨uniform 2, fun hNorm => ?_⟩
  have hLe := hNorm.union_add_union_add_union_le {x} {y} {z}
  have hThree : ({x} ∪ {y} ∪ {z} : Finset V).card = 3 :=
    Finset.card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, by grind⟩
  have hPair {a b : V} (hab : a ≠ b) : ({a} ∪ {b} : Finset V).card = 2 :=
    Finset.card_pair hab
  simp only [uniform_apply, hThree, hPair hxy, hPair hxz, hPair hyz,
    Finset.card_singleton] at hLe
  norm_cast at hLe

/--
With at least two variables, some normal polymatroid is not
modular. The proof uses the step function of `∅`.
-/
public theorem exists_isNormal_not_isModular [Fintype V] (hV : 2 ≤ Fintype.card V) :
    ∃ h : Polymatroid V, h.IsNormal ∧ ¬ h.IsModular := by
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hV
  refine ⟨step ∅, isNormal_step ∅, ?_⟩
  rintro ⟨w, hw, hEq⟩
  have hOne {X : Finset V} (hX : X.Nonempty) : ∑ i ∈ X, w i = 1 := by
    rw [← modular_apply w hw, ← hEq, step_apply,
      if_neg fun hSub => hX.ne_empty (Finset.subset_empty.mp hSub)]
  have hPair := hOne (Finset.insert_nonempty x {y})
  have hx := hOne (Finset.singleton_nonempty x)
  have hy := hOne (Finset.singleton_nonempty y)
  rw [Finset.sum_pair hxy] at hPair
  rw [Finset.sum_singleton] at hx hy
  linarith

end Polymatroid
