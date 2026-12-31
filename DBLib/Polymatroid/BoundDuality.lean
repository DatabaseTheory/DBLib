/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.Bound
public import Mathlib.Data.Fintype.BigOperators
import DBLib.Polymatroid.Farkas
import DBLib.Polymatroid.Shearer
import DBLib.Polymatroid.Instances
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
Duality for the polymatroid bound. Each dual solution gives a weighted
Shannon-flow inequality and hence an upper bound. For a finite bound,
Farkas' lemma gives both a maximizing polymatroid and dual coefficients
of the same cost. For an infinite bound the dual is infeasible.

Key declarations:

* `Polymatroid.IsBoundDual`
* `Polymatroid.bound_duality`
* `Polymatroid.dualValues_eq_empty_iff`
* `Polymatroid.exists_optimal_target_weights`
* `Polymatroid.bound_eq_min_fractionalCoverOn`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

/-- A dual solution for the polymatroid bound. Weights index occurrences in the
two lists, so constraints on the same term may have different bounds. -/
public structure IsBoundDual (dc : List (DegreeConstraint V)) (targets : List (Finset V))
    (lam : Fin targets.length → ℝ) (w : Fin dc.length → ℝ) : Prop where
  /-- Target weights are nonnegative. -/
  target_nonneg : ∀ j, 0 ≤ lam j
  /-- Target weights sum to one. -/
  target_sum : ∑ j, lam j = 1
  /-- Degree constraint weights are nonnegative. -/
  cond_nonneg : ∀ i, 0 ≤ w i
  /-- The weighted inequality holds for every polymatroid. -/
  le : ∀ h : Polymatroid V, ∑ j, lam j * h (targets.get j) ≤
    ∑ i, w i * (dc.get i).toCondTerm.value h

/-- Costs of all feasible dual solutions. -/
@[expose] public def dualValues (dc : List (DegreeConstraint V))
    (targets : List (Finset V)) : Set ℝ :=
  {z | ∃ lam w, IsBoundDual dc targets lam w ∧ ∑ i, w i * (dc.get i).bound = z}

/-- Values of a fixed weighted sum of the targets over all feasible polymatroids. -/
@[expose] public def weightedValues (dc : List (DegreeConstraint V))
    (targets : List (Finset V)) (lam : Fin targets.length → ℝ) : Set ℝ :=
  {z | ∃ h : Polymatroid V, h.Satisfies dc ∧ ∑ j, lam j * h (targets.get j) = z}

private theorem le_weighted_sum {targets : List (Finset V)} {lam : Fin targets.length → ℝ}
    (hl : ∀ j, 0 ≤ lam j) (hsum : ∑ j, lam j = 1)
    {h : Polymatroid V} {t : ℝ} (hb : ∀ B ∈ targets, t ≤ h B) :
    t ≤ ∑ j, lam j * h (targets.get j) := by
  calc
    t = ∑ j, lam j * t := by rw [← Finset.sum_mul, hsum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hb _ (targets.get_mem j)) (hl j)

private theorem IsBoundDual.weighted_sum_le {dc : List (DegreeConstraint V)}
    {targets : List (Finset V)} {lam : Fin targets.length → ℝ} {w : Fin dc.length → ℝ}
    (hd : IsBoundDual dc targets lam w) {h : Polymatroid V} (hs : h.Satisfies dc) :
    ∑ j, lam j * h (targets.get j) ≤ ∑ i, w i * (dc.get i).bound :=
  (hd.le h).trans (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hs _ (dc.get_mem i)) (hd.cond_nonneg i))

/-- Weak duality. A feasible dual solution bounds every feasible primal value. -/
public theorem primal_le_dual {dc : List (DegreeConstraint V)} {targets : List (Finset V)}
    {t z : ℝ} (ht : t ∈ primalValues dc targets) (hz : z ∈ dualValues dc targets) :
    t ≤ z := by
  obtain ⟨h, hs, hb⟩ := ht
  obtain ⟨lam, w, hd, rfl⟩ := hz
  exact (le_weighted_sum hd.target_nonneg hd.target_sum hb).trans (hd.weighted_sum_le hs)

/- Maximize t on the slice r = 1 of a polyhedral cone. Farkas first shows
that the supremum is attained, then expresses the optimal inequality
M r - t ≥ 0 as a nonnegative combination of the defining inequalities. -/
private theorem slice_optimum {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    (a : ι → E →ₗ[ℝ] ℝ) (r t : E →ₗ[ℝ] ℝ) (hr : ∀ x, (∀ i, 0 ≤ a i x) → 0 ≤ r x)
    {s : Set ℝ} (hs : ∀ y, y ∈ s ↔ ∃ x, (∀ i, 0 ≤ a i x) ∧ r x = 1 ∧ t x = y)
    (hne : s.Nonempty) (hb : BddAbove s) :
    ∃ M, IsGreatest s M ∧ ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧
      ∀ x, M * r x - t x = ∑ i, w i * a i x := by
  let M := sSup s
  have scale (x : E) (hx : ∀ i, 0 ≤ a i x) (hp : 0 < r x) : t x / r x ∈ s := by
    refine (hs _).2 ⟨(r x)⁻¹ • x, fun i => ?_, ?_, ?_⟩
    · rw [map_smul, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.mpr hp.le) (hx i)
    · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hp.ne']
    · rw [map_smul, smul_eq_mul, div_eq_inv_mul]
  have attained : M ∈ s := by
    by_contra hn
    -- Adding t ≥ M r would force r ≤ 0. Its multiplier then gives a uniform gap below M.
    let rows : Option ι → E →ₗ[ℝ] ℝ := fun i => i.elim (t - M • r) a
    obtain ⟨u, hu, he⟩ := farkas Finset.univ rows (-r) (by
      intro x hx
      rw [LinearMap.neg_apply, neg_nonneg]
      by_contra! hp
      have ha (i : ι) : 0 ≤ a i x := hx (some i) (Finset.mem_univ _)
      have ht : 0 ≤ t x - M * r x := hx none (Finset.mem_univ _)
      have hy := scale x ha hp
      have heq : t x / r x = M := le_antisymm (le_csSup hb hy)
        ((le_div_iff₀ hp).2 (sub_nonneg.mp ht))
      exact hn (heq ▸ hy))
    have gap (y : ℝ) (hy : y ∈ s) : u none * (y - M) ≤ -1 := by
      obtain ⟨x, hx, h1, rfl⟩ := (hs y).1 hy
      have eq := he x
      rw [LinearMap.neg_apply, h1, Fintype.sum_option] at eq
      have hsum : 0 ≤ ∑ i, u (some i) * rows (some i) x :=
        Finset.sum_nonneg fun i _ => mul_nonneg (hu _ (Finset.mem_univ _)) (hx i)
      have heq : rows none x = t x - M := by
        change t x - M * r x = _
        rw [h1, mul_one]
      rw [heq] at eq
      linarith
    have hpos : 0 < u none := by
      obtain ⟨y, hy⟩ := hne
      exact lt_of_le_of_ne (hu _ (Finset.mem_univ _)) fun heq => by
        have := gap y hy
        rw [← heq, zero_mul] at this
        linarith
    have hlt : M - 1 / u none < M := sub_lt_self _ (one_div_pos.mpr hpos)
    obtain ⟨y, hy, hgt⟩ := exists_lt_of_lt_csSup hne hlt
    have hlt' := (lt_div_iff₀ hpos).mp (show M - y < 1 / u none by linarith)
    linarith [gap y hy]
  obtain ⟨x₀, h₀, hr₀, ht₀⟩ := (hs M).1 attained
  obtain ⟨w, hw, he⟩ := farkas Finset.univ a (M • r - t) (by
    intro x hx
    have ha (i) := hx i (Finset.mem_univ _)
    change 0 ≤ M * r x - t x
    apply sub_nonneg.mpr
    rcases (hr x ha).eq_or_lt with heq | hp
    · -- At r = 0, add a maximizing point to return to the slice r = 1.
      have hsum : ∀ i, 0 ≤ a i (x + x₀) := fun i => by
        rw [map_add]
        exact add_nonneg (ha i) (h₀ i)
      have h1 : r (x + x₀) = 1 := by rw [map_add, hr₀, ← heq, zero_add]
      have h : t (x + x₀) / r (x + x₀) ≤ M :=
        le_csSup hb (scale _ hsum (by rw [h1]; exact zero_lt_one))
      rw [h1, div_one, map_add, ht₀] at h
      rw [← heq, mul_zero]
      linarith
    · exact (div_le_iff₀ hp).mp (le_csSup hb (scale x ha hp)))
  exact ⟨M, ⟨attained, fun _ h => le_csSup hb h⟩, w, fun i => hw i (Finset.mem_univ _), he⟩

------------------------------------------------------------
-- Homogeneous linear constraints
------------------------------------------------------------

noncomputable section

/- The coordinates are (r, t, g). On the slice r = 1, t is a common lower
bound on the target values of h(X) = g(X) - g(∅). -/
private abbrev Point (V : Type*) := ℝ × ℝ × (Finset V → ℝ)

private def scaleCoord : Point V →ₗ[ℝ] ℝ := LinearMap.fst _ _ _

private def objective : Point V →ₗ[ℝ] ℝ :=
  (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)

private def rankCoord (X : Finset V) : Point V →ₗ[ℝ] ℝ :=
  let g : Point V →ₗ[ℝ] (Finset V → ℝ) := (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)
  let e : Finset V → (Finset V → ℝ) →ₗ[ℝ] ℝ := fun Y => LinearMap.proj Y
  (e X - e ∅).comp g

private theorem rankCoord_apply (r t : ℝ) (h : Polymatroid V) (X : Finset V) :
    rankCoord X (r, t, h.toFun) = h X := by
  change h X - h ∅ = _
  rw [h.map_empty, sub_zero]

private abbrev ConeRow (V : Type*) :=
  Option ((Finset V × Finset V) ⊕ (Finset V × Finset V))

/- Apart from r ≥ 0, these rows express monotonicity and submodularity. -/
private def coneRow : ConeRow V → Point V →ₗ[ℝ] ℝ
  | none => scaleCoord
  | some (.inl (X, Y)) => rankCoord (X ∪ Y) - rankCoord X
  | some (.inr (X, Y)) =>
    rankCoord X + rankCoord Y - rankCoord (X ∪ Y) - rankCoord (X ∩ Y)

private theorem coneRow_nonneg (r t : ℝ) (hr : 0 ≤ r) (h : Polymatroid V) :
    ∀ i, 0 ≤ coneRow i (r, t, h.toFun) := by
  rintro (_ | (⟨X, Y⟩ | ⟨X, Y⟩))
  · exact hr
  · rw [coneRow, LinearMap.sub_apply, rankCoord_apply, rankCoord_apply]
    exact sub_nonneg.mpr (h.mono Finset.subset_union_left)
  · simp only [coneRow, LinearMap.sub_apply, LinearMap.add_apply, rankCoord_apply]
    linarith [h.submodular X Y]

variable (dc : List (DegreeConstraint V)) (targets : List (Finset V))

private def row : Fin targets.length ⊕ Fin dc.length ⊕ ConeRow V → Point V →ₗ[ℝ] ℝ
  | .inl j => rankCoord (targets.get j) - objective
  | .inr (.inl i) =>
    let d := dc.get i
    d.bound • scaleCoord - (rankCoord (d.given ∪ d.target) - rankCoord d.given)
  | .inr (.inr i) => coneRow i

private theorem primal_iff (y : ℝ) :
    y ∈ primalValues dc targets ↔ ∃ x : Point V,
      (∀ i, 0 ≤ row dc targets i x) ∧ scaleCoord x = 1 ∧ objective x = y := by
  constructor
  · rintro ⟨h, hs, ht⟩
    refine ⟨(1, y, h.toFun), ?_, rfl, rfl⟩
    rintro (j | i | i)
    · rw [row, LinearMap.sub_apply, rankCoord_apply]
      exact sub_nonneg.mpr (ht _ (targets.get_mem j))
    · simp only [row, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, rankCoord_apply]
      change 0 ≤ (dc.get i).bound * 1 - _
      rw [mul_one]
      exact sub_nonneg.mpr (hs _ (dc.get_mem i))
    · exact coneRow_nonneg 1 y zero_le_one h i
  · rintro ⟨x, hx, hr, rfl⟩
    let h : Polymatroid V := {
      toFun := fun X => rankCoord X x
      map_empty := sub_self _
      mono := by
        intro X Y hXY
        have hle := hx (.inr (.inr (some (.inl (X, Y)))))
        change 0 ≤ rankCoord (X ∪ Y) x - rankCoord X x at hle
        rw [Finset.union_eq_right.mpr hXY] at hle
        exact sub_nonneg.mp hle
      submodular := by
        intro X Y
        have hle := hx (.inr (.inr (some (.inr (X, Y)))))
        simp only [row, coneRow, LinearMap.sub_apply, LinearMap.add_apply] at hle
        linarith }
    refine ⟨h, ?_, ?_⟩
    · intro d hd
      obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
      have hle := hx (.inr (.inl i))
      simp only [row, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hr, mul_one] at hle
      exact sub_nonneg.mp hle
    · intro B hB
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hB
      exact sub_nonneg.mp (hx (.inl j))

/- Drop the nonnegative cone terms from the Farkas identity. Varying t forces
the target weights to sum to one. Setting r = 0 gives the Shannon-flow inequality,
and setting r = 1 with h = 0 bounds the cost. -/
private theorem extract_dual [Fintype V] (M : ℝ)
    (u : Fin targets.length ⊕ Fin dc.length ⊕ ConeRow V → ℝ) (hu : ∀ i, 0 ≤ u i)
    (he : ∀ x, M * scaleCoord x - objective x = ∑ i, u i * row dc targets i x) :
    ∃ z ∈ dualValues dc targets, z ≤ M := by
  let lam := fun j => u (.inl j)
  let w := fun i => u (.inr (.inl i))
  have key (r t : ℝ) (hr : 0 ≤ r) (h : Polymatroid V) :
      (∑ j, lam j * (h (targets.get j) - t)) +
        (∑ i, w i * ((dc.get i).bound * r - (dc.get i).toCondTerm.value h)) ≤ M * r - t := by
    have eq := he (r, t, h.toFun)
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at eq
    have hcone : 0 ≤ ∑ i, u (.inr (.inr i)) * coneRow i (r, t, h.toFun) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hu _) (coneRow_nonneg r t hr h i)
    simp only [row, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, rankCoord_apply] at eq
    change _ ≤ M * scaleCoord (r, t, h.toFun) - objective (r, t, h.toFun)
    rw [eq]
    exact add_le_add_right (le_add_of_nonneg_right hcone) _
  refine ⟨∑ i, w i * (dc.get i).bound, ⟨lam, w, ⟨fun j => hu _, ?_, fun i => hu _, ?_⟩, rfl⟩, ?_⟩
  · have hp := key 0 1 le_rfl 0
    have hn := key 0 (-1) le_rfl 0
    simp only [CondTerm.value, cond, zero_apply, sub_self, mul_zero, Finset.sum_const_zero,
      add_zero, zero_sub, mul_neg, mul_one, Finset.sum_neg_distrib, neg_neg] at hp hn
    linarith
  · intro h
    have hi := key 0 0 le_rfl h
    simp only [sub_zero, mul_zero, zero_sub, mul_neg, Finset.sum_neg_distrib] at hi
    exact sub_nonpos.mp (by rw [sub_eq_add_neg]; exact hi)
  · simpa [CondTerm.value, cond, zero_apply] using key 1 0 zero_le_one 0

/-- If the polymatroid bound is infinite, every normalized nonnegative weighted
sum of the targets is unbounded on the feasible polymatroids. -/
public theorem weightedValues_unbounded (hb : ¬ HasFiniteBound dc targets)
    (lam : Fin targets.length → ℝ) (hl : ∀ j, 0 ≤ lam j) (hsum : ∑ j, lam j = 1) :
    ¬ BddAbove (weightedValues dc targets lam) := by
  rintro ⟨M, hM⟩
  apply hb
  refine ⟨M, ?_⟩
  rintro t ⟨h, hs, ht⟩
  exact (le_weighted_sum hl hsum ht).trans (hM ⟨h, hs, rfl⟩)

variable [Finite V]

/-- Strong duality for the polymatroid bound. If the bound is finite, the primal
maximum and the dual minimum are both attained and equal. -/
public theorem bound_duality (hb : HasFiniteBound dc targets) :
    ∃ M, IsGreatest (primalValues dc targets) M ∧ IsLeast (dualValues dc targets) M := by
  let := Fintype.ofFinite V
  have hne : (primalValues dc targets).Nonempty := by
    refine ⟨0, 0, ?_, fun _ _ => le_rfl⟩
    intro d _
    simpa [cond, zero_apply] using d.nonneg
  obtain ⟨M, hp, u, hu, he⟩ := slice_optimum (row dc targets) scaleCoord objective
    (fun _ hx => hx (.inr (.inr none))) (primal_iff dc targets) hne hb
  obtain ⟨z, hz, hle⟩ := extract_dual dc targets M u hu he
  have heq := le_antisymm hle (primal_le_dual hp.1 hz)
  exact ⟨M, hp, heq ▸ hz, fun _ h => primal_le_dual hp.1 h⟩

/-- The dual has no feasible solution exactly when the polymatroid bound is infinite. -/
public theorem dualValues_eq_empty_iff :
    dualValues dc targets = ∅ ↔ ¬ HasFiniteBound dc targets := by
  constructor
  · intro he hb
    obtain ⟨M, _, hd⟩ := bound_duality dc targets hb
    exact Set.notMem_empty M (he ▸ hd.1)
  · intro hn
    exact Set.eq_empty_of_forall_notMem fun z hz =>
      hn ⟨z, fun _ ht => primal_le_dual ht hz⟩

/-- When the bound is finite, take the target weights from an optimal dual solution.
A primal maximizer also maximizes this weighted sum, with the same value. -/
public theorem exists_optimal_target_weights (hb : HasFiniteBound dc targets) :
    ∃ lam : Fin targets.length → ℝ, (∀ j, 0 ≤ lam j) ∧ (∑ j, lam j = 1) ∧
      ∃ M, IsGreatest (primalValues dc targets) M ∧
        IsGreatest (weightedValues dc targets lam) M := by
  obtain ⟨M, hp, hd⟩ := bound_duality dc targets hb
  obtain ⟨lam, w, hw, rfl⟩ := hd.1
  refine ⟨lam, hw.target_nonneg, hw.target_sum, _, hp, ?_, ?_⟩
  · obtain ⟨h, hs, ht⟩ := hp.1
    exact ⟨h, hs, le_antisymm (hw.weighted_sum_le hs)
      (le_weighted_sum hw.target_nonneg hw.target_sum ht)⟩
  · rintro _ ⟨h, hs, rfl⟩
    exact hw.weighted_sum_le hs

end

------------------------------------------------------------
-- Unconditional constraints and a single target
------------------------------------------------------------

variable (dc : List (DegreeConstraint V))

/-- Costs of fractional covers of B by the edges `Yᵢ`. Each occurrence has its
own weight and cost, even when edges repeat. -/
@[expose] public def fractionalCoverCostsOn (B : Finset V) : Set ℝ :=
  {z | ∃ w : Fin dc.length → ℝ, (∀ i, 0 ≤ w i) ∧
    (∀ v ∈ B, 1 ≤ ∑ i with v ∈ (dc.get i).target, w i) ∧ ∑ i, w i * (dc.get i).bound = z}

/-- Costs of fractional edge covers of the whole ground set. -/
@[expose] public def fractionalCoverCosts : Set ℝ :=
  {z | ∃ w : Fin dc.length → ℝ, (∀ i, 0 ≤ w i) ∧
    (∀ v : V, 1 ≤ ∑ i with v ∈ (dc.get i).target, w i) ∧ ∑ i, w i * (dc.get i).bound = z}

/- Group repeated edges for Shearer's lemma, keeping their costs separate. -/
private theorem cover_iff [Fintype V] {ι : Type*} [Fintype ι] (Y : ι → Finset V)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∀ h : Polymatroid V, h Finset.univ ≤ ∑ i, w i * h (Y i)) ↔
    ∀ v : V, 1 ≤ ∑ i with v ∈ Y i, w i := by
  let W := fun F : Finset V => ∑ i with Y i = F, w i
  have hW (F) : 0 ≤ W F := Finset.sum_nonneg fun i _ => hw i
  have group (h : Polymatroid V) : ∑ F, W F * h F = ∑ i, w i * h (Y i) := by
    simp only [W, Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp
  simp only [← group]
  rw [shearer hW, IsFractionalEdgeCover]
  apply forall_congr'
  intro v
  have he : ∑ F with v ∈ F, W F = ∑ i with v ∈ Y i, w i := by
    simp only [W, Finset.sum_filter (fun i => Y i = _)]
    rw [Finset.sum_comm]
    simp [Finset.sum_filter]
  rw [he]

/- Apply Shearer's lemma on B to the edges Yᵢ ∩ B. For necessity, test
the inequality on the Dirac polymatroid of each variable in B. -/
private theorem cover_iff_on (B : Finset V) {w : Fin dc.length → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (∀ h : Polymatroid V, h B ≤ ∑ i, w i * h (dc.get i).target) ↔
    ∀ v ∈ B, 1 ≤ ∑ i with v ∈ (dc.get i).target, w i := by
  constructor
  · intro hle v hv
    simpa only [dirac_apply, hv, ite_true, mul_ite, mul_one, mul_zero, Finset.sum_filter]
      using hle (dirac v)
  · intro hc h
    let Y := fun i => (dc.get i).target.subtype (· ∈ B)
    let e := Function.Embedding.subtype (· ∈ B)
    let g : Polymatroid B := {
      toFun := fun S => h (S.map e)
      map_empty := by simp [h.map_empty]
      mono := fun _ _ hst => h.mono (Finset.map_subset_map.mpr hst)
      submodular := fun S T => by
        rw [Finset.map_union, Finset.map_inter]
        exact h.submodular _ _ }
    have hc' (v : B) : 1 ≤ ∑ i with v ∈ Y i, w i := by
      simpa only [Y, Finset.mem_subtype] using hc v v.property
    have hle := (cover_iff Y hw).2 hc' g
    have hg : g Finset.univ = h B := by
      change h (Finset.univ.map e) = _
      rw [Finset.univ_eq_attach, Finset.attach_map_val]
    rw [← hg]
    refine hle.trans (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h.mono ?_) (hw i))
    rw [Finset.subtype_map]
    exact Finset.filter_subset _ _

/-- With unconditional constraints the dual only has to cover variables in B. -/
public theorem dualValues_eq_fractionalCoverCostsOn (B : Finset V) (hx : ∀ d ∈ dc, d.given = ∅) :
    dualValues dc [B] = fractionalCoverCostsOn dc B := by
  have he (h : Polymatroid V) (i : Fin dc.length) :
      (dc.get i).toCondTerm.value h = h (dc.get i).target := by
    rw [CondTerm.value, hx _ (dc.get_mem i), h.cond_empty]
  ext z
  constructor
  · rintro ⟨lam, w, hd, rfl⟩
    refine ⟨w, hd.cond_nonneg, (cover_iff_on dc B hd.cond_nonneg).1 fun h => ?_, rfl⟩
    have ht : lam 0 = 1 := by simpa using hd.target_sum
    have hle := hd.le h
    simp only [he] at hle
    simpa [ht] using hle
  · rintro ⟨w, hw, hc, rfl⟩
    refine ⟨fun _ => 1, w, ⟨fun _ => zero_le_one, by simp, hw, fun h => ?_⟩, rfl⟩
    simp only [he]
    simpa using (cover_iff_on dc B hw).2 hc h

/-- With unconditional constraints covering B, the maximum feasible h(B)
equals the minimum cost of a fractional cover of B. -/
public theorem bound_eq_min_fractionalCoverOn [Finite V] (B : Finset V)
    (hx : ∀ d ∈ dc, d.given = ∅)
    (hc : ∀ v ∈ B, ∃ d ∈ dc, v ∈ d.target) :
    ∃ M, IsGreatest {z | ∃ h : Polymatroid V, h.Satisfies dc ∧ h B = z} M ∧
      IsLeast (fractionalCoverCostsOn dc B) M := by
  let := Fintype.ofFinite V
  have hb : HasFiniteBound dc [B] := by
    refine (hasFiniteBound_iff dc _).2 ⟨B, by simp, ?_⟩
    intro v hvB
    obtain ⟨d, hd, hv⟩ := hc v hvB
    exact (emptyClosure_isLeast dc).1 d hd (by rw [hx d hd]; exact Finset.empty_subset _) hv
  obtain ⟨M, hp, hd⟩ := bound_duality dc _ hb
  rw [dualValues_eq_fractionalCoverCostsOn dc B hx] at hd
  have upper (h : Polymatroid V) (hs : h.Satisfies dc) : h B ≤ M :=
    hp.2 ⟨h, hs, by simp⟩
  obtain ⟨h, hs, ht⟩ := hp.1
  refine ⟨M, ⟨⟨h, hs, le_antisymm (upper h hs) (ht _ (by simp))⟩, ?_⟩, hd⟩
  rintro _ ⟨g, hg, rfl⟩
  exact upper g hg

/-- A variable in B that occurs in no edge makes the bound unbounded. -/
public theorem unbounded_of_uncovered_mem [Finite V] {B : Finset V} {v : V} (hB : v ∈ B)
    (hv : ∀ d ∈ dc, v ∉ d.target) : ¬ HasFiniteBound dc [B] := by
  let := Fintype.ofFinite V
  have hs : emptyClosure dc ⊆ Finset.univ.erase v := by
    apply (emptyClosure_isLeast dc).2
    intro d hd _ u hu
    exact Finset.mem_erase.mpr ⟨fun he => hv d hd (he ▸ hu), Finset.mem_univ _⟩
  rw [hasFiniteBound_iff]
  rintro ⟨Z, hZ, hb⟩
  obtain rfl := List.mem_singleton.mp hZ
  exact Finset.notMem_erase _ _ (hs (hb hB))

variable [Fintype V]

/-- For the sole target V and unconditional constraints, the feasible dual
costs are exactly the costs of fractional edge covers. -/
public theorem dualValues_eq_fractionalCoverCosts (hx : ∀ d ∈ dc, d.given = ∅) :
    dualValues dc [Finset.univ] = fractionalCoverCosts dc := by
  simpa only [fractionalCoverCostsOn, fractionalCoverCosts, Finset.mem_univ, forall_const]
    using dualValues_eq_fractionalCoverCostsOn dc Finset.univ hx

/-- With unconditional constraints covering V, the maximum feasible h(V)
equals the minimum cost of a fractional edge cover. -/
public theorem bound_eq_min_fractionalCover (hx : ∀ d ∈ dc, d.given = ∅)
    (hc : ∀ v : V, ∃ d ∈ dc, v ∈ d.target) :
    ∃ M, IsGreatest {z | ∃ h : Polymatroid V, h.Satisfies dc ∧ h Finset.univ = z} M ∧
      IsLeast (fractionalCoverCosts dc) M := by
  simpa only [fractionalCoverCostsOn, fractionalCoverCosts, Finset.mem_univ, forall_const]
    using bound_eq_min_fractionalCoverOn dc Finset.univ hx (fun v _ => hc v)

/-- If a variable occurs in no edge, the value of the whole ground set is unbounded. -/
public theorem unbounded_of_uncovered (v : V) (hv : ∀ d ∈ dc, v ∉ d.target) :
    ¬ HasFiniteBound dc [Finset.univ] := by
  exact unbounded_of_uncovered_mem dc (Finset.mem_univ v) hv

end Polymatroid
