/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.Bound
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Symmetrization converts a maximum average into a polymatroid bound. Make one
copy of the variables per target. Each new target visits all the copies,
taking a different original target in each, in cyclic order.

Dividing each degree bound by the number of copies gives the average.
Leaving the bounds unchanged gives the sum, which preserves integer bounds
in reductions. Both statements compare feasible thresholds, so they also
apply to unbounded objectives.

Key declarations:

* `Polymatroid.Symmetrization.constraints`
* `Polymatroid.Symmetrization.targets`
* `Polymatroid.Symmetrization.mem_primalValues_iff`
* `Polymatroid.Symmetrization.average`
-/

namespace Polymatroid.Symmetrization

open Finset

variable {V : Type*} {k : ℕ}

private def tag (j : Fin k) : V ↪ Fin k × V := Function.Embedding.sectR j V

private theorem tag_apply (j : Fin k) (v : V) : tag j v = (j, v) := rfl

private noncomputable def copyRow (r : ℕ) (j : Fin k) (d : DegreeConstraint V) :
    DegreeConstraint (Fin k × V) :=
  ⟨⟨d.given.map (tag j), d.target.map (tag j)⟩, d.bound / r,
    div_nonneg d.nonneg (Nat.cast_nonneg _)⟩

/-- Make `k` disjoint copies, dividing every bound by `r`. Use `r = k` for
the average and `r = 1` for the sum. -/
public noncomputable def constraints (k r : ℕ) (dc : List (DegreeConstraint V)) :=
  (List.finRange k).flatMap fun j => dc.map (copyRow r j)

/-- Each copy contains exactly as many constraints as the original instance. -/
public theorem constraints_length (r : ℕ) (dc : List (DegreeConstraint V)) :
    (constraints k r dc).length = k * dc.length := by
  simp [constraints, List.length_flatMap]

/-- Copying a row preserves the size of its conditioning set. -/
public theorem row_spec {r : ℕ} {dc : List (DegreeConstraint V)} {d}
    (hd : d ∈ constraints k r dc) :
    ∃ e ∈ dc, d.given.card = e.given.card ∧ d.bound = e.bound / r := by
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
  exact ⟨e, he, card_map _, rfl⟩

variable [DecidableEq V]

/-- Target `i` takes target `i + j` in copy `j`, with indices modulo `k`. -/
public def target (B : Fin k → Finset V) (i : Fin k) :=
  univ.biUnion fun j : Fin k => (B (i + j)).map (tag j)

/-- All cyclic shifts, one for each occurrence in the original target list. -/
@[expose] public def targets (B : Fin k → Finset V) := List.ofFn (target B)

/-- Membership in a cyclically shifted target, read in one copy. -/
public theorem mem_target (B : Fin k → Finset V) (i j : Fin k) (v : V) :
    (j, v) ∈ target B i ↔ v ∈ B (i + j) := by
  simp [target, tag_apply]

private def slice (j : Fin k) (X : Finset (Fin k × V)) :=
  (X.filter fun p => p.1 = j).image Prod.snd

private theorem mem_slice (j : Fin k) (X : Finset (Fin k × V)) (v : V) :
    v ∈ slice j X ↔ (j, v) ∈ X := by
  simp [slice]

private noncomputable def directSum (k r : ℕ) (h : Polymatroid V) : Polymatroid (Fin k × V) where
  toFun X := (∑ j, h (slice j X)) / r
  map_empty := by simp [slice, h.map_empty]
  mono X Y hxy := by
    refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => h.mono ?_) (Nat.cast_nonneg _)
    intro v hv
    exact (mem_slice _ _ _).mpr (hxy ((mem_slice _ _ _).mp hv))
  submodular X Y := by
    rw [← add_div, ← add_div, ← sum_add_distrib, ← sum_add_distrib]
    refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
    have hu : slice j (X ∪ Y) = slice j X ∪ slice j Y := by ext; simp [mem_slice]
    have hi : slice j (X ∩ Y) = slice j X ∩ slice j Y := by ext; simp [mem_slice]
    rw [hu, hi]
    exact h.submodular _ _

private theorem directSum_copy (r : ℕ) (h : Polymatroid V) (j : Fin k) (S : Finset V) :
    directSum k r h (S.map (tag j)) = h S / r := by
  have hs (i : Fin k) : slice i (S.map (tag j)) = if j = i then S else ∅ := by
    ext v
    by_cases he : j = i <;> simp [mem_slice, tag_apply, he]
  simp [directSum, hs, apply_ite h.toFun, h.map_empty]

private theorem directSum_feasible {dc : List (DegreeConstraint V)} {h : Polymatroid V}
    (hs : h.Satisfies dc) (k r : ℕ) :
    (directSum k r h).Satisfies (constraints k r dc) := by
  intro d hd
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hj
  simp only [copyRow, cond, ← map_union, directSum_copy, ← sub_div]
  exact div_le_div_of_nonneg_right (hs e he) (Nat.cast_nonneg _)

private noncomputable def restrict (r : ℕ) (h : Polymatroid (Fin k × V)) (j : Fin k) :
    Polymatroid V where
  toFun X := h (X.map (tag j)) * r
  map_empty := by rw [Finset.map_empty, h.map_empty, zero_mul]
  mono _ _ hxy := mul_le_mul_of_nonneg_right (h.mono (map_subset_map.mpr hxy)) (Nat.cast_nonneg _)
  submodular X Y := by
    rw [map_union, map_inter, ← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (h.submodular _ _) (Nat.cast_nonneg _)

private theorem restrict_feasible {r : ℕ} [NeZero r] {dc : List (DegreeConstraint V)}
    {h : Polymatroid (Fin k × V)} (hs : h.Satisfies (constraints k r dc)) (j : Fin k) :
    (restrict r h j).Satisfies dc := by
  intro e he
  have hc := hs (copyRow r j e) (List.mem_flatMap.mpr
    ⟨j, List.mem_finRange j, List.mem_map.mpr ⟨e, he, rfl⟩⟩)
  simp only [restrict, cond, map_union, ← sub_mul]
  exact (le_div_iff₀ (Nat.cast_pos.mpr (NeZero.pos r))).mp hc

/- Subadditivity bounds the value of a new target by the sum of its pieces. -/
private theorem union_le (h : Polymatroid V) (X : Fin k → Finset V) (S : Finset (Fin k)) :
    h (S.biUnion X) ≤ ∑ i ∈ S, h (X i) := by
  induction S using Finset.induction_on with
  | empty => simp [h.map_empty]
  | @insert i S hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (h.subadditive _ _).trans (add_le_add le_rfl ih)

variable [NeZero k]

/- Each column of the cyclic arrangement contains every original target once.
At least one copy therefore has total target value at least the common threshold. -/
private theorem good_copy (B : Fin k → Finset V) (h : Polymatroid (Fin k × V)) {t : ℝ}
    (ht : ∀ X ∈ targets B, t ≤ h X) :
    ∃ j : Fin k, t ≤ ∑ i, h ((B i).map (tag j)) := by
  have bound : ∑ _ : Fin k, t ≤ ∑ j : Fin k, ∑ i, h ((B i).map (tag j)) := by
    calc
      _ ≤ ∑ i : Fin k, ∑ j : Fin k, h ((B (i + j)).map (tag j)) := by
        refine sum_le_sum fun i _ => ?_
        exact (ht _ (List.mem_ofFn.mpr ⟨i, rfl⟩)).trans (union_le h _ univ)
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun j _ =>
          Equiv.sum_comp (Equiv.addRight j) (fun i => h ((B i).map (tag j)))
  obtain ⟨j, _, hj⟩ := exists_le_of_sum_le univ_nonempty bound
  exact ⟨j, hj⟩

/-- Symmetrization with divisor `r`. The common thresholds for the cyclic targets
are exactly the lower bounds achieved by some feasible original target sum divided
by `r`. In particular `r = 1` preserves the original integer bounds. -/
public theorem mem_primalValues_iff (dc : List (DegreeConstraint V)) (B : Fin k → Finset V)
    (r : ℕ) [NeZero r] (t : ℝ) :
    t ∈ primalValues (constraints k r dc) (targets B) ↔
      ∃ h : Polymatroid V, h.Satisfies dc ∧ t ≤ (∑ i, h (B i)) / r := by
  constructor
  · rintro ⟨h, hs, ht⟩
    obtain ⟨j, hj⟩ := good_copy B h ht
    refine ⟨restrict r h j, restrict_feasible hs j, ?_⟩
    have hr : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
    simpa only [restrict, ← sum_mul, mul_div_cancel_right₀ _ hr] using hj
  · rintro ⟨h, hs, ht⟩
    refine ⟨directSum k r h, directSum_feasible hs k r, ?_⟩
    intro X hX
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
    have he (j : Fin k) : slice j (target B i) = B (i + j) := by
      ext v
      rw [mem_slice, mem_target]
    have hp : ∑ j, h (B (i + j)) = ∑ j, h (B j) :=
      Equiv.sum_comp (Equiv.addLeft i) (fun j => h (B j))
    simpa only [directSum, he, hp] using ht

/-- With one copy per target and each bound divided by `k`, maximizing the minimum
of the cyclic target values is equivalent to maximizing the original average.
This holds at every threshold, including when the objective is unbounded. -/
public theorem average (dc : List (DegreeConstraint V)) (B : Fin k → Finset V) (t : ℝ) :
    t ∈ primalValues (constraints k k dc) (targets B) ↔
      ∃ h : Polymatroid V, h.Satisfies dc ∧ t ≤ (∑ i, h (B i)) / k :=
  mem_primalValues_iff dc B k t

/-- The cyclic instance and the original sum divided by the chosen divisor
have the same attained maximum, whenever one exists. -/
public theorem optimum_iff (dc : List (DegreeConstraint V)) (B : Fin k → Finset V)
    (r : ℕ) [NeZero r] (M : ℝ) :
    IsGreatest (primalValues (constraints k r dc) (targets B)) M ↔
      IsGreatest {z : ℝ | ∃ h : Polymatroid V, h.Satisfies dc ∧ (∑ i, h (B i)) / r = z} M := by
  have mem := mem_primalValues_iff dc B r
  constructor
  · rintro ⟨hm, hu⟩
    obtain ⟨h, hs, hl⟩ := (mem M).mp hm
    refine ⟨⟨h, hs, le_antisymm (hu ((mem _).mpr ⟨h, hs, le_rfl⟩)) hl⟩, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact hu ((mem _).mpr ⟨g, hg, le_rfl⟩)
  · rintro ⟨⟨h, hs, rfl⟩, hu⟩
    refine ⟨(mem _).mpr ⟨h, hs, le_rfl⟩, ?_⟩
    intro t ht
    obtain ⟨g, hg, hl⟩ := (mem t).mp ht
    exact hl.trans (hu ⟨g, hg, rfl⟩)

end Polymatroid.Symmetrization
