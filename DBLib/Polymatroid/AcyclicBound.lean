/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.BoundDuality
public import DBLib.Polymatroid.Instances
import Mathlib.Data.Finset.Max

/-!
The polymatroid bound for acyclic degree constraints and the single
target V. Lovász modularization assigns each variable its marginal value
given its predecessors in a topological order. The resulting modular
polymatroid preserves the value of V and satisfies every constraint.
The bound therefore reduces to an LP with one weight per variable.

Key declarations:

* `Polymatroid.IsAcyclicDC`
* `Polymatroid.IsAcyclicDC.modularize`
* `Polymatroid.IsAcyclicDC.exists_modular_optimum`
* `Polymatroid.IsAcyclicDC.values_eq_modularValues`
-/

namespace Polymatroid

open Finset

variable {V : Type*} [DecidableEq V]

/-- Acyclic degree constraints admit an ordering in which each variable of
X precedes every variable of Y outside X, for each constraint h(Y | X) ≤ c. -/
@[expose] public def IsAcyclicDC (dc : List (DegreeConstraint V)) : Prop :=
  ∃ π : V ↪ ℕ, ∀ d ∈ dc, ∀ x ∈ d.given, ∀ y ∈ d.target \ d.given, π x < π y

/-- A modular conditional value sums exactly the weights outside the condition. -/
public theorem modular_cond (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) (Y X : Finset V) :
    (modular w hw).cond Y X = ∑ v ∈ Y \ X, w v := by
  rw [cond, modular_apply, modular_apply, ← sum_sdiff_eq_sub subset_union_left, union_sdiff_left]

/- Expand h(S | X) by adding S in the order π. -/
private theorem chain (h : Polymatroid V) (π : V ↪ ℕ) (X S : Finset V) :
    h.cond S X = ∑ v ∈ S, h.cond {v} (X ∪ S.filter fun u => π u < π v) := by
  induction S using Finset.induction_on_max_value π with
  | empty => simp [cond]
  | insert v S hv hmax ih =>
    have hlt (u) (hu : u ∈ S) : π u < π v :=
      (hmax u hu).lt_of_ne fun he => hv (π.injective he ▸ hu)
    rw [sum_insert hv, filter_insert, ite_eq_right (lt_irrefl _), filter_eq_self.mpr hlt]
    have he : (∑ x ∈ S, h.cond {x} (X ∪ (insert v S).filter fun u => π u < π x)) =
        h.cond S X := by
      rw [ih]
      refine sum_congr rfl fun x hx => ?_
      rw [filter_insert, ite_eq_right (not_lt.mpr (hmax x hx))]
    rw [he, cond, cond, cond, union_insert, union_singleton, sub_add_sub_cancel]

variable [Fintype V] {dc : List (DegreeConstraint V)}

/-- Lovász modularization along an acyclic order preserves the objective
h(V) of every feasible polymatroid, even when the bound is infinite. -/
public theorem IsAcyclicDC.modularize (ha : IsAcyclicDC dc) {h : Polymatroid V}
    (hh : h.Satisfies dc) :
    ∃ g : Polymatroid V, g.IsModular ∧ g.Satisfies dc ∧ g univ = h univ := by
  obtain ⟨π, hπ⟩ := ha
  let w := fun v => h.cond {v} (univ.filter fun u => π u < π v)
  have hw : ∀ v, 0 ≤ w v := fun _ => h.cond_nonneg _ _
  refine ⟨modular w hw, ⟨w, hw, rfl⟩, ?_, ?_⟩
  · intro d hd
    rw [modular_cond]
    apply le_trans _ (hh d hd)
    have he : h.cond d.target d.given = h.cond (d.target \ d.given) d.given := by
      rw [cond, cond, union_sdiff_self_eq_union]
    rw [he, chain h π]
    refine sum_le_sum fun v hv => h.cond_anti_mono _ ?_
    -- Every conditioning variable and every earlier new variable precedes v.
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _, (mem_union.mp hu).elim
      (fun hx => hπ d hd u hx v hv) (fun hy => (mem_filter.mp hy).2)⟩
  · simpa only [modular_apply, w, cond_empty, empty_union] using (chain h π ∅ univ).symm

/-- If the bound is finite, a feasible modular polymatroid attains it. -/
public theorem IsAcyclicDC.exists_modular_optimum (ha : IsAcyclicDC dc)
    (hb : HasFiniteBound dc [univ]) :
    ∃ g : Polymatroid V, g.IsModular ∧ g.Satisfies dc ∧
      IsGreatest (primalValues dc [univ]) (g univ) := by
  obtain ⟨M, hp, _⟩ := bound_duality dc [univ] hb
  obtain ⟨h, hh, ht⟩ := hp.1
  obtain ⟨g, hg, hs, he⟩ := ha.modularize hh
  have hM : h univ = M := le_antisymm (hp.2 ⟨h, hh, by simp⟩) (ht _ (by simp))
  exact ⟨g, hg, hs, by rw [he, hM]; exact hp⟩

/-- Objective values of the modular LP with one nonnegative weight per variable. -/
@[expose] public def modularValues (dc : List (DegreeConstraint V)) : Set ℝ :=
  {z | ∃ w : V → ℝ, (∀ v, 0 ≤ w v) ∧
    (∀ d ∈ dc, ∑ v ∈ d.target \ d.given, w v ≤ d.bound) ∧ ∑ v, w v = z}

/-- The acyclic instance and the modular LP attain exactly the same values of h(V).
In particular, one is unbounded if and only if the other is. -/
public theorem IsAcyclicDC.values_eq_modularValues (ha : IsAcyclicDC dc) :
    {z | ∃ h : Polymatroid V, h.Satisfies dc ∧ h univ = z} = modularValues dc := by
  ext z
  constructor
  · rintro ⟨h, hh, rfl⟩
    obtain ⟨g, ⟨w, hw, rfl⟩, hs, he⟩ := ha.modularize hh
    refine ⟨w, hw, fun d hd => ?_, he⟩
    rw [← modular_cond w hw]
    exact hs d hd
  · rintro ⟨w, hw, hs, rfl⟩
    refine ⟨modular w hw, ?_, rfl⟩
    intro d hd
    rw [modular_cond]
    exact hs d hd

end Polymatroid
