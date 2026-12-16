/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.QueryOptimization.CardinalityEstimation.DegreeConstraint
public import Mathlib.Data.EReal.Basic

/-!
The polymatroid bound of a family of targets under degree
constraints is the supremum, over polymatroids satisfying
the constraints, of the smallest value of a target:

  `sup_h min_{B ∈ targets} h(B)`.

One target is the setting of a conjunctive query. Several
targets are the setting of a disjunctive datalog rule. The
bound is on a logarithmic scale and is infinite when the
constraints do not limit the targets.

This file defines the bound and its order properties. It
does not relate the bound to sizes of query answers.

Key declarations:

* `Polymatroid.logBound`
* `Polymatroid.logBound_le`
-/

noncomputable section

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

/--
The logarithm of the polymatroid bound, as an extended
real. No targets at all give the value `⊤`.
-/
@[expose] public def logBound (targets : Finset (Finset V))
    (C : Set (DegreeConstraint V)) : EReal :=
  ⨆ (h : Polymatroid V) (_ : ∀ c ∈ C, h.Satisfies c), ⨅ B ∈ targets, (h B : EReal)

/-- A satisfying polymatroid is a lower bound. -/
public theorem le_logBound {targets : Finset (Finset V)} {C : Set (DegreeConstraint V)}
    (h : Polymatroid V) (hC : ∀ c ∈ C, h.Satisfies c) {r : ℝ}
    (hr : ∀ B ∈ targets, r ≤ h B) : (r : EReal) ≤ logBound targets C :=
  le_iSup₂_of_le h hC (le_iInf₂ fun B hB => EReal.coe_le_coe_iff.mpr (hr B hB))

/--
To bound `logBound`, bound some target in every satisfying
polymatroid. The choice of target may depend on `h`.
-/
public theorem logBound_le {targets : Finset (Finset V)} {C : Set (DegreeConstraint V)}
    {r : ℝ} (hr : ∀ h : Polymatroid V, (∀ c ∈ C, h.Satisfies c) → ∃ B ∈ targets, h B ≤ r) :
    logBound targets C ≤ r := by
  refine iSup₂_le fun h hC => ?_
  obtain ⟨B, hB, hLe⟩ := hr h hC
  exact (iInf₂_le B hB).trans (EReal.coe_le_coe_iff.mpr hLe)

/-- The bound is never negative. -/
public theorem logBound_nonneg (targets : Finset (Finset V)) (C : Set (DegreeConstraint V)) :
    0 ≤ logBound targets C :=
  le_logBound 0 (fun c _ => zero_satisfies c) fun B _ => (zero_apply B).symm.le

/-- More constraints cannot increase the bound. -/
public theorem logBound_anti_mono_constraints (targets : Finset (Finset V))
    {C D : Set (DegreeConstraint V)} (hCD : C ⊆ D) :
    logBound targets D ≤ logBound targets C :=
  iSup₂_le fun h hD => le_iSup₂_of_le h (fun c hc => hD c (hCD hc)) le_rfl

/-- More targets cannot increase the bound. -/
public theorem logBound_anti_mono_targets {S T : Finset (Finset V)} (hST : S ⊆ T)
    (C : Set (DegreeConstraint V)) : logBound T C ≤ logBound S C :=
  iSup₂_mono fun _ _ => le_iInf₂ fun B hB => iInf₂_le B (hST hB)

end Polymatroid
