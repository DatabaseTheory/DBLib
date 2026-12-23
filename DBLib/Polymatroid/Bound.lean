/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.ProofSequence
public import Mathlib.Data.Fintype.Card
import DBLib.Polymatroid.Instances

/-!
Finiteness of the polymatroid bound. Treat each degree constraint
`h(Y | X) ≤ c` as a functional dependency `X → Y`. The bound is finite
exactly when the closure of the empty set contains a target.

Key declarations:

* `Polymatroid.DegreeConstraint`
* `Polymatroid.emptyClosure`
* `Polymatroid.hasFiniteBound_iff`
-/

namespace Polymatroid

/-- A degree constraint `h(target | given) ≤ bound` in polymatroid space. -/
public structure DegreeConstraint (V : Type*) extends CondTerm V where
  /-- The upper bound on the conditional value. -/
  bound : ℝ
  /-- All degree constraints admit the zero polymatroid. -/
  nonneg : 0 ≤ bound

variable {V : Type*} [DecidableEq V]

/-- The polymatroid `h` satisfies every degree constraint in `dc`. -/
@[expose] public def Satisfies (h : Polymatroid V) (dc : List (DegreeConstraint V)) : Prop :=
  ∀ d ∈ dc, h.cond d.target d.given ≤ d.bound

/-- Feasible objective values for the polymatroid bound. A value `t` is feasible
when one polymatroid satisfying `dc` gives every target value at least `t`. -/
@[expose] public def primalValues (dc : List (DegreeConstraint V))
    (targets : List (Finset V)) : Set ℝ :=
  {t | ∃ h : Polymatroid V, h.Satisfies dc ∧ ∀ B ∈ targets, t ≤ h B}

/-- The common lower bounds on the target values of feasible polymatroids are bounded
above. For a nonempty target list this is finiteness of the maximum of the minimum. -/
@[expose] public def HasFiniteBound (dc : List (DegreeConstraint V))
    (targets : List (Finset V)) : Prop :=
  BddAbove (primalValues dc targets)

/-- Every FD `X → Y` from `dc` with `X ⊆ S` also has `Y ⊆ S`. -/
@[expose] public def ClosedUnder (dc : List (DegreeConstraint V)) (S : Finset V) : Prop :=
  ∀ d ∈ dc, d.given ⊆ S → d.target ⊆ S

variable (dc : List (DegreeConstraint V))

private def close : ℕ → Finset V → Finset V
  | 0, S => S
  | k + 1, S =>
    match dc.find? (fun d => decide (d.given ⊆ S ∧ ¬ d.target ⊆ S)) with
    | none => S
    | some d => close k (S ∪ d.target)

variable [Fintype V]

/-- The FD-closure of the empty set. Each successful scan adds at least one variable,
so at most `Fintype.card V` scans suffice. The scan ignores the numerical bounds. -/
public def emptyClosure : Finset V :=
  close dc (Fintype.card V) ∅

/- Each extension of S stays inside every closed superset and increases h(S)
by at most the bound of the constraint used. -/
private theorem close_spec (k : ℕ) (S : Finset V) (hk : Fintype.card V ≤ S.card + k) :
    ClosedUnder dc (close dc k S) ∧
    (∀ T, ClosedUnder dc T → S ⊆ T → close dc k S ⊆ T) ∧
    ∃ M : ℝ, ∀ h : Polymatroid V, h.Satisfies dc → h (close dc k S) ≤ h S + M := by
  induction k generalizing S with
  | zero =>
    rw [close]
    have he := Finset.eq_univ_of_card S (le_antisymm (Finset.card_le_univ S) hk)
    exact ⟨fun d _ _ => he ▸ Finset.subset_univ _, fun _ _ h => h, 0, by simp⟩
  | succ k ih =>
    rw [close]
    split
    · rename_i hn
      refine ⟨?_, fun _ _ h => h, 0, by simp⟩
      intro d hd hx
      exact of_not_not fun hy => List.find?_eq_none.mp hn d hd (decide_eq_true ⟨hx, hy⟩)
    · rename_i d hd
      have hm := List.mem_of_find?_eq_some hd
      have htest := List.find?_some hd
      obtain ⟨hx, hy⟩ := of_decide_eq_true htest
      have hlt : S.card < (S ∪ d.target).card :=
        Finset.card_lt_card ⟨Finset.subset_union_left, fun h =>
          hy (Finset.subset_union_right.trans h)⟩
      obtain ⟨hc, hl, M, hb⟩ := ih (S ∪ d.target) (by omega)
      refine ⟨hc, fun T ht hs => hl T ht (Finset.union_subset hs (ht d hm (hx.trans hs))),
        d.bound + M, ?_⟩
      intro h hh
      apply (hb h hh).trans
      rw [← h.composition, ← add_assoc]
      exact add_le_add_left (add_le_add_right ((h.cond_anti_mono _ hx).trans (hh d hm)) _) _

/-- The scan computes the least set closed under the FDs from `dc`. -/
public theorem emptyClosure_isLeast : IsLeast {S | ClosedUnder dc S} (emptyClosure dc) := by
  obtain ⟨hc, hl, _⟩ := close_spec dc (Fintype.card V) ∅ (by simp)
  exact ⟨hc, fun T ht => hl T ht (Finset.empty_subset T)⟩

/-- The polymatroid bound is finite exactly when some target lies inside the
FD-closure of the empty set. -/
public theorem hasFiniteBound_iff (targets : List (Finset V)) :
    HasFiniteBound dc targets ↔ ∃ B ∈ targets, B ⊆ emptyClosure dc := by
  constructor
  · rintro ⟨M, hM⟩
    -- A scaled step polymatroid vanishes on the closure and exceeds M everywhere else.
    let C := emptyClosure dc
    let a := max M 0 + 1
    have ha : 0 ≤ a := add_nonneg (le_max_right _ _) zero_le_one
    let h := conic {C} (fun _ => a) (fun _ _ => ha) step
    have he (S : Finset V) : h S = if S ⊆ C then 0 else a := by
      simp [h, conic_apply, step_apply, mul_ite]
    have hs : h.Satisfies dc := by
      intro d hd
      simp only [cond, he, Finset.union_subset_iff]
      by_cases hx : d.given ⊆ C
      · have hy : d.target ⊆ C := (emptyClosure_isLeast dc).1 d hd hx
        simp [hx, hy, d.nonneg]
      · simp [hx, d.nonneg]
    by_contra hn
    have hle : a ≤ M := by
      refine hM ⟨h, hs, ?_⟩
      intro B hB
      rw [he, ite_eq_right (fun hb => hn ⟨B, hB, hb⟩)]
    exact (lt_add_of_le_of_pos (le_max_left M 0) zero_lt_one).not_ge hle
  · rintro ⟨B, hB, hsub⟩
    obtain ⟨M, hb⟩ := (close_spec dc (Fintype.card V) ∅ (by simp)).2.2
    refine ⟨M, ?_⟩
    rintro t ⟨h, hs, ht⟩
    exact (ht B hB).trans ((h.mono hsub).trans (by simpa [emptyClosure, h.map_empty] using hb h hs))

end Polymatroid
