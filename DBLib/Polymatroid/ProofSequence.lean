/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Linarith

/-!
Proof sequences. A bag of terms `h(Y | X)` is rewritten step by
step, where each step replaces one or two terms by terms with no
larger total value. If the sources of an inequality can be
rewritten into a bag that contains all of its targets, then the
inequality holds for every polymatroid.

Steps are data, so that a proof sequence can guide an algorithm.
Terms are compared as written: `h(Y | X)` and `h(X ∪ Y | X)` have
the same value but are different terms.

Key declarations:

* `Polymatroid.CondTerm`
* `Polymatroid.ProofStep`
* `Polymatroid.IsProofSequence`
* `Polymatroid.Proves`
* `Polymatroid.Proves.sum_le`
-/

namespace Polymatroid

------------------------------------------------------------
-- Terms
------------------------------------------------------------

/-- The term `h(target | given)`. It is unconditional when `given` is empty. -/
public structure CondTerm (V : Type*) where
  /-- The conditioning set `X`. -/
  given : Finset V
  /-- The set `Y` whose value is taken. -/
  target : Finset V

/-- Terms are equal when both of their sets are. -/
public instance {V : Type*} [DecidableEq V] : DecidableEq (CondTerm V) := fun s t =>
  decidable_of_iff (s.given = t.given ∧ s.target = t.target)
    ⟨fun h => by cases s; cases t; cases h.1; cases h.2; rfl, fun h => h ▸ ⟨rfl, rfl⟩⟩

variable {V : Type*} [DecidableEq V]

/-- The value `h(Y | X)` of a term. -/
@[expose] public def CondTerm.value (h : Polymatroid V) (t : CondTerm V) : ℝ :=
  h.cond t.target t.given

------------------------------------------------------------
-- Proof Steps
------------------------------------------------------------

/-- The four kinds of proof steps. -/
public inductive ProofStep (V : Type*) where
  /-- `h(X ∪ Y) → h(X) + h(Y | X)` -/
  | decomposition (X Y : Finset V)
  /-- `h(X) + h(Y | X) → h(X ∪ Y)` -/
  | composition (X Y : Finset V)
  /-- `h(X ∪ Y) → h(X)` -/
  | monotonicity (X Y : Finset V)
  /-- `h(Y | X) → h(Y | X ∪ Z)` -/
  | submodularity (X Y Z : Finset V)

/-- The terms that a step uses up. -/
@[expose] public def ProofStep.consumes : ProofStep V → Multiset (CondTerm V)
  | decomposition X Y => {⟨∅, X ∪ Y⟩}
  | composition X Y => {⟨∅, X⟩, ⟨X, Y⟩}
  | monotonicity X Y => {⟨∅, X ∪ Y⟩}
  | submodularity X Y _ => {⟨X, Y⟩}

/-- The terms that a step creates. -/
@[expose] public def ProofStep.produces : ProofStep V → Multiset (CondTerm V)
  | decomposition X Y => {⟨∅, X⟩, ⟨X, Y⟩}
  | composition X Y => {⟨∅, X ∪ Y⟩}
  | monotonicity X _ => {⟨∅, X⟩}
  | submodularity X Y Z => {⟨X ∪ Z, Y⟩}

/-- A step does not increase the total value. -/
public theorem ProofStep.sum_produces_le (s : ProofStep V) (h : Polymatroid V) :
    (s.produces.map (CondTerm.value h)).sum ≤ (s.consumes.map (CondTerm.value h)).sum := by
  cases s with
  | decomposition X Y =>
    simp only [produces, consumes, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, CondTerm.value,
      h.cond_empty]
    exact (h.composition X Y).le
  | composition X Y =>
    simp only [produces, consumes, Multiset.insert_eq_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, CondTerm.value,
      h.cond_empty]
    exact (h.composition X Y).ge
  | monotonicity X Y =>
    simp only [produces, consumes, Multiset.map_singleton, Multiset.sum_singleton,
      CondTerm.value, h.cond_empty]
    exact h.mono Finset.subset_union_left
  | submodularity X Y Z =>
    simp only [produces, consumes, Multiset.map_singleton, Multiset.sum_singleton, CondTerm.value]
    exact h.cond_anti_mono Y Finset.subset_union_left

------------------------------------------------------------
-- Proof Sequences
------------------------------------------------------------

/--
The list of steps turns the bag `D` into the bag `D'`. Each step
finds the terms that it consumes in the current bag and replaces
them by the terms that it produces.
-/
@[expose] public def IsProofSequence :
    List (ProofStep V) → Multiset (CondTerm V) → Multiset (CondTerm V) → Prop
  | [], D, D' => D = D'
  | s :: rest, D, D' =>
      s.consumes ≤ D ∧ IsProofSequence rest (D - s.consumes + s.produces) D'

/--
The steps prove the inequality with sources `D` and targets `T`:
they turn `D` into a bag that contains every target, as often as
it occurs in `T`.
-/
@[expose] public def Proves (steps : List (ProofStep V)) (D : Multiset (CondTerm V))
    (T : Multiset (Finset V)) : Prop :=
  ∃ D', IsProofSequence steps D D' ∧ T.map (fun B => ⟨∅, B⟩) ≤ D'

/-- A proof sequence does not increase the total value. -/
public theorem IsProofSequence.sum_le {steps : List (ProofStep V)} {D D' : Multiset (CondTerm V)}
    (hSeq : IsProofSequence steps D D') (h : Polymatroid V) :
    (D'.map (CondTerm.value h)).sum ≤ (D.map (CondTerm.value h)).sum := by
  induction steps generalizing D with
  | nil => exact (congrArg (fun E => (E.map (CondTerm.value h)).sum) hSeq).ge
  | cons s rest ih =>
    obtain ⟨hMem, hRest⟩ := hSeq
    have hLe := ih hRest
    have hSplit := congrArg (fun E => (E.map (CondTerm.value h)).sum) (tsub_add_cancel_of_le hMem)
    simp only [Multiset.map_add, Multiset.sum_add] at hLe hSplit
    linarith [s.sum_produces_le h]

/--
Soundness. If a proof sequence exists, then every polymatroid
satisfies the inequality: the targets have at most the total
value of the sources.
-/
public theorem Proves.sum_le {steps : List (ProofStep V)} {D : Multiset (CondTerm V)}
    {T : Multiset (Finset V)} (hProves : Proves steps D T) (h : Polymatroid V) :
    (T.map fun B => h B).sum ≤ (D.map (CondTerm.value h)).sum := by
  obtain ⟨D', hSeq, hT⟩ := hProves
  refine le_trans ?_ (hSeq.sum_le h)
  have hSplit := congrArg (fun E => (E.map (CondTerm.value h)).sum) (tsub_add_cancel_of_le hT)
  simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def,
    CondTerm.value, h.cond_empty] at hSplit
  -- The terms that are left over have nonnegative values.
  have hRest : 0 ≤ ((D' - T.map fun B => (⟨∅, B⟩ : CondTerm V)).map (CondTerm.value h)).sum := by
    refine Multiset.sum_nonneg fun r hr => ?_
    obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hr
    exact h.cond_nonneg t.target t.given
  simp only [CondTerm.value] at hRest ⊢
  linarith

end Polymatroid
