/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.Instances
import DBLib.Polymatroid.Lattice
import Lean
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Grade
import Mathlib.Data.Finset.Lattice.Union
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Ordinary-import clients of polymatroids: conditioning, step and
modular functions, normality on two variables and the ranks of
joins of finite sets.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

variable {V : Type} [DecidableEq V] (h : Polymatroid V) {x : V}

/- Submodularity is monotonicity of conditioning, even for overlapping sets. -/
example (X Y : Finset V) : h.cond X Y ≤ h.cond X (X ∩ Y) :=
  h.cond_anti_mono X Finset.inter_subset_right

/- A step function is zero on its set and one on any set that leaves it. -/
example (W : Finset V) : Polymatroid.step W W = 0 := by
  rw [Polymatroid.step_apply, ite_eq_left subset_rfl]

example (W : Finset V) (hx : x ∉ W) : Polymatroid.step W {x} = 1 := by
  rw [Polymatroid.step_apply, ite_eq_right (fun hSub => hx (Finset.singleton_subset_iff.mp hSub))]

/- The step function of the whole ground set is zero. -/
example [Fintype V] : Polymatroid.step (Finset.univ : Finset V) = 0 := by
  ext X
  rw [Polymatroid.step_apply, ite_eq_left (Finset.subset_univ X), Polymatroid.zero_apply]

/- The empty combination shows that the zero polymatroid is normal. -/
example : (0 : Polymatroid V).IsNormal := by
  refine ⟨∅, 0, fun W hW => absurd hW (Finset.notMem_empty W), ?_⟩
  ext X
  rw [Polymatroid.conic_apply, Finset.sum_empty, Polymatroid.zero_apply]

/- Counting variables is modular, with unit weights. -/
example (X : Finset V) : Polymatroid.modular 1 (fun _ => zero_le_one) X = X.card := by
  rw [Polymatroid.modular_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => Nat.cast_one.symm

/- Three variables are needed: with two, every polymatroid is normal. -/
example (h : Polymatroid Bool) : h.IsNormal := by
  have hSub := h.subadditive {false} {true}
  have hf : h {false} ≤ h ({false} ∪ {true}) := h.mono Finset.subset_union_left
  have ht : h {true} ≤ h ({false} ∪ {true}) := h.mono Finset.subset_union_right
  rw [show ({false} ∪ {true} : Finset Bool) = {false, true} from rfl] at hSub hf ht
  refine ⟨{∅, {false}, {true}}, fun W =>
    if W = ∅ then h {false} + h {true} - h {false, true} else h {false, true} - h W, ?_, ?_⟩
  · intro W hW
    simp only [Finset.mem_insert, Finset.mem_singleton] at hW
    rcases hW with rfl | rfl | rfl <;> dsimp only
    · rw [ite_eq_left rfl]; linarith
    · rw [ite_eq_right (by decide)]; linarith
    · rw [ite_eq_right (by decide)]; linarith
  · ext X
    rw [Polymatroid.conic_apply, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide)]
    simp only [Polymatroid.step_apply]
    have hX : X = ∅ ∨ X = {false} ∨ X = {true} ∨ X = {false, true} := by
      revert X; decide
    rcases hX with rfl | rfl | rfl | rfl
    · rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_left (by decide), h.map_empty]
      ring
    · rw [ite_eq_right (by decide), ite_eq_left (by decide), ite_eq_right (by decide)]; ring
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left (by decide)]; ring
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]; ring

/- In the lattice of finite sets, the rank of a join is the size of a union. -/
example (f : V → Finset ℕ) (X : Finset V) :
    Polymatroid.latticeRank f X = (X.biUnion f).card := by
  rw [Polymatroid.latticeRank_apply, Finset.grade_eq, Finset.sup_eq_biUnion]

/- Finite sets form a distributive lattice, so the size of a union is normal. -/
example [Finite V] (f : V → Finset ℕ) : (Polymatroid.latticeRank f).IsNormal :=
  Polymatroid.isNormal_latticeRank f

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.cond_anti_mono, `Polymatroid.step, `Polymatroid.conic,
      `Polymatroid.isNormal_step, `Polymatroid.isModular_iff, `Polymatroid.IsModular.isNormal,
      `Polymatroid.hitting_eq_step, `Polymatroid.dirac_eq_hitting,
      `Polymatroid.isNormal_iff_hitting, `Polymatroid.exists_not_isNormal,
      `Polymatroid.exists_isNormal_not_isModular,
      `IsUpperModularLattice.grade_sup_add_grade_inf_le, `Polymatroid.latticeRank,
      `Polymatroid.IsNormal.conic, `Polymatroid.isNormal_latticeRank] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
