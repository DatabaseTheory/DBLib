/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.Examples
import DBLib.Polymatroid.Lattice
import DBLib.QueryOptimization.CardinalityEstimation.PolymatroidBound
import DBLib.QueryOptimization.CardinalityEstimation.RelationDegree
import Lean
import Mathlib.Data.Finset.Grade
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Ordinary-import clients of the polymatroid bound.
When each edge of the triangle has size at most `N`, its
bound is at most `N^(3/2)`. So is the bound of the two targets
`{x, y, z}` and `{y, z, w}` on the path `x, y, z, w`, where
each polymatroid needs only one small target. Relations supply
size constraints to any relation that restricts into them.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Polymatroid Arguments
------------------------------------------------------------

section

variable {V : Type} [DecidableEq V] (h : Polymatroid V) {x y z w : V} {L : ℝ}

/- Two submodularity steps bound the triangle. -/
private theorem triangle_le (hxy : h {x, y} ≤ L) (hyz : h {y, z} ≤ L) (hxz : h {x, z} ≤ L) :
    h {x, y, z} ≤ 3 / 2 * L := by
  have h₁ := h.submodular {x, y} {y, z}
  have h₂ := h.submodular {y} {x, z}
  have hy : h {y} ≤ h ({x, y} ∩ {y, z}) := h.mono (by grind)
  rw [show ({x, y} ∪ {y, z} : Finset V) = {x, y, z} by grind] at h₁
  rw [show ({y} ∪ {x, z} : Finset V) = {x, y, z} by grind] at h₂
  linarith [h.nonneg ({y} ∩ {x, z})]

/- The smaller of two targets obeys the same bound on a path. -/
private theorem path_le (hxy : h {x, y} ≤ L) (hyz : h {y, z} ≤ L) (hzw : h {z, w} ≤ L) :
    h {x, y, z} ≤ 3 / 2 * L ∨ h {y, z, w} ≤ 3 / 2 * L := by
  have h₁ := h.submodular {x, y} {y, z}
  have h₂ := h.subadditive {y} {z, w}
  have hy : h {y} ≤ h ({x, y} ∩ {y, z}) := h.mono (by grind)
  rw [show ({x, y} ∪ {y, z} : Finset V) = {x, y, z} by grind] at h₁
  rw [show ({y} ∪ {z, w} : Finset V) = {y, z, w} by grind] at h₂
  by_contra hNone
  rw [not_or, not_le, not_le] at hNone
  linarith [hNone.1, hNone.2]

/- A functional dependency from a key bounds the whole set. -/
example (hKey : h.Satisfies (.functional {x} {y})) : h ({x} ∪ {y}) = h {x} :=
  (h.satisfies_functional_iff {x} {y}).mp hKey

/- Submodularity is monotonicity of conditioning, even for overlapping sets. -/
example (X Y : Finset V) : h.cond X Y ≤ h.cond X (X ∩ Y) :=
  h.cond_anti_mono X Finset.inter_subset_right

/- A step function is zero on its set and one on any set that leaves it. -/
example (W : Finset V) : Polymatroid.step W W = 0 := by
  rw [Polymatroid.step_apply, if_pos subset_rfl]

example (W : Finset V) (hx : x ∉ W) : Polymatroid.step W {x} = 1 := by
  rw [Polymatroid.step_apply, if_neg (fun hSub => hx (Finset.singleton_subset_iff.mp hSub))]

/- The step function of the whole ground set is zero. -/
example [Fintype V] : Polymatroid.step (Finset.univ : Finset V) = 0 := by
  ext X
  rw [Polymatroid.step_apply, if_pos (Finset.subset_univ X), Polymatroid.zero_apply]

/- The empty combination shows that the zero polymatroid is normal. -/
example : (0 : Polymatroid V).IsNormal := by
  refine ⟨∅, 0, fun W hW => absurd hW (Finset.notMem_empty W), ?_⟩
  ext X
  rw [Polymatroid.conic_apply, Finset.sum_empty, Polymatroid.zero_apply]

/- Counting elements is modular, with every weight one. -/
example (X : Finset V) : Polymatroid.modular 1 (fun _ => zero_le_one) X = X.card := by
  rw [Polymatroid.modular_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_congr rfl fun _ _ => Nat.cast_one.symm

/- Three elements are needed: with two, every polymatroid is normal. -/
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
    · rw [if_pos rfl]; linarith
    · rw [if_neg (by decide)]; linarith
    · rw [if_neg (by decide)]; linarith
  · ext X
    rw [Polymatroid.conic_apply, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, if_pos rfl, if_neg (by decide), if_neg (by decide)]
    simp only [Polymatroid.step_apply]
    have hX : X = ∅ ∨ X = {false} ∨ X = {true} ∨ X = {false, true} := by
      revert X; decide
    rcases hX with rfl | rfl | rfl | rfl
    · rw [if_pos (by decide), if_pos (by decide), if_pos (by decide), h.map_empty]; ring
    · rw [if_neg (by decide), if_pos (by decide), if_neg (by decide)]; ring
    · rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; ring
    · rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]; ring

/- In the lattice of finite sets, the rank of a join is the size of a union. -/
example (f : V → Finset ℕ) (X : Finset V) :
    Polymatroid.latticeRank f X = (X.biUnion f).card := by
  rw [Polymatroid.latticeRank_apply, Finset.grade_eq, Finset.sup_eq_biUnion]

/- Finite sets form a distributive lattice, so the size of a union is normal. -/
example [Finite V] (f : V → Finset ℕ) : (Polymatroid.latticeRank f).IsNormal :=
  Polymatroid.isNormal_latticeRank f

end

------------------------------------------------------------
-- Bounds Under Size Constraints
------------------------------------------------------------

/- A size constraint on the edge between `m` and `n`. -/
private abbrev sizeOf (N m n : ℕ) : DegreeConstraint ℕ := .cardinality {m, n} N

/- The triangle's bound is at most `N^(3/2)` on a log scale. -/
example (N : ℕ) :
    Polymatroid.logBound {{0, 1, 2}} {sizeOf N 0 1, sizeOf N 1 2, sizeOf N 0 2} ≤
      ((3 / 2 * Real.log N : ℝ) : EReal) := by
  refine Polymatroid.logBound_le fun h hC => ?_
  refine ⟨_, Finset.mem_singleton_self _, triangle_le h ?_ ?_ ?_⟩ <;>
    refine (h.satisfies_cardinality_iff _ _).mp (hC _ ?_)
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

/- One of the two targets suffices in each polymatroid. -/
example (N : ℕ) :
    Polymatroid.logBound {{0, 1, 2}, {1, 2, 3}} {sizeOf N 0 1, sizeOf N 1 2, sizeOf N 2 3} ≤
      ((3 / 2 * Real.log N : ℝ) : EReal) := by
  refine Polymatroid.logBound_le fun h hC => ?_
  have h01 := (h.satisfies_cardinality_iff _ _).mp (hC (sizeOf N 0 1) (.inl rfl))
  have h12 := (h.satisfies_cardinality_iff _ _).mp (hC (sizeOf N 1 2) (.inr (.inl rfl)))
  have h23 := (h.satisfies_cardinality_iff _ _).mp (hC (sizeOf N 2 3) (.inr (.inr rfl)))
  rcases path_le h h01 h12 h23 with hLe | hLe
  · exact ⟨_, Finset.mem_insert_self _ _, hLe⟩
  · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hLe⟩

------------------------------------------------------------
-- Constraints on Relations
------------------------------------------------------------

/- The size of `S` constrains every relation that restricts into it. -/
example {α : Type} [Attributes α] {A B : Finset α} {τ : A → Type} [∀ a : A, Domain (τ a)]
    (hBA : B ⊆ A) {R : FinRelation A τ}
    {S : FinRelation B (fun b => τ ⟨b.val, hBA b.property⟩)}
    (hRS : ∀ t ∈ R, t.restrict hBA ∈ S) {N : ℕ} (hN : S.card ≤ N) :
    R.Satisfies (.cardinality B N) :=
  (FinRelation.satisfies_cardinality hN B).of_restrict hBA subset_rfl hRS

------------------------------------------------------------
-- Axioms
------------------------------------------------------------

/- Selected results rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`Polymatroid.cond_anti_mono, `Polymatroid.step, `Polymatroid.conic,
      `Polymatroid.isNormal_step, `Polymatroid.isModular_iff, `Polymatroid.IsModular.isNormal,
      `Polymatroid.hitting_eq_step, `Polymatroid.dirac_eq_hitting,
      `Polymatroid.isNormal_iff_hitting, `Polymatroid.exists_not_isNormal,
      `Polymatroid.exists_isNormal_not_isModular,
      `IsUpperModularLattice.grade_sup_add_grade_inf_le, `Polymatroid.latticeRank,
      `Polymatroid.IsNormal.conic, `Polymatroid.isNormal_latticeRank,
      `Polymatroid.le_logBound, `Polymatroid.logBound_le,
      `FinRelation.satisfies_cardinality, `FinRelation.Satisfies.of_restrict] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"
