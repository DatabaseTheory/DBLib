/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.Instances
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Grade
public import Mathlib.Order.ModularLattice
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.SuccPred
import Mathlib.Order.Atoms

/-!
Polymatroids from lattices. Let `L` be a lattice with least element
`⊥`, and let `f : V → L` be a function. It extends to finite sets
`X ⊆ V` by `F(X) = ⋁ i ∈ X, f i`. Let `r : L → ℝ` satisfy

* `r(⊥) = 0`,
* `r(a) ≤ r(b)` if `a ≤ b`, and
* `r(a ⊔ b) + r(a ⊓ b) ≤ r(a) + r(b)`.

Then the composition `r ∘ F`, which maps `X` to `r(F(X))`, is a
polymatroid on `V`.

The rank function of an upper semimodular lattice is such a
function `r`. Modular, distributive and geometric lattices are
upper semimodular. Mathlib calls the rank `grade` and upper
semimodular lattices `IsUpperModularLattice`.

On a finite ground set, the rank function of a distributive
lattice gives a normal polymatroid.

Key declarations:

* `IsUpperModularLattice.grade_sup_add_grade_inf_le`
* `Polymatroid.ofLattice`
* `Polymatroid.latticeRank`
* `Polymatroid.isNormal_latticeRank`
-/

------------------------------------------------------------
-- Rank in Semimodular Lattices
------------------------------------------------------------

namespace IsUpperModularLattice

variable {L : Type*} [Lattice L] [IsUpperModularLattice L] [GradeOrder ℕ L]

/- Going up one step raises the rank of a join by at most one. -/
private theorem grade_sup_le_of_covBy {x y : L} (hxy : x ⋖ y) (b : L) :
    grade ℕ (y ⊔ b) ≤ grade ℕ (x ⊔ b) + 1 := by
  by_cases hy : y ≤ x ⊔ b
  · exact (grade_mono (sup_le hy le_sup_right)).trans (Nat.le_succ _)
  · have hInf : y ⊓ (x ⊔ b) = x :=
      (hxy.eq_or_eq (le_inf hxy.le le_sup_left) inf_le_left).resolve_right
        fun hEq => hy (inf_eq_left.mp hEq)
    have hCov : x ⊔ b ⋖ y ⊔ (x ⊔ b) := covBy_sup_of_inf_covBy_left (hInf.symm ▸ hxy)
    rw [← sup_assoc, sup_eq_left.mpr hxy.le] at hCov
    exact (Order.covBy_iff_add_one_eq.mp (hCov.grade ℕ)).ge

/- Climb from `x` to `y` one step at a time. -/
private theorem grade_sup_add_le {x y : L} (hxy : x ≤ y) (b : L) :
    grade ℕ (y ⊔ b) + grade ℕ x ≤ grade ℕ y + grade ℕ (x ⊔ b) := by
  induction hn : grade ℕ y - grade ℕ x generalizing x with
  | zero =>
    obtain rfl | hLt := hxy.eq_or_lt
    · exact (add_comm _ _).le
    · have := grade_strictMono (𝕆 := ℕ) hLt
      omega
  | succ n ih =>
    obtain rfl | hLt := hxy.eq_or_lt
    · exact (add_comm _ _).le
    · obtain ⟨z, hxz, hzy⟩ := exists_covBy_le_of_lt hLt
      have hStep := grade_sup_le_of_covBy hxz b
      have hOne := Order.covBy_iff_add_one_eq.mp (hxz.grade ℕ)
      have hRest := ih hzy (by omega)
      omega

/--
The rank function `r` of an upper semimodular lattice is
submodular: `r(a ⊔ b) + r(a ⊓ b) ≤ r(a) + r(b)`.
-/
public theorem grade_sup_add_grade_inf_le (a b : L) :
    grade ℕ (a ⊔ b) + grade ℕ (a ⊓ b) ≤ grade ℕ a + grade ℕ b := by
  have hLe := grade_sup_add_le (inf_le_left : a ⊓ b ≤ a) b
  rwa [sup_eq_right.mpr (inf_le_right : a ⊓ b ≤ b)] at hLe

end IsUpperModularLattice

------------------------------------------------------------
-- Polymatroids on the Ground Set
------------------------------------------------------------

namespace Polymatroid

variable {V L : Type*} [DecidableEq V] [Lattice L] [OrderBot L]

/--
The polymatroid `r ∘ F` on `V`, where `F(X) = ⋁ i ∈ X, f i` extends
`f : V → L` to finite sets, and `r : L → ℝ` is monotone and
submodular with `r(⊥) = 0`.
-/
@[expose] public def ofLattice (r : L → ℝ) (hBot : r ⊥ = 0) (hMono : Monotone r)
    (hSub : ∀ a b, r (a ⊔ b) + r (a ⊓ b) ≤ r a + r b) (f : V → L) : Polymatroid V where
  toFun X := r (X.sup f)
  map_empty := by rw [Finset.sup_empty, hBot]
  mono _ _ hXY := hMono (Finset.sup_mono hXY)
  submodular X Y := by
    have hInter : (X ∩ Y).sup f ≤ X.sup f ⊓ Y.sup f :=
      le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right)
    rw [Finset.sup_union]
    exact (add_le_add_right (hMono hInter) _).trans (hSub _ _)

/--
The polymatroid `r ∘ F` on `V`, where `F(X) = ⋁ i ∈ X, f i` extends
`f : V → L` to finite sets, and `r` is the rank function of the
upper semimodular lattice `L`.
-/
@[expose] public def latticeRank [IsUpperModularLattice L] [GradeMinOrder ℕ L] (f : V → L) :
    Polymatroid V :=
  ofLattice (fun a => (grade ℕ a : ℝ))
    (by dsimp only; rw [grade_bot, Nat.bot_eq_zero, Nat.cast_zero])
    (fun _ _ hab => Nat.cast_le.mpr (grade_mono hab))
    (fun a b => by
      rw [← Nat.cast_add, ← Nat.cast_add, Nat.cast_le]
      exact IsUpperModularLattice.grade_sup_add_grade_inf_le a b) f

/-- The value of a lattice rank polymatroid. -/
public theorem latticeRank_apply [IsUpperModularLattice L] [GradeMinOrder ℕ L] (f : V → L)
    (X : Finset V) : latticeRank f X = grade ℕ (X.sup f) := by rfl

end Polymatroid

------------------------------------------------------------
-- Distributive Lattices
------------------------------------------------------------

namespace Polymatroid

variable {V L : Type*} [DecidableEq V] [DistribLattice L] [OrderBot L] [GradeMinOrder ℕ L]

/- One step up from `x` to `z` adds a hitting function to the rank. -/
private theorem exists_grade_inf_eq_add_hitting [Finite V] (f : V → L) {x z : L} (hxz : x ⋖ z) :
    ∃ W : Finset V, ∀ X : Finset V,
      (grade ℕ (X.sup f ⊓ z) : ℝ) = grade ℕ (X.sup f ⊓ x) + hitting W X := by
  classical
  cases nonempty_fintype V
  refine ⟨Finset.univ.filter fun i => ¬ f i ⊓ z ≤ x, fun X => ?_⟩
  have hHit : (X ∩ Finset.univ.filter fun i => ¬ f i ⊓ z ≤ x).Nonempty ↔ ¬ X.sup f ⊓ z ≤ x := by
    rw [Finset.sup_inf_distrib_right, Finset.sup_le_iff]
    constructor
    · rintro ⟨i, hi⟩ hAll
      obtain ⟨hiX, hiW⟩ := Finset.mem_inter.mp hi
      exact (Finset.mem_filter.mp hiW).2 (hAll i hiX)
    · intro hNot
      simp only [not_forall, exists_prop] at hNot
      obtain ⟨i, hiX, hi⟩ := hNot
      exact ⟨i, Finset.mem_inter.mpr ⟨hiX, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩⟩
  rw [hitting_apply]
  by_cases hLe : X.sup f ⊓ z ≤ x
  · rw [if_neg fun hNe => hHit.mp hNe hLe, add_zero,
      le_antisymm (le_inf inf_le_left hLe) (inf_le_inf_left _ hxz.le)]
  · have hSup : x ⊔ X.sup f ⊓ z = z :=
      (hxz.eq_or_eq le_sup_left (sup_le hxz.le inf_le_right)).resolve_left
        fun hEq => hLe (sup_eq_left.mp hEq)
    have hCov : x ⊓ (X.sup f ⊓ z) ⋖ X.sup f ⊓ z :=
      inf_covBy_of_covBy_sup_left (hSup.symm ▸ hxz)
    rw [inf_left_comm, inf_eq_left.mpr hxz.le] at hCov
    rw [if_pos (hHit.mpr hLe), ← Order.covBy_iff_add_one_eq.mp (hCov.grade ℕ), Nat.cast_add,
      Nat.cast_one]

/- Climbing from `x` to `y` adds a normal polymatroid to the rank. -/
private theorem exists_isNormal_grade_inf_eq_add [Finite V] (f : V → L) {x y : L} (hxy : x ≤ y) :
    ∃ h : Polymatroid V, h.IsNormal ∧ ∀ X : Finset V,
      (grade ℕ (X.sup f ⊓ y) : ℝ) = grade ℕ (X.sup f ⊓ x) + h X := by
  induction hn : grade ℕ y - grade ℕ x generalizing x with
  | zero =>
    obtain rfl | hLt := hxy.eq_or_lt
    · exact ⟨hitting ∅, isNormal_hitting ∅, fun X => by
        rw [hitting_apply, Finset.inter_empty, if_neg Finset.not_nonempty_empty, add_zero]⟩
    · have := grade_strictMono (𝕆 := ℕ) hLt
      omega
  | succ n ih =>
    obtain rfl | hLt := hxy.eq_or_lt
    · omega
    · obtain ⟨z, hxz, hzy⟩ := exists_covBy_le_of_lt hLt
      have hOne := Order.covBy_iff_add_one_eq.mp (hxz.grade ℕ)
      obtain ⟨k, hk, hkEq⟩ := ih hzy (by omega)
      obtain ⟨W, hW⟩ := exists_grade_inf_eq_add_hitting f hxz
      refine ⟨conic Finset.univ 1 (fun _ _ => zero_le_one) fun b : Bool =>
        if b then k else hitting W, IsNormal.conic _ fun b => ?_, fun X => ?_⟩
      · cases b
        · exact isNormal_hitting W
        · exact hk
      · rw [hkEq, hW, conic_apply, Fintype.sum_bool, Pi.one_apply, Pi.one_apply, one_mul, one_mul,
          if_pos rfl, if_neg Bool.false_ne_true, add_assoc, add_comm (k X)]

/--
On a finite ground set, the rank function of a distributive
lattice gives a normal polymatroid.
-/
public theorem isNormal_latticeRank [Finite V] (f : V → L) : (latticeRank f).IsNormal := by
  cases nonempty_fintype V
  obtain ⟨h, hNorm, hEq⟩ := exists_isNormal_grade_inf_eq_add f (bot_le : ⊥ ≤ Finset.univ.sup f)
  suffices latticeRank f = h from this ▸ hNorm
  ext X
  have hX := hEq X
  rwa [inf_eq_left.mpr (Finset.sup_mono (Finset.subset_univ X)), inf_bot_eq, grade_bot,
    Nat.bot_eq_zero, Nat.cast_zero, zero_add] at hX

end Polymatroid
