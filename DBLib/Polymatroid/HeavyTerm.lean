/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.Route
public import DBLib.Polymatroid.ShannonFlow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Heavy terms. Fix a threshold `θ` and call a term heavy if its
weight is at least `θ`. Consider the sets that can be reached
from the empty set by routes whose source terms are all heavy.

If the threshold is small compared with the total weight of the
targets, then there is always something heavy to work on. Either
one of these sets is a heavy target, or two of them have a heavy
submodularity term whose union is not one of them.

The proof evaluates the flow balance equations at the set
function that is zero on the sets that can be reached and one on
every other set. Without heavy terms to work on, the source terms
and the submodularity terms are too light to pay for the targets.

Key declarations:

* `Polymatroid.IsHeavilyReachable`
* `Polymatroid.exists_heavy_target_or_submodularity`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

open ShannonFlow

------------------------------------------------------------
-- Reachable Sets
------------------------------------------------------------

/--
The set `Z` can be reached from the empty set by a route in which
every source term `h(Y | X)` has weight `w X Y` at least `θ`.
-/
@[expose] public def IsHeavilyReachable (w : Finset V → Finset V → ℝ) (θ : ℝ)
    (Z : Finset V) : Prop :=
  ∃ r : List (CondTerm V), (∀ s ∈ r, θ ≤ w s.given s.target) ∧ IsRoute ∅ ∅ r Z

/-- The empty set is reached by the empty route. -/
public theorem isHeavilyReachable_empty (w : Finset V → Finset V → ℝ) (θ : ℝ) :
    IsHeavilyReachable w θ ∅ :=
  ⟨[], fun _ hs => absurd hs List.not_mem_nil, Finset.Subset.refl ∅⟩

/-- Every subset of a set that can be reached can be reached. -/
public theorem IsHeavilyReachable.of_subset {w : Finset V → Finset V → ℝ} {θ : ℝ}
    {Z Z' : Finset V} (h : IsHeavilyReachable w θ Z) (hZ : Z' ⊆ Z) :
    IsHeavilyReachable w θ Z' := by
  obtain ⟨r, hHeavy, hr⟩ := h
  exact ⟨r, hHeavy, hr.of_subset hZ⟩

/-- A heavy source term `h(Y | X)` leads from `X` to `X ∪ Y`. -/
public theorem IsHeavilyReachable.union {w : Finset V → Finset V → ℝ} {θ : ℝ} {X Y : Finset V}
    (h : IsHeavilyReachable w θ X) (hXY : θ ≤ w X Y) : IsHeavilyReachable w θ (X ∪ Y) := by
  obtain ⟨r, hHeavy, hr⟩ := h
  refine ⟨r ++ [⟨X, Y⟩], fun s hs => ?_, IsRoute.concat (s := ⟨X, Y⟩) hr ?_⟩
  · rcases List.mem_append.mp hs with hs | hs
    · exact hHeavy s hs
    · rw [List.mem_singleton.mp hs]
      exact hXY
  · rw [Finset.empty_union]

------------------------------------------------------------
-- Finding a Heavy Term
------------------------------------------------------------

/--
Let `(μ, σ)` be a witness of the inequality given by `lam` and
`w`, and let `3 * 4 ^ n * θ` be less than the total weight of the
targets, where `n` is the size of `V`. Then one of these holds:

* some target `B` with weight at least `θ` can be reached by
  source terms with weight at least `θ`, or
* some `I` and `J` can be reached in this way, their
  submodularity term has weight at least `θ`, and `I ∪ J` cannot
  be reached.
-/
public theorem exists_heavy_target_or_submodularity [Fintype V] {lam : Finset V → ℝ}
    {w μ σ : Finset V → Finset V → ℝ} (hW : IsWitnessWeights μ σ)
    (hbal : ∀ Z, Z ≠ ∅ → excess w μ σ Z = lam Z) {θ : ℝ} (hθ : 0 ≤ θ)
    (hlt : 3 * 4 ^ Fintype.card V * θ < ∑ B, lam B) :
    (∃ B, IsHeavilyReachable w θ B ∧ θ ≤ lam B) ∨
    (∃ I J, IsHeavilyReachable w θ I ∧ IsHeavilyReachable w θ J ∧
      ¬ IsHeavilyReachable w θ (I ∪ J) ∧ θ ≤ σ I J) := by
  classical
  by_contra hNone
  obtain ⟨hTarget, hSub⟩ := not_or.mp hNone
  -- The function that is zero on the sets that can be reached and one on the others.
  let g : Finset V → ℝ := fun Z => if IsHeavilyReachable w θ Z then 0 else 1
  have hg₀ : ∀ {Z}, IsHeavilyReachable w θ Z → g Z = 0 := fun h => ite_eq_left h
  have hg₁ : ∀ {Z}, ¬ IsHeavilyReachable w θ Z → g Z = 1 := fun h => ite_eq_right h
  have hid := excess_eq_iff.mp hbal g (hg₀ (isHeavilyReachable_empty w θ))
  -- A target loses less than `θ` if it can be reached, and nothing otherwise.
  have hlam : ∑ B, (lam B - θ) ≤ ∑ B, lam B * g B := Finset.sum_le_sum fun B _ => by
    by_cases hB : IsHeavilyReachable w θ B
    · have hLight : lam B < θ := not_le.mp fun h => hTarget ⟨B, hB, h⟩
      rw [hg₀ hB]
      linarith
    · rw [hg₁ hB]
      linarith
  -- A source term counts only if it leads from a set that can be reached to one that cannot.
  have hw : ∑ X, ∑ Y, w X Y * (g (X ∪ Y) - g X) ≤ ∑ _X : Finset V, ∑ _Y : Finset V, θ :=
    Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun Y _ => by
      by_cases hX : IsHeavilyReachable w θ X
      · by_cases hXY : IsHeavilyReachable w θ (X ∪ Y)
        · rw [hg₀ hX, hg₀ hXY]
          linarith
        · have hLight : w X Y < θ := not_le.mp fun h => hXY (hX.union h)
          rw [hg₀ hX, hg₁ hXY]
          linarith
      · rw [hg₁ hX, hg₁ fun h => hX (h.of_subset Finset.subset_union_left)]
        linarith
  have hMono : 0 ≤ ∑ X, ∑ Y, μ X Y * (g Y - g X) :=
    Finset.sum_nonneg fun X _ => Finset.sum_nonneg fun Y _ => by
      by_cases hμ : μ X Y = 0
      · rw [hμ, zero_mul]
      refine mul_nonneg (hW.nonneg_mono X Y) ?_
      by_cases hY : IsHeavilyReachable w θ Y
      · rw [hg₀ hY, hg₀ (hY.of_subset (hW.ssubset X Y hμ).subset), sub_self]
      · rw [hg₁ hY]
        by_cases hX : IsHeavilyReachable w θ X
        · rw [hg₀ hX]
          linarith
        · rw [hg₁ hX, sub_self]
  -- Submodularity fails only if `I` and `J` can be reached and `I ∪ J` cannot.
  have hSubmod : ∑ _I : Finset V, ∑ _J : Finset V, -θ ≤
      ∑ I, ∑ J, σ I J * (g I + g J - g (I ∪ J) - g (I ∩ J)) :=
    Finset.sum_le_sum fun I _ => Finset.sum_le_sum fun J _ => by
      by_cases hI : IsHeavilyReachable w θ I
      · rw [hg₀ hI, hg₀ (hI.of_subset Finset.inter_subset_left)]
        by_cases hJ : IsHeavilyReachable w θ J
        · by_cases hIJ : IsHeavilyReachable w θ (I ∪ J)
          · rw [hg₀ hJ, hg₀ hIJ]
            linarith
          · have hLight : σ I J < θ := not_le.mp fun h => hSub ⟨I, J, hI, hJ, hIJ, h⟩
            rw [hg₀ hJ, hg₁ hIJ]
            linarith
        · rw [hg₁ hJ, hg₁ fun h => hJ (h.of_subset Finset.subset_union_right)]
          linarith
      · rw [hg₁ hI, hg₁ fun h => hI (h.of_subset Finset.subset_union_left)]
        by_cases hJ : IsHeavilyReachable w θ J
        · rw [hg₀ hJ, hg₀ (hJ.of_subset Finset.inter_subset_right)]
          linarith
        · rw [hg₁ hJ]
          by_cases hInter : IsHeavilyReachable w θ (I ∩ J)
          · rw [hg₀ hInter]
            linarith [hW.nonneg_sub I J]
          · rw [hg₁ hInter]
            linarith
  -- So the targets weigh at most `(2 ^ n + 2 * 4 ^ n) * θ`.
  have hPow : (4 : ℝ) ^ Fintype.card V = 2 ^ Fintype.card V * 2 ^ Fintype.card V := by
    rw [← mul_pow]
    norm_num
  have hOne : (1 : ℝ) ≤ 2 ^ Fintype.card V := one_le_pow₀ one_le_two
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hlam hw hSubmod
  rw [hPow] at hlt
  have hLe := mul_le_mul_of_nonneg_right hOne (mul_nonneg (zero_le_one.trans hOne) hθ)
  linarith

end Polymatroid
