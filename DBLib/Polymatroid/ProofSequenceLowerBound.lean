/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.WeightedProofSequence
import DBLib.Polymatroid.IdentityForm
import DBLib.Polymatroid.Instances
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
A lower bound on the length of weighted proof sequences. Average the
chain rule along ∅, X, X ∪ Y, V over all ordered pairs of sets X, Y.
This gives a single target V and positive weight on every source term.

The identity is tight for the cardinality polymatroid, so no term
with nonempty condition and positive value can remain at the end.
Each step consumes at most one such term. Terms are compared as
written, even when X and Y overlap.

Key declarations:

* `Polymatroid.exists_shannonFlow_with_length_lower_bound`
-/

namespace Polymatroid

open Finset

variable {V : Type*} [DecidableEq V]

/- At most one pair with nonempty condition can lose weight in a step. -/
private theorem one_input (s : ProofStep V) :
    ∃ p : Finset V × Finset V, ∀ X Y, X ≠ ∅ → (X, Y) ≠ p →
      s.consumes.count ⟨X, Y⟩ = 0 := by
  cases s with
  | decomposition A B | monotonicity A B =>
    refine ⟨(∅, ∅), fun X Y hX _ => Multiset.count_eq_zero.mpr ?_⟩
    simp [ProofStep.consumes, hX]
  | composition A B | submodularity A B _ =>
    refine ⟨(A, B), fun X Y hX h => Multiset.count_eq_zero.mpr ?_⟩
    simp only [ne_eq, Prod.mk.injEq] at h
    simp [ProofStep.consumes, hX, h]

private theorem length_of_decreases {steps : List (WeightedStep V)}
    {w u : Finset V → Finset V → ℝ} (hs : IsWeightedProofSequence steps w u)
    (S : Finset (Finset V × Finset V))
    (hS : ∀ p ∈ S, p.1 ≠ ∅ ∧ u p.1 p.2 < w p.1 p.2) :
    S.card ≤ steps.length := by
  induction steps generalizing w S with
  | nil =>
    obtain rfl : w = u := hs
    have h : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => (lt_irrefl _ (hS p hp).2)
    simp [h]
  | cons s rest ih =>
    obtain ⟨p, hp⟩ := one_input s.step
    have h := ih hs.2.2 (S.erase p) fun q hq => by
      obtain ⟨hne, hmem⟩ := mem_erase.mp hq
      obtain ⟨hX, hlt⟩ := hS q hmem
      refine ⟨hX, hlt.trans_le ?_⟩
      rw [WeightedStep.apply, hp _ _ hX hne, Nat.cast_zero, mul_zero, sub_zero]
      exact le_add_of_nonneg_right (mul_nonneg hs.1 (Nat.cast_nonneg _))
    rw [List.length_cons]
    rw [card_erase_eq_ite] at h
    split at h <;> omega

variable [Fintype V]

/- Count excluded pairs by fixing X. There are 2^|X| choices of Y ⊆ X,
and for X = ∅ we must exclude all the other Y as well. -/
private theorem count_pairs :
    (univ.filter fun p : Finset V × Finset V => p.1 ≠ ∅ ∧ ¬p.2 ⊆ p.1).card =
      4 ^ Fintype.card V + 1 - 3 ^ Fintype.card V - 2 ^ Fintype.card V := by
  have hsum : ∑ X : Finset V, 2 ^ X.card = (3 : ℕ) ^ Fintype.card V := by
    simpa only [prod_const, powerset_univ, card_univ] using
      (prod_one_add (f := fun _ : V => (2 : ℕ)) univ).symm
  have hbad : (univ.filter fun p : Finset V × Finset V =>
      ¬(p.1 ≠ ∅ ∧ ¬p.2 ⊆ p.1)).card = 3 ^ Fintype.card V + (2 ^ Fintype.card V - 1) := by
    rw [card_filter, Fintype.sum_prod_type, ← hsum,
      ← show (∑ X : Finset V, if X = ∅ then 2 ^ Fintype.card V - 1 else 0) =
        (2 : ℕ) ^ Fintype.card V - 1 by simp, ← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    by_cases hx : X = ∅
    · subst X
      simp only [ne_eq, not_true_eq_false, false_and, not_false_eq_true, ite_true, sum_const,
        card_univ, Fintype.card_finset, smul_eq_mul, mul_one, card_empty, pow_zero]
      have : 0 < 2 ^ Fintype.card V := Nat.pow_pos (by decide)
      omega
    · simp only [hx, ne_eq, not_false_eq_true, true_and, not_not, ite_false, add_zero,
        ← card_filter, ← card_powerset]
      congr 1
      ext Y
      simp
  have h := card_filter_add_card_filter_not (s := univ)
    (fun p : Finset V × Finset V => p.1 ≠ ∅ ∧ ¬p.2 ⊆ p.1)
  rw [hbad, card_univ, Fintype.card_prod, Fintype.card_finset, ← mul_pow,
    show 2 * 2 = 4 from rfl] at h
  have : 0 < 2 ^ Fintype.card V := Nat.pow_pos (by decide)
  omega

private def chain (p : Finset V × Finset V) : Multiset (CondTerm V) :=
  {⟨∅, p.1⟩, ⟨p.1, p.2⟩, ⟨p.1 ∪ p.2, univ⟩}

private noncomputable def averageWeight (X Y : Finset V) : ℝ :=
  (∑ p : Finset V × Finset V, ((chain p).count ⟨X, Y⟩ : ℝ)) / 4 ^ Fintype.card V

private theorem averageWeight_pos (X Y : Finset V) : 0 < averageWeight X Y := by
  unfold averageWeight
  apply div_pos _ (pow_pos (by norm_num) _)
  apply sum_pos' (fun _ _ => Nat.cast_nonneg _)
  refine ⟨(X, Y), mem_univ _, ?_⟩
  exact Nat.cast_pos.mpr (Multiset.count_pos.mpr (by simp [chain]))

private theorem averageWeight_eq (h : Polymatroid V) :
    ∑ X, ∑ Y, averageWeight X Y * h.cond Y X = h univ := by
  have hchain (p : Finset V × Finset V) :
      ∑ X, ∑ Y, ((chain p).count ⟨X, Y⟩ : ℝ) * h.cond Y X = h univ := by
    rw [sum_count_term_mul _ (fun X Y => h.cond Y X)]
    simp only [chain, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, h.cond_empty, ← add_assoc, h.composition,
      union_eq_right.mpr (subset_univ _)]
  simp only [averageWeight, div_eq_inv_mul, mul_assoc, ← mul_sum, sum_mul]
  simp_rw [sum_comm (s := (univ : Finset (Finset V))) (t := (univ : Finset (Finset V × Finset V)))]
  simp only [hchain, sum_const, card_univ, Fintype.card_prod, Fintype.card_finset,
    ← mul_pow, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  rw [← mul_assoc, show (2 : ℝ) * 2 = 4 by norm_num,
    inv_mul_cancel₀ (pow_pos (by norm_num : (0 : ℝ) < 4) _).ne', one_mul]

/- The final weight on h(V) already accounts for the whole initial value. -/
private theorem no_leftover {steps : List (WeightedStep V)} {u : Finset V → Finset V → ℝ}
    (hs : IsWeightedProofSequence steps averageWeight u) (ht : 1 ≤ u ∅ univ)
    (X Y : Finset V) (hx : X ≠ ∅) (hy : ¬Y ⊆ X) : u X Y = 0 := by
  let h : Polymatroid V := modular (fun _ => 1) (fun _ => zero_le_one)
  have hcard (A : Finset V) : h A = (A.card : ℝ) := by simp [h, modular_apply]
  have hpos : 0 < h.cond Y X := by
    rw [cond, hcard, hcard]
    exact sub_pos.mpr (Nat.cast_lt.mpr (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_union_left, fun he => hy (union_eq_left.mp he.symm)⟩)))
  have hu := hs.nonneg fun A B => (averageWeight_pos A B).le
  let row (A : Finset V) := ∑ B, u A B * h.cond B A
  have hn (A : Finset V) (B : Finset V) : 0 ≤ u A B * h.cond B A :=
    mul_nonneg (hu A B) (h.cond_nonneg B A)
  have hrow (A : Finset V) : 0 ≤ row A := sum_nonneg fun B _ => hn A B
  have htarget : h univ ≤ row ∅ := by
    calc h univ ≤ u ∅ univ * h.cond univ ∅ := by
           rw [h.cond_empty]
           exact le_mul_of_one_le_left (h.nonneg _) ht
         _ ≤ row ∅ := single_le_sum (fun B _ => hn ∅ B) (mem_univ _)
  have htotal : ∑ A, row A ≤ h univ := (hs.sum_le h).trans_eq (averageWeight_eq h)
  rw [← add_sum_erase _ row (mem_univ ∅)] at htotal
  have hrest : row X ≤ ∑ A ∈ univ.erase ∅, row A :=
    single_le_sum (fun A _ => hrow A) (mem_erase.mpr ⟨hx, mem_univ _⟩)
  have hterm : u X Y * h.cond Y X ≤ row X := single_le_sum (fun B _ => hn X B) (mem_univ _)
  exact le_antisymm (nonpos_of_mul_nonpos_left (by linarith) hpos) (hu X Y)

/--
On every nonempty ground set of size n, there is a Shannon-flow inequality
with sole target V for which every weighted proof sequence takes at least
4^n + 1 - 3^n - 2^n steps. The source weights average the chain rule over
all ordered pairs of subsets, including overlapping pairs.
-/
public theorem exists_shannonFlow_with_length_lower_bound (V : Type*) [DecidableEq V]
    [Fintype V] [Nonempty V] :
    ∃ w : Finset V → Finset V → ℝ,
      IsShannonFlowInequality (fun B => if B = univ then 1 else 0) w ∧
      ∀ steps, WeightedProves steps w (fun B => if B = univ then 1 else 0) →
        4 ^ Fintype.card V + 1 - 3 ^ Fintype.card V - 2 ^ Fintype.card V ≤ steps.length := by
  refine ⟨averageWeight, ⟨fun B => by split <;> simp, by simp,
    fun X Y => (averageWeight_pos X Y).le, fun h => ?_⟩, ?_⟩
  · simp [averageWeight_eq]
  · rintro steps ⟨u, hs, ht⟩
    have ht' : 1 ≤ u ∅ univ := by simpa using ht univ
    rw [← count_pairs (V := V)]
    apply length_of_decreases hs
    rintro ⟨X, Y⟩ hp
    obtain ⟨hx, hy⟩ := (mem_filter.mp hp).2
    exact ⟨hx, (no_leftover hs ht' X Y hx hy).trans_lt (averageWeight_pos X Y)⟩

end Polymatroid
