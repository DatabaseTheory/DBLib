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
chain rule along ∅, X, X ∪ Y, V over all ordered disjoint pairs X, Y.
The only target is V. We represent h(Y | X) by the pair (X, Y ∖ X),
so each source term has a unique disjoint representative.

The identity is tight for the cardinality polymatroid, so no term
with nonempty condition and positive value can remain at the end.
Each step consumes at most one such normalized term.

Key declarations:

* `Polymatroid.exists_shannonFlow_with_length_lower_bound`
-/

namespace Polymatroid

open Finset

variable {V : Type*} [DecidableEq V]

/- At most one pair with nonempty condition can lose weight in a step. -/
private theorem one_input (s : ProofStep V) :
    ∃ p : Finset V × Finset V, ∀ X Y, X ≠ ∅ → (X, Y \ X) ≠ p →
      s.consumes.count ⟨X, Y⟩ = 0 := by
  cases s with
  | decomposition A B | monotonicity A B =>
    refine ⟨(∅, ∅), fun X Y hX _ => Multiset.count_eq_zero.mpr ?_⟩
    simp [ProofStep.consumes, hX]
  | composition A B | submodularity A B _ =>
    refine ⟨(A, B \ A), fun X Y hX h => Multiset.count_eq_zero.mpr ?_⟩
    have hne : ¬(X = A ∧ Y = B) := by
      rintro ⟨rfl, rfl⟩
      exact h rfl
    simp [ProofStep.consumes, hX, hne]

private theorem length_of_decreases {steps : List (WeightedStep V)}
    {w u : Finset V → Finset V → ℝ} (hs : IsWeightedProofSequence steps w u)
    (S : Finset (Finset V × Finset V))
    (hS : ∀ p ∈ S, p.1 ≠ ∅ ∧ Disjoint p.1 p.2 ∧ u p.1 p.2 < w p.1 p.2) :
    S.card ≤ steps.length := by
  induction steps generalizing w S with
  | nil =>
    obtain rfl : w = u := hs
    have h : S = ∅ := eq_empty_iff_forall_notMem.mpr fun p hp => (lt_irrefl _ (hS p hp).2.2)
    simp [h]
  | cons s rest ih =>
    obtain ⟨p, hp⟩ := one_input s.step
    have h := ih hs.2.2 (S.erase p) fun q hq => by
      obtain ⟨hne, hmem⟩ := mem_erase.mp hq
      obtain ⟨hX, hd, hlt⟩ := hS q hmem
      refine ⟨hX, hd, hlt.trans_le ?_⟩
      rw [WeightedStep.apply, hp _ _ hX (by rw [sdiff_eq_self_of_disjoint hd.symm]; exact hne),
        Nat.cast_zero, mul_zero, sub_zero]
      exact le_add_of_nonneg_right (mul_nonneg hs.1 (Nat.cast_nonneg _))
    rw [List.length_cons]
    rw [card_erase_eq_ite] at h
    split at h <;> omega

variable [Fintype V]

private def pairs (V : Type*) [DecidableEq V] [Fintype V] : Finset (Finset V × Finset V) :=
  univ.filter fun p => Disjoint p.1 p.2

/- For each X, the second component can be any subset of its complement. -/
private theorem pairs_card : (pairs V).card = 3 ^ Fintype.card V := by
  let e : Equiv.Perm (Finset V) := ⟨fun X => Xᶜ, fun X => Xᶜ, compl_compl, compl_compl⟩
  rw [pairs, card_filter, Fintype.sum_prod_type]
  calc
    _ = ∑ X : Finset V, 2 ^ (Xᶜ).card := by
      refine sum_congr rfl fun X _ => ?_
      rw [← card_filter, ← card_powerset]
      congr 1
      ext Y
      simp only [mem_filter, mem_univ, true_and, mem_powerset]
      exact ⟨fun h _ hy => mem_compl.mpr (disjoint_left.mp h.symm hy),
        fun h => disjoint_left.mpr fun _ hx hy => mem_compl.mp (h hy) hx⟩
    _ = ∑ X : Finset V, 2 ^ X.card := Equiv.sum_comp e (fun X => 2 ^ X.card)
    _ = _ := by
      simpa only [prod_const, powerset_univ, card_univ] using
        (prod_one_add (f := fun _ : V => (2 : ℕ)) univ).symm

/- Exclude the two families with an empty component. They intersect at (∅, ∅). -/
private theorem count_pairs :
    ((pairs V).filter fun p => p.1 ≠ ∅ ∧ p.2 ≠ ∅).card =
      3 ^ Fintype.card V + 1 - 2 ^ (Fintype.card V + 1) := by
  let A := ({∅} : Finset (Finset V)) ×ˢ (univ : Finset (Finset V))
  let B := (univ : Finset (Finset V)) ×ˢ ({∅} : Finset (Finset V))
  have he : ((pairs V).filter fun p => ¬(p.1 ≠ ∅ ∧ p.2 ≠ ∅)) = A ∪ B := by
    ext ⟨X, Y⟩
    by_cases hx : X = ∅ <;> by_cases hy : Y = ∅ <;>
      simp [pairs, A, B, hx, hy, ← ne_empty_iff_nonempty]
  have hi : A ∩ B = {(∅, ∅)} := by
    ext ⟨X, Y⟩
    simp [A, B, eq_comm]
  have hab := card_union_add_card_inter A B
  rw [hi, card_singleton, show A.card = 2 ^ Fintype.card V by simp [A],
    show B.card = 2 ^ Fintype.card V by simp [B]] at hab
  have h := card_filter_add_card_filter_not (s := pairs V) fun p => p.1 ≠ ∅ ∧ p.2 ≠ ∅
  rw [he, pairs_card] at h
  rw [pow_succ]
  omega

private def chain (p : Finset V × Finset V) : Multiset (CondTerm V) :=
  {⟨∅, p.1⟩, ⟨p.1, p.2⟩, ⟨p.1 ∪ p.2, univ \ (p.1 ∪ p.2)⟩}

private noncomputable def averageWeight (X Y : Finset V) : ℝ :=
  (∑ p ∈ pairs V, ((chain p).count ⟨X, Y⟩ : ℝ)) / 3 ^ Fintype.card V

private theorem averageWeight_nonneg (X Y : Finset V) : 0 ≤ averageWeight X Y :=
  div_nonneg (sum_nonneg fun _ _ => Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)

private theorem averageWeight_pos (X Y : Finset V) : 0 < averageWeight X Y ↔ Disjoint X Y := by
  constructor
  · intro h
    by_contra hn
    have hz (p) (hp : p ∈ pairs V) : (chain p).count ⟨X, Y⟩ = 0 := by
      have hd : ∀ t ∈ chain p, Disjoint t.given t.target := by
        intro t ht
        simp only [chain, Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact disjoint_empty_left _
        · exact (mem_filter.mp hp).2
        · exact sdiff_disjoint.symm
      exact Multiset.count_eq_zero.mpr fun ht => hn (hd _ ht)
    rw [averageWeight, sum_eq_zero (fun p hp => by rw [hz p hp, Nat.cast_zero]), zero_div] at h
    exact lt_irrefl _ h
  · intro hd
    unfold averageWeight
    apply div_pos _ (pow_pos (by norm_num) _)
    apply sum_pos' (fun _ _ => Nat.cast_nonneg _)
    refine ⟨(X, Y), mem_filter.mpr ⟨mem_univ _, hd⟩, ?_⟩
    exact Nat.cast_pos.mpr (Multiset.count_pos.mpr (by simp [chain]))

private theorem averageWeight_eq (h : Polymatroid V) :
    ∑ X, ∑ Y, averageWeight X Y * h.cond Y X = h univ := by
  have hchain (p : Finset V × Finset V) :
      ∑ X, ∑ Y, ((chain p).count ⟨X, Y⟩ : ℝ) * h.cond Y X = h univ := by
    rw [sum_count_term_mul _ (fun X Y => h.cond Y X)]
    simp only [chain, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton, h.cond_empty, ← add_assoc, h.composition,
      union_sdiff_of_subset (subset_univ _)]
  simp only [averageWeight, div_eq_inv_mul, mul_assoc, ← mul_sum, sum_mul]
  simp_rw [sum_comm (s := (univ : Finset (Finset V))) (t := pairs V)]
  simp only [hchain, sum_const, pairs_card, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_pos (by norm_num : (0 : ℝ) < 3) _).ne', one_mul]

/- The final weight on h(V) already accounts for the whole initial value. -/
private theorem no_leftover {steps : List (WeightedStep V)} {u : Finset V → Finset V → ℝ}
    (hs : IsWeightedProofSequence steps averageWeight u) (ht : 1 ≤ u ∅ univ)
    (X Y : Finset V) (hx : X ≠ ∅) (hy : Y ≠ ∅) (hd : Disjoint X Y) : u X Y = 0 := by
  let h : Polymatroid V := modular (fun _ => 1) (fun _ => zero_le_one)
  have hcard (A : Finset V) : h A = (A.card : ℝ) := by simp [h, modular_apply]
  have hpos : 0 < h.cond Y X := by
    rw [cond, hcard, hcard, card_union_of_disjoint hd, Nat.cast_add, add_sub_cancel_left]
    exact Nat.cast_pos.mpr (card_pos.mpr (ne_empty_iff_nonempty.mp hy))
  have hu := hs.nonneg averageWeight_nonneg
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
3^n + 1 - 2^(n+1) steps. The source weights average the chain rule over
all ordered disjoint pairs of subsets.
-/
public theorem exists_shannonFlow_with_length_lower_bound (V : Type*) [DecidableEq V]
    [Fintype V] [Nonempty V] :
    ∃ w : Finset V → Finset V → ℝ,
      IsShannonFlowInequality (fun B => if B = univ then 1 else 0) w ∧
      (∀ X Y, 0 < w X Y ↔ Disjoint X Y) ∧
      ∀ steps, WeightedProves steps w (fun B => if B = univ then 1 else 0) →
        3 ^ Fintype.card V + 1 - 2 ^ (Fintype.card V + 1) ≤ steps.length := by
  refine ⟨averageWeight, ⟨fun B => by split <;> simp, by simp,
    averageWeight_nonneg, fun h => ?_⟩, averageWeight_pos, ?_⟩
  · simp [averageWeight_eq]
  · rintro steps ⟨u, hs, ht⟩
    have ht' : 1 ≤ u ∅ univ := by simpa using ht univ
    rw [← count_pairs (V := V)]
    apply length_of_decreases hs
    rintro ⟨X, Y⟩ hp
    obtain ⟨hx, hy⟩ := (mem_filter.mp hp).2
    have hd : Disjoint X Y := (mem_filter.mp (mem_filter.mp hp).1).2
    exact ⟨hx, hd, (no_leftover hs ht' X Y hx hy hd).trans_lt ((averageWeight_pos X Y).mpr hd)⟩

end Polymatroid
