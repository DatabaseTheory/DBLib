/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.IntegralFlow
public import DBLib.Polymatroid.ProofSequence
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The identity form of an integral Shannon-flow inequality. The
targets `𝒵`, the source terms `𝒟`, the monotonicity terms `ℳ` and
the submodularity terms `𝒮` are bags, and

`∑ 𝒟 = ∑ 𝒵 + ∑ ℳ + ∑ 𝒮`

holds as an identity between set functions `g` with `g ∅ = 0`.
Counting the members of the bags gives the natural-number
weights of `IsIntegralShannonFlow`.

Bags are convenient when terms are used up one at a time. If
`h(W)` is a source term but not a target, then some other term of
the identity cancels it. Proof sequences and the Reset Lemma both
proceed by a case analysis on that term.

Key declarations:

* `Polymatroid.Balanced`
* `Polymatroid.Balanced.exists_unconditional`
* `Polymatroid.Balanced.cancel`
* `Polymatroid.Balanced.isIntegralShannonFlow`
* `Polymatroid.IsIntegralShannonFlow.exists_balanced`
-/

namespace Polymatroid

open ShannonFlow

------------------------------------------------------------
-- The Identity
------------------------------------------------------------

section

variable {V : Type*} [DecidableEq V]

/-- The value `g(X ∪ Y) - g(X)` of a conditional term, for any set function `g`. -/
@[expose] public def condVal (g : Finset V → ℝ) (t : CondTerm V) : ℝ :=
  g (t.given ∪ t.target) - g t.given

/-- The value `g(X ∪ Y) - g(X)` of the monotonicity inequality of a pair `(X, Y)`. -/
@[expose] public def monoVal (g : Finset V → ℝ) (p : Finset V × Finset V) : ℝ :=
  g (p.1 ∪ p.2) - g p.1

/--
The value `g(X) + g(Y) - g(X ∪ Y) - g(X ∩ Y)` of the
submodularity inequality of a pair `(X, Y)`.
-/
@[expose] public def subVal (g : Finset V → ℝ) (p : Finset V × Finset V) : ℝ :=
  g p.1 + g p.2 - g (p.1 ∪ p.2) - g (p.1 ∩ p.2)

/--
The source terms `𝒟` are the targets `𝒵` plus the monotonicity
terms `ℳ` and the submodularity terms `𝒮`, as an identity between
set functions that vanish on the empty set.
-/
@[expose] public def Balanced (𝒵 : Multiset (Finset V)) (𝒟 : Multiset (CondTerm V))
    (ℳ 𝒮 : Multiset (Finset V × Finset V)) : Prop :=
  ∀ g : Finset V → ℝ, g ∅ = 0 →
    (𝒟.map (condVal g)).sum = (𝒵.map g).sum + (ℳ.map (monoVal g)).sum + (𝒮.map (subVal g)).sum

------------------------------------------------------------
-- Finding the Next Term
------------------------------------------------------------

/- Some member of a bag with positive sum has a positive value. -/
private theorem exists_pos_of_sum_pos {α : Type*} {s : Multiset α} {f : α → ℝ}
    (h : 0 < (s.map f).sum) : ∃ a ∈ s, 0 < f a := by
  by_contra hNone
  simp only [not_exists, not_and, not_lt] at hNone
  have hLe := Multiset.sum_le_card_nsmul (s.map f) 0 fun r hr => by
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hr
    exact hNone a ha
  rw [smul_zero] at hLe
  exact absurd h (not_lt.mpr hLe)

/-- While a target remains, some source term `h(W)` is unconditional. -/
public theorem Balanced.exists_unconditional {𝒵 : Multiset (Finset V)}
    {𝒟 : Multiset (CondTerm V)} {ℳ 𝒮 : Multiset (Finset V × Finset V)}
    (hBal : Balanced 𝒵 𝒟 ℳ 𝒮) (h𝒵 : ∅ ∉ 𝒵) (h𝒵₀ : 𝒵 ≠ 0) :
    ∃ W, W ≠ ∅ ∧ (⟨∅, W⟩ : CondTerm V) ∈ 𝒟 := by
  -- Evaluate the identity at the function that is one on every nonempty set.
  let g : Finset V → ℝ := fun X => if X = ∅ then 0 else 1
  have hg := hBal g (if_pos rfl)
  have hTarget : (𝒵.map g).sum = 𝒵.card := by
    rw [Multiset.map_congr rfl fun B hB => if_neg fun h : B = ∅ => h𝒵 (h ▸ hB), Multiset.map_const',
      Multiset.sum_replicate, nsmul_eq_mul, mul_one]
  have hCard : (0 : ℝ) < 𝒵.card := Nat.cast_pos.mpr (Multiset.card_pos.mpr h𝒵₀)
  have hMono : 0 ≤ (ℳ.map (monoVal g)).sum := by
    refine Multiset.sum_nonneg fun r hr => ?_
    obtain ⟨⟨X, Y⟩, _, rfl⟩ := Multiset.mem_map.mp hr
    simp only [monoVal, g, Finset.union_eq_empty]
    split_ifs with h₁ h₂ h₂
    · exact (sub_self _).ge
    · exact absurd h₁.1 h₂
    · linarith
    · exact (sub_self _).ge
  have hSub : 0 ≤ (𝒮.map (subVal g)).sum := by
    refine Multiset.sum_nonneg fun r hr => ?_
    obtain ⟨⟨X, Y⟩, _, rfl⟩ := Multiset.mem_map.mp hr
    simp only [subVal, g, Finset.union_eq_empty]
    by_cases hX : X = ∅
    · by_cases hY : Y = ∅
      · simp only [hX, hY, Finset.empty_inter, and_self, if_true]
        linarith
      · simp only [hX, hY, Finset.empty_inter, and_false, if_true, if_false]
        linarith
    · by_cases hY : Y = ∅
      · simp only [hX, hY, Finset.inter_empty, and_true, if_true, if_false]
        linarith
      · simp only [hX, hY, and_false, if_false]
        split_ifs <;> linarith
  obtain ⟨⟨X, Y⟩, hMem, hPos⟩ := exists_pos_of_sum_pos (s := 𝒟) (f := condVal g) (by linarith)
  simp only [condVal, g, Finset.union_eq_empty] at hPos
  by_cases hX : X = ∅
  · subst hX
    refine ⟨Y, fun hY => ?_, hMem⟩
    simp only [hY, and_self, if_true, sub_self, lt_self_iff_false] at hPos
  · simp only [hX, false_and, if_false, sub_self, lt_self_iff_false] at hPos

/--
What cancels an unconditional source term `h(W)` that is not a
target:

* a monotonicity term of a pair `(X, Y)` with `X ∪ Y = W`,
* a submodularity term of `W` and some set `J`, or
* a source term `h(Y | W)`.

In each case the term is split off from its bag.
-/
public theorem Balanced.cancel {𝒵 : Multiset (Finset V)} {𝒟 : Multiset (CondTerm V)}
    {ℳ 𝒮 : Multiset (Finset V × Finset V)} {W : Finset V}
    (hBal : Balanced 𝒵 (⟨∅, W⟩ ::ₘ 𝒟) ℳ 𝒮) (hW : W ≠ ∅) (hW𝒵 : W ∉ 𝒵) :
    (∃ X Y ℳ₁, ℳ = (X, Y) ::ₘ ℳ₁ ∧ X ∪ Y = W) ∨
    (∃ (J : Finset V) (𝒮₁ : Multiset (Finset V × Finset V)), 𝒮.card = 𝒮₁.card + 1 ∧
      (∀ g : Finset V → ℝ, (𝒮.map (subVal g)).sum = subVal g (W, J) + (𝒮₁.map (subVal g)).sum) ∧
      (𝒮 = (W, J) ::ₘ 𝒮₁ ∨ 𝒮 = (J, W) ::ₘ 𝒮₁)) ∨
    (∃ Y 𝒟₁, 𝒟 = ⟨W, Y⟩ ::ₘ 𝒟₁) := by
  -- Compare the coefficients of `h(W)`.
  let g : Finset V → ℝ := Pi.single W 1
  have hgW : g W = 1 := Pi.single_eq_same W 1
  have hgne : ∀ {X}, X ≠ W → g X = 0 := fun h => Pi.single_eq_of_ne h 1
  have hgnn : ∀ X, 0 ≤ g X := fun X => by
    by_cases h : X = W
    · rw [h, hgW]; exact zero_le_one
    · rw [hgne h]
  have hg₀ : g ∅ = 0 := hgne hW.symm
  have hCoeff := hBal g hg₀
  have hTarget : (𝒵.map g).sum = 0 :=
    Multiset.sum_eq_zero fun r hr => by
      obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hr
      exact hgne fun h => hW𝒵 (h ▸ hB)
  rw [hTarget, Multiset.map_cons, Multiset.sum_cons, condVal, Finset.empty_union, hgW, hg₀]
    at hCoeff
  by_cases hℳ : 0 < (ℳ.map (monoVal g)).sum
  · obtain ⟨⟨X, Y⟩, hXY, hPos⟩ := exists_pos_of_sum_pos hℳ
    obtain ⟨ℳ₁, rfl⟩ := Multiset.exists_cons_of_mem hXY
    refine .inl ⟨X, Y, ℳ₁, rfl, ?_⟩
    by_contra h
    rw [monoVal, hgne h] at hPos
    linarith [hgnn X]
  by_cases h𝒮 : 0 < (𝒮.map (subVal g)).sum
  · obtain ⟨⟨X, Y⟩, hXY, hPos⟩ := exists_pos_of_sum_pos h𝒮
    obtain ⟨𝒮₁, rfl⟩ := Multiset.exists_cons_of_mem hXY
    refine .inr (.inl ?_)
    by_cases hX : X = W
    · exact ⟨Y, 𝒮₁, Multiset.card_cons _ _, fun g' => by
        rw [Multiset.map_cons, Multiset.sum_cons, hX], .inl (by rw [hX])⟩
    by_cases hY : Y = W
    · refine ⟨X, 𝒮₁, Multiset.card_cons _ _, fun g' => ?_, .inr (by rw [hY])⟩
      rw [Multiset.map_cons, Multiset.sum_cons, hY]
      simp only [subVal, Finset.union_comm X W, Finset.inter_comm X W]
      ring
    · rw [subVal, hgne hX, hgne hY] at hPos
      linarith [hgnn (X ∪ Y), hgnn (X ∩ Y)]
  · have hNeg : 0 < (𝒟.map fun t => -condVal g t).sum := by
      rw [Multiset.sum_map_neg]
      linarith
    obtain ⟨⟨X, Y⟩, hXY, hPos⟩ := exists_pos_of_sum_pos hNeg
    obtain ⟨𝒟₁, rfl⟩ := Multiset.exists_cons_of_mem hXY
    obtain rfl : X = W := by
      by_contra h
      rw [condVal, hgne h] at hPos
      linarith [hgnn (X ∪ Y)]
    exact .inr (.inr ⟨Y, 𝒟₁, rfl⟩)

end

------------------------------------------------------------
-- Bags and Weights
------------------------------------------------------------

/- A sum over a bag, grouped by its members. -/
private theorem sum_count_mul {α : Type*} [DecidableEq α] [Fintype α] (s : Multiset α)
    (f : α → ℝ) : ∑ a, (s.count a : ℝ) * f a = (s.map f).sum := by
  induction s using Multiset.induction_on with
  | empty =>
    simp only [Multiset.count_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
      Multiset.map_zero, Multiset.sum_zero]
  | cons b s ih =>
    simp only [Multiset.count_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib, ih,
      Multiset.map_cons, Multiset.sum_cons, apply_ite (Nat.cast : ℕ → ℝ), Nat.cast_one,
      Nat.cast_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact add_comm _ _

/-- There is a bag in which each `a` occurs `f a` times. -/
public theorem exists_count_eq {α : Type*} [DecidableEq α] [Fintype α] (f : α → ℕ) :
    ∃ s : Multiset α, (∀ a, s.count a = f a) ∧ s.card = ∑ a, f a := by
  refine ⟨∑ a, Multiset.replicate (f a) a, fun a => ?_, ?_⟩
  · simp only [Multiset.count_sum', Multiset.count_replicate, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
  · simp only [Multiset.card_sum, Multiset.card_replicate]

section

variable {V : Type*} [DecidableEq V]

/- A term as a pair of sets. -/
private theorem count_map_pair (𝒟 : Multiset (CondTerm V)) (X Y : Finset V) :
    (𝒟.map fun t => (t.given, t.target)).count (X, Y) = 𝒟.count ⟨X, Y⟩ := by
  refine Multiset.count_map_eq_count' (fun t : CondTerm V => (t.given, t.target)) 𝒟 ?_ ⟨X, Y⟩
  intro s t h
  cases s
  cases t
  cases h
  rfl

/-- There is a bag of terms in which each `h(Y | X)` occurs `w X Y` times. -/
public theorem exists_count_term_eq [Finite V] (w : Finset V → Finset V → ℕ) :
    ∃ 𝒟 : Multiset (CondTerm V), ∀ X Y, 𝒟.count ⟨X, Y⟩ = w X Y := by
  cases nonempty_fintype V
  obtain ⟨s, hs, _⟩ := exists_count_eq fun p : Finset V × Finset V => w p.1 p.2
  refine ⟨s.map fun p => ⟨p.1, p.2⟩, fun X Y => ?_⟩
  rw [← count_map_pair, Multiset.map_map]
  simp only [Function.comp_def, Multiset.map_id', hs]

variable [Fintype V]

private theorem sum_count_pair_mul (ℳ : Multiset (Finset V × Finset V))
    (f : Finset V → Finset V → ℝ) :
    ∑ X, ∑ Y, (ℳ.count (X, Y) : ℝ) * f X Y = (ℳ.map fun p => f p.1 p.2).sum := by
  rw [← sum_count_mul, Fintype.sum_prod_type]

/-- Weighting each term by its number of occurrences gives the sum over the bag. -/
public theorem sum_count_term_mul (𝒟 : Multiset (CondTerm V)) (f : Finset V → Finset V → ℝ) :
    ∑ X, ∑ Y, (𝒟.count ⟨X, Y⟩ : ℝ) * f X Y = (𝒟.map fun t => f t.given t.target).sum := by
  simp only [← count_map_pair, sum_count_pair_mul, Multiset.map_map, Function.comp_def]

/- The identity between bags is the flow balance of their counts. -/
private theorem balanced_iff {𝒵 : Multiset (Finset V)} {𝒟 : Multiset (CondTerm V)}
    {ℳ 𝒮 : Multiset (Finset V × Finset V)} :
    Balanced 𝒵 𝒟 ℳ 𝒮 ↔ ∀ Z, Z ≠ ∅ → excess (fun X Y => (𝒟.count ⟨X, Y⟩ : ℝ))
      (fun X Y => (ℳ.count (X, Y) : ℝ)) (fun X Y => (𝒮.count (X, Y) : ℝ)) Z = 𝒵.count Z := by
  rw [excess_eq_iff (lam := fun Z => (𝒵.count Z : ℝ))]
  simp only [sum_count_mul, sum_count_pair_mul, sum_count_term_mul]
  refine forall₂_congr fun g _ => ?_
  change (𝒟.map (condVal g)).sum = _ ↔
    _ = (𝒟.map (condVal g)).sum - (ℳ.map (monoVal g)).sum - (𝒮.map (subVal g)).sum
  constructor <;> intro h <;> linarith

/-- The number of members of a bag of pairs. -/
public theorem sum_count_pair (ℳ : Multiset (Finset V × Finset V)) :
    ∑ X, ∑ Y, ℳ.count (X, Y) = ℳ.card := by
  rw [← Fintype.sum_prod_type fun p => ℳ.count p]
  exact Multiset.sum_count_eq_card fun p _ => Finset.mem_univ p

/-- The occurrences of all pairs `(X, Y)` add up to the number of terms. -/
public theorem sum_count_term (𝒟 : Multiset (CondTerm V)) :
    ∑ X, ∑ Y, 𝒟.count ⟨X, Y⟩ = 𝒟.card := by
  simpa only [count_map_pair, Multiset.card_map] using
    sum_count_pair (𝒟.map fun t => (t.given, t.target))

/-- Counting turns a balanced identity into an integral Shannon-flow inequality. -/
public theorem Balanced.isIntegralShannonFlow {𝒵 : Multiset (Finset V)}
    {𝒟 : Multiset (CondTerm V)} {ℳ 𝒮 : Multiset (Finset V × Finset V)}
    (hBal : Balanced 𝒵 𝒟 ℳ 𝒮) (h𝒵 : 𝒵 ≠ 0) :
    IsIntegralShannonFlow (fun B => 𝒵.count B) (fun X Y => 𝒟.count ⟨X, Y⟩)
      (fun X Y => ℳ.count (X, Y)) (fun X Y => 𝒮.count (X, Y)) := by
  refine ⟨?_, balanced_iff.mp hBal⟩
  obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero h𝒵
  exact (Multiset.count_pos.mpr hB).trans_le
    (Finset.single_le_sum (f := fun B => 𝒵.count B) (fun _ _ => Nat.zero_le _) (Finset.mem_univ B))

/-- The weights `μ` and `σ` of an integral Shannon-flow inequality as bags. -/
public theorem IsIntegralShannonFlow.exists_balanced {𝒟 : Multiset (CondTerm V)}
    {𝒵 : Multiset (Finset V)} {μ σ : Finset V → Finset V → ℕ}
    (hInt : IsIntegralShannonFlow (fun B => 𝒵.count B) (fun X Y => 𝒟.count ⟨X, Y⟩) μ σ) :
    ∃ ℳ 𝒮, Balanced 𝒵 𝒟 ℳ 𝒮 ∧ ℳ.card = ∑ X, ∑ Y, μ X Y ∧ 𝒮.card = ∑ X, ∑ Y, σ X Y := by
  obtain ⟨ℳ, hℳ, hℳCard⟩ := exists_count_eq fun p : Finset V × Finset V => μ p.1 p.2
  obtain ⟨𝒮, h𝒮, h𝒮Card⟩ := exists_count_eq fun p : Finset V × Finset V => σ p.1 p.2
  refine ⟨ℳ, 𝒮, balanced_iff.mpr ?_, ?_, ?_⟩
  · simpa only [hℳ, h𝒮] using hInt.excess_eq
  · rw [hℳCard, Fintype.sum_prod_type]
  · rw [h𝒮Card, Fintype.sum_prod_type]

end

end Polymatroid
