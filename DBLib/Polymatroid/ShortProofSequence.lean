/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.RoutePass
public import DBLib.Polymatroid.WeightedProofSequence
import DBLib.Polymatroid.IdentityForm
import DBLib.Polymatroid.ProofSequenceExistence
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Short proof sequences for one target `B`. The variables of `B` are
reached one at a time. If `T` is what has been reached, then we
hold the term `h(T)` with unit weight, and all source terms
conditioned on `T` with their original weights. A round routes
unit weight from `T` to the next variable and restores the source
terms.

The number of steps depends only on the number of variables, the
number of source terms and the number of different sets `X` in
them. It does not depend on the weights.

The variables may also be reached in an order that passes through
variables outside `B`. When every source term has at most one
variable in `X`, any order of `B` works.

Key declarations:

* `Polymatroid.conditionedWeights`
* `Polymatroid.IsRoutable.exists_round`
* `Polymatroid.exists_weightedProves_of_isRoutable`
* `Polymatroid.exists_weightedProves_of_card_le_one`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

------------------------------------------------------------
-- Adding Many Sequences
------------------------------------------------------------

/- Weight one on a single term, and zero on all others. -/
private def unit (s : CondTerm V) (X Y : Finset V) : ℝ := if s = ⟨X, Y⟩ then 1 else 0

private theorem unit_nonneg (s : CondTerm V) (X Y : Finset V) : 0 ≤ unit s X Y := by
  unfold unit
  split_ifs
  · exact zero_le_one
  · exact le_rfl

private theorem count_singleton_eq_unit (s : CondTerm V) (X Y : Finset V) :
    ((({s} : Multiset (CondTerm V)).count ⟨X, Y⟩ : ℕ) : ℝ) = unit s X Y := by
  rw [Multiset.count_singleton, unit]
  by_cases h : s = ⟨X, Y⟩
  · rw [ite_eq_left h, ite_eq_left h.symm, Nat.cast_one]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), Nat.cast_zero]

/- Sequences indexed by a finite set can be added. -/
private theorem exists_sum_sequence {ι : Type*} (s : Finset ι) {L : ℕ}
    {w w' : ι → Finset V → Finset V → ℝ} (hw : ∀ i ∈ s, ∀ X Y, 0 ≤ w i X Y)
    (h : ∀ i ∈ s, ∃ steps, steps.length ≤ L ∧ IsWeightedProofSequence steps (w i) (w' i)) :
    ∃ steps, steps.length ≤ s.card * L ∧ IsWeightedProofSequence steps
      (fun X Y => ∑ i ∈ s, w i X Y) (fun X Y => ∑ i ∈ s, w' i X Y) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], Nat.zero_le _, rfl⟩
  | insert i s hi ih =>
    obtain ⟨steps₁, hLen₁, h₁⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨steps₂, hLen₂, h₂⟩ := ih (fun j hj => hw j (Finset.mem_insert_of_mem hj))
      fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨steps₁ ++ steps₂, ?_, ?_⟩
    · rw [List.length_append, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
      exact add_le_add hLen₂ hLen₁
    · simp only [Finset.sum_insert hi]
      exact h₁.add h₂ (hw i (Finset.mem_insert_self i s)) fun X Y =>
        Finset.sum_nonneg fun j hj => hw j (Finset.mem_insert_of_mem hj) X Y

------------------------------------------------------------
-- One Round
------------------------------------------------------------

variable [Fintype V]

/--
The weights of the terms after the variables of `T` have been
reached. The term `h(T)` has unit weight, and each term
`h(C | T ∪ A)` gets the weight `w A C` of the source term
`h(C | A)`. Weights of source terms that become equal are added.
-/
@[expose] public def conditionedWeights (w : Finset V → Finset V → ℝ) (T : Finset V) :
    Finset V → Finset V → ℝ := fun X Y =>
  (if X = ∅ ∧ Y = T then 1 else 0) + ∑ A, if T ∪ A = X then w A Y else 0

/- The same weights, with one summand for each source term. -/
private theorem conditionedWeights_eq (w : Finset V → Finset V → ℝ) (T X Y : Finset V) :
    conditionedWeights w T X Y = unit ⟨∅, T⟩ X Y +
      ∑ p : Finset V × Finset V, w p.1 p.2 * unit (CondTerm.conditionOn T ⟨p.1, p.2⟩) X Y := by
  have hUnit : ∀ A C : Finset V, (unit ⟨A, C⟩ X Y : ℝ) = if A = X then if C = Y then 1 else 0
      else 0 := fun A C => by
    simp only [unit, CondTerm.mk.injEq, ite_and]
  rw [Fintype.sum_prod_type]
  unfold conditionedWeights
  congr 1
  · simp only [unit, CondTerm.mk.injEq, eq_comm]
  · refine Finset.sum_congr rfl fun A _ => ?_
    simp only [CondTerm.conditionOn, hUnit]
    split_ifs
    · simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · simp only [mul_zero, Finset.sum_const_zero]

/- The occurrences of a term in the bag of a route, with one summand for each source term. -/
private theorem count_route_eq (r : List (CondTerm V)) (T X Y : Finset V) :
    ((((⟨∅, T⟩ : CondTerm V) ::ₘ ↑(r.map (CondTerm.conditionOn T)) :
      Multiset (CondTerm V)).count ⟨X, Y⟩ : ℕ) : ℝ) = unit ⟨∅, T⟩ X Y +
      ∑ p : Finset V × Finset V, (r.count ⟨p.1, p.2⟩ : ℝ) *
        unit (CondTerm.conditionOn T ⟨p.1, p.2⟩) X Y := by
  have hList : ∀ r : List (CondTerm V), (((r.map (CondTerm.conditionOn T) :
      Multiset (CondTerm V)).count ⟨X, Y⟩ : ℕ) : ℝ) =
      (r.map fun s => unit (CondTerm.conditionOn T s) X Y).sum := by
    intro r
    induction r with
    | nil => exact Nat.cast_zero
    | cons s rest ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, ← ih, ← Multiset.cons_coe,
        ← Multiset.singleton_add, Multiset.count_add, Nat.cast_add, count_singleton_eq_unit]
  rw [← Multiset.singleton_add, Multiset.count_add, Nat.cast_add, count_singleton_eq_unit, hList,
    Fintype.sum_prod_type]
  congr 1
  have h := sum_count_term_mul (r : Multiset (CondTerm V))
    fun A C => unit (CondTerm.conditionOn T ⟨A, C⟩) X Y
  rw [Multiset.map_coe, Multiset.sum_coe] at h
  simp only [Multiset.coe_count] at h
  exact h.symm

/--
One round. If unit weight can be routed from `T` to `Z`, then a
weighted proof sequence replaces the starting set `T` by `T ∪ Z`:
it turns `h(T)` and the source terms conditioned on `T` into
`h(T ∪ Z)` and the source terms conditioned on `T ∪ Z`.

Let `k` be the number of source terms with nonzero weight, and let
`p` be the number of different sets `X` in them. At most `k + 1`
routes take at most `5 * p` steps each, and at most `k` steps move
the weight that the routes do not use.
-/
public theorem IsRoutable.exists_round {w : Finset V → Finset V → ℝ} {T Z : Finset V}
    (h : IsRoutable w T Z) :
    ∃ steps, IsWeightedProofSequence steps (conditionedWeights w T)
        (conditionedWeights w (T ∪ Z)) ∧
      steps.length ≤
        ((Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card + 1) *
          (5 * (Finset.univ.filter fun X => ∃ Y, w X Y ≠ 0).card) +
        (Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card := by
  obtain ⟨R, f, hR, hSum, hCap, hCard⟩ := h.exists_few_routes
  let K := Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0
  -- The weight of each source term that no route uses.
  let u : Finset V × Finset V → ℝ := fun p => w p.1 p.2 - ∑ r ∈ R, f r * r.count ⟨p.1, p.2⟩
  have hu : ∀ p, 0 ≤ u p := fun p => sub_nonneg.mpr (hCap p.1 p.2)
  have huK : ∀ p, p ∉ K → u p = 0 := fun p hp => by
    have hw : w p.1 p.2 = 0 := by
      by_contra hne
      exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hne⟩)
    have hUsed : 0 ≤ ∑ r ∈ R, f r * (r.count ⟨p.1, p.2⟩ : ℝ) :=
      Finset.sum_nonneg fun r hr => mul_nonneg (hR r hr).2.1.le (Nat.cast_nonneg _)
    have hp := hu p
    simp only [u, hw] at hp ⊢
    linarith
  let bag : List (CondTerm V) → Finset V → Multiset (CondTerm V) := fun r S =>
    (⟨∅, S⟩ : CondTerm V) ::ₘ ↑(r.map (CondTerm.conditionOn S))
  -- Follow each route with its weight.
  obtain ⟨steps₁, hLen₁, h₁⟩ := exists_sum_sequence R
    (L := 5 * (Finset.univ.filter fun X => ∃ Y, w X Y ≠ 0).card)
    (w := fun r X Y => f r * ((bag r T).count ⟨X, Y⟩ : ℝ))
    (w' := fun r X Y => f r * ((bag r (T ∪ Z)).count ⟨X, Y⟩ : ℝ))
    (fun r hr X Y => mul_nonneg (hR r hr).2.1.le (Nat.cast_nonneg _)) fun r hr => by
      obtain ⟨hRoute, hf, hLen⟩ := hR r hr
      obtain ⟨steps, hSteps, hSeq⟩ := hRoute.exists_pass (Finset.Subset.refl T)
      refine ⟨_, ?_, hSeq.isWeightedProofSequence.scale hf.le⟩
      rw [List.length_map, List.length_map, hSteps]
      exact Nat.mul_le_mul_left 5 hLen
  -- Condition the rest of each source term on `Z`.
  obtain ⟨steps₂, hLen₂, h₂⟩ := exists_sum_sequence K (L := 1)
    (w := fun p X Y => u p * unit (CondTerm.conditionOn T ⟨p.1, p.2⟩) X Y)
    (w' := fun p X Y => u p * unit (CondTerm.conditionOn (T ∪ Z) ⟨p.1, p.2⟩) X Y)
    (fun p _ X Y => mul_nonneg (hu p) (unit_nonneg _ X Y)) fun p _ => by
      have hSeq := (((ProofStep.submodularity (T ∪ p.1) p.2 Z).isProofSequence
        0).isWeightedProofSequence).scale (hu p)
      simp only [ProofStep.consumes, ProofStep.produces, zero_add, count_singleton_eq_unit,
        Finset.union_right_comm T p.1 Z] at hSeq
      exact ⟨_, le_rfl, hSeq⟩
  have hEnds : ∀ S, (fun X Y => (∑ r ∈ R, f r * ((bag r S).count ⟨X, Y⟩ : ℝ)) +
      ∑ p ∈ K, u p * unit (CondTerm.conditionOn S ⟨p.1, p.2⟩) X Y) = conditionedWeights w S := by
    intro S
    funext X Y
    have hK : ∑ p ∈ K, u p * unit (CondTerm.conditionOn S ⟨p.1, p.2⟩) X Y =
        ∑ p, u p * unit (CondTerm.conditionOn S ⟨p.1, p.2⟩) X Y :=
      Finset.sum_subset (Finset.subset_univ K) fun p _ hp => by rw [huK p hp, zero_mul]
    simp only [bag, count_route_eq]
    rw [hK, conditionedWeights_eq]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hSum, one_mul, Finset.mul_sum]
    rw [Finset.sum_comm, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [u, ← mul_assoc, ← Finset.sum_mul]
    ring
  have hAll := h₁.add h₂
    (fun X Y => Finset.sum_nonneg fun r hr => mul_nonneg (hR r hr).2.1.le (Nat.cast_nonneg _))
    (fun X Y => Finset.sum_nonneg fun p _ => mul_nonneg (hu p) (unit_nonneg _ X Y))
  rw [hEnds, hEnds] at hAll
  refine ⟨_, hAll, ?_⟩
  rw [List.length_append]
  refine add_le_add (hLen₁.trans (Nat.mul_le_mul_right _ hCard)) ?_
  rwa [mul_one] at hLen₂

------------------------------------------------------------
-- The First and the Last Step
------------------------------------------------------------

/-
Before the first round we need `h(∅)` with unit weight. Each route
starts with an unconditional source term `h(Y)`, and decomposing
it into `h(∅)` and `h(Y | ∅)` creates `h(∅)` at no cost.
-/
private theorem IsRoutable.exists_start {w : Finset V → Finset V → ℝ} {Z : Finset V}
    (hw : ∀ X Y, 0 ≤ w X Y) (h : IsRoutable w ∅ Z) (hZ : Z.Nonempty) :
    ∃ steps, IsWeightedProofSequence steps w (conditionedWeights w ∅) ∧
      steps.length ≤
        (Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card + 1 := by
  classical
  obtain ⟨R, f, hR, hSum, hCap, hCard⟩ := h.exists_few_routes
  have hStart : ∀ R' ⊆ R, ∃ steps, steps.length ≤ R'.card ∧ IsWeightedProofSequence steps w
      (fun X Y => w X Y + (∑ r ∈ R', f r) * unit ⟨∅, ∅⟩ X Y) := by
    intro R'
    induction R' using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨[], le_rfl, ?_⟩
      simp only [Finset.sum_empty, zero_mul, add_zero]
      rfl
    | insert r R' hr ih =>
      intro hSub
      obtain ⟨steps, hLen, hSeq⟩ := ih ((Finset.subset_insert r R').trans hSub)
      have hrR := hSub (Finset.mem_insert_self r R')
      obtain ⟨hRoute, hf, _⟩ := hR r hrR
      -- The route starts with an unconditional source term of enough weight.
      obtain ⟨Y, hY⟩ : ∃ Y, (⟨∅, Y⟩ : CondTerm V) ∈ r := by
        cases r with
        | nil => exact absurd (Finset.subset_empty.mp hRoute) hZ.ne_empty
        | cons s rest =>
          have hGiven : s.given = ∅ := Finset.subset_empty.mp hRoute.1
          exact ⟨s.target, hGiven ▸ List.mem_cons_self⟩
      have hfw : f r ≤ w ∅ Y := by
        refine le_trans ?_ ((Finset.single_le_sum
          (f := fun r => f r * (r.count ⟨∅, Y⟩ : ℝ))
          (fun r hr => mul_nonneg (hR r hr).2.1.le (Nat.cast_nonneg _)) hrR).trans (hCap ∅ Y))
        exact le_mul_of_one_le_right hf.le (Nat.one_le_cast.mpr (List.count_pos_iff.mpr hY))
      have hc : 0 ≤ ∑ r ∈ R', f r := Finset.sum_nonneg fun r' hr' =>
        (hR r' (hSub (Finset.mem_insert_of_mem hr'))).2.1.le
      refine ⟨steps ++ [⟨f r, .decomposition ∅ Y⟩], ?_, hSeq.append ⟨hf.le, fun X Y' => ?_, ?_⟩⟩
      · rw [List.length_append, Finset.card_insert_of_notMem hr]
        exact Nat.succ_le_succ hLen
      · simp only [ProofStep.consumes, Finset.empty_union, count_singleton_eq_unit]
        refine le_add_of_le_of_nonneg ?_ (mul_nonneg hc (unit_nonneg _ X Y'))
        unfold unit
        split_ifs with hEq
        · rw [mul_one]
          cases hEq
          exact hfw
        · rw [mul_zero]
          exact hw X Y'
      · funext X Y'
        simp only [WeightedStep.apply, ProofStep.consumes, ProofStep.produces, Finset.empty_union,
          Multiset.insert_eq_cons, ← Multiset.singleton_add, Multiset.count_add, Nat.cast_add,
          count_singleton_eq_unit, Finset.sum_insert hr]
        ring
  obtain ⟨steps, hLen, hSeq⟩ := hStart R (Finset.Subset.refl R)
  refine ⟨steps, ?_, hLen.trans hCard⟩
  convert hSeq using 1
  funext X Y
  have hUnit : (unit ⟨∅, ∅⟩ X Y : ℝ) = if X = ∅ ∧ Y = ∅ then 1 else 0 := by
    simp only [unit, CondTerm.mk.injEq, eq_comm]
  rw [hSum, one_mul, add_comm (w X Y), hUnit]
  simp only [conditionedWeights, Finset.empty_union, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/- Something can be routed only if some source term has nonzero weight. -/
private theorem IsRoutable.card_pos {w : Finset V → Finset V → ℝ} {Z : Finset V}
    (h : IsRoutable w ∅ Z) (hZ : Z.Nonempty) :
    0 < (Finset.univ.filter fun X => ∃ Y, w X Y ≠ 0).card ∧
      0 < (Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card := by
  obtain ⟨R, f, hR, hSum, _⟩ := h.exists_few_routes
  obtain ⟨r, hr⟩ : R.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    rintro rfl
    exact zero_ne_one hSum
  obtain ⟨hRoute, _, hLen⟩ := hR r hr
  have hPos : 0 < r.length := by
    cases r with
    | nil => exact absurd (Finset.subset_empty.mp hRoute) hZ.ne_empty
    | cons s rest => exact Nat.succ_pos _
  have hX := hPos.trans_le hLen
  obtain ⟨X, hMem⟩ := Finset.card_pos.mp hX
  obtain ⟨Y, hY⟩ := (Finset.mem_filter.mp hMem).2
  exact ⟨hX, Finset.card_pos.mpr ⟨(X, Y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hY⟩⟩⟩

/- One round for each variable of a list. -/
private theorem exists_rounds {w : Finset V → Finset V → ℝ} (order : List V) (T : Finset V)
    (hRoute : ∀ l₁ t l₂, order = l₁ ++ t :: l₂ → IsRoutable w (T ∪ l₁.toFinset) {t}) :
    ∃ steps, IsWeightedProofSequence steps (conditionedWeights w T)
        (conditionedWeights w (T ∪ order.toFinset)) ∧
      steps.length ≤ order.length *
        (((Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card + 1) *
          (5 * (Finset.univ.filter fun X => ∃ Y, w X Y ≠ 0).card) +
        (Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card) := by
  induction order generalizing T with
  | nil => exact ⟨[], by rw [List.toFinset_nil, Finset.union_empty]; rfl, Nat.zero_le _⟩
  | cons t rest ih =>
    have hFirst := hRoute [] t rest rfl
    rw [List.toFinset_nil, Finset.union_empty] at hFirst
    obtain ⟨steps₁, h₁, hLen₁⟩ := hFirst.exists_round
    obtain ⟨steps₂, h₂, hLen₂⟩ := ih (T ∪ {t}) fun l₁ t' l₂ hEq => by
      have h := hRoute (t :: l₁) t' l₂ (by rw [hEq]; rfl)
      rwa [List.toFinset_cons, Finset.insert_eq, ← Finset.union_assoc] at h
    refine ⟨steps₁ ++ steps₂, ?_, ?_⟩
    · rw [List.toFinset_cons, Finset.insert_eq, ← Finset.union_assoc]
      exact h₁.append h₂
    · rw [List.length_append, List.length_cons, Nat.succ_mul, add_comm]
      exact add_le_add hLen₂ hLen₁

------------------------------------------------------------
-- Short Proof Sequences
------------------------------------------------------------

/- The first steps, the rounds and the last step together. -/
private theorem length_bound {m k p a b : ℕ} (hm : 0 < m) (hk : 0 < k) (hp : 0 < p)
    (ha : a ≤ k + 1) (hb : b ≤ m * ((k + 1) * (5 * p) + k)) :
    a + b + 1 ≤ 14 * m * k * p := by
  have hRound : (k + 1) * (5 * p) + k ≤ 11 * (k * p) := by nlinarith
  have hRounds : m * ((k + 1) * (5 * p) + k) ≤ 11 * (m * (k * p)) :=
    (Nat.mul_le_mul_left m hRound).trans_eq (by ring)
  have hkp : k ≤ k * p := Nat.le_mul_of_pos_right k hp
  have hmkp : k * p ≤ m * (k * p) := Nat.le_mul_of_pos_left _ hm
  calc a + b + 1 ≤ 14 * (m * (k * p)) := by omega
    _ = 14 * m * k * p := by ring

/--
Let `order` be a list of variables that contains the nonempty set
`B`. Suppose that unit weight can be routed to each variable of the
list from the set of the variables before it. Then weighted steps
prove `h(B) ≤ ∑ X, ∑ Y, w X Y * h(Y | X)`. The number of steps is
at most `14 * m * k * p`, where `m` is the length of the list, `k`
is the number of source terms with nonzero weight, and `p` is the
number of different sets `X` in them.
-/
public theorem exists_weightedProves_of_isRoutable {w : Finset V → Finset V → ℝ} {B : Finset V}
    (hw : ∀ X Y, 0 ≤ w X Y) (hB : B.Nonempty) (order : List V) (hOrder : ∀ v ∈ B, v ∈ order)
    (hRoute : ∀ l₁ t l₂, order = l₁ ++ t :: l₂ → IsRoutable w l₁.toFinset {t}) :
    ∃ steps, WeightedProves steps w (fun Z => if Z = B then 1 else 0) ∧
      steps.length ≤ 14 * order.length *
        (Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card *
        (Finset.univ.filter fun X => ∃ Y, w X Y ≠ 0).card := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨t, rest, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem (hOrder b hb))
  obtain ⟨steps₁, h₁, hLen₁⟩ := (hRoute [] t rest rfl).exists_start hw (Finset.singleton_nonempty t)
  obtain ⟨steps₂, h₂, hLen₂⟩ := exists_rounds (t :: rest) ∅ fun l₁ t' l₂ hEq => by
    rw [Finset.empty_union]
    exact hRoute l₁ t' l₂ hEq
  -- In the end, go down from the set of all variables in the list to `B`.
  have hSub : B ∪ (∅ ∪ (t :: rest).toFinset) = ∅ ∪ (t :: rest).toFinset :=
    Finset.union_eq_right.mpr fun v hv => by
      rw [Finset.empty_union]
      exact List.mem_toFinset.mpr (hOrder v hv)
  let L := ∅ ∪ (t :: rest).toFinset
  have hEnd : ∀ X Y, unit ⟨∅, L⟩ X Y ≤ conditionedWeights w L X Y := fun X Y => by
    rw [conditionedWeights_eq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun p _ =>
      mul_nonneg (hw _ _) (unit_nonneg _ X Y))
  refine ⟨steps₁ ++ steps₂ ++ [⟨1, .monotonicity B L⟩], ⟨_, (h₁.append h₂).append
    ⟨zero_le_one, fun X Y => ?_, rfl⟩, fun Z => ?_⟩, ?_⟩
  · rw [one_mul]
    simp only [ProofStep.consumes, L, hSub, count_singleton_eq_unit]
    exact hEnd X Y
  · have hZ : (if Z = B then (1 : ℝ) else 0) = unit ⟨∅, B⟩ ∅ Z := by
      simp only [unit, CondTerm.mk.injEq, true_and, eq_comm]
    have h := hEnd ∅ Z
    change (if Z = B then (1 : ℝ) else 0) ≤ _
    rw [hZ]
    simp only [WeightedStep.apply, ProofStep.consumes, ProofStep.produces, L, hSub,
      count_singleton_eq_unit, one_mul] at h ⊢
    linarith
  · obtain ⟨hp, hk⟩ := (hRoute [] t rest rfl).card_pos (Finset.singleton_nonempty t)
    have hm : 0 < (t :: rest).length := Nat.succ_pos _
    rw [List.length_append, List.length_append]
    exact length_bound hm hk hp hLen₁ hLen₂

/--
Suppose that every source term with nonzero weight has at most one
variable in `X`, that the weights are nonnegative, and that
`h(B) ≤ ∑ X, ∑ Y, w X Y * h(Y | X)` holds for every polymatroid.
Then it has a weighted proof sequence with at most
`14 * |B| * k * (n + 1)` steps, where `k` is the number of source
terms with nonzero weight and `n` is the size of `V`. The weights
can be any real numbers, and the bound does not depend on them.
-/
public theorem exists_weightedProves_of_card_le_one {w : Finset V → Finset V → ℝ} {B : Finset V}
    (hw : ∀ X Y, 0 ≤ w X Y) (hB : B.Nonempty) (hCard : ∀ X Y, w X Y ≠ 0 → X.card ≤ 1)
    (hLe : ∀ h : Polymatroid V, h B ≤ ∑ X, ∑ Y, w X Y * h.cond Y X) :
    ∃ steps, WeightedProves steps w (fun Z => if Z = B then 1 else 0) ∧
      steps.length ≤ 14 * B.card *
        (Finset.univ.filter fun p : Finset V × Finset V => w p.1 p.2 ≠ 0).card *
        (Fintype.card V + 1) := by
  obtain ⟨steps, hSteps, hLen⟩ := exists_weightedProves_of_isRoutable hw hB B.toList
    (fun v hv => Finset.mem_toList.mpr hv) fun l₁ t l₂ hEq =>
      isRoutable_of_card_le_one hw hCard hLe
        (Finset.mem_toList.mp (hEq ▸ List.mem_append_right l₁ List.mem_cons_self)) _
  rw [Finset.length_toList] at hLen
  refine ⟨steps, hSteps, hLen.trans (Nat.mul_le_mul_left _ ?_)⟩
  -- The sets `X` are among the empty set and the singletons.
  have hSub : (Finset.univ.filter fun X => ∃ Y, w X Y ≠ 0) ⊆
      insert ∅ (Finset.univ.image fun v : V => ({v} : Finset V)) := by
    intro X hX
    obtain ⟨Y, hY⟩ := (Finset.mem_filter.mp hX).2
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hCard X Y hY) with h | h
    · exact Finset.mem_insert.mpr (.inl (Finset.card_eq_zero.mp h))
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  exact (Finset.card_le_card hSub).trans ((Finset.card_insert_le _ _).trans
    (Nat.succ_le_succ Finset.card_image_le))

end Polymatroid
