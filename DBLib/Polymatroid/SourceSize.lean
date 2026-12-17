/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.IdentityForm
public import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The number of source terms. An integral Shannon-flow inequality
may have many more source terms than its targets need. With `n`
variables, `n ^ 2` source terms for each target are enough, and
the others can be set aside.

The proof changes the identity in two ways. First, if more source
terms `h(Y)` contain a variable `v` than there are targets, then
everything else is conditioned on `v`. So few source terms are
unconditional. Second, monotonicity is postponed. A monotonicity
term of a pair `(X, Y)` gives up the variables of `Y` and continues
with `h(X)`. If `X` is not empty, then some other term of the
identity uses `h(X)`, and it can use `h(X ∪ Y)` instead. In the
end, every monotonicity term goes down to the empty set.

Evaluating the new identity at one set function bounds the number
of source terms. Both changes only condition source terms on
larger sets and make targets larger, so the original source terms
and targets can be put back.

Key declarations:

* `Polymatroid.Balanced.exists_postponed`
* `Polymatroid.Balanced.exists_few_source_terms`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

------------------------------------------------------------
-- Postponing Monotonicity
------------------------------------------------------------

/- The second term is the first one, conditioned on a larger set. -/
private instance : IsTrans (CondTerm V) fun s t => s.given ⊆ t.given ∧ s.target = t.target :=
  ⟨fun _ _ _ h₁ h₂ => ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩⟩

/-
This number goes down whenever a monotonicity term is postponed.
The variables missing from each set count twice, because
postponing can add one monotonicity term.
-/
private def postponeSize [Fintype V] (𝒵 : Multiset (Finset V)) (𝒟 : Multiset (CondTerm V))
    (ℳ 𝒮 : Multiset (Finset V × Finset V)) : ℕ :=
  2 * ((𝒵.map fun B => Bᶜ.card).sum + (𝒟.map fun t => t.givenᶜ.card).sum +
    (𝒮.map fun p => p.1ᶜ.card + p.2ᶜ.card).sum) + ℳ.card

/--
Monotonicity can be postponed until it goes down to the empty set.
The targets may become larger, and each source term `h(Y | X)` may
turn into some `h(Y | X')` with `X ⊆ X'`. The number of targets and
the number of source terms stay the same.
-/
public theorem Balanced.exists_postponed [Finite V] {𝒵 : Multiset (Finset V)}
    {𝒟 : Multiset (CondTerm V)} {ℳ 𝒮 : Multiset (Finset V × Finset V)}
    (hBal : Balanced 𝒵 𝒟 ℳ 𝒮) :
    ∃ 𝒵' 𝒟' ℳ' 𝒮', Balanced 𝒵' 𝒟' ℳ' 𝒮' ∧ Multiset.Rel (· ⊆ ·) 𝒵 𝒵' ∧
      Multiset.Rel (fun s t => s.given ⊆ t.given ∧ s.target = t.target) 𝒟 𝒟' ∧
      ∀ p ∈ ℳ', p.1 = ∅ := by
  classical
  cases nonempty_fintype V
  have h𝒵Refl : ∀ 𝒵 : Multiset (Finset V), Multiset.Rel (· ⊆ ·) 𝒵 𝒵 := fun 𝒵 =>
    Multiset.rel_refl_of_refl_on fun B _ => Finset.Subset.refl B
  have h𝒟Refl : ∀ 𝒟 : Multiset (CondTerm V),
      Multiset.Rel (fun s t => s.given ⊆ t.given ∧ s.target = t.target) 𝒟 𝒟 := fun 𝒟 =>
    Multiset.rel_refl_of_refl_on fun s _ => ⟨Finset.Subset.refl s.given, rfl⟩
  induction hn : postponeSize 𝒵 𝒟 ℳ 𝒮 using Nat.strong_induction_on
    generalizing 𝒵 𝒟 ℳ 𝒮 with
  | _ n ih =>
  subst hn
  by_cases hDone : ∀ p ∈ ℳ, p.1 = ∅
  · exact ⟨𝒵, 𝒟, ℳ, 𝒮, hBal, h𝒵Refl 𝒵, h𝒟Refl 𝒟, hDone⟩
  simp only [not_forall] at hDone
  obtain ⟨⟨X, Y⟩, hMem, hX⟩ := hDone
  obtain ⟨ℳ, rfl⟩ := Multiset.exists_cons_of_mem hMem
  by_cases hY : Y ⊆ X
  · -- The term is zero, so drop it.
    refine ih _ ?_ (ℳ := ℳ) (𝒮 := 𝒮) (fun g hg => ?_) rfl
    · simp only [postponeSize, Multiset.card_cons]
      omega
    · have h := hBal g hg
      simp only [Multiset.map_cons, Multiset.sum_cons, monoVal, Finset.union_eq_left.mpr hY] at h ⊢
      linarith
  have hLt : (X ∪ Y)ᶜ.card < Xᶜ.card := Finset.card_lt_card
    (Finset.compl_ssubset_compl.mpr
    ⟨Finset.subset_union_left, fun h => hY (Finset.subset_union_right.trans h)⟩)
  by_cases hX𝒵 : X ∈ 𝒵
  · -- Raise the target `h(X)` to `h(X ∪ Y)`.
    obtain ⟨𝒵, rfl⟩ := Multiset.exists_cons_of_mem hX𝒵
    obtain ⟨𝒵', 𝒟', ℳ', 𝒮', hBal', h𝒵, h𝒟, hℳ⟩ := ih _ (by
      simp only [postponeSize, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      omega) (𝒵 := (X ∪ Y) ::ₘ 𝒵) (𝒟 := 𝒟) (ℳ := ℳ) (𝒮 := 𝒮) (fun g hg => by
        have h := hBal g hg
        simp only [Multiset.map_cons, Multiset.sum_cons, monoVal] at h ⊢
        linarith) rfl
    exact ⟨𝒵', 𝒟', ℳ', 𝒮', hBal', (Multiset.Rel.cons Finset.subset_union_left
      (h𝒵Refl 𝒵)).trans _ h𝒵, h𝒟, hℳ⟩
  -- Otherwise move the term to the other side, and look for what cancels `h(X)`.
  have hMove : Balanced ((X ∪ Y) ::ₘ 𝒵) (⟨∅, X⟩ ::ₘ 𝒟) ℳ 𝒮 := fun g hg => by
    have h := hBal g hg
    simp only [Multiset.map_cons, Multiset.sum_cons, condVal, monoVal, Finset.empty_union,
      hg] at h ⊢
    linarith
  have hNotMem : X ∉ (X ∪ Y) ::ₘ 𝒵 := fun h => (Multiset.mem_cons.mp h).elim
    (fun h => hY (Finset.union_eq_left.mp h.symm)) hX𝒵
  rcases hMove.cancel hX hNotMem with
    ⟨A, B, ℳ₁, rfl, hUnion⟩ | ⟨J, 𝒮₁, -, h𝒮Val, h𝒮⟩ | ⟨Y', 𝒟₁, rfl⟩
  · -- Merge two monotonicity terms into one.
    refine ih _ ?_ (ℳ := (A, X ∪ Y) ::ₘ ℳ₁) (𝒮 := 𝒮) (fun g hg => ?_) rfl
    · simp only [postponeSize, Multiset.card_cons]
      omega
    · have h := hBal g hg
      have hA : A ∪ (X ∪ Y) = X ∪ Y := by rw [← hUnion, ← Finset.union_assoc,
        ← Finset.union_assoc, Finset.union_self]
      simp only [Multiset.map_cons, Multiset.sum_cons, monoVal, hUnion, hA] at h ⊢
      linarith
  · -- Use `h(X ∪ Y)` in the submodularity term of `X` and `J`.
    have h𝒮Size : (𝒮.map fun p => p.1ᶜ.card + p.2ᶜ.card).sum =
        Xᶜ.card + Jᶜ.card + (𝒮₁.map fun p => p.1ᶜ.card + p.2ᶜ.card).sum := by
      rcases h𝒮 with rfl | rfl <;> simp only [Multiset.map_cons, Multiset.sum_cons, add_comm]
    refine ih _ ?_ (ℳ := (X ∪ J, Y) ::ₘ (X ∩ J, (X ∪ Y) ∩ J) ::ₘ ℳ) (𝒮 := (X ∪ Y, J) ::ₘ 𝒮₁)
      (fun g hg => ?_) rfl
    · simp only [postponeSize, h𝒮Size, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      omega
    · have h := hBal g hg
      rw [h𝒮Val] at h
      simp only [Multiset.map_cons, Multiset.sum_cons, monoVal, subVal,
        Finset.union_right_comm X J Y, Finset.union_eq_right.mpr
          (Finset.inter_subset_inter_right (u := J) (Finset.subset_union_left (s₁ := X) (s₂ := Y)))]
        at h ⊢
      linarith
  · -- Condition the source term `h(Y' | X)` on `X ∪ Y`.
    obtain ⟨𝒵', 𝒟', ℳ', 𝒮', hBal', h𝒵, h𝒟, hℳ⟩ := ih _ (by
      simp only [postponeSize, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
      omega) (𝒵 := 𝒵) (𝒟 := ⟨X ∪ Y, Y'⟩ ::ₘ 𝒟₁) (ℳ := (X ∪ Y', Y) ::ₘ ℳ) (𝒮 := 𝒮)
      (fun g hg => by
        have h := hBal g hg
        simp only [Multiset.map_cons, Multiset.sum_cons, condVal, monoVal,
          Finset.union_right_comm X Y' Y] at h ⊢
        linarith) rfl
    exact ⟨𝒵', 𝒟', ℳ', 𝒮', hBal', h𝒵, (Multiset.Rel.cons
      ⟨Finset.subset_union_left, rfl⟩ (h𝒟Refl 𝒟₁)).trans _ h𝒟, hℳ⟩

------------------------------------------------------------
-- Conditioning on a Variable
------------------------------------------------------------

/- The total size of the sets `Y` in the unconditional source terms `h(Y)`. -/
private def unconditionalSize (𝒟 : Multiset (CondTerm V)) : ℕ :=
  (𝒟.map fun t => if t.given = ∅ then t.target.card else 0).sum

/- Count the unconditional source terms that contain each variable. -/
private theorem unconditionalSize_eq [Fintype V] (𝒟 : Multiset (CondTerm V)) :
    unconditionalSize 𝒟 = ∑ v, 𝒟.countP fun t => t.given = ∅ ∧ v ∈ t.target := by
  induction 𝒟 using Multiset.induction_on with
  | empty => simp only [unconditionalSize, Multiset.map_zero, Multiset.sum_zero,
      Multiset.countP_zero, Finset.sum_const_zero]
  | cons t 𝒟 ih =>
    rw [unconditionalSize, Multiset.map_cons, Multiset.sum_cons, ← unconditionalSize, ih]
    simp only [Multiset.countP_cons, Finset.sum_add_distrib, add_comm]
    by_cases ht : t.given = ∅
    · simp only [ht, ite_true, true_and, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.card_eq_sum_ones]
    · simp only [ht, ite_false, false_and, Finset.sum_const_zero]

/- Conditioning makes the unconditional source terms fewer. -/
private theorem unconditionalSize_le {𝒟 𝒟' : Multiset (CondTerm V)}
    (h : Multiset.Rel (fun s t => s.given ⊆ t.given ∧ s.target = t.target) 𝒟 𝒟') :
    unconditionalSize 𝒟' ≤ unconditionalSize 𝒟 := by
  induction h with
  | zero => exact le_rfl
  | @cons s t _ _ hst _ ih =>
    simp only [unconditionalSize, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    refine Nat.add_le_add ?_ ih
    by_cases ht : t.given = ∅
    · rw [ite_eq_left ht, ite_eq_left (Finset.subset_empty.mp (ht ▸ hst.1)), hst.2]
    · rw [ite_eq_right ht]
      exact Nat.zero_le _

/-
If more source terms `h(Y)` contain a variable `v` than there are
targets, keep one for each target and condition everything else on
`v`. Each target `h(B)` turns into `h(B ∪ {v})`.
-/
private theorem Balanced.exists_conditioned [Fintype V] {𝒵 : Multiset (Finset V)}
    {𝒟 : Multiset (CondTerm V)} {ℳ 𝒮 : Multiset (Finset V × Finset V)}
    (hBal : Balanced 𝒵 𝒟 ℳ 𝒮) :
    ∃ 𝒵' 𝒟' ℳ' 𝒮', Balanced 𝒵' 𝒟' ℳ' 𝒮' ∧ Multiset.Rel (· ⊆ ·) 𝒵 𝒵' ∧
      Multiset.Rel (fun s t => s.given ⊆ t.given ∧ s.target = t.target) 𝒟 𝒟' ∧
      unconditionalSize 𝒟' ≤ Fintype.card V * 𝒵.card := by
  classical
  by_cases hMany : ∃ v, 𝒵.card ≤ 𝒟.countP fun t => t.given = ∅ ∧ v ∈ t.target
  · obtain ⟨v, hv⟩ := hMany
    rw [Multiset.countP_eq_card_filter] at hv
    obtain ⟨𝒦, h𝒦⟩ := Multiset.card_pos_iff_exists_mem.mp (Multiset.card_powersetCard _ _ ▸
      Nat.choose_pos hv)
    obtain ⟨h𝒦, h𝒦Card⟩ := Multiset.mem_powersetCard.mp h𝒦
    obtain ⟨h𝒦Le, h𝒦Mem⟩ := Multiset.le_filter.mp h𝒦
    obtain ⟨ℛ, rfl⟩ := Multiset.le_iff_exists_add.mp h𝒦Le
    refine ⟨𝒵.map (· ∪ {v}), 𝒦 + ℛ.map fun t => ⟨t.given ∪ {v}, t.target⟩,
      ℳ.map fun p => (p.1 ∪ {v}, p.2), 𝒮.map fun p => (p.1 ∪ {v}, p.2 ∪ {v}),
      fun g hg => ?_, ?_, ?_, ?_⟩
    · -- Apply the identity to the contraction of `g` by `v`.
      let g' : Finset V → ℝ := fun X => g (X ∪ {v}) - g {v}
      have h := hBal g' (by simp only [g', Finset.empty_union, sub_self])
      have hKeep : ∀ t ∈ 𝒦, condVal g' t = condVal g t - g {v} := fun t ht => by
        obtain ⟨hGiven, hTarget⟩ := h𝒦Mem t ht
        simp only [g', condVal, hGiven, Finset.empty_union, hg, sub_self, sub_zero,
          Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hTarget)]
      have hCond : condVal g' = fun t => condVal g ⟨t.given ∪ {v}, t.target⟩ := funext fun t => by
        simp only [g', condVal, Finset.union_right_comm, sub_sub_sub_cancel_right]
      have hMono : monoVal g' = fun p => monoVal g (p.1 ∪ {v}, p.2) := funext fun p => by
        simp only [g', monoVal, Finset.union_right_comm, sub_sub_sub_cancel_right]
      have hSub : subVal g' = fun p => subVal g (p.1 ∪ {v}, p.2 ∪ {v}) := funext fun p => by
        simp only [g', subVal, ← Finset.union_union_distrib_right,
          ← Finset.inter_union_distrib_right]
        ring
      rw [Multiset.map_add, Multiset.sum_add, Multiset.map_congr rfl hKeep, hCond, hMono, hSub,
        Multiset.sum_map_sub, Multiset.sum_map_sub, Multiset.map_const', Multiset.map_const',
        Multiset.sum_replicate, Multiset.sum_replicate, h𝒦Card] at h
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_map, Function.comp_def]
      linarith
    · exact Multiset.rel_map_right.mpr
        (Multiset.rel_refl_of_refl_on fun B _ => Finset.subset_union_left)
    · exact .add (Multiset.rel_refl_of_refl_on fun t _ => ⟨Finset.Subset.refl _, rfl⟩)
        (Multiset.rel_map_right.mpr
          (Multiset.rel_refl_of_refl_on fun t _ => ⟨Finset.subset_union_left, rfl⟩))
    · simp only [unconditionalSize, Multiset.map_add, Multiset.sum_add, Multiset.map_map,
        Function.comp_def, Finset.union_eq_empty, (Finset.singleton_nonempty _).ne_empty, and_false,
        ite_false, Multiset.map_const', Multiset.sum_replicate, smul_zero, add_zero]
      refine (Multiset.sum_le_card_nsmul _ (Fintype.card V) fun k hk => ?_).trans_eq
        (by rw [Multiset.card_map, h𝒦Card, smul_eq_mul, mul_comm])
      obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hk
      split_ifs
      · exact Finset.card_le_univ _
      · exact Nat.zero_le _
  · simp only [not_exists, not_le] at hMany
    refine ⟨𝒵, 𝒟, ℳ, 𝒮, hBal, Multiset.rel_refl_of_refl_on fun B _ => Finset.Subset.refl B,
      Multiset.rel_refl_of_refl_on fun t _ => ⟨Finset.Subset.refl _, rfl⟩, ?_⟩
    rw [unconditionalSize_eq]
    exact (Finset.sum_le_card_nsmul _ _ _ fun v _ => (hMany v).le).trans_eq
      (by rw [smul_eq_mul, Finset.card_univ])

------------------------------------------------------------
-- The Number of Source Terms
------------------------------------------------------------

/- Larger targets give the original ones, with more monotonicity terms. -/
private theorem exists_restore_targets {𝒵 𝒵' : Multiset (Finset V)}
    (h : Multiset.Rel (· ⊆ ·) 𝒵 𝒵') : ∃ ℳ : Multiset (Finset V × Finset V),
      ∀ g : Finset V → ℝ, (𝒵'.map g).sum = (𝒵.map g).sum + (ℳ.map (monoVal g)).sum := by
  induction h with
  | zero => exact ⟨0, fun g => by simp only [Multiset.map_zero, Multiset.sum_zero, add_zero]⟩
  | @cons B B' _ _ hB _ ih =>
    obtain ⟨ℳ, hℳ⟩ := ih
    refine ⟨(B, B') ::ₘ ℳ, fun g => ?_⟩
    simp only [Multiset.map_cons, Multiset.sum_cons, hℳ, monoVal, Finset.union_eq_right.mpr hB]
    ring

/-
The original source terms give the conditioned ones, with more
terms in the witness. The conditioned terms that are zero are not
needed.
-/
private theorem exists_restore_sources {𝒟 𝒟' : Multiset (CondTerm V)}
    (h : Multiset.Rel (fun s t => s.given ⊆ t.given ∧ s.target = t.target) 𝒟 𝒟') :
    ∃ 𝒟₁ ≤ 𝒟, ∃ ℳ 𝒮 : Multiset (Finset V × Finset V),
      𝒟₁.card = 𝒟'.countP (fun t => ¬ t.target ⊆ t.given) ∧
      ∀ g : Finset V → ℝ, (𝒟₁.map (condVal g)).sum =
        (𝒟'.map (condVal g)).sum + (ℳ.map (monoVal g)).sum + (𝒮.map (subVal g)).sum := by
  induction h with
  | zero => exact ⟨0, le_rfl, 0, 0, rfl, fun g => by
      simp only [Multiset.map_zero, Multiset.sum_zero, add_zero]⟩
  | @cons s t _ _ hst _ ih =>
    obtain ⟨𝒟₁, hLe, ℳ, 𝒮, hCard, hSum⟩ := ih
    by_cases ht : t.target ⊆ t.given
    · refine ⟨𝒟₁, hLe.trans (Multiset.le_cons_self _ _), ℳ, 𝒮, ?_, fun g => ?_⟩
      · simp only [Multiset.countP_cons, ht, not_true_eq_false, ite_false, add_zero, hCard]
      · rw [Multiset.map_cons, Multiset.sum_cons, hSum, condVal, Finset.union_eq_left.mpr ht,
          sub_self, zero_add]
    · refine ⟨s ::ₘ 𝒟₁, Multiset.cons_le_cons s hLe,
        (s.given, t.given ∩ (s.given ∪ s.target)) ::ₘ ℳ,
        (t.given, s.given ∪ s.target) ::ₘ 𝒮, ?_, fun g => ?_⟩
      · simp only [Multiset.card_cons, Multiset.countP_cons, ht, not_false_eq_true, ite_true, hCard]
      · simp only [Multiset.map_cons, Multiset.sum_cons, hSum]
        simp only [condVal, monoVal, subVal, ← hst.2, ← Finset.union_assoc,
          Finset.union_eq_left.mpr hst.1, Finset.union_eq_right.mpr
            (Finset.subset_inter hst.1 Finset.subset_union_left)]
        ring

private theorem sum_map_nonpos {α : Type*} {s : Multiset α} {f : α → ℝ}
    (h : ∀ a ∈ s, f a ≤ 0) : (s.map f).sum ≤ 0 := by
  refine (Multiset.sum_le_card_nsmul _ 0 fun r hr => ?_).trans_eq (smul_zero _)
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hr
  exact h a ha

/- The set function at which the identity is evaluated: `|X| - n`, and zero on the empty set. -/
private noncomputable def sizeVal [Fintype V] (X : Finset V) : ℝ :=
  if X = ∅ then 0 else X.card - Fintype.card V

/- At `sizeVal`, source terms count at least one, unless they are zero or unconditional. -/
private theorem countP_le [Fintype V] (𝒟 : Multiset (CondTerm V)) :
    ((𝒟.countP fun t => ¬ t.target ⊆ t.given : ℕ) : ℝ) ≤
      (𝒟.map (condVal sizeVal)).sum + Fintype.card V * unconditionalSize 𝒟 := by
  induction 𝒟 using Multiset.induction_on with
  | empty => simp only [unconditionalSize, Multiset.map_zero, Multiset.sum_zero,
      Multiset.countP_zero, Nat.cast_zero, mul_zero, add_zero, le_refl]
  | cons t 𝒟 ih =>
    obtain ⟨X, Y⟩ := t
    have hTerm : (if ¬ Y ⊆ X then 1 else 0 : ℝ) ≤ condVal sizeVal ⟨X, Y⟩ +
        Fintype.card V * (if X = ∅ then Y.card else 0 : ℕ) := by
      have hn : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
      by_cases hX : X = ∅
      · by_cases hY : Y = ∅
        · simp only [hX, hY, condVal, not_true_eq_false, ite_false, Finset.union_self,
            sub_self, ite_true, Finset.card_empty, Nat.cast_zero, mul_zero,
            add_zero, le_refl]
        · have hPos : (1 : ℝ) ≤ Y.card := Nat.one_le_cast.mpr (Finset.card_pos.mpr
            (Finset.ne_empty_iff_nonempty.mp hY))
          simp only [hX, hY, condVal, sizeVal, Finset.subset_empty, not_false_eq_true, ite_true,
            Finset.empty_union, ite_false]
          nlinarith
      · simp only [condVal, sizeVal, Finset.union_eq_empty, hX, false_and, ite_false, Nat.cast_zero,
          mul_zero, add_zero, sub_sub_sub_cancel_right]
        split_ifs with hY
        · exact sub_nonneg.mpr (Nat.cast_le.mpr (Finset.card_le_card Finset.subset_union_left))
        · have hLt : X.card < (X ∪ Y).card := Finset.card_lt_card
            ⟨Finset.subset_union_left, fun h => hY (Finset.subset_union_right.trans h)⟩
          have hLe : (X.card : ℝ) + 1 ≤ (X ∪ Y).card := by exact_mod_cast hLt
          linarith
    simp only [unconditionalSize, Multiset.countP_cons, Multiset.map_cons, Multiset.sum_cons,
      Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_add] at ih hTerm ⊢
    linarith

private theorem sizeVal_nonpos [Fintype V] (X : Finset V) : sizeVal X ≤ 0 := by
  unfold sizeVal
  split_ifs
  · exact le_rfl
  · exact sub_nonpos.mpr (Nat.cast_le.mpr X.card_le_univ)

private theorem subVal_sizeVal_nonpos [Fintype V] (p : Finset V × Finset V) :
    subVal sizeVal p ≤ 0 := by
  obtain ⟨I, J⟩ := p
  have hCard : ((I ∪ J).card : ℝ) + (I ∩ J).card = I.card + J.card := by
    exact_mod_cast Finset.card_union_add_card_inter I J
  by_cases hI : I = ∅
  · simp only [subVal, hI, Finset.empty_union, Finset.empty_inter, sizeVal, ite_true]
    linarith
  by_cases hJ : J = ∅
  · simp only [subVal, hJ, Finset.union_empty, Finset.inter_empty, sizeVal, ite_true]
    linarith
  simp only [subVal, sizeVal, Finset.union_eq_empty, hI, hJ, false_and, ite_false]
  split_ifs with h
  · rw [h, Finset.card_empty, Nat.cast_zero] at hCard
    linarith [(Nat.cast_nonneg (Fintype.card V) : (0 : ℝ) ≤ _)]
  · linarith

/--
Few source terms are enough. Some bag `𝒟' ⊆ 𝒟` of at most
`n ^ 2 * |𝒵|` source terms has the same targets `𝒵`, with a new
witness. Here `n` is the size of `V`.
-/
public theorem Balanced.exists_few_source_terms [Fintype V] {𝒵 : Multiset (Finset V)}
    {𝒟 : Multiset (CondTerm V)} {ℳ 𝒮 : Multiset (Finset V × Finset V)}
    (hBal : Balanced 𝒵 𝒟 ℳ 𝒮) :
    ∃ 𝒟' ℳ' 𝒮', 𝒟' ≤ 𝒟 ∧ Balanced 𝒵 𝒟' ℳ' 𝒮' ∧
      𝒟'.card ≤ Fintype.card V ^ 2 * 𝒵.card := by
  have : IsTrans (Finset V) (· ⊆ ·) := ⟨fun _ _ _ => Finset.Subset.trans⟩
  obtain ⟨𝒵₁, 𝒟₁, ℳ₁, 𝒮₁, hBal₁, h𝒵₁, h𝒟₁, hSize⟩ := hBal.exists_conditioned
  obtain ⟨𝒵₂, 𝒟₂, ℳ₂, 𝒮₂, hBal₂, h𝒵₂, h𝒟₂, hℳ₂⟩ := hBal₁.exists_postponed
  obtain ⟨ℳ₃, hTargets⟩ := exists_restore_targets (h𝒵₁.trans _ h𝒵₂)
  obtain ⟨𝒟', hLe, ℳ₄, 𝒮₄, hCard, hSources⟩ := exists_restore_sources (h𝒟₁.trans _ h𝒟₂)
  refine ⟨𝒟', ℳ₂ + ℳ₃ + ℳ₄, 𝒮₂ + 𝒮₄, hLe, fun g hg => ?_, ?_⟩
  · have h := hBal₂ g hg
    simp only [Multiset.map_add, Multiset.sum_add, hSources]
    linarith [hTargets g]
  · -- Evaluate the identity at `sizeVal`. Only the source terms can be positive.
    have h := hBal₂ sizeVal (ite_eq_left rfl)
    have h𝒵 := sum_map_nonpos fun B (_ : B ∈ 𝒵₂) => sizeVal_nonpos B
    have hℳ := sum_map_nonpos fun p (hp : p ∈ ℳ₂) => show monoVal sizeVal p ≤ 0 by
      rw [monoVal, hℳ₂ p hp, sizeVal.eq_def ∅, ite_eq_left rfl, sub_zero]
      exact sizeVal_nonpos _
    have h𝒮 := sum_map_nonpos fun p (_ : p ∈ 𝒮₂) => subVal_sizeVal_nonpos p
    have hCount := countP_le 𝒟₂
    rw [← hCard] at hCount
    have hLe : 𝒟'.card ≤ Fintype.card V * unconditionalSize 𝒟₂ := by
      exact_mod_cast hCount.trans (by linarith : _ ≤ (Fintype.card V * unconditionalSize 𝒟₂ : ℝ))
    calc 𝒟'.card ≤ Fintype.card V * unconditionalSize 𝒟₂ := hLe
      _ ≤ Fintype.card V * (Fintype.card V * 𝒵.card) :=
        Nat.mul_le_mul_left _ ((unconditionalSize_le h𝒟₂).trans hSize)
      _ = Fintype.card V ^ 2 * 𝒵.card := by ring

end Polymatroid
