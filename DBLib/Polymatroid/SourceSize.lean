/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.IdentityForm
public import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
Postponing monotonicity. A monotonicity term of a pair `(X, Y)`
gives up the variables of `Y` and continues with `h(X)`. If `X` is
not empty, then `h(X)` is used by some other term of the identity,
and that term can use `h(X ∪ Y)` instead. The variables of `Y` are
then given up later, or not at all.

In the end, every monotonicity term goes down to the empty set. On
the way, targets become larger, and source terms `h(Y | X)` are
conditioned on larger sets.

Key declarations:

* `Polymatroid.Balanced.exists_postponed`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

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

end Polymatroid
