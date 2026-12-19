/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.IdentityForm
import Mathlib.Tactic.Linarith

/-!
The Reset Lemma. An unconditional source term `h(W)` of an
integral Shannon-flow inequality can be dropped, at the price of
at most one target. No new source terms or targets appear, and the
quantity `|𝒟| + |ℳ| + 2 |𝒮|` goes down, where `𝒟`, `ℳ` and `𝒮` are
the bags of source terms, monotonicity terms and submodularity
terms.

If the last target is dropped, then no inequality is left. The
result is therefore stated for the identity form first, where
this case needs no exception.

Key declarations:

* `Polymatroid.Balanced.reset`
* `Polymatroid.IsIntegralShannonFlow.reset`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

/-
The proof follows the source term `h(W)`. If `W` is empty, the
source term is zero and can be dropped. If `W` is a target, drop
both. Otherwise some term cancels `h(W)`, and `h(W)` is replaced
by another unconditional source term, which is dropped in turn:

* a monotonicity term from `W` to `X` leaves `h(X)`;
* a submodularity term of `W` and `J` leaves `h(W ∪ J)` and a
  new monotonicity term from `J` to `W ∩ J`;
* a source term `h(Y | W)` is composed with `h(W)` to `h(W ∪ Y)`.

Each replacement lowers `|𝒟| + |ℳ| + 2 |𝒮|`.
-/
private theorem Balanced.reset_aux (n : ℕ) : ∀ {𝒵 : Multiset (Finset V)}
    {𝒟 : Multiset (CondTerm V)} {ℳ 𝒮 : Multiset (Finset V × Finset V)} {W : Finset V},
    Balanced 𝒵 (⟨∅, W⟩ ::ₘ 𝒟) ℳ 𝒮 → 𝒟.card + ℳ.card + 2 * 𝒮.card ≤ n →
    ∃ 𝒵' 𝒟' ℳ' 𝒮', Balanced 𝒵' 𝒟' ℳ' 𝒮' ∧ 𝒵' ≤ 𝒵 ∧ 𝒟' ≤ 𝒟 ∧
      𝒵.card ≤ 𝒵'.card + 1 ∧ 𝒮'.card ≤ 𝒮.card ∧
      𝒟'.card + ℳ'.card + 2 * 𝒮'.card ≤ 𝒟.card + ℳ.card + 2 * 𝒮.card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro 𝒵 𝒟 ℳ 𝒮 W hBal hn
  by_cases hW : W = ∅
  · refine ⟨𝒵, 𝒟, ℳ, 𝒮, fun g hg => ?_, le_rfl, le_rfl, Nat.le_succ _, le_rfl, le_rfl⟩
    have h := hBal g hg
    rw [Multiset.map_cons, Multiset.sum_cons, condVal, hW, Finset.empty_union, sub_self,
      zero_add] at h
    exact h
  by_cases hW𝒵 : W ∈ 𝒵
  · obtain ⟨𝒵₁, rfl⟩ := Multiset.exists_cons_of_mem hW𝒵
    refine ⟨𝒵₁, 𝒟, ℳ, 𝒮, fun g hg => ?_, Multiset.le_cons_self _ _, le_rfl,
      (Multiset.card_cons _ _).le, le_rfl, le_rfl⟩
    have h := hBal g hg
    simp only [Multiset.map_cons, Multiset.sum_cons, condVal, Finset.empty_union, hg] at h ⊢
    linarith
  rcases hBal.cancel hW hW𝒵 with ⟨X, Y, ℳ₁, rfl, hUnion⟩ | ⟨J, 𝒮₁, h𝒮Card, h𝒮Val, _⟩ | ⟨Y, 𝒟₁, rfl⟩
  · -- Continue with `h(X)`.
    have hBal₁ : Balanced 𝒵 (⟨∅, X⟩ ::ₘ 𝒟) ℳ₁ 𝒮 := fun g hg => by
      have h := hBal g hg
      simp only [Multiset.map_cons, Multiset.sum_cons, condVal, monoVal, Finset.empty_union, hg,
        hUnion] at h ⊢
      linarith
    rw [Multiset.card_cons] at hn ⊢
    obtain ⟨𝒵', 𝒟', ℳ', 𝒮', h, h𝒵, h𝒟, h𝒵Card, h𝒮Le, hCard⟩ := ih _ (by omega) hBal₁ le_rfl
    exact ⟨𝒵', 𝒟', ℳ', 𝒮', h, h𝒵, h𝒟, h𝒵Card, by omega, by omega⟩
  · -- Continue with `h(W ∪ J)`.
    have hBal₁ : Balanced 𝒵 (⟨∅, W ∪ J⟩ ::ₘ 𝒟) ((W ∩ J, J) ::ₘ ℳ) 𝒮₁ := fun g hg => by
      have h := hBal g hg
      rw [h𝒮Val] at h
      simp only [Multiset.map_cons, Multiset.sum_cons, condVal, monoVal, subVal,
        Finset.empty_union, hg, Finset.union_eq_right.mpr (Finset.inter_subset_right (s₁ := W))]
        at h ⊢
      linarith
    obtain ⟨𝒵', 𝒟', ℳ', 𝒮', h, h𝒵, h𝒟, h𝒵Card, h𝒮Le, hCard⟩ := ih _ (by
      rw [Multiset.card_cons]; omega) hBal₁ le_rfl
    rw [Multiset.card_cons] at hCard
    exact ⟨𝒵', 𝒟', ℳ', 𝒮', h, h𝒵, h𝒟, h𝒵Card, by omega, by omega⟩
  · -- Continue with `h(W ∪ Y)`.
    have hBal₁ : Balanced 𝒵 (⟨∅, W ∪ Y⟩ ::ₘ 𝒟₁) ℳ 𝒮 := fun g hg => by
      have h := hBal g hg
      simp only [Multiset.map_cons, Multiset.sum_cons, condVal, Finset.empty_union, hg] at h ⊢
      linarith
    rw [Multiset.card_cons] at hn ⊢
    obtain ⟨𝒵', 𝒟', ℳ', 𝒮', h, h𝒵, h𝒟, h𝒵Card, h𝒮Le, hCard⟩ := ih _ (by omega) hBal₁ le_rfl
    exact ⟨𝒵', 𝒟', ℳ', 𝒮', h, h𝒵, h𝒟.trans (Multiset.le_cons_self _ _), h𝒵Card, by omega, by omega⟩

/--
The Reset Lemma in identity form. An unconditional source term
`h(W)` can be dropped from the identity. The new targets and
source terms are among the old ones, at most one target is lost,
and `|𝒟| + |ℳ| + 2 |𝒮|` goes down by at least one. Since `|𝒮|`
does not grow, the same holds with any larger factor in place of
two.
-/
public theorem Balanced.reset {𝒵 : Multiset (Finset V)} {𝒟 : Multiset (CondTerm V)}
    {ℳ 𝒮 : Multiset (Finset V × Finset V)} (hBal : Balanced 𝒵 𝒟 ℳ 𝒮) {W : Finset V}
    (hW : ⟨∅, W⟩ ∈ 𝒟) :
    ∃ 𝒵' 𝒟' ℳ' 𝒮', Balanced 𝒵' 𝒟' ℳ' 𝒮' ∧ 𝒵' ≤ 𝒵 ∧ 𝒟' ≤ 𝒟.erase ⟨∅, W⟩ ∧
      𝒵.card ≤ 𝒵'.card + 1 ∧ 𝒮'.card ≤ 𝒮.card ∧
      𝒟'.card + ℳ'.card + 2 * 𝒮'.card + 1 ≤ 𝒟.card + ℳ.card + 2 * 𝒮.card := by
  obtain ⟨𝒟₁, rfl⟩ := Multiset.exists_cons_of_mem hW
  obtain ⟨𝒵', 𝒟', ℳ', 𝒮', h, h𝒵, h𝒟, h𝒵Card, h𝒮Le, hCard⟩ := Balanced.reset_aux _ hBal le_rfl
  refine ⟨𝒵', 𝒟', ℳ', 𝒮', h, h𝒵, by rwa [Multiset.erase_cons_head], h𝒵Card, h𝒮Le, ?_⟩
  rw [Multiset.card_cons]
  omega

/--
The Reset Lemma. Let `𝒟` and `𝒵` be the source terms and targets
of an integral Shannon-flow inequality with witness `(μ, σ)`, and
let `h(W)` be an unconditional source term. There are source terms
`𝒟'` among the remaining ones and targets `𝒵'` among the old ones,
with at most one target lost, that again form an integral
Shannon-flow inequality, unless no target is left. The number of
source terms and monotonicity terms plus twice the number of
submodularity terms goes down by at least one. Since the latter
number does not grow, the same holds with any larger factor, such
as the three in `IsIntegralShannonFlow.exists_round`.
-/
public theorem IsIntegralShannonFlow.reset [Fintype V] {𝒟 : Multiset (CondTerm V)}
    {𝒵 : Multiset (Finset V)} {μ σ : Finset V → Finset V → ℕ}
    (hInt : IsIntegralShannonFlow (fun B => 𝒵.count B) (fun X Y => 𝒟.count ⟨X, Y⟩) μ σ)
    {W : Finset V} (hW : ⟨∅, W⟩ ∈ 𝒟) :
    ∃ (𝒟' : Multiset (CondTerm V)) (𝒵' : Multiset (Finset V)) (μ' σ' : Finset V → Finset V → ℕ),
      𝒟' ≤ 𝒟.erase ⟨∅, W⟩ ∧ 𝒵' ≤ 𝒵 ∧ 𝒵.card ≤ 𝒵'.card + 1 ∧
      (𝒵' ≠ 0 →
        IsIntegralShannonFlow (fun B => 𝒵'.count B) (fun X Y => 𝒟'.count ⟨X, Y⟩) μ' σ') ∧
      ∑ X, ∑ Y, σ' X Y ≤ ∑ X, ∑ Y, σ X Y ∧
      𝒟'.card + ∑ X, ∑ Y, μ' X Y + 2 * ∑ X, ∑ Y, σ' X Y + 1 ≤
        𝒟.card + ∑ X, ∑ Y, μ X Y + 2 * ∑ X, ∑ Y, σ X Y := by
  obtain ⟨ℳ, 𝒮, hBal, hℳ, h𝒮⟩ := hInt.exists_balanced
  obtain ⟨𝒵', 𝒟', ℳ', 𝒮', h, h𝒵, h𝒟, h𝒵Card, h𝒮Le, hCard⟩ := hBal.reset hW
  rw [← hℳ, ← h𝒮]
  by_cases h𝒵₀ : 𝒵' = 0
  · refine ⟨𝒟', 𝒵', fun _ _ => 0, fun _ _ => 0, h𝒟, h𝒵, h𝒵Card, fun h => absurd h𝒵₀ h, ?_⟩
    simp only [Finset.sum_const_zero]
    omega
  · obtain ⟨μ', σ', hInt', _, hμ, hσ⟩ := h.isIntegralShannonFlow h𝒵₀
    exact ⟨𝒟', 𝒵', μ', σ', h𝒟, h𝒵, h𝒵Card, fun _ => hInt', hσ.trans h𝒮Le, by omega⟩

end Polymatroid
