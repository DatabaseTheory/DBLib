/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.IdentityForm
import Mathlib.Tactic.Linarith

/-!
The Reset Lemma. An unconditional source `h(W)` of an integral
Shannon-flow inequality can be dropped, at the price of at most
one target. No new sources or targets appear, and the quantity
`|D| + |M| + 2 |S|` goes down, where `D`, `M` and `S` are the
bags of sources, monotonicity terms and submodularity terms.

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
The proof follows the source `h(W)`. If `W` is empty, the source
is zero and can be dropped. If `W` is a target, drop both.
Otherwise some term cancels `h(W)`, and `h(W)` is replaced by
another unconditional source, which is dropped in turn:

* a monotonicity term from `W` to `X` leaves `h(X)`;
* a submodularity term of `W` and `J` leaves `h(W ∪ J)` and a
  new monotonicity term from `J` to `W ∩ J`;
* a source `h(Y | W)` is composed with `h(W)` to `h(W ∪ Y)`.

Each replacement lowers `|D| + |M| + 2 |S|`.
-/
private theorem Balanced.reset_aux (n : ℕ) : ∀ {T : Multiset (Finset V)}
    {D : Multiset (CondTerm V)} {M S : Multiset (Finset V × Finset V)} {W : Finset V},
    Balanced T (⟨∅, W⟩ ::ₘ D) M S → D.card + M.card + 2 * S.card ≤ n →
    ∃ T' D' M' S', Balanced T' D' M' S' ∧ T' ≤ T ∧ D' ≤ D ∧
      T.card ≤ T'.card + 1 ∧ S'.card ≤ S.card ∧
      D'.card + M'.card + 2 * S'.card ≤ D.card + M.card + 2 * S.card := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T D M S W hBal hn
  by_cases hW : W = ∅
  · refine ⟨T, D, M, S, fun g hg => ?_, le_rfl, le_rfl, Nat.le_succ _, le_rfl, le_rfl⟩
    have h := hBal g hg
    rw [Multiset.map_cons, Multiset.sum_cons, condVal, hW, Finset.empty_union, sub_self,
      zero_add] at h
    exact h
  by_cases hWT : W ∈ T
  · obtain ⟨T₁, rfl⟩ := Multiset.exists_cons_of_mem hWT
    refine ⟨T₁, D, M, S, fun g hg => ?_, Multiset.le_cons_self _ _, le_rfl,
      (Multiset.card_cons _ _).le, le_rfl, le_rfl⟩
    have h := hBal g hg
    simp only [Multiset.map_cons, Multiset.sum_cons, condVal, Finset.empty_union, hg] at h ⊢
    linarith
  rcases hBal.cancel hW hWT with ⟨X, Y, M₁, rfl, hUnion⟩ | ⟨J, S₁, hSCard, hSVal⟩ | ⟨Y, D₁, rfl⟩
  · -- Continue with `h(X)`.
    have hBal₁ : Balanced T (⟨∅, X⟩ ::ₘ D) M₁ S := fun g hg => by
      have h := hBal g hg
      simp only [Multiset.map_cons, Multiset.sum_cons, condVal, monoVal, Finset.empty_union, hg,
        hUnion] at h ⊢
      linarith
    rw [Multiset.card_cons] at hn ⊢
    obtain ⟨T', D', M', S', h, hT, hD, hTCard, hSLe, hCard⟩ := ih _ (by omega) hBal₁ le_rfl
    exact ⟨T', D', M', S', h, hT, hD, hTCard, by omega, by omega⟩
  · -- Continue with `h(W ∪ J)`.
    have hBal₁ : Balanced T (⟨∅, W ∪ J⟩ ::ₘ D) ((W ∩ J, J) ::ₘ M) S₁ := fun g hg => by
      have h := hBal g hg
      rw [hSVal] at h
      simp only [Multiset.map_cons, Multiset.sum_cons, condVal, monoVal, subVal,
        Finset.empty_union, hg, Finset.union_eq_right.mpr (Finset.inter_subset_right (s₁ := W))]
        at h ⊢
      linarith
    obtain ⟨T', D', M', S', h, hT, hD, hTCard, hSLe, hCard⟩ := ih _ (by
      rw [Multiset.card_cons]; omega) hBal₁ le_rfl
    rw [Multiset.card_cons] at hCard
    exact ⟨T', D', M', S', h, hT, hD, hTCard, by omega, by omega⟩
  · -- Continue with `h(W ∪ Y)`.
    have hBal₁ : Balanced T (⟨∅, W ∪ Y⟩ ::ₘ D₁) M S := fun g hg => by
      have h := hBal g hg
      simp only [Multiset.map_cons, Multiset.sum_cons, condVal, Finset.empty_union, hg] at h ⊢
      linarith
    rw [Multiset.card_cons] at hn ⊢
    obtain ⟨T', D', M', S', h, hT, hD, hTCard, hSLe, hCard⟩ := ih _ (by omega) hBal₁ le_rfl
    exact ⟨T', D', M', S', h, hT, hD.trans (Multiset.le_cons_self _ _), hTCard, by omega, by omega⟩

/--
The Reset Lemma in identity form. An unconditional source `h(W)`
can be dropped from the identity. The new targets and sources
are among the old ones, at most one target is lost, and
`|D| + |M| + 2 |S|` goes down by at least one. Since `|S|` does
not grow, the same holds with any larger factor in place of two.
-/
public theorem Balanced.reset {T : Multiset (Finset V)} {D : Multiset (CondTerm V)}
    {M S : Multiset (Finset V × Finset V)} (hBal : Balanced T D M S) {W : Finset V}
    (hW : ⟨∅, W⟩ ∈ D) :
    ∃ T' D' M' S', Balanced T' D' M' S' ∧ T' ≤ T ∧ D' ≤ D.erase ⟨∅, W⟩ ∧
      T.card ≤ T'.card + 1 ∧ S'.card ≤ S.card ∧
      D'.card + M'.card + 2 * S'.card + 1 ≤ D.card + M.card + 2 * S.card := by
  obtain ⟨D₁, rfl⟩ := Multiset.exists_cons_of_mem hW
  obtain ⟨T', D', M', S', h, hT, hD, hTCard, hSLe, hCard⟩ := Balanced.reset_aux _ hBal le_rfl
  refine ⟨T', D', M', S', h, hT, by rwa [Multiset.erase_cons_head], hTCard, hSLe, ?_⟩
  rw [Multiset.card_cons]
  omega

/--
The Reset Lemma. Let `D` and `T` be the sources and targets of an
integral Shannon-flow inequality with witness `(μ, σ)`, and let
`h(W)` be an unconditional source. There are sources `D'` among
the remaining ones and targets `T'` among the old ones, with at
most one target lost, that again form an integral Shannon-flow
inequality, unless no target is left. The number of sources and
monotonicity terms plus twice the number of submodularity terms
goes down by at least one. Since the latter number does not grow,
the same holds with any larger factor, such as the three in
`IsIntegralShannonFlow.exists_round`.
-/
public theorem IsIntegralShannonFlow.reset [Fintype V] {D : Multiset (CondTerm V)}
    {T : Multiset (Finset V)} {μ σ : Finset V → Finset V → ℕ}
    (hInt : IsIntegralShannonFlow (fun B => T.count B) (fun X Y => D.count ⟨X, Y⟩) μ σ)
    {W : Finset V} (hW : ⟨∅, W⟩ ∈ D) :
    ∃ (D' : Multiset (CondTerm V)) (T' : Multiset (Finset V)) (μ' σ' : Finset V → Finset V → ℕ),
      D' ≤ D.erase ⟨∅, W⟩ ∧ T' ≤ T ∧ T.card ≤ T'.card + 1 ∧
      (T' ≠ 0 →
        IsIntegralShannonFlow (fun B => T'.count B) (fun X Y => D'.count ⟨X, Y⟩) μ' σ') ∧
      ∑ X, ∑ Y, σ' X Y ≤ ∑ X, ∑ Y, σ X Y ∧
      D'.card + ∑ X, ∑ Y, μ' X Y + 2 * ∑ X, ∑ Y, σ' X Y + 1 ≤
        D.card + ∑ X, ∑ Y, μ X Y + 2 * ∑ X, ∑ Y, σ X Y := by
  obtain ⟨M, S, hBal, hM, hS⟩ := hInt.exists_balanced
  obtain ⟨T', D', M', S', h, hT, hD, hTCard, hSLe, hCard⟩ := hBal.reset hW
  refine ⟨D', T', fun X Y => M'.count (X, Y), fun X Y => S'.count (X, Y), hD, hT, hTCard,
    h.isIntegralShannonFlow, ?_⟩
  rw [sum_count_pair, sum_count_pair, ← hM, ← hS]
  exact ⟨hSLe, hCard⟩

end Polymatroid
