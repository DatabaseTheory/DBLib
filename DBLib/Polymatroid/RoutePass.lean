/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.Route
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import DBLib.Polymatroid.ProofSequenceExistence
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Following a route. A route from `T` to `Z` turns `h(T)` into
`h(T ∪ Z)`, and at the same time turns every source term
`h(Y | T ∪ X)` that it uses into `h(Y | T ∪ Z ∪ X)`. So the source
terms can be used again, now from the larger starting set. The
steps follow the route forward to reach `Z`, and then backward to
restore the source terms.

This moves from the inequality
`h(B) ≤ h(T) + ∑ X, ∑ Y, w X Y * h(Y | T ∪ X)` to the one with
`T ∪ Z` in place of `T`. Both hold for every polymatroid as soon
as the one with `T = ∅` does.

Key declarations:

* `Polymatroid.le_add_sum_cond_union`
* `Polymatroid.CondTerm.conditionOn`
* `Polymatroid.IsRoute.exists_pass`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

------------------------------------------------------------
-- Conditioning on a Set
------------------------------------------------------------

/--
If the source terms bound `h(B)` for every polymatroid, then for
every set `T`, the term `h(T)` and the source terms conditioned on
`T` bound `h(B)`, and even `h(T ∪ B)`.
-/
public theorem le_add_sum_cond_union [Fintype V] {w : Finset V → Finset V → ℝ} {B : Finset V}
    (hLe : ∀ h : Polymatroid V, h B ≤ ∑ X, ∑ Y, w X Y * h.cond Y X) (T : Finset V)
    (h : Polymatroid V) : h (T ∪ B) ≤ h T + ∑ X, ∑ Y, w X Y * h.cond Y (T ∪ X) := by
  have hContract : h (T ∪ B) - h T ≤ _ := hLe (h.contract T)
  simp only [contract_cond] at hContract
  linarith

/-- The term `h(Y | T ∪ X)` obtained from the term `h(Y | X)`. -/
@[expose] public def CondTerm.conditionOn (T : Finset V) (s : CondTerm V) : CondTerm V :=
  ⟨T ∪ s.given, s.target⟩

------------------------------------------------------------
-- Forward and Backward
------------------------------------------------------------

/- Proof sequences can be joined when the bags in the middle are equal. -/
private theorem IsProofSequence.append_of_eq {steps steps' : List (ProofStep V)}
    {𝒟 𝒟₁ 𝒟₂ 𝒟' : Multiset (CondTerm V)} (hSeq : IsProofSequence steps 𝒟 𝒟₁)
    (hSeq' : IsProofSequence steps' 𝒟₂ 𝒟') (hEq : 𝒟₁ = 𝒟₂) :
    IsProofSequence (steps ++ steps') 𝒟 𝒟' :=
  hSeq.append (hEq ▸ hSeq')

/--
Let the source terms in `r` lead from `S` to `Z`, where `T ⊆ S` is
the starting set. Then `5 * r.length` steps turn `h(S)` into
`h(S ∪ Z)`, and each source term conditioned on `T` into the same
one conditioned on `T ∪ Z`.
-/
public theorem IsRoute.exists_pass {T S Z : Finset V} {r : List (CondTerm V)}
    (hr : IsRoute T S r Z) (hTS : T ⊆ S) :
    ∃ steps, steps.length = 5 * r.length ∧
      IsProofSequence steps
        ((⟨∅, S⟩ : CondTerm V) ::ₘ ↑(r.map (CondTerm.conditionOn T)))
        ((⟨∅, S ∪ Z⟩ : CondTerm V) ::ₘ ↑(r.map (CondTerm.conditionOn (T ∪ Z)))) := by
  induction r generalizing S with
  | nil => exact ⟨[], rfl, by rw [Finset.union_eq_left.mpr hr]; rfl⟩
  | cons s rest ih =>
    obtain ⟨hGiven, hRest⟩ := hr
    obtain ⟨X, Y⟩ := s
    obtain ⟨steps, hLen, hSeq⟩ := ih hRest (Finset.subset_union_left.trans Finset.subset_union_left)
    have hS : T ∪ X ∪ S = S := Finset.union_eq_right.mpr (Finset.union_subset hTS hGiven)
    have hP : T ∪ X ∪ Z = T ∪ Z ∪ X := Finset.union_right_comm T X Z
    have hY : T ∪ X ∪ Y ∪ Z = T ∪ Z ∪ X ∪ Y := by rw [Finset.union_right_comm _ Y Z, hP]
    have hSZ : T ∪ Z ∪ X ∪ S = S ∪ Z := by rw [← hP, Finset.union_right_comm, hS]
    let D : Multiset (CondTerm V) := ↑(rest.map (CondTerm.conditionOn T))
    let D' : Multiset (CondTerm V) := ↑(rest.map (CondTerm.conditionOn (T ∪ Z)))
    -- Forward: go down from `S` to what the source term needs, then use the source term.
    have h₁ := (ProofStep.decomposition (T ∪ X) S).isProofSequence ({⟨T ∪ X, Y⟩} + D)
    have h₂ := (ProofStep.composition (T ∪ X) Y).isProofSequence ({⟨T ∪ X, S⟩} + D)
    -- The rest of the route, with the term `h(S | T ∪ X)` set aside.
    have h₃ := hSeq.add_right {⟨T ∪ X, S⟩}
    -- Backward: restore the source term, then climb back up to `S ∪ Z`.
    have h₄ := (ProofStep.decomposition (T ∪ Z ∪ X) Y).isProofSequence ({⟨T ∪ X, S⟩} + D')
    have h₅ := (ProofStep.submodularity (T ∪ X) S Z).isProofSequence
      ({⟨∅, T ∪ Z ∪ X⟩} + {⟨T ∪ Z ∪ X, Y⟩} + D')
    have h₆ := (ProofStep.composition (T ∪ Z ∪ X) S).isProofSequence ({⟨T ∪ Z ∪ X, Y⟩} + D')
    simp only [ProofStep.consumes, ProofStep.produces, Multiset.insert_eq_cons, hS, hP, hY, hSZ,
      ← Multiset.singleton_add] at h₁ h₂ h₃ h₄ h₅ h₆
    have h := ((((h₁.append_of_eq h₂ (by abel)).append_of_eq h₃ (by abel)).append_of_eq h₄
      (by abel)).append_of_eq h₅ (by abel)).append_of_eq h₆ (by abel)
    have hStart : (⟨∅, S⟩ : CondTerm V) ::ₘ ↑((⟨X, Y⟩ :: rest).map (CondTerm.conditionOn T)) =
        {⟨T ∪ X, Y⟩} + D + {⟨∅, S⟩} := by
      simp only [List.map_cons, CondTerm.conditionOn, ← Multiset.cons_coe,
        ← Multiset.singleton_add, D]
      abel
    have hEnd : (⟨∅, S ∪ Z⟩ : CondTerm V) ::ₘ
        ↑((⟨X, Y⟩ :: rest).map (CondTerm.conditionOn (T ∪ Z))) =
        {⟨T ∪ Z ∪ X, Y⟩} + D' + {⟨∅, S ∪ Z⟩} := by
      simp only [List.map_cons, CondTerm.conditionOn, ← Multiset.cons_coe,
        ← Multiset.singleton_add, D']
      abel
    rw [hStart, hEnd]
    refine ⟨_, ?_, h⟩
    simp only [List.length_append, List.length_cons, List.length_nil, hLen]
    ring

end Polymatroid
