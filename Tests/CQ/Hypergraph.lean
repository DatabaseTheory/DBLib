/-
Copyright (c) 2026 Paris Koutris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paris Koutris
-/
module

import DBLib.CQ.Hypergraph

/-!
Examples of the body hypergraph of a conjunctive query with duplicate atoms,
a ground atom, or a head variable and an empty body.
-/

set_option linter.privateModule false

section

variable {Rel α ι : Type} [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ V : ι → Type}
variable [Interpretation δ] [∀ s, DecidableEq (V s)] {H : Heading α ι}

private abbrev query (head : SortedTuple H (Term δ V))
    (body : Multiset (Atom Γ (Term δ V))) : CQ Γ δ V H := ⟨head, body⟩

/- Two occurrences of the same atom give exactly one edge. -/
example (head : SortedTuple H (Term δ V)) (A : Atom Γ (Term δ V)) :
    (query head (A ::ₘ {A})).hyperedges = {A.varSet} := by
  ext e
  simp only [CQ.hyperedges, CQ.atoms, Set.mem_image, Set.mem_ofPred_eq,
    Multiset.mem_cons, Multiset.mem_singleton, or_self,
    Set.mem_singleton_iff, eq_comm]
  constructor
  · rintro ⟨_, rfl, he⟩
    exact he
  · exact fun he => ⟨A, rfl, he⟩

private def ground (X : Γ.relations) : Atom Γ (Term δ V) :=
  ⟨X, fun _ => .const default⟩

private theorem ground_varSet (X : Γ.relations) :
    (ground (δ := δ) (V := V) X).varSet = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro ⟨s, x⟩ ⟨a, ha⟩
  cases ha

/- A single ground atom gives one empty edge, even for a nullary relation. -/
example (head : SortedTuple H (Term δ V)) (X : Γ.relations) :
    (query head {ground X}).hyperedges = {∅} := by
  ext e
  simp only [CQ.hyperedges, CQ.atoms, Set.mem_image, Set.mem_ofPred_eq,
    Multiset.mem_singleton, exists_eq_left, ground_varSet, Set.mem_singleton_iff, eq_comm]

/- An empty body has no edges. A variable appearing in the head makes this query unsafe. -/
example (head : SortedTuple H (Term δ V)) (a : H.attrs) (x : V (H.sort a))
    (hx : head a = .var x) :
    let q := query (Γ := Γ) head 0
    q.hyperedges = ∅ ∧ ¬ q.IsSafe := by
  dsimp only
  constructor
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨A, hA, _⟩
    exact Multiset.notMem_zero A hA
  · intro h
    obtain ⟨A, hA, _⟩ := h _ x ⟨a, congrArg (Sigma.mk _) hx⟩
    exact Multiset.notMem_zero A hA

end
