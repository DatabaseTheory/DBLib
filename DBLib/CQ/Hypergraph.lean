/-
Copyright (c) 2026 Paris Koutris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paris Koutris
-/
module

public import DBLib.CQ.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
The body hypergraph of a conjunctive query has one edge for each distinct set of
variables occurring in a body atom. Vertices carry their sorts. Repeated occurrences
of a variable give a single vertex in the edge, and a ground atom gives the empty edge.
The vertices are the union of the edges, so variables occurring only in the head are
outside the body hypergraph. A query is safe exactly when there are no such variables.

Key declarations:

* `Atom.varSet`
* `CQ.hyperedges`
* `CQ.vertices`
* `CQ.isSafe_iff_mem_vertices`
-/

------------------------------------------------------------
-- Variables of an Atom
------------------------------------------------------------

namespace Atom

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ V : ι → Type}
variable [Interpretation δ] [∀ s, DecidableEq (V s)]

/-- The sort-tagged variables occurring among the arguments of an atom. -/
@[expose] public def varSet (A : Atom Γ (Term δ V)) : Set (DataValue V) :=
  {v | (⟨v.sort, .var v.value⟩ : DataValue (Term δ V)) ∈ A.values}

/-- Each atom contributes a finite edge. -/
public theorem finite_varSet (A : Atom Γ (Term δ V)) : A.varSet.Finite := by
  refine A.finite_values.preimage ?_
  rintro ⟨s, x⟩ _ ⟨t, y⟩ _ h
  cases h
  rfl

end Atom

------------------------------------------------------------
-- The Body Hypergraph
------------------------------------------------------------

namespace CQ

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ V : ι → Type}
variable [Interpretation δ] [∀ s, DecidableEq (V s)]
variable {H : Heading α ι}

/-- The distinct variable sets of the body atoms. -/
@[expose] public def hyperedges (q : CQ Γ δ V H) : Set (Set (DataValue V)) :=
  Atom.varSet '' q.atoms

/-- The vertices of the body hypergraph. -/
@[expose] public def vertices (q : CQ Γ δ V H) : Set (DataValue V) :=
  ⋃₀ q.hyperedges

/-- A vertex belongs to the body hypergraph exactly when some body atom uses it. -/
public theorem mem_vertices (q : CQ Γ δ V H) (v : DataValue V) :
    v ∈ q.vertices ↔ ∃ A ∈ q.body, v ∈ A.varSet := by
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, hv⟩
    exact ⟨A, hA, hv⟩
  · rintro ⟨A, hA, hv⟩
    exact ⟨A.varSet, ⟨A, hA, rfl⟩, hv⟩

/-- The body hypergraph has finitely many edges. -/
public theorem finite_hyperedges (q : CQ Γ δ V H) : q.hyperedges.Finite :=
  q.finite_atoms.image Atom.varSet

/-- The body hypergraph has finitely many vertices. -/
public theorem finite_vertices (q : CQ Γ δ V H) : q.vertices.Finite := by
  apply q.finite_hyperedges.sUnion
  rintro _ ⟨A, _, rfl⟩
  exact A.finite_varSet

end CQ

------------------------------------------------------------
-- Vertices and Safety
------------------------------------------------------------

namespace CQ

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ V : ι → Type}
variable [Interpretation δ] [∀ s, DecidableEq (V s)]
variable {H : Heading α ι}

/-- Every vertex of the body hypergraph is a variable of the query. -/
public theorem mem_vars_of_mem_vertices (q : CQ Γ δ V H) {v : DataValue V}
    (hv : v ∈ q.vertices) : v.value ∈ q.vars v.sort := by
  obtain ⟨A, hA, hvA⟩ := (q.mem_vertices v).mp hv
  exact q.atom_values_subset_terms hA hvA

/--
A query is safe exactly when all its variables, including those of its head, are
vertices of the body hypergraph.
-/
public theorem isSafe_iff_mem_vertices (q : CQ Γ δ V H) :
    q.IsSafe ↔ ∀ v : DataValue V, v.value ∈ q.vars v.sort → v ∈ q.vertices := by
  constructor
  · rintro hq v (hHead | hBody)
    · exact (q.mem_vertices v).mpr (hq v.sort v.value hHead)
    · obtain ⟨A, hA, hvA⟩ := Set.mem_iUnion₂.mp hBody
      exact (q.mem_vertices v).mpr ⟨A, hA, hvA⟩
  · intro h s x hx
    exact (q.mem_vertices ⟨s, x⟩).mp (h ⟨s, x⟩ (q.head_values_subset_terms hx))

end CQ
