/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.Core.Enumeration
public import Theory.Core.Heading

/-!
A schema has a finite relation vocabulary and a local
heading for each relation. Interpreted Lean value types
come from an external sort-to-type map.
Ordered columns use supplied relation and attribute
orders, preserving the local heading of each column.

Key declarations:

* `Schema`
* `Schema.columns`
-/

------------------------------------------------------------
-- Schemas
------------------------------------------------------------

/--
A schema assigns each relation name a local heading.
-/
public structure Schema
    (Rel α ι : Type)
    [RelationNames Rel]
    [Attributes α]
    [Sorts ι] where
  /-- The schema's finite relation-name vocabulary. -/
  relations : Finset Rel
  /-- The local heading assigned to each relation. -/
  headingOf : relations → Heading α ι

namespace Schema

variable {Rel α ι : Type}
variable [RelationNames Rel]
variable [Attributes α]
variable [Sorts ι]

/-- The attributes of a schema relation's heading. -/
public abbrev attrs (Γ : Schema Rel α ι) (X : Γ.relations) : Finset α :=
  (Γ.headingOf X).attrs

/-- The local sort assigned to a relation attribute. -/
public abbrev sort (Γ : Schema Rel α ι) (X : Γ.relations) : Γ.attrs X → ι :=
  (Γ.headingOf X).sort

/--
Interpret a schema relation's local sorts as Lean value
types: `Γ.carrier δ X a = δ (Γ.sort X a)`.
-/
public abbrev carrier
    (Γ : Schema Rel α ι)
    (δ : ι → Type)
    (X : Γ.relations) :
    Γ.attrs X → Type :=
  fun a => δ (Γ.sort X a)

/--
A domain interpretation makes every local attribute
carrier of a schema relation a database value domain.
-/
@[reducible] public instance carrierInterpretation
    (Γ : Schema Rel α ι)
    (δ : ι → Type)
    [Interpretation δ]
    (X : Γ.relations) :
    Interpretation (Γ.carrier δ X) where
  domain := fun a => Interpretation.domain (Γ.sort X a)

end Schema

------------------------------------------------------------
-- Ordered Columns
------------------------------------------------------------

namespace Schema

open Enumeration

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]

/--
List all schema columns in relation and attribute order.

API tags: `kernel-reducible`.
Requires reducing metadata and supplied orders.
-/
@[expose] public def columns (Γ : Schema Rel α ι) :
    List (Σ X : Γ.relations, Γ.attrs X) :=
  (elements Γ.relations).attach.flatMap fun X =>
    let Y : Γ.relations := ⟨X.val, mem_elements.mp X.property⟩
    (elements (Γ.attrs Y)).attach.map fun a =>
      ⟨Y, ⟨a.val, mem_elements.mp a.property⟩⟩

/-- Every relation-local column appears in the listing. -/
public theorem mem_columns (Γ : Schema Rel α ι)
    (X : Γ.relations) (a : Γ.attrs X) :
    (⟨X, a⟩ : Σ X : Γ.relations, Γ.attrs X) ∈ columns Γ := by
  apply List.mem_flatMap.mpr
  let Y : { X // X ∈ elements Γ.relations } :=
    ⟨X.val, mem_elements.mpr X.property⟩
  refine ⟨Y, List.mem_attach _ _, ?_⟩
  apply List.mem_map.mpr
  exact ⟨⟨a.val, mem_elements.mpr a.property⟩, List.mem_attach _ _, rfl⟩

end Schema
