/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.Core.FinRelation
public import Theory.Core.Schema

/-!
A database instance assigns a finite relation to each
schema relation name. Its dependent-function type keeps
relation-local headings and their interpretation aligned.

Key declarations:

* `Instance`
-/

------------------------------------------------------------
-- Database Instances
------------------------------------------------------------

/--
A database instance assigns each relation name for a Schema
a relation with its heading interpreted through `δ`.
-/
public abbrev Instance
    {Rel α ι : Type}
    [RelationNames Rel]
    [Attributes α]
    [Sorts ι]
    (Γ : Schema Rel α ι)
    (δ : ι → Type)
    [Interpretation δ] : Type :=
  (X : Γ.relations) →
    SortedRelation (Γ.headingOf X) δ

namespace Instance

variable {Rel α ι : Type}
variable [RelationNames Rel]
variable [Attributes α]
variable [Sorts ι]
variable {Γ : Schema Rel α ι}
variable {δ : ι → Type}
variable [Interpretation δ]

/--
Two instances are equal when they assign equal relations
to every schema relation name.
-/
@[ext] public theorem ext
    {I J : Instance Γ δ}
    (h : ∀ X, I X = J X) :
    I = J :=
  funext h

end Instance
