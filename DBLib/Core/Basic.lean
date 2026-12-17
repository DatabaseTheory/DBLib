/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Mathlib.Init

/-!
Minimal language-independent assumptions for identifiers
and value domains.

Key declarations:

* `Domain`
* `RelationNames`
* `Attributes`
* `Sorts`
-/

------------------------------------------------------------
-- Value Domains
------------------------------------------------------------

/--
A data domain with a default and decidable equality.
-/
public class Domain (D : Type) where
  /-- The domain's designated default element. -/
  [inhabited : Inhabited D]
  /-- The domain's supplied equality decision. -/
  [decEq : DecidableEq D]

attribute [reducible, instance] Domain.inhabited Domain.decEq

------------------------------------------------------------
-- Relation Names
------------------------------------------------------------

/-- Relation identifiers with decidable equality. -/
public class RelationNames (Rel : Type) where
  /-- Equality of relation names. -/
  [decEq : DecidableEq Rel]

attribute [reducible, instance] RelationNames.decEq

------------------------------------------------------------
-- Attributes
------------------------------------------------------------

/-- Attribute identifiers with decidable equality. -/
public class Attributes (α : Type) where
  /-- Equality of attribute names. -/
  [decEq : DecidableEq α]

attribute [reducible, instance] Attributes.decEq

------------------------------------------------------------
-- Domain Sorts
------------------------------------------------------------

/-- Syntactic sort names with decidable equality. -/
public class Sorts (ι : Type) where
  /-- Equality of syntactic sorts. -/
  [decEq : DecidableEq ι]

attribute [reducible, instance] Sorts.decEq
