/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.Core.Tuple

/-!
A finite relation is a finite set of dependent tuples.
Its semantics are unordered and duplicate-free.
`SortedRelation` interprets a syntactic heading through
an external sort-to-type map.

Key declarations:

* `FinRelation`
* `SortedRelation`
-/

------------------------------------------------------------
-- Finite Relations
------------------------------------------------------------

/--
A finite relation is a finite set of tuples sharing one
local Lean type map.
-/
public abbrev FinRelation
    {α : Type}
    [Attributes α]
    (A : Finset α)
    (τ : A → Type)
    [∀ a : A, Domain (τ a)] : Type :=
  Finset (Tuple A τ)

/--
A sorted relation is `Finset (SortedTuple H δ)`: a
finite set of tuples over heading `H` interpreted by `δ`.
-/
public abbrev SortedRelation
    {α ι : Type}
    [Attributes α]
    [Sorts ι]
    (H : Heading α ι)
    (δ : ι → Type)
    [Interpretation δ] : Type :=
  FinRelation H.attrs (H.carrier δ)
