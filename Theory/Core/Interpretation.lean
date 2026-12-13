/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.Core.Basic

/-!
A map `F : κ → Type` selects a value type for each
element of `κ`. `Interpretation F` equips each selected
type with a `Domain` instance.

For syntactic sorts, `δ : ι → Type` gives each sort its
meaning as a value domain. Composing `δ` with a heading's
sort map interprets its attributes instead. Both uses
share the same `Interpretation` class.

A `DataValue` pairs a syntactic sort with a value of its
interpreted domain. The sort remains part of its identity.
Its equality procedure can be selected locally.

Key declarations:

* `Interpretation`
* `DataValue`
-/

------------------------------------------------------------
-- Interpretations
------------------------------------------------------------

/-- Domain structure for every type selected by `F`. -/
public class Interpretation {κ : Type} (F : κ → Type) where
  /-- The database domain structure on `F x`. -/
  [domain : ∀ x : κ, Domain (F x)]

attribute [reducible, instance] Interpretation.domain

------------------------------------------------------------
-- Data Values
------------------------------------------------------------

/-- A sort-tagged value as a dependent pair. -/
public abbrev DataValue {ι : Type} (δ : ι → Type) : Type :=
  Σ s, δ s

namespace DataValue

variable {ι : Type}
variable {δ : ι → Type}

/-- The syntactic sort tagging a data value. -/
public abbrev sort (u : DataValue δ) : ι := u.1

/-- The payload in the carrier of its tagged sort. -/
public abbrev value (u : DataValue δ) : δ u.sort := u.2

/--
Tagged values are equal exactly when their sorts agree
and their payloads are heterogeneously equal.
-/
public theorem eq_iff (u v : DataValue δ) :
    u = v ↔ u.sort = v.sort ∧ HEq u.value v.value := by
  cases u
  cases v
  simp only [sort, value, Sigma.mk.injEq]

/--
Decide equality of sort-tagged values. Clients can select
this procedure as a local instance.

API tags: `kernel-reducible`.
Sort and carrier equality dictionaries must reduce.
For equal sorts, the carrier-type cast must also reduce.
This includes definitionally equal carrier types even
when the sort representations differ. Arbitrary
dependent carrier families may require extra transport
support; sort equality alone does not provide it.
-/
@[expose, reducible] public def decEq
    {ι : Type} [Sorts ι] {δ : ι → Type} [Interpretation δ] :
    DecidableEq (DataValue δ)
  | ⟨s, x⟩, ⟨t, y⟩ =>
      if hSort : s = t then
        if hValue : cast (congrArg δ hSort) x = y then
          isTrue (by cases hSort; cases hValue; rfl)
        else
          isFalse (by
            intro h
            cases h
            exact hValue rfl)
      else
        isFalse (fun h => hSort (congrArg Sigma.fst h))

end DataValue
