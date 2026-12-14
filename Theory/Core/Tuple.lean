/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.Core.Heading
public import Mathlib.Data.Fintype.Sets

/-!
A tuple assigns each attribute a value of its local Lean
value type. `SortedTuple` interprets a heading through a
sort-to-type map. Both are dependent-function aliases.
Tagged observations compare values at named attributes
without explicit dependent casts.

Key declarations:

* `Tuple`
* `SortedTuple`
-/

------------------------------------------------------------
-- Tuples
------------------------------------------------------------

/--
A tuple assigns each attribute a value of its locally
specified Lean type.
-/
public abbrev Tuple
    {α : Type}
    [Attributes α]
    (A : Finset α)
    (τ : A → Type)
    [∀ a : A, Domain (τ a)] : Type :=
  (a : A) → τ a

/--
A sorted tuple interprets the sorts of heading `H`
through `δ`: it is a function
`(a : H.attrs) → δ (H.sort a)`.
-/
public abbrev SortedTuple
    {α ι : Type}
    [Attributes α]
    [Sorts ι]
    (H : Heading α ι)
    (δ : ι → Type)
    [Interpretation δ] : Type :=
  Tuple H.attrs (H.carrier δ)

namespace Tuple

variable {α : Type}
variable [Attributes α]
variable {A : Finset α}
variable {τ : A → Type}
variable [∀ a : A, Domain (τ a)]

/-- Pointwise equality determines a tuple. -/
@[ext] public theorem ext
    {t u : Tuple A τ}
    (h : ∀ a, t a = u a) :
    t = u :=
  funext h

/--
The empty attribute set has a tuple because no values
are required.
-/
@[expose] public def empty
    {τ : (∅ : Finset α) → Type}
    [∀ a, Domain (τ a)] :
    Tuple (∅ : Finset α) τ :=
  fun a => nomatch a

/-- Every tuple on the empty attribute set is empty. -/
public theorem empty_unique
    {τ : (∅ : Finset α) → Type}
    [∀ a, Domain (τ a)]
    (t : Tuple (∅ : Finset α) τ) :
    t = empty := by
  apply ext
  intro a
  nomatch a

/--
Restrict a tuple to a subset of its attributes.

API tags: `kernel-reducible`.
-/
@[expose] public def restrict
    (t : Tuple A τ)
    {B : Finset α}
    (hBA : B ⊆ A) :
    Tuple B (fun b => τ ⟨b.1, hBA b.2⟩) :=
  fun b => t ⟨b.1, hBA b.2⟩

end Tuple

------------------------------------------------------------
-- Reading Sorted Tuple Values
------------------------------------------------------------

namespace SortedTuple

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/-- Read an attribute as a value tagged by its sort. -/
public def value? {H : Heading α ι} (t : SortedTuple H δ) (a : α) :
    Option (DataValue δ) :=
  if h : a ∈ H.attrs then some ⟨H.sort ⟨a, h⟩, t ⟨a, h⟩⟩ else none

/-- A present attribute returns its sort and value. -/
public theorem value?_of_mem {H : Heading α ι} (t : SortedTuple H δ)
    (a : α) (h : a ∈ H.attrs) :
    value? t a = some ⟨H.sort ⟨a, h⟩, t ⟨a, h⟩⟩ := by
  simp only [value?, dif_pos h]

/-- An absent attribute has no tuple value. -/
public theorem value?_of_not_mem {H : Heading α ι} (t : SortedTuple H δ)
    (a : α) (h : a ∉ H.attrs) : value? t a = none := by
  simp only [value?, dif_neg h]

/-- Absent values correspond exactly to absent names. -/
public theorem value?_eq_none_iff {H : Heading α ι}
    (t : SortedTuple H δ) (a : α) :
    value? t a = none ↔ a ∉ H.attrs := by
  by_cases h : a ∈ H.attrs
  · simp only [value?_of_mem t a h, Option.some_ne_none, h, not_true_eq_false]
  · simp only [value?_of_not_mem t a h, h, not_false_eq_true]

/-- A returned value retains both its sort and payload. -/
public theorem value?_eq_some_iff {H : Heading α ι} (t : SortedTuple H δ)
    (a : α) (v : DataValue δ) :
    value? t a = some v ↔
      ∃ h : a ∈ H.attrs, (⟨H.sort ⟨a, h⟩, t ⟨a, h⟩⟩ : DataValue δ) = v := by
  constructor
  · intro hValue
    by_cases h : a ∈ H.attrs
    · exact ⟨h, Option.some.inj ((value?_of_mem t a h).symm.trans hValue)⟩
    · rw [value?_of_not_mem t a h] at hValue
      cases hValue
  · rintro ⟨h, hValue⟩
    exact (value?_of_mem t a h).trans (congrArg some hValue)

/-- Equal tagged observations determine a sorted tuple. -/
public theorem eq_of_value?_eq {H : Heading α ι}
    {t u : SortedTuple H δ}
    (h : ∀ a, value? t a = value? u a) : t = u := by
  funext a
  have hValue := h a.val
  rw [value?_of_mem t a.val a.property,
    value?_of_mem u a.val a.property] at hValue
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj hValue)).2

end SortedTuple
