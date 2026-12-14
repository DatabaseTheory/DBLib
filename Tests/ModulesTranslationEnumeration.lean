/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.Core.Enumeration
import Theory.Core.AssignmentsAndTuples

/-!
Ordinary-import regressions for shared translation support.
Ordered enumeration must reduce in the kernel through the
Theory path, and computed output headings must expose their
attributes and sorts, including the first-entry fallback for
repeated output names.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Ordered Enumeration
------------------------------------------------------------

section

open Enumeration

/- Insertion uses the supplied ordinary comparison. -/
example : orderedInsert 3 [1, 3, 5] = [1, 3, 3, 5] := by decide

/- Insertion order does not affect sorted enumeration. -/
example : elements ({4, 1} : Finset Nat) = [1, 4] ∧
    elements ({1, 4} : Finset Nat) = [1, 4] := by decide

/- Empty and singleton sets retain their exact shape. -/
example : elements (∅ : Finset Nat) = [] ∧
    elements ({7} : Finset Nat) = [7] := by decide

/- Attached membership proofs do not block reduction. -/
example : (elements ({4, 1} : Finset Nat).attach).map Subtype.val =
    [1, 4] := by decide

/- The enumeration exposes its exact membership law. -/
example {α : Type*} [LinearOrder α] (A : Finset α) (a : α) :
    a ∈ elements A ↔ a ∈ A := mem_elements

/- Structural clients recover the original finite set. -/
example {α : Type*} [LinearOrder α] (A : Finset α) :
    (elements A).Nodup ∧ (elements A).toFinset = A :=
  ⟨elements_nodup A, toFinset_elements A⟩

end

------------------------------------------------------------
-- Computed Output Headings
------------------------------------------------------------

section

open VariableContext

/- Natural attributes accept direct output labels. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Boolean tags distinguish same-named variables. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- A malformed output repeats one attribute at two sorts. -/
private def repeated : List (Nat × SortedVar Bool) :=
  [(3, ⟨0, false⟩), (8, ⟨99, true⟩), (3, ⟨0, true⟩)]

/- Repeated names collapse to one attribute set. -/
example : (outputHeading repeated).attrs = {3, 8} := by decide

/- A repeated name selects its first listed variable. -/
example : outputVariable repeated ⟨3, by decide⟩ = ⟨0, false⟩ := by
  decide

/- Both computed sorts follow the first listed entries. -/
example : (outputHeading repeated).sort ⟨3, by decide⟩ = false ∧
    (outputHeading repeated).sort ⟨8, by decide⟩ = true := by decide

/- A well-formed output lists distinct names. -/
private def distinct : List (Nat × SortedVar Bool) :=
  [(1, ⟨0, true⟩), (2, ⟨5, false⟩)]

/- Distinct names give exactly the listed attributes. -/
example : (outputHeading distinct).attrs = {1, 2} := by decide

/- Each distinct name observes its variable's sort. -/
example : (outputHeading distinct).sort ⟨1, by decide⟩ = true ∧
    (outputHeading distinct).sort ⟨2, by decide⟩ = false := by decide

/- The empty output list has no attributes. -/
example :
    (outputHeading ([] : List (Nat × SortedVar Bool))).attrs = ∅ := by
  decide

end

------------------------------------------------------------
-- Generic Heading Clients
------------------------------------------------------------

section

open VariableContext

variable {α ι : Type} [Attributes α] [Sorts ι]

/- Selection always returns a listed entry. -/
example (out : List (α × SortedVar ι))
    (a : (out.map Prod.fst).toFinset) :
    (a.val, outputVariable out a) ∈ out :=
  outputVariable_mem out a

/- Distinct names recover each variable's sort. -/
example (out : List (α × SortedVar ι))
    (hDistinct : (out.map Prod.fst).Nodup)
    {a : α} {x : SortedVar ι} (hx : (a, x) ∈ out)
    (ha : a ∈ (outputHeading out).attrs) :
    (outputHeading out).sort ⟨a, ha⟩ = x.sort :=
  outputHeading_sort out hDistinct hx ha

/- Output typing determines the computed heading. -/
example (out : List (α × SortedVar ι)) (H : Heading α ι)
    (hDistinct : (out.map Prod.fst).Nodup)
    (hAttrs : (out.map Prod.fst).toFinset = H.attrs)
    (hSorts : ∀ a x, (a, x) ∈ out →
      ∃ ha : a ∈ H.attrs, x.sort = H.sort ⟨a, ha⟩) :
    outputHeading out = H :=
  outputHeading_eq out H hDistinct hAttrs hSorts

end
