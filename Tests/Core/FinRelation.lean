/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import DBLib.Core.FinRelation

/-!
Ordinary-import checks of dependent tuples and finite
relations, including inherited equality and membership.
Public API: none; all fixtures are private.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Generic Clients
------------------------------------------------------------

/- Generic tuple equality needs no finite value carriers. -/
example {α ι : Type} [Attributes α] [Sorts ι]
    {δ : ι → Type} [Interpretation δ] (H : Heading α ι) :
    DecidableEq (SortedTuple H δ) := inferInstance

section

variable {α : Type} [Attributes α] {A : Finset α}
variable {τ : A → Type} [∀ a, Domain (τ a)]

/- Obtain defaults from the pointwise dictionaries. -/
private def tupleDefault : Tuple A τ := default

/- Synthesize function equality on the finite heading. -/
private def tupleEqual (t u : Tuple A τ) : Bool := decide (t = u)

/- Synthesize relation equality through the tuple alias. -/
private def relationEqual (R S : FinRelation A τ) : Bool := decide (R = S)

/- Synthesize relation membership through the set alias. -/
private def relationContains (R : FinRelation A τ) (t : Tuple A τ) : Bool :=
  decide (t ∈ R)

/- Tuples retain their public dependent-function form. -/
example : Tuple A τ = ((a : A) → τ a) := rfl

/- Relations retain their public finite-set form. -/
example : FinRelation A τ = Finset (Tuple A τ) := rfl

/- The tuple extensionality theorem remains available. -/
example {t u : Tuple A τ} (h : ∀ a, t a = u a) : t = u := Tuple.ext h

/- Restriction unfolds to the original tuple's value. -/
example (t : Tuple A τ) {B : Finset α} (hBA : B ⊆ A) (b : B) :
    Tuple.restrict t hBA b = t ⟨b.val, hBA b.property⟩ :=
  rfl

/- Self-restriction reduces to the original tuple. -/
example (t : Tuple A τ) (hAA : A ⊆ A) : Tuple.restrict t hAA = t :=
  rfl

/- Successive restrictions reduce to their composite. -/
example (t : Tuple A τ) {B C : Finset α} (hBA : B ⊆ A) (hCB : C ⊆ B) :
    Tuple.restrict (Tuple.restrict t hBA) hCB =
      Tuple.restrict t (fun _ h => hBA (hCB h)) :=
  rfl

end

------------------------------------------------------------
-- Heterogeneous Relations
------------------------------------------------------------

/- Boolean attribute names provide a two-column heading. -/
local instance : Attributes Bool where
  decEq := inferInstance

/- The tuple index contains both test attributes. -/
private abbrev testAttrs : Finset Bool := {false, true}

/- The columns have distinct Lean value types. -/
private abbrev testCarrier : testAttrs → Type
  | ⟨false, _⟩ => Nat
  | ⟨true, _⟩ => Bool

/- Each column supplies a distinct nonstandard default. -/
local instance (a : testAttrs) : Domain (testCarrier a) :=
  match a with
  | ⟨false, _⟩ =>
      { inhabited := ⟨37⟩, decEq := inferInstanceAs (DecidableEq Nat) }
  | ⟨true, _⟩ =>
      { inhabited := ⟨true⟩, decEq := inferInstanceAs (DecidableEq Bool) }

/- A tuple with a natural-number and a Boolean column. -/
private def firstTuple : Tuple testAttrs testCarrier
  | ⟨false, _⟩ => 3
  | ⟨true, _⟩ => true

/- An independent construction of the same tuple. -/
private def equalTuple : Tuple testAttrs testCarrier
  | ⟨false, _⟩ => 3
  | ⟨true, _⟩ => true

/- A tuple whose Boolean column differs. -/
private def differentTuple : Tuple testAttrs testCarrier
  | ⟨false, _⟩ => 3
  | ⟨true, _⟩ => false

/- The natural-number default comes from its dictionary. -/
example :
    (tupleDefault : Tuple testAttrs testCarrier) ⟨false, by decide⟩ = 37 := by
  decide

/- The Boolean default comes from its dictionary. -/
example :
    (tupleDefault : Tuple testAttrs testCarrier) ⟨true, by decide⟩ = true := by
  decide

/- Inherited tuple equality computes a positive result. -/
example : tupleEqual firstTuple equalTuple = true := by decide

/- Inherited tuple equality detects a differing column. -/
example : tupleEqual firstTuple differentTuple = false := by decide

/- Inherited membership accepts the stored tuple. -/
example : relationContains {firstTuple} equalTuple = true := by decide

/- Inherited membership rejects a different tuple. -/
example : relationContains {firstTuple} differentTuple = false := by decide

/- Relation equality uses extensional tuple equality. -/
example : relationEqual {firstTuple} {equalTuple} = true := by decide

/- Relation equality rejects distinct singleton sets. -/
example : relationEqual {firstTuple} {differentTuple} = false := by decide

/- Restriction computes the selected payload. -/
example :
    Tuple.restrict firstTuple (B := {true}) (by decide) ⟨true, by decide⟩ =
      true := by decide

------------------------------------------------------------
-- Empty Headings and Nullary Relations
------------------------------------------------------------

/- The empty heading has a unique carrier family. -/
private abbrev emptyCarrier : (∅ : Finset Bool) → Type := fun a => nomatch a

/- Pointwise domain requirements are vacuous here. -/
local instance (a : (∅ : Finset Bool)) : Domain (emptyCarrier a) := nomatch a

/- The empty tuple uses the public constructor function. -/
private def emptyTuple : Tuple ∅ emptyCarrier := Tuple.empty

/- A separate construction checks empty-domain equality. -/
private def anotherEmptyTuple : Tuple ∅ emptyCarrier := fun a => nomatch a

/- Clients can use the public uniqueness theorem. -/
example (t : Tuple ∅ emptyCarrier) : t = Tuple.empty := Tuple.empty_unique t

/- Function equality reduces on the empty attribute set. -/
example : tupleEqual emptyTuple anotherEmptyTuple = true := by decide

/- The empty relation is a false nullary assignment. -/
example : relationContains ∅ emptyTuple = false := by decide

/- A singleton empty tuple is a true nullary assignment. -/
example : relationContains {emptyTuple} anotherEmptyTuple = true := by decide

/- False and true nullary assignments remain distinct. -/
example : relationEqual ∅ {emptyTuple} = false := by decide

/- Equal true nullary assignments remain equal. -/
example : relationEqual {emptyTuple} {anotherEmptyTuple} = true := by decide
