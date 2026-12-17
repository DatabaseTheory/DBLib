/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import DBLib.Core.Instance

/-!
Ordinary-import checks of schema carriers and database
instances, including empty schemas and nullary relations.
Public API: none; all fixtures are private.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Generic Clients
------------------------------------------------------------

section

variable {Rel α ι : Type} [RelationNames Rel] [Attributes α] [Sorts ι]
variable (Γ : Schema Rel α ι) (δ : ι → Type) [Interpretation δ]

/- Obtain a default through the schema interpretation. -/
private def schemaDefault (X : Γ.relations) (a : Γ.attrs X) :
    Γ.carrier δ X a := default

/- Synthesize database equality from the public aliases. -/
private def instanceEqual (I J : Instance Γ δ) : Bool := decide (I = J)

/- The derived schema interpretation is registered. -/
example (X : Γ.relations) : Interpretation (Γ.carrier δ X) := inferInstance

/- Relation lookup retains the schema's carrier types. -/
example (I : Instance Γ δ) (X : Γ.relations) :
    FinRelation (Γ.attrs X) (Γ.carrier δ X) := I X

/- Attribute access agrees with the stored heading. -/
example (X : Γ.relations) : (Γ.headingOf X).attrs = Γ.attrs X := rfl

/- Sort access agrees with the stored local heading. -/
example (X : Γ.relations) (a : Γ.attrs X) :
    (Γ.headingOf X).sort a = Γ.sort X a := rfl

/- Both public carrier presentations agree by reduction. -/
example (X : Γ.relations) : (Γ.headingOf X).carrier δ = Γ.carrier δ X := rfl

/- Sorted tuples expose their dependent-function form. -/
example (X : Γ.relations) :
    SortedTuple (Γ.headingOf X) δ = ((a : Γ.attrs X) → Γ.carrier δ X a) := rfl

/- Sorted relations expose the standard finite-set API. -/
example (X : Γ.relations) :
    SortedRelation (Γ.headingOf X) δ =
      Finset (SortedTuple (Γ.headingOf X) δ) := rfl

/- Instances expose their dependent-function interface. -/
example :
    Instance Γ δ = ((X : Γ.relations) → SortedRelation (Γ.headingOf X) δ) := rfl

/- Extensionality remains a public theorem. -/
example {I J : Instance Γ δ} (h : ∀ X, I X = J X) : I = J := Instance.ext h

end

------------------------------------------------------------
-- Relation-Local Schema
------------------------------------------------------------

/- Two unary relations and a nullary truth assignment. -/
private inductive TestRel
  | numbers
  | flags
  | truth
  deriving DecidableEq

/- Schema names require only their equality dictionary. -/
local instance : RelationNames TestRel where
  decEq := inferInstance

/- The ambient attribute type need not be finite. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Two syntactic sorts support the local assignments. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- The false sort carries numbers and the true flags. -/
private abbrev testCarrier : Bool → Type
  | false => Nat
  | true => Bool

/- Direct tuple notation uses a carrier-type dictionary. -/
local instance : Domain Nat where
  inhabited := inferInstance
  decEq := inferInstance

/- Boolean tuple values use their ordinary dictionary. -/
local instance : Domain Bool where
  inhabited := inferInstance
  decEq := inferInstance

/- Nonstandard defaults expose the carrier selection. -/
local instance : Interpretation testCarrier where
  domain
    | false => { inhabited := ⟨37⟩, decEq := inferInstanceAs (DecidableEq Nat) }
    | true =>
        { inhabited := ⟨true⟩, decEq := inferInstanceAs (DecidableEq Bool) }

/- Attribute zero has different sorts in two relations. -/
private abbrev testSchema : Schema TestRel Nat Bool where
  relations := {.numbers, .flags, .truth}
  headingOf X :=
    { attrs := match X.val with
        | .numbers | .flags => {0}
        | .truth => ∅
      sort := fun _ => match X.val with
        | .numbers | .truth => false
        | .flags => true }

/- The live name of the natural-number relation. -/
private abbrev numbers : testSchema.relations := ⟨.numbers, by decide⟩

/- The live name of the Boolean relation. -/
private abbrev flags : testSchema.relations := ⟨.flags, by decide⟩

/- The live name of the nullary relation. -/
private abbrev truth : testSchema.relations := ⟨.truth, by decide⟩

/- A tuple uses the schema-local natural-number carrier. -/
private def numberTuple :
    Tuple (testSchema.attrs numbers) (testSchema.carrier testCarrier numbers) :=
  fun _ => 3

/- A tuple uses the schema-local Boolean carrier. -/
private def flagTuple :
    Tuple (testSchema.attrs flags) (testSchema.carrier testCarrier flags) :=
  fun _ => true

/- The truth relation has the unique empty tuple. -/
private def nullaryTuple :
    Tuple (testSchema.attrs truth) (testSchema.carrier testCarrier truth) :=
  Tuple.empty

/- A database assigns true to its nullary relation. -/
private def trueInstance : Instance testSchema testCarrier
  | ⟨.numbers, _⟩ => {numberTuple}
  | ⟨.flags, _⟩ => {flagTuple}
  | ⟨.truth, _⟩ => {nullaryTuple}

/- A second construction supplies identical relations. -/
private def equalInstance : Instance testSchema testCarrier
  | ⟨.numbers, _⟩ => {fun _ => (3 : Nat)}
  | ⟨.flags, _⟩ => {fun _ => true}
  | ⟨.truth, _⟩ => {nullaryTuple}

/- The other database differs on its nullary relation. -/
private def falseInstance : Instance testSchema testCarrier
  | ⟨.numbers, _⟩ => {numberTuple}
  | ⟨.flags, _⟩ => {flagTuple}
  | ⟨.truth, _⟩ => ∅

------------------------------------------------------------
-- Kernel Computation
------------------------------------------------------------

/- The shared attribute retains relation-local sorts. -/
example :
    testSchema.sort numbers ⟨0, by decide⟩ ≠
      testSchema.sort flags ⟨0, by decide⟩ := by
  decide

/- The natural-number carrier follows its dictionary. -/
example :
    schemaDefault testSchema testCarrier numbers ⟨0, by decide⟩ = 37 := by
  decide

/- The Boolean carrier follows its dictionary. -/
example :
    schemaDefault testSchema testCarrier flags ⟨0, by decide⟩ = true := by
  decide

/- Membership computes after dependent relation lookup. -/
example : numberTuple ∈ trueInstance numbers := by decide

/- The other relation has its own interpreted carrier. -/
example : flagTuple ∈ trueInstance flags := by decide

/- True nullary assignments contain the empty tuple. -/
example : nullaryTuple ∈ trueInstance truth := by decide

/- False nullary assignments omit the empty tuple. -/
example : nullaryTuple ∉ falseInstance truth := by decide

/- Inherited instance equality accepts equal databases. -/
example :
    instanceEqual testSchema testCarrier trueInstance equalInstance = true := by
  decide

/- Inherited instance equality detects nullary changes. -/
example :
    instanceEqual testSchema testCarrier trueInstance falseInstance =
      false := by
  decide

/- An empty schema needs no local headings. -/
private abbrev emptySchema : Schema TestRel Nat Bool where
  relations := ∅
  headingOf X := nomatch X

/- There is a unique assignment over the empty schema. -/
private def emptyInstance : Instance emptySchema testCarrier :=
  fun X => nomatch X

/- Empty-schema equality reduces without any entries. -/
example :
    instanceEqual emptySchema testCarrier emptyInstance emptyInstance =
      true := by
  decide
