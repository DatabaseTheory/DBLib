/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.RelCalc.Syntax

/-!
Formula typing checks reduce through the ordinary syntax
interface. Tests inspect only names and sort tags, with no
interpretation or equality of constant payloads.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Generic Interface
------------------------------------------------------------

section

open RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} (Γ : Schema Rel α ι)

/-
Typing is decidable without an interpretation or order.
-/
example (φ : RawFormula Rel α ι δ) : Decidable (φ.WellFormed Γ) :=
  inferInstance

/- Computed success provides independent typing evidence. -/
example (φ : RawFormula Rel α ι δ)
    (hCheck : RawFormula.wellFormed Γ φ = true) :
    φ.WellFormed Γ :=
  (RawFormula.wellFormed_eq_true_iff Γ φ).mp hCheck

/- The established typing rules imply checker success. -/
example (φ : RawFormula Rel α ι δ) (hTyping : φ.WellFormed Γ) :
    RawFormula.wellFormed Γ φ = true :=
  (RawFormula.wellFormed_eq_true_iff Γ φ).mpr hTyping

/- Checked implication preserves its primitive syntax. -/
example (φ ψ : Formula Γ δ) :
    (φ.implies ψ).raw = .implies φ.raw ψ.raw := rfl

end

------------------------------------------------------------
-- Names, Sorts, And Uninspected Payloads
------------------------------------------------------------

namespace RelCalcSyntaxTests

open RelCalc

/- Numerals distinguish local relation names. -/
@[reducible] private def testRelationNames : RelationNames Nat where
  decEq := inferInstance

attribute [local instance] testRelationNames

/- Numerals also name attributes within each relation. -/
@[reducible] private def testAttributes : Attributes Nat where
  decEq := inferInstance

attribute [local instance] testAttributes

/- Two syntactic sorts deliberately share one carrier. -/
@[reducible] private def testSorts : Sorts Bool where
  decEq := inferInstance

attribute [local instance] testSorts

/-
Function payloads need no equality or domain dictionary.
-/
private abbrev carrier (_ : Bool) : Type := Nat → Nat

/- This payload remains opaque during the syntax checks. -/
private opaque payload : Nat → Nat := fun n => n + 1

/- Relation headings give attribute zero different sorts. -/
private abbrev schema : Schema Nat Nat Bool where
  relations := {0, 1, 2, 3}
  headingOf X :=
    { attrs := if X.val = 2 then ∅ else
        if X.val = 3 then {0} else {0, 1}
      sort := fun a => if X.val = 0 then decide (a.val = 1) else
        decide (X.val = 3) }

/- The false-sorted variable uses identifier zero. -/
private abbrev x : Term Bool carrier := .var ⟨0, false⟩

/- The true-sorted variable uses the same identifier. -/
private abbrev y : Term Bool carrier := .var ⟨0, true⟩

/- A different variable has the false sort. -/
private abbrev z : Term Bool carrier := .var ⟨1, false⟩

/-
A constant supplies its tag without exposing its value.
-/
private abbrev c (s : Bool) : Term Bool carrier := .const ⟨s, payload⟩

/- Truth and falsity are both well-formed formulas. -/
example :
    RawFormula.wellFormed schema
        (.top : RawFormula Nat Nat Bool carrier) = true ∧
      RawFormula.wellFormed schema
        (.bot : RawFormula Nat Nat Bool carrier) = true := by
  decide

/-
Different variables of one sort have well-typed equality.
-/
example : (RawFormula.eq x z).WellFormed schema := by decide

/- Equal carrier types do not identify syntactic sorts. -/
example : ¬(RawFormula.eq x y).WellFormed schema := by decide

/- Opaque function payloads do not block valid equality. -/
example : (RawFormula.eq x (c false)).WellFormed schema := by decide

/-
Equal opaque payloads with different tags are ill-typed.
-/
example : ¬(RawFormula.eq (c false) (c true)).WellFormed schema := by
  decide

/- Relation arguments may appear in any attribute order. -/
example : (RawFormula.rel 0 [(1, y), (0, x)]).WellFormed schema := by
  decide

/- A variable may occur at several distinct attributes. -/
example : (RawFormula.rel 1 [(0, x), (1, x)]).WellFormed schema := by
  decide

/- The same attribute can have another sort elsewhere. -/
example : (RawFormula.rel 3 [(0, y)]).WellFormed schema := by decide

/- Relation-local sorting rejects a wrong term sort. -/
example : ¬(RawFormula.rel 3 [(0, x)]).WellFormed schema := by decide

/-
Swapped sorts fail even with complete argument coverage.
-/
example : ¬(RawFormula.rel 0 [(0, y), (1, x)]).WellFormed schema := by
  decide

/-
A relation outside the schema has no typing derivation.
-/
example : ¬(RawFormula.rel 4 [(0, x)]).WellFormed schema := by decide

/- Omitting an expected attribute fails exact coverage. -/
example : ¬(RawFormula.rel 0 [(0, x)]).WellFormed schema := by decide

/-
Extra attributes fail even if expected ones are present.
-/
example : ¬(RawFormula.rel 0 [(0, x), (1, y), (2, z)]).WellFormed
    schema := by decide

/-
A nonexistent name cannot replace an expected attribute.
-/
example : ¬(RawFormula.rel 0 [(0, x), (2, y)]).WellFormed schema := by
  decide

/- Repeated names fail despite covering the full heading. -/
example : ¬(RawFormula.rel 0 [(0, x), (1, y), (0, x)]).WellFormed
    schema := by decide

/- A nullary relation requires an empty argument list. -/
example : (RawFormula.rel 2 [] : RawFormula Nat Nat Bool carrier).WellFormed
    schema := by decide

/- A nullary relation rejects even one supplied argument. -/
example : ¬(RawFormula.rel 2 [(0, x)]).WellFormed schema := by decide

/-
Boolean failure is observable without logical negation.
-/
example : RawFormula.wellFormed schema (.rel 4 [(0, x)]) =
    false := by decide

end RelCalcSyntaxTests

------------------------------------------------------------
-- Connectives And Quantifiers
------------------------------------------------------------

namespace RelCalcSyntaxTests

open RelCalc

attribute [local instance] testRelationNames testAttributes testSorts

/-
Valid and invalid equality atoms drive recursive checks.
-/
private abbrev good : RawFormula Nat Nat Bool carrier := .eq x z

/- This atom is invalid because its term sorts differ. -/
private abbrev bad : RawFormula Nat Nat Bool carrier := .eq x y

/- Negation propagates typing, rather than reversing it. -/
example : (RawFormula.neg good).WellFormed schema ∧
    ¬(RawFormula.neg bad).WellFormed schema := by decide

/- Conjunction accepts two well-typed operands. -/
example : (RawFormula.conj good .bot).WellFormed schema := by decide

/- Either ill-typed conjunct makes a conjunction invalid. -/
example : ¬(RawFormula.conj bad good).WellFormed schema ∧
    ¬(RawFormula.conj good bad).WellFormed schema := by decide

/-
Disjunction also requires both operands to be well typed.
-/
example : (RawFormula.disj good .bot).WellFormed schema ∧
    ¬(RawFormula.disj bad good).WellFormed schema ∧
    ¬(RawFormula.disj good bad).WellFormed schema := by decide

/- Implication also requires two well-typed operands. -/
example : (RawFormula.implies good .bot).WellFormed schema ∧
    ¬(RawFormula.implies bad good).WellFormed schema ∧
    ¬(RawFormula.implies .bot bad).WellFormed schema := by decide

/- A false antecedent cannot bypass consequent typing. -/
example : RawFormula.wellFormed schema (.implies .bot bad) =
    false := by decide

/- Both sides retain their complete sorted identities. -/
example : (RawFormula.implies (.eq x x) (.eq y y) :
    RawFormula Nat Nat Bool carrier).freeVars =
      {⟨0, false⟩, ⟨0, true⟩} := by decide

/- Constants are collected without inspecting payloads. -/
example : (RawFormula.implies (.eq x (c false)) (.eq y (c true)) :
    RawFormula Nat Nat Bool carrier).constants =
      [⟨false, payload⟩, ⟨true, payload⟩] := rfl

/-
An unused existential binder needs no range restriction.
-/
example : (RawFormula.exists ⟨9, true⟩ good).WellFormed schema ∧
    ¬(RawFormula.exists ⟨9, true⟩ bad).WellFormed schema := by decide

/- Universal quantification also propagates body typing. -/
example : (RawFormula.forall ⟨9, true⟩ good).WellFormed schema ∧
    ¬(RawFormula.forall ⟨9, true⟩ bad).WellFormed schema := by decide

/-
Same-named binders at different sorts remain independent.
-/
example : (RawFormula.exists ⟨0, false⟩
    (.forall ⟨0, true⟩ (.conj (.eq x z) (.eq y (c true))))).WellFormed
    schema := by decide

end RelCalcSyntaxTests

------------------------------------------------------------
-- Empty Vocabularies
------------------------------------------------------------

namespace RelCalcSyntaxTests

open RelCalc

attribute [local instance] testRelationNames testAttributes testSorts

/- An empty schema still permits logical formulas. -/
private abbrev emptySchema : Schema Nat Nat Bool where
  relations := ∅
  headingOf X := False.elim (Finset.notMem_empty X.val X.property)

/-
Empty vocabularies permit truth and reject relation use.
-/
example :
    (RawFormula.top : RawFormula Nat Nat Bool carrier).WellFormed emptySchema ∧
      (RawFormula.bot : RawFormula Nat Nat Bool carrier).WellFormed
        emptySchema ∧
      ¬(RawFormula.rel 0 [] : RawFormula Nat Nat Bool carrier).WellFormed
        emptySchema := by decide

/-
An empty attribute-name universe has decidable equality.
-/
@[reducible] private def emptyAttributes : Attributes Empty where
  decEq := inferInstance

attribute [local instance] emptyAttributes

/- No inhabited-sort assumption is needed for typing. -/
@[reducible] private def emptySorts : Sorts Empty where
  decEq := inferInstance

attribute [local instance] emptySorts

/-
A nullary relation can live over an empty sort universe.
-/
private abbrev nullarySchema : Schema Nat Empty Empty where
  relations := {0}
  headingOf _ := Heading.empty

/-
Empty sort universes still support nullary relation atoms.
-/
example :
    (RawFormula.rel 0 [] : RawFormula Nat Empty Empty Empty.elim).WellFormed
        nullarySchema ∧
      ¬(RawFormula.rel 1 [] : RawFormula Nat Empty Empty Empty.elim).WellFormed
        nullarySchema := by decide

end RelCalcSyntaxTests
