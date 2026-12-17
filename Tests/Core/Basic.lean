/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import DBLib.Core.Variables
import Mathlib.Data.Finset.Insert

/-!
  Ordinary-import checks of Basic and Variables.
  Public API: none; all fixtures are private.

  Generic clients force synthesis through DBLib's class
  projections before specializing to concrete carriers.
  Concrete checks use ordinary kernel reduction.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Generic Clients
------------------------------------------------------------

/- Obtain a default solely from the domain class. -/
def domainDefault (D : Type) [Domain D] : D := default

/- Obtain equality solely from the domain class. -/
def domainEqual {D : Type} [Domain D] (x y : D) : Bool := decide (x = y)

/- Obtain equality solely from the relation-name class. -/
def relationEqual {Rel : Type} [RelationNames Rel] (x y : Rel) :
    Bool := decide (x = y)

/- Obtain equality solely from the attribute class. -/
def attributeEqual {α : Type} [Attributes α] (x y : α) : Bool := decide (x = y)

/- Obtain equality solely from the sort class. -/
def sortEqual {ι : Type} [Sorts ι] (x y : ι) : Bool := decide (x = y)

------------------------------------------------------------
-- Concrete Dictionaries
------------------------------------------------------------

/- Use a distinct default to detect bypassed projection. -/
local instance : Domain Nat where
  inhabited := ⟨37⟩
  decEq := inferInstance

/- Supply the relation-name equality decision. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- Supply the attribute equality decision. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Supply the sort equality decision. -/
local instance : Sorts Nat where
  decEq := inferInstance

------------------------------------------------------------
-- Public Representation and Kernel Computation
------------------------------------------------------------

/- The public abbreviation retains Nat as its type. -/
example : Var = Nat := rfl

/- Nat operations and instances remain available on Var. -/
example : (3 : Var) + 2 = 5 := by decide

/- The client's default follows the supplied field. -/
example : domainDefault Nat = 37 := by decide

/- Domain equality reduces to a positive decision. -/
example : domainEqual (3 : Nat) 3 = true := by decide

/- Domain equality reduces to a negative decision. -/
example : domainEqual (3 : Nat) 4 = false := by decide

/- Relation-name equality reduces to true. -/
example : relationEqual (3 : Nat) 3 = true := by decide

/- Relation-name equality reduces to false. -/
example : relationEqual (3 : Nat) 4 = false := by decide

/- Attribute equality reduces to a positive decision. -/
example : attributeEqual (3 : Nat) 3 = true := by decide

/- Attribute equality reduces to a negative decision. -/
example : attributeEqual (3 : Nat) 4 = false := by decide

/- Sort equality reduces to a positive decision. -/
example : sortEqual (3 : Nat) 3 = true := by decide

/- Sort equality reduces to a negative decision. -/
example : sortEqual (3 : Nat) 4 = false := by decide

/- Sorted-variable equality checks both identity fields. -/
example : (⟨3, 2⟩ : SortedVar Nat) = ⟨3, 2⟩ := by decide

/- A different name changes the sorted variable. -/
example : (⟨3, 2⟩ : SortedVar Nat) ≠ ⟨4, 2⟩ := by decide

/- A different sort changes the same-named variable. -/
example : (⟨3, 2⟩ : SortedVar Nat) ≠ ⟨3, 4⟩ := by decide

/- Finite-set sort equality ignores insertion order. -/
example : ({false, true} : Finset Bool) = {true, false} := by decide

/- Equal sorts need not have identical representations. -/
example : (⟨3, {false, true}⟩ : SortedVar (Finset Bool)) =
    ⟨3, {true, false}⟩ := by decide

/- Different names remain distinct with equal set sorts. -/
example : (⟨3, {false, true}⟩ : SortedVar (Finset Bool)) ≠
    ⟨4, {true, false}⟩ := by decide

/- Different set sorts remain distinct at the same name. -/
example : (⟨3, {false}⟩ : SortedVar (Finset Bool)) ≠
    ⟨3, {true}⟩ := by decide
