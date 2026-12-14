/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.Core.AssignmentsAndTuples
import Theory.RelCalc.Syntax

/-!
Ordinary clients of sorted names and named correspondence.
Assignment extension preserves unlisted sorted variables.
Raw output typing and empty contexts need no compiler API.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Sorted Names and Output Coverage
------------------------------------------------------------

section

open VariableContext

/- Natural attributes admit direct output labels. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Boolean tags distinguish same-named variables. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- The fixture contains two relation symbols. -/
local instance : RelationNames Bool where
  decEq := inferInstance

/- Variable identity includes the syntactic sort. -/
example : (⟨0, false⟩ : SortedVar Bool) ≠ ⟨0, true⟩ := by decide

/- A shared column name has relation-local sorts. -/
private def sharedSchema : Schema Bool Nat Bool where
  relations := {false, true}
  headingOf X := Heading.singleton 0 X.val

/- A raw output can mention an absent body variable. -/
private def extraOutput : RelCalc.RawQuery Bool Nat Bool (fun _ => Nat) :=
  ⟨.top, [(3, ⟨0, false⟩)]⟩

/- The mathematical typing judgment rejects that output. -/
example (H : Heading Nat Bool) :
    (⟨0, false⟩ : SortedVar Bool) ∈
        (extraOutput.output.map Prod.snd).toFinset ∧
      ¬extraOutput.HasHeading sharedSchema H := by
  constructor
  · decide
  · intro hTyped
    have hFree := hTyped.freeVars
    change {⟨0, false⟩} = (∅ : Finset (SortedVar Bool)) at hFree
    exact Finset.notMem_empty (⟨0, false⟩ : SortedVar Bool)
      (hFree ▸ Finset.mem_singleton_self (⟨0, false⟩ : SortedVar Bool))

/- Realization preserves the same name at another sort. -/
example {δ : Bool → Type} [Interpretation δ]
    (t : SortedTuple (Heading.singleton (0 : Nat) false) δ)
    (σ₀ : Assignment δ) :
    ∃ σ, OutputMatches [(0, ⟨0, false⟩)] σ t ∧
      σ ⟨0, true⟩ = σ₀ ⟨0, true⟩ := by
  have hSorts : ∀ (a : Nat) (x : SortedVar Bool),
      (a, x) ∈ [(0, ⟨0, false⟩)] →
      ∃ ha : a ∈ (Heading.singleton (0 : Nat) false).attrs,
        x.sort = (Heading.singleton (0 : Nat) false).sort ⟨a, ha⟩ := by
    intro a x hMem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hMem)
    exact ⟨by decide, rfl⟩
  obtain ⟨σ, hMatches, hOutside⟩ := exists_assignment
    [(0, ⟨0, false⟩)] t σ₀ hSorts (by decide)
  exact ⟨σ, hMatches, hOutside ⟨0, true⟩ (by decide)⟩

end

------------------------------------------------------------
-- Empty Sort Universe
------------------------------------------------------------

section

open VariableContext

/- Attribute names are independent of the sort universe. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Empty sorts require no invented sort witness. -/
local instance : Sorts Empty where
  decEq := inferInstance

/- Empty contexts determine the unique nullary tuple. -/
example {δ : Empty → Type} [Interpretation δ]
    (σ : Assignment δ) :
    ∃! t : SortedTuple (Heading.empty : Heading Nat Empty) δ,
      OutputMatches [] σ t :=
  existsUnique_tuple [] σ Heading.empty (by decide) rfl
    (fun _ _ h => False.elim (List.not_mem_nil h))

end
