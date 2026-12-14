/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Tests.Support.Freshness
import Theory.Core.FreshNames
import Theory.Core.AssignmentsAndTuples
import Theory.Core.Schema
import Theory.RelCalc.ToRelAlg

/-!
Ordinary-import reductions of reverse naming support.
Tests observe listings, conflict avoidance, full sorted
identities, actual heading lookups, and raw output fallback.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

open RelCalc RelCalc.ToRelAlg

/- Natural relation names use their ordinary equality. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- Natural attributes support explicit finite freshness. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Variable comparisons retain Boolean sort tags. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- One variable uses the first syntactic sort. -/
private def x : SortedVar Bool := ⟨0, false⟩

/- The same variable name at the other sort is distinct. -/
private def y : SortedVar Bool := ⟨0, true⟩

/- An unused binder must still receive an allocation. -/
private def z : SortedVar Bool := ⟨2, false⟩

/- An invalid extra output is retained without typing. -/
private def extra : SortedVar Bool := ⟨99, true⟩

/- Different relations reuse attribute zero at two sorts. -/
private def schema : Schema Nat Nat Bool where
  relations := {2, 0}
  headingOf X := if X.val = 0 then Heading.singleton 0 false
    else ⟨{4, 0}, fun a => if a.val = 0 then true else false⟩

/- Raw syntax includes deliberately invalid outputs. -/
private def raw : RawQuery Nat Nat Bool (fun _ => Nat) :=
  ⟨.conj (.exists z (.eq (.var x) (.const ⟨false, 7⟩)))
    (.neg (.rel 2 [(0, .var y), (4, .const ⟨false, 9⟩)])),
    [(3, x), (8, extra), (3, y)]⟩

/- Deduplication retains complete sorted identities. -/
example : RawQuery.variablesList raw = [z, x, extra, y] := by decide

/- The constants remain a direct syntax-derived list. -/
example : raw.body.constants = [⟨false, 7⟩, ⟨false, 9⟩] := by decide

/- Schema ordering preserves each relation's local sort. -/
example : (Schema.columns schema).map
    (fun p => (p.1.val, p.2.val, schema.sort p.1 p.2)) =
      [(0, 0, false), (2, 0, true), (2, 4, false)] := by decide

/- Every schema and output name is excluded in advance. -/
example : reservedAttributes schema raw = {0, 3, 4, 8} := by decide

/- Allocation starts above conflicts and separates sorts. -/
example : (RawQuery.variablesList raw).map (fun v =>
    (v, FreshNames.assign Tests.Freshness.fresh
      (reservedAttributes schema raw) raw.variablesList v)) =
      [(z, 9), (x, 10), (extra, 11), (y, 12)] := by decide

/- Context filtering retains the allocated named entries. -/
example : VariableContext.output
    (FreshNames.assign Tests.Freshness.fresh
      (reservedAttributes schema raw) raw.variablesList)
    raw.variablesList {x, y} = [(10, x), (12, y)] := by decide

/- A derived context stores computational heading fields. -/
private def context : Heading Nat Bool :=
  VariableContext.heading
    (FreshNames.assign Tests.Freshness.fresh
      (reservedAttributes schema raw) raw.variablesList)
    raw.variablesList {x, y}

/- The full attribute set computes for ordinary clients. -/
example : context.attrs = {10, 12} := by decide

/- Both present sorts and absent attributes compute. -/
example : Heading.lookup context 10 = some false ∧
    Heading.lookup context 12 = some true ∧
    Heading.lookup context 8 = none := by decide

/- Invalid duplicate output names use the first sort. -/
example : Heading.lookup (VariableContext.outputHeading raw.output) 3 =
    some false ∧ (VariableContext.outputHeading raw.output).attrs = {3, 8} := by
  decide

/- All formula constructors retain every binder name. -/
example : RawFormula.variablesList (δ := fun _ => Nat) (Rel := Nat) (α := Nat)
    (.disj (.conj .top .bot) (.forall y (.exists z
      (.neg (.conj (.eq (.var x) (.var x)) (.rel 0 [(0, .var y)])))))) =
      [y, z, x, x, y] := by decide

/- Carrier functions need no equality or interpretation. -/
private def functionConstants : RawQuery Nat Nat Bool (fun _ => Nat → Nat) :=
  ⟨.eq (.const ⟨false, fun n => n + 1⟩)
    (.const ⟨false, fun n => n + 1⟩), []⟩

/- Collection reads values without comparing carriers. -/
example : RawQuery.variablesList functionConstants = [] ∧
    functionConstants.body.constants.map (fun v => v.value 3) = [4, 4] := by
  decide

------------------------------------------------------------
-- Generic Proof Clients
------------------------------------------------------------

section

variable {α ι : Type} [Attributes α] [Sorts ι]
variable (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
variable (A : Finset α) (xs : List (SortedVar ι))

/- Allocation injectivity needs no carrier dictionaries. -/
example {v w : SortedVar ι} (hv : v ∈ xs) (hw : w ∈ xs)
    (h : FreshNames.assign fresh A xs v =
      FreshNames.assign fresh A xs w) : v = w :=
  FreshNames.assign_injective fresh hFresh A xs hv hw h


end

------------------------------------------------------------
-- Empty Sort Universe
------------------------------------------------------------

/- The naming layer accepts an empty syntactic sort type. -/
local instance : Sorts Empty where
  decEq := inferInstance

/- Empty contexts retain computational nullarity. -/
example :
    (VariableContext.heading
      (FreshNames.assign Tests.Freshness.fresh (∅ : Finset Nat) [])
      ([] : List (SortedVar Empty)) ∅).attrs = ∅ ∧
    Heading.lookup
      (VariableContext.heading
        (FreshNames.assign Tests.Freshness.fresh (∅ : Finset Nat) [])
        ([] : List (SortedVar Empty)) ∅) 0 = none := by decide

/- Empty allocations have a deterministic raw fallback. -/
example : FreshNames.assign Tests.Freshness.fresh {0, 9}
    ([] : List (SortedVar Bool)) x =
    1 := by decide

/- Unlisted variables keep the raw fallback. -/
example : y ∉ [x, z] ∧
    FreshNames.assign Tests.Freshness.fresh {0, 1, 9} [x, z] y =
      Tests.Freshness.fresh ∅ := by decide

------------------------------------------------------------
-- Finite Context Names
------------------------------------------------------------

namespace FiniteContextNames

/- Two attribute names suffice for this local context. -/
local instance : Attributes Bool where
  decEq := inferInstance

/- Distinct tags are independent of attribute names. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- The first variable belongs to the first sort. -/
private def x₀ : SortedVar Bool := ⟨0, false⟩

/- The second variable belongs to another sort. -/
private def x₁ : SortedVar Bool := ⟨1, true⟩

/- An unlisted variable shares the first column name. -/
private def x₂ : SortedVar Bool := ⟨2, false⟩

/- Only the two listed variables need distinct columns. -/
private def names (x : SortedVar Bool) : Bool := x.name == 1

/- This order determines the complete context output. -/
private def listed : List (SortedVar Bool) := [x₀, x₁]

/- The naming map is injective on this finite list. -/
private theorem names_injective
    {x y : SortedVar Bool} (hx : x ∈ listed) (hy : y ∈ listed)
    (h : names x = names y) : x = y := by
  simp only [listed, List.mem_cons, List.not_mem_nil, or_false] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rfl
  · cases h
  · cases h
  · rfl

/- Collisions outside the list are permitted. -/
example : x₂ ∉ listed ∧ names x₂ = names x₀ := by decide

/- Requested but unlisted variables are omitted. -/
example : VariableContext.output names listed {x₀, x₁, x₂} =
    [(false, x₀), (true, x₁)] := by decide

/- The complete computed heading has both columns. -/
example : (VariableContext.heading names listed {x₀, x₁, x₂}).attrs =
    {false, true} := by decide

/- Both computed sorts reduce through first-match lookup. -/
example :
    (VariableContext.heading names listed {x₀, x₁, x₂}).sort
        ⟨false, by decide⟩ = false ∧
      (VariableContext.heading names listed {x₀, x₁, x₂}).sort
        ⟨true, by decide⟩ = true := by decide

/- Raw duplicate names retain the first listed variable. -/
example : VariableContext.outputVariable [(false, x₀), (false, x₁)]
    ⟨false, by decide⟩ = x₀ := by decide

/- The lookup law applies to a merely local injection. -/
example : (VariableContext.heading names listed {x₀, x₁}).lookup true =
    some true := by decide


end FiniteContextNames
