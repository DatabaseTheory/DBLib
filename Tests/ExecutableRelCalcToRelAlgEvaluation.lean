/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Tests.Support.Heading
import Tests.Support.Freshness
import Theory.RelCalc.ToRelAlg
import Theory.Core.Heading

/-!
The fixtures cover heterogeneous carriers, named aliases,
and hidden stored headings.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

open RelCalc

/- Checked public types contain no private proof helpers. -/
run_meta do
  for name in [`RelCalc.Query.toRelAlg, `RelCalc.Query.toRelAlg_correct] do
    let info ← Lean.getConstInfo name
    for dependency in info.type.getUsedConstants do
      if Lean.isPrivateName dependency then
        throwError "private name in public type: {dependency}"

------------------------------------------------------------
-- Generic Checked Interface
------------------------------------------------------------

section

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- Checked construction needs no carrier interpretation. -/
example (q : Query Γ δ) (fresh : Finset α → α)
    (hFresh : ∀ A, fresh A ∉ A) : RelAlg.RAExpr Γ δ :=
  q.toRelAlg fresh hFresh

/- Interpretation enters only the semantic certificate. -/
example [Interpretation δ] (q : Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A) :
    (⟨(q.toRelAlg fresh hFresh).heading,
      (q.toRelAlg fresh hFresh).eval⟩ : QueryDenotation Γ δ) =
      ⟨q.heading, q.answer⟩ :=
  q.toRelAlg_correct fresh hFresh

end

------------------------------------------------------------
-- Hidden Headings
------------------------------------------------------------

namespace ReverseAnswerTests

/- Natural names give reducing relation equality. -/
local instance relationNames : RelationNames Nat where
  decEq := inferInstance

/- Natural attributes permit ordered fresh allocation. -/
local instance attributes : Attributes Nat where
  decEq := inferInstance

/- Boolean tags select distinct carrier types. -/
local instance sorts : Sorts Bool where
  decEq := inferInstance

/- Numeric and text columns have different Lean types. -/
private abbrev carrier : Bool → Type
  | false => Nat
  | true => String

/- Input metadata has one numeric and one text column. -/
private abbrev inputHeading : Heading Nat Bool :=
  Heading.join (Heading.singleton 0 false)
    (Heading.singleton 1 true)

/- Relation 1 has a single numeric column. -/
private def schema : Schema Nat Nat Bool where
  relations := {0, 1, 2, 3}
  headingOf X := match X.val with
    | 0 => inputHeading
    | 1 => Heading.singleton 0 false
    | _ => Heading.empty

/- A numeric variable supplies two named aliases. -/
private def x : SortedVar Bool := ⟨0, false⟩

/- Its same-named text counterpart remains distinct. -/
private def y : SortedVar Bool := ⟨0, true⟩

/- Named arguments read both schema-local sorts. -/
private def atom : RawFormula Nat Nat Bool carrier :=
  .rel 0 [(0, .var x), (1, .var y)]

/- The atom has exactly the relation's typed columns. -/
private theorem atom_wf : atom.WellFormed schema := by
  apply RawFormula.WellFormed.rel ⟨0, by decide⟩
  · decide
  · decide
  · intro a t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at ht
    rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals exact ⟨by decide, rfl⟩

/- Two numeric aliases precede the text output column. -/
private def numericOutputs : Heading Nat Bool :=
  Heading.join (Heading.singleton 3 false)
    (Heading.singleton 4 false)

/- A computational heading supplies source typing. -/
private def checked : Query schema carrier where
  raw := ⟨.conj atom atom, [(3, x), (4, x), (1, y)]⟩
  heading := Heading.join numericOutputs (Heading.singleton 1 true)
  hasHeading := {
    wellFormed := .conj atom_wf atom_wf
    distinct := by decide
    attrs := by decide
    sorts := by
      intro a v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals exact ⟨by decide, rfl⟩
    freeVars := by decide }

/- The stored join is hidden behind the test wrapper. -/
private def aliased : Query schema carrier :=
  { checked with
    heading := Tests.hiddenHeading
      (numericOutputs.join (Heading.singleton 1 true))
    hasHeading := by
      rw [Tests.hiddenHeading_eq]
      exact checked.hasHeading }

/- The checked translator exposes its computed heading. -/
example : (aliased.toRelAlg Tests.Freshness.fresh
    Tests.Freshness.fresh_not_mem).heading.attrs =
    {1, 3, 4} := by decide

end ReverseAnswerTests
