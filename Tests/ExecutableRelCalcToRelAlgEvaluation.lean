/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Tests.Support.Heading
import Tests.Support.Freshness
import Theory.RelCalc.ToRelAlg
import Executable.RelAlg.Evaluation
import Theory.Core.Heading

/-!
Checked reverse translations compute complete answers.
The fixtures cover heterogeneous carriers, named aliases,
hidden stored headings, and fixed whole-query domains.
The public semantic bridge certifies a concrete source
answer from the target's ordinary kernel computation.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

open RelCalc RelAlg.Eval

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
-- Heterogeneous Answers And Hidden Headings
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

/- Concrete defaults also form the stored mixed row. -/
local instance interpretation : Interpretation carrier where
  domain s := match s with
    | false => { inhabited := ⟨7⟩, decEq := inferInstance }
    | true => { inhabited := ⟨"hello"⟩, decEq := inferInstance }

attribute [local instance] DataValue.decEq

/- Input metadata has one numeric and one text column. -/
private abbrev inputHeading : Heading Nat Bool :=
  Heading.join (Heading.singleton 0 false)
    (Heading.singleton 1 true)

/- Another relation supplies an unreferenced domain cell. -/
private def schema : Schema Nat Nat Bool where
  relations := {0, 1, 2, 3}
  headingOf X := match X.val with
    | 0 => inputHeading
    | 1 => Heading.singleton 0 false
    | _ => Heading.empty

/- Mixed rows and true/false nullary tables coexist. -/
private def database : Instance schema carrier
  | ⟨0, _⟩ => {fun _ => default}
  | ⟨1, _⟩ => {fun _ => (9 : Nat)}
  | ⟨2, _⟩ => {fun a => False.elim (Finset.notMem_empty _ a.property)}
  | _ => ∅

/- Empty tables contribute no values to active domains. -/
private def emptyDatabase : Instance schema carrier := fun _ => ∅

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

/- The target evaluator returns its actual computed pair. -/
private def result :=
  evaluate (aliased.toRelAlg Tests.Freshness.fresh
      Tests.Freshness.fresh_not_mem) database

/- Expected rows include every alias and payload. -/
private def expected : Relation Nat carrier :=
  {{(3, ⟨false, 7⟩), (4, ⟨false, 7⟩), (1, ⟨true, "hello"⟩)}}

/- The checked translator exposes its computed heading. -/
example : (aliased.toRelAlg Tests.Freshness.fresh
    Tests.Freshness.fresh_not_mem).heading.attrs =
    {1, 3, 4} := by decide

/- Evaluation retains all heterogeneous output values. -/
example : encodeRelation result.2 = expected := by decide

/- The bridge certifies the complete source answer. -/
example : encodeRelation (aliased.answer database) = expected := by
  have hRun := evaluate_eq
    (aliased.toRelAlg Tests.Freshness.fresh Tests.Freshness.fresh_not_mem)
      database
  have hMeaning := QueryDenotation.eval_eq
    (aliased.toRelAlg_correct Tests.Freshness.fresh
      Tests.Freshness.fresh_not_mem) database
  have hEncoded := congrArg
    (fun r : Σ H : Heading Nat Bool, SortedRelation H carrier =>
      encodeRelation r.2) (hRun.trans hMeaning)
  exact hEncoded.symm.trans (by decide)

/- Empty input tables remove the repeated relation atom. -/
example : encodeRelation (evaluate
    (aliased.toRelAlg Tests.Freshness.fresh
        Tests.Freshness.fresh_not_mem) emptyDatabase).2 = ∅ := by
  decide

end ReverseAnswerTests

------------------------------------------------------------
-- Whole-Query And Whole-Schema Domains
------------------------------------------------------------

namespace ReverseAnswerTests

attribute [local instance] relationNames attributes sorts interpretation
attribute [local instance] DataValue.decEq

/- One-column queries expose exactly their free variable. -/
private def unary (φ : RawFormula Nat Nat Bool carrier)
    (h : φ.WellFormed schema) (hFree : φ.freeVars = {x}) :
    Query schema carrier where
  raw := ⟨φ, [(8, x)]⟩
  heading := Heading.singleton 8 false
  hasHeading := {
    wellFormed := h
    distinct := by change ([8] : List Nat).Nodup; decide
    attrs := rfl
    sorts := by
      intro a v hv
      cases List.mem_singleton.mp hv
      exact ⟨by decide, rfl⟩
    freeVars := hFree.symm }

/- Negative and sibling constants both enter the domain. -/
private def sibling : Query schema carrier :=
  unary (.disj (.neg (.eq (.var x) (.const ⟨false, 11⟩)))
    (.eq (.const ⟨false, 13⟩) (.const ⟨false, 13⟩)))
    (.disj (.neg (.eq _ _ rfl)) (.eq _ _ rfl)) (by decide)

/- Domain values retain all schema cells and constants. -/
example : encodeRelation (evaluate
    (sibling.toRelAlg Tests.Freshness.fresh
        Tests.Freshness.fresh_not_mem) database).2 =
      {{(8, ⟨false, 7⟩)}, {(8, ⟨false, 9⟩)},
        {(8, ⟨false, 11⟩)}, {(8, ⟨false, 13⟩)}} := by decide

/- Negation removes its matching active-domain value. -/
private def negative : Query schema carrier :=
  unary (.neg (.eq (.var x) (.const ⟨false, 11⟩)))
    (.neg (.eq _ _ rfl)) (by decide)

/- Unreferenced cells survive negative selection. -/
example : encodeRelation (evaluate
    (negative.toRelAlg Tests.Freshness.fresh
        Tests.Freshness.fresh_not_mem) database).2 =
      {{(8, ⟨false, 7⟩)}, {(8, ⟨false, 9⟩)}} := by decide

/- Closed formulas use the unique empty output heading. -/
private def closed (φ : RawFormula Nat Nat Bool carrier)
    (h : φ.WellFormed schema) (hFree : φ.freeVars = ∅) :
    Query schema carrier where
  raw := ⟨φ, []⟩
  heading := Heading.empty
  hasHeading := {
    wellFormed := h
    distinct := List.nodup_nil
    attrs := rfl
    sorts := by intro a v hv; cases hv
    freeVars := hFree.symm }

/- A false antecedent still contributes free variables. -/
private def guardedImplication : Query schema carrier :=
  unary (.implies (.conj .bot (.eq (.var x) (.var x))) .bot)
    (.implies (.conj .bot (.eq _ _ rfl)) .bot) (by decide)

/- Vacuity cannot create values beyond the domain. -/
example : encodeRelation (evaluate
    (guardedImplication.toRelAlg Tests.Freshness.fresh
        Tests.Freshness.fresh_not_mem) emptyDatabase).2 = ∅ ∧
    encodeRelation (evaluate
      (guardedImplication.toRelAlg Tests.Freshness.fresh
          Tests.Freshness.fresh_not_mem) database).2 =
        {{(8, ⟨false, 7⟩)}, {(8, ⟨false, 9⟩)}} := by decide

/- Both implication branches supply query constants. -/
private def implicationConstants : Query schema carrier :=
  unary (.implies (.eq (.var x) (.const ⟨false, 11⟩))
    (.eq (.const ⟨false, 13⟩) (.const ⟨false, 13⟩)))
    (.implies (.eq _ _ rfl) (.eq _ _ rfl)) (by decide)

/- True consequents retain constants and instance values. -/
example : encodeRelation (evaluate
    (implicationConstants.toRelAlg Tests.Freshness.fresh
        Tests.Freshness.fresh_not_mem) database).2 =
      {{(8, ⟨false, 7⟩)}, {(8, ⟨false, 9⟩)},
        {(8, ⟨false, 11⟩)}, {(8, ⟨false, 13⟩)}} := by decide

/- Closed false implication has no output row. -/
private def falseImplication : Query schema carrier :=
  closed (.implies .top .bot) (.implies .top .bot) (by decide)

/- Nullary implication separates falsity from vacuity. -/
example : encodeRelation (evaluate
    (falseImplication.toRelAlg Tests.Freshness.fresh
        Tests.Freshness.fresh_not_mem) emptyDatabase).2 = ∅ := by decide

/- An unused existential keeps its numeric factor. -/
private def unused : Query schema carrier :=
  closed (.exists x .top) (.exists x .top) (by decide)

/- Empty domains remove the existential's nullary result. -/
example : encodeRelation (evaluate
    (unused.toRelAlg Tests.Freshness.fresh
        Tests.Freshness.fresh_not_mem) emptyDatabase).2 = ∅ ∧
    encodeRelation (evaluate
      (unused.toRelAlg Tests.Freshness.fresh
          Tests.Freshness.fresh_not_mem) database).2 = {∅} := by
  decide

/- Universal falsehood is vacuous only on empty domains. -/
private def universal : Query schema carrier :=
  closed (.forall x .bot) (.forall x .bot) (by decide)

/- The same compiled syntax handles both domain cases. -/
example : encodeRelation (evaluate
    (universal.toRelAlg Tests.Freshness.fresh
        Tests.Freshness.fresh_not_mem) emptyDatabase).2 = {∅} ∧
    encodeRelation (evaluate
      (universal.toRelAlg Tests.Freshness.fresh
          Tests.Freshness.fresh_not_mem) database).2 = ∅ := by
  decide

/- Inner rebinding hides the outer witness's value. -/
private def shadowed : Query schema carrier :=
  closed (.exists x (.forall x (.eq (.var x) (.const ⟨false, 7⟩))))
    (.exists x (.forall x (.eq _ _ rfl))) (by decide)

/- Another domain value falsifies the shadowed universal. -/
example : encodeRelation (evaluate
    (shadowed.toRelAlg Tests.Freshness.fresh
        Tests.Freshness.fresh_not_mem) database).2 = ∅ ∧
    encodeRelation (evaluate
      (shadowed.toRelAlg Tests.Freshness.fresh Tests.Freshness.fresh_not_mem)
        emptyDatabase).2 = {∅} := by
  decide

/- Stored nullary atoms require no invented variable. -/
private def nullary (truth : Bool) : Query schema carrier := by
  cases truth
  · apply closed (.rel 3 [])
    · apply RawFormula.WellFormed.rel ⟨3, by decide⟩
      · decide
      · decide
      · intro a t ht; cases ht
    · decide
  · apply closed (.rel 2 [])
    · apply RawFormula.WellFormed.rel ⟨2, by decide⟩
      · decide
      · decide
      · intro a t ht; cases ht
    · decide

/- True and false nullary tables remain distinct. -/
example : encodeRelation (evaluate
    ((nullary true).toRelAlg Tests.Freshness.fresh
      Tests.Freshness.fresh_not_mem)
      database).2 = {∅} ∧
    encodeRelation (evaluate
      ((nullary false).toRelAlg Tests.Freshness.fresh
        Tests.Freshness.fresh_not_mem)
        database).2 = ∅ := by decide

end ReverseAnswerTests

------------------------------------------------------------
-- Empty Sort Universes
------------------------------------------------------------

namespace ReverseEmptySortAnswers

attribute [local instance] DataValue.decEq

/- Empty vocabularies still have ordinary relation names. -/
local instance relationNames : RelationNames Nat where
  decEq := inferInstance

/- Attribute allocation needs no inhabited sort universe. -/
local instance attributes : Attributes Nat where
  decEq := inferInstance

/- There is no sort to enumerate or choose. -/
local instance : Sorts Empty where
  decEq := inferInstance

/- No carrier dictionary is needed for an absent sort. -/
local instance : Interpretation (Empty.elim : Empty → Type) where
  domain s := nomatch s

/- An empty schema contains no columns or relation cells. -/
private def schema : Schema Nat Nat Empty :=
  ⟨∅, fun X => False.elim (Finset.notMem_empty X.val X.property)⟩

/- Its instance has no stored entries. -/
private def database : Instance schema Empty.elim :=
  fun X => False.elim (Finset.notMem_empty X.val X.property)

/- Closed truth and falsehood need no sort or payload. -/
private def query (truth : Bool) : Query schema Empty.elim where
  raw := ⟨if truth then .top else .bot, []⟩
  heading := Heading.empty
  hasHeading := by
    cases truth
    all_goals exact {
      wellFormed := by first | exact .top | exact .bot
      distinct := by decide
      attrs := by decide
      sorts := by intro a v hv; cases hv
      freeVars := by decide }

/- Checked translation retains both nullary results. -/
example : encodeRelation (evaluate
    ((query true).toRelAlg Tests.Freshness.fresh
        Tests.Freshness.fresh_not_mem) database).2 = {∅} ∧
    encodeRelation (evaluate
      ((query false).toRelAlg Tests.Freshness.fresh
          Tests.Freshness.fresh_not_mem) database).2 = ∅ := by
  decide

end ReverseEmptySortAnswers
