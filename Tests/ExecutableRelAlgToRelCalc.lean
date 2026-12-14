/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Tests.Support.Heading
import Theory.RelAlg.ToRelCalc
import Executable.RelCalc.AdomSemantics
import Executable.RelAlg.Semantics
import Theory.Core.Heading
import Theory.RelAlg.Properties

/-!
Ordinary-import checks force complete raw query syntax,
including sorted variables, direct values, and binders.
The reference translation needs attribute ordering but
no carrier interpretation dictionary to construct syntax.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Generic Construction
------------------------------------------------------------

section

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder α] {δ : ι → Type}

/- Construction is independent of carrier dictionaries. -/
example (Γ : Schema Rel α ι) (e : RelAlg.RawRAExpr Rel α ι δ) :
    RelCalc.RawQuery Rel α ι δ :=
  e.toRelCalc Γ

/- Typing needs no carrier interpretation dictionary. -/
example (Γ : Schema Rel α ι) (e : RelAlg.RawRAExpr Rel α ι δ)
    (H : Heading α ι) (h : e.HasHeading Γ H) :
    (e.toRelCalc Γ).HasHeading Γ H :=
  e.toRelCalc_hasHeading h

/- Exact free outputs follow from the public typing law. -/
example (Γ : Schema Rel α ι) (e : RelAlg.RawRAExpr Rel α ι δ)
    (H : Heading α ι) (h : e.HasHeading Γ H) :
    ((e.toRelCalc Γ).output.map Prod.snd).toFinset =
      (e.toRelCalc Γ).body.freeVars :=
  (e.toRelCalc_hasHeading h).freeVars

/- Checked construction still needs no interpretation. -/
example (Γ : Schema Rel α ι) (e : RelAlg.RAExpr Γ δ) :
    RelCalc.Query Γ δ :=
  e.toRelCalc

/- Checked construction retains its raw translation. -/
example (Γ : Schema Rel α ι) (e : RelAlg.RAExpr Γ δ) :
    e.toRelCalc.raw = e.raw.toRelCalc Γ :=
  rfl

/- Semantic correspondence is uniform over instances. -/
example [Interpretation δ] (Γ : Schema Rel α ι)
    (e : RelAlg.RAExpr Γ δ) :
    (⟨e.heading, fun I => e.eval I⟩ : QueryDenotation Γ δ) =
      ⟨e.toRelCalc.heading, fun I => e.toRelCalc.answer I⟩ :=
  e.toRelCalc_correct

end

------------------------------------------------------------
-- Complete Syntax Observations
------------------------------------------------------------

namespace ForwardKernelTests

/- Tests use natural-number relation identifiers. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- Ordered natural-number attributes expose enumeration. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Two syntactic sorts share a concrete payload type. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- A closed term view retains every computational field. -/
private inductive TermView where
  | var (name : Nat) (sort : Bool)
  | value (sort : Bool) (value : Nat)
  deriving DecidableEq

/- A closed formula view supports structural comparison. -/
private inductive FormulaView where
  | top
  | bot
  | eq (left right : TermView)
  | rel (name : Nat) (args : List (Nat × TermView))
  | neg (body : FormulaView)
  | conj (left right : FormulaView)
  | disj (left right : FormulaView)
  | implies (left right : FormulaView)
  | ex (name : Nat) (sort : Bool) (body : FormulaView)
  | all (name : Nat) (sort : Bool) (body : FormulaView)
  deriving DecidableEq

/- Inspect both the sort tag and the entire payload. -/
private def termView : RelCalc.Term Bool (fun _ => Nat) → TermView
  | .var x => .var x.name x.sort
  | .const value => .value value.sort value.value

/- Traverse every branch of the generated syntax. -/
private def formulaView :
    RelCalc.RawFormula Nat Nat Bool (fun _ => Nat) → FormulaView
  | .top => .top
  | .bot => .bot
  | .eq t u => .eq (termView t) (termView u)
  | .rel X args => .rel X (args.map fun p => (p.1, termView p.2))
  | .neg φ => .neg (formulaView φ)
  | .conj φ ψ => .conj (formulaView φ) (formulaView ψ)
  | .disj φ ψ => .disj (formulaView φ) (formulaView ψ)
  | .implies φ ψ => .implies (formulaView φ) (formulaView ψ)
  | .exists x φ => .ex x.name x.sort (formulaView φ)
  | .forall x φ => .all x.name x.sort (formulaView φ)

/- Observe the complete body and named output list. -/
private def queryView (q : RelCalc.RawQuery Nat Nat Bool (fun _ => Nat)) :
    FormulaView × List (Nat × Nat × Bool) :=
  (formulaView q.body, q.output.map fun p => (p.1, p.2.name, p.2.sort))

/- Stored attributes deliberately begin out of order. -/
private def columns : Heading Nat Bool :=
  ⟨{4, 1}, fun a => if a.val = 1 then false else true⟩

/- The sole stored relation uses those two local sorts. -/
private def schema : Schema Nat Nat Bool :=
  ⟨{0}, fun _ => columns⟩

/- A raw relation expression introduces both columns. -/
private def relation : RelAlg.RawRAExpr Nat Nat Bool (fun _ => Nat) :=
  .relation 0

/- The first branch uses variable names zero and one. -/
private def firstAtom : FormulaView :=
  .rel 0 [(1, .var 0 false), (4, .var 1 true)]

/- A later branch receives names two and three. -/
private def secondAtom : FormulaView :=
  .rel 0 [(1, .var 2 false), (4, .var 3 true)]

/- Sorting the input heading determines allocation order. -/
example : queryView (relation.toRelCalc schema) =
    (firstAtom, [(1, 0, false), (4, 1, true)]) := by decide

/- Missing relations take the total falsehood branch. -/
example : queryView ((RelAlg.RawRAExpr.relation 9).toRelCalc schema) =
    (.bot, []) := by decide

/- Empty relations still mention every output variable. -/
example : queryView ((RelAlg.RawRAExpr.empty columns).toRelCalc schema) =
    (.conj .bot (.conj (.eq (.var 0 false) (.var 0 false))
      (.conj (.eq (.var 1 true) (.var 1 true)) .top)),
      [(1, 0, false), (4, 1, true)]) := by decide

/- Nullary truth contains no output variable or binder. -/
example : queryView ((RelAlg.RawRAExpr.top).toRelCalc schema) =
    (.top, []) := by decide

/- Nullary alignment binds no variables in empty domains. -/
example : queryView
    ((RelAlg.RawRAExpr.union .top .top).toRelCalc schema) =
      (.disj .top (.conj .top .top), []) := by decide

/- Nullary joining also has no hidden binder requirement. -/
example : queryView
    ((RelAlg.RawRAExpr.join .top .top).toRelCalc schema) =
      (.conj .top (.conj .top .top), []) := by decide

/- Direct values are copied without carrier decisions. -/
example : queryView
    ((RelAlg.RawRAExpr.singleton 1 ⟨false, 7⟩).toRelCalc schema) =
      (.eq (.var 0 false) (.value false 7), [(1, 0, false)]) := by decide

/- Selection traverses each kind of Boolean condition. -/
example : queryView
    ((RelAlg.RawRAExpr.select
      (.conj (.equalAttrs 1 1)
        (.disj (.neg (.equalConst 1 ⟨false, 9⟩)) (.conj .top .bot)))
      relation).toRelCalc schema) =
    (.conj firstAtom
      (.conj (.eq (.var 0 false) (.var 0 false))
        (.disj (.neg (.eq (.var 0 false) (.value false 9)))
          (.conj .top .bot))), [(1, 0, false), (4, 1, true)]) := by decide

/- A missing condition attribute also produces falsehood. -/
example : queryView
    ((RelAlg.RawRAExpr.select (.equalConst 99 ⟨false, 1⟩)
      .top).toRelCalc schema) = (.conj .top .bot, []) := by decide

/- Projection binds precisely the omitted variable. -/
example : queryView
    ((RelAlg.RawRAExpr.project {4} relation).toRelCalc schema) =
      (.ex 0 false firstAtom, [(4, 1, true)]) := by decide

/- Rename changes labels and preserves allocated names. -/
example : queryView
    ((RelAlg.RawRAExpr.rename 1 9 relation).toRelCalc schema) =
      (firstAtom, [(9, 0, false), (4, 1, true)]) := by decide

/- Join retains the right-only column and binds overlap. -/
example : queryView
    ((RelAlg.RawRAExpr.join (.project {1} relation) relation).toRelCalc
      schema) =
    (.ex 2 false (.conj (.ex 1 true firstAtom)
      (.conj secondAtom (.conj (.eq (.var 0 false) (.var 2 false)) .top))),
      [(1, 0, false), (4, 3, true)]) := by decide

/- Union aligns its separately allocated right branch. -/
example : queryView
    ((RelAlg.RawRAExpr.union (.singleton 1 ⟨false, 7⟩)
      (.singleton 1 ⟨false, 9⟩)).toRelCalc schema) =
    (.disj (.eq (.var 0 false) (.value false 7))
      (.ex 1 false (.conj (.eq (.var 1 false) (.value false 9))
        (.conj (.eq (.var 0 false) (.var 1 false)) .top))),
      [(1, 0, false)]) := by decide

/- Difference binds the right branch underneath negation. -/
example : queryView
    ((RelAlg.RawRAExpr.difference (.singleton 1 ⟨false, 7⟩)
      (.singleton 1 ⟨false, 9⟩)).toRelCalc schema) =
    (.conj (.eq (.var 0 false) (.value false 7))
      (.neg (.ex 1 false (.conj (.eq (.var 1 false) (.value false 9))
        (.conj (.eq (.var 0 false) (.var 1 false)) .top)))),
      [(1, 0, false)]) := by decide

/- Later syntax observes the name after both branches. -/
example : queryView
    ((RelAlg.RawRAExpr.join (.join relation relation)
      (.singleton 9 ⟨true, 7⟩)).toRelCalc schema) =
    (.conj
      (.ex 2 false (.ex 3 true (.conj firstAtom
        (.conj secondAtom
          (.conj (.eq (.var 0 false) (.var 2 false))
            (.conj (.eq (.var 1 true) (.var 3 true)) .top))))))
      (.conj (.eq (.var 4 true) (.value true 7)) .top),
      [(1, 0, false), (4, 1, true), (9, 4, true)]) := by decide

/- An earlier branch consumes seven consecutive names. -/
private def prefixExpr : RelAlg.RawRAExpr Nat Nat Bool (fun _ => Nat) :=
  .empty ⟨{10, 11, 12, 13, 14, 15, 16}, fun _ => false⟩

/- The complete prefix keeps every allocated variable. -/
private def prefixBody : FormulaView :=
  .conj .bot
    (.conj (.eq (.var 0 false) (.var 0 false))
      (.conj (.eq (.var 1 false) (.var 1 false))
        (.conj (.eq (.var 2 false) (.var 2 false))
          (.conj (.eq (.var 3 false) (.var 3 false))
            (.conj (.eq (.var 4 false) (.var 4 false))
              (.conj (.eq (.var 5 false) (.var 5 false))
                (.conj (.eq (.var 6 false) (.var 6 false)) .top)))))))

/- A later sorted heading begins at the accumulated name. -/
example : queryView
    ((RelAlg.RawRAExpr.join prefixExpr relation).toRelCalc schema) =
    (.conj prefixBody
      (.conj (.rel 0 [(1, .var 7 false), (4, .var 8 true)]) .top),
      [(10, 0, false), (11, 1, false), (12, 2, false), (13, 3, false),
        (14, 4, false), (15, 5, false), (16, 6, false),
        (1, 7, false), (4, 8, true)]) := by decide

/- Malformed alignment uses the missing-column fallback. -/
example : queryView
    ((RelAlg.RawRAExpr.union (.singleton 1 ⟨false, 7⟩)
      (.singleton 9 ⟨false, 9⟩)).toRelCalc schema) =
    (.disj (.eq (.var 0 false) (.value false 7))
      (.ex 1 false (.conj (.eq (.var 1 false) (.value false 9))
        (.conj .bot .top))), [(1, 0, false)]) := by decide

/- Missing attribute comparisons remain total. -/
example : queryView
    ((RelAlg.RawRAExpr.select (.equalAttrs 1 99)
      relation).toRelCalc schema) =
    (.conj firstAtom .bot, [(1, 0, false), (4, 1, true)]) := by decide

/- Projection keeps constants from negative contexts. -/
private def negativeProjected :
    RelAlg.RawRAExpr Nat Nat Bool (fun _ => Nat) :=
  .project ∅ (.difference
    (.select (.neg (.equalConst 1 ⟨false, 11⟩)) (.singleton 1 ⟨false, 7⟩))
    (.singleton 1 ⟨false, 9⟩))

/- Every source payload survives in the closed body. -/
example :
    ((negativeProjected.toRelCalc schema).body.constants.map
      fun v => (v.sort, v.value)) = [(false, 7), (false, 11), (false, 9)] := by
  decide

/- Source collection includes selection and difference. -/
example : (negativeProjected.constants.map fun v => (v.sort, v.value)) =
    [(false, 11), (false, 7), (false, 9)] := by decide

/- The nested query retains its projected heading. -/
example : (negativeProjected.toRelCalc schema).HasHeading schema
    ((Heading.singleton 1 false).project ∅ (Finset.empty_subset _)) := by
  apply negativeProjected.toRelCalc_hasHeading
  apply RelAlg.RawRAExpr.HasHeading.project ∅ _ (Finset.empty_subset _)
  apply RelAlg.RawRAExpr.HasHeading.difference
  · apply RelAlg.RawRAExpr.HasHeading.select _ (.singleton _ _)
    apply (RelAlg.Condition.wellFormed_neg_iff _ _).mpr
    apply (RelAlg.Condition.wellFormed_equalConst_iff _ _ _).mpr
    exact ⟨Finset.mem_singleton_self _, rfl⟩
  · exact .singleton _ _

end ForwardKernelTests

------------------------------------------------------------
-- Empty Sort Universes
------------------------------------------------------------

section

/- An empty sort universe still has decidable equality. -/
local instance : Sorts Empty where
  decEq := inferInstance

/- Empty schemas still permit ordinary attribute names. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- No stored relation is required for nullary syntax. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- A schema with no relations requires no sort selection. -/
private def emptySchema : Schema Nat Nat Empty :=
  ⟨∅, fun X => False.elim (Finset.notMem_empty X.val X.property)⟩

/- Nullary truth translates without inventing a sort. -/
example :
    let q := (RelAlg.RawRAExpr.top (δ := fun _ : Empty => Nat)).toRelCalc
      emptySchema
    q.output = [] ∧
      (match q.body with | .top => true | _ => false) = true := by
  decide

/- Empty nullary relations remain distinct from truth. -/
example :
    let q := (RelAlg.RawRAExpr.empty (δ := fun _ : Empty => Nat)
      Heading.empty).toRelCalc emptySchema
    q.output = [] ∧
      (match q.body with | .conj .bot .top => true | _ => false) = true := by
  decide

end

------------------------------------------------------------
-- Computed Headings and Complete Answers
------------------------------------------------------------

namespace ForwardAnswerTests

open RelAlg

attribute [local instance] DataValue.decEq

/- Natural relation identifiers have reducing equality. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- Natural attributes also supply the translation order. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Boolean tags select two distinct carrier types. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- Numeric and text fields use genuinely different types. -/
private abbrev carrier : Bool → Type
  | false => Nat
  | true => String

/- Concrete dictionaries supply defaults and equality. -/
local instance : Interpretation carrier where
  domain s := match s with
    | false => { inhabited := ⟨7⟩, decEq := inferInstance }
    | true => { inhabited := ⟨"hello"⟩, decEq := inferInstance }

/- Input metadata has one numeric and one text column. -/
private abbrev heading : Heading Nat Bool :=
  Heading.join (Heading.singleton 0 false)
    (Heading.singleton 1 true)

/- The sole stored relation has computational metadata. -/
private abbrev schema : Schema Nat Nat Bool :=
  ⟨{0}, fun _ => heading⟩

/- The stored row contains both concrete carrier values. -/
private def database : Instance schema carrier :=
  fun _ => {fun _ => default}

/- Empty tables supply no active values in either sort. -/
private def emptyDatabase : Instance schema carrier :=
  fun _ => ∅

/- Renaming records the computed output heading. -/
private def renamed : RAExpr schema carrier :=
  (RAExpr.relation ⟨0, by decide⟩).rename 0 3 (by decide) (by decide)

/- The final joined heading is hidden from the client. -/
private def joined : RAExpr schema carrier :=
  let e := renamed.join renamed (Heading.Compatible.refl _)
  { e with
    heading := Tests.hiddenHeading e.heading
    wf := by
      rw [Tests.hiddenHeading_eq]
      exact e.wf }

/- The expected graph lists every heterogeneous payload. -/
private def expected : Eval.Relation Nat carrier :=
  {{(3, ⟨false, 7⟩), (1, ⟨true, "hello"⟩)}}

/- The target computes independently of stored headings. -/
example : joined.toRelCalc.heading.attrs = {1, 3} := by decide

/- Complete answer encoding forces both actual payloads. -/
example : Eval.encodeRelation
    (RelCalc.Eval.answer joined.toRelCalc database) = expected := by
  decide

/- Computation certifies the original Theory result. -/
example : Eval.encodeRelation (joined.eval database) = expected := by
  have hComputed : Eval.encodeRelation
      (RelCalc.Eval.answer joined.toRelCalc database) = expected := by
    decide
  have hSound := congrArg
    (fun result : Σ H : Heading Nat Bool, SortedRelation H carrier =>
      Eval.encodeRelation result.2)
    (QueryDenotation.eval_eq joined.toRelCalc_correct database)
  change Eval.encodeRelation (joined.eval database) =
    Eval.encodeRelation (joined.toRelCalc.answer database) at hSound
  rw [← RelCalc.Eval.answer_eq] at hSound
  exact hSound.trans hComputed

/- Negative and projected contexts retain constants. -/
private def negativeProjected : RAExpr schema carrier :=
  let selected := (RAExpr.singleton 0 ⟨false, 7⟩).select
    (.neg (.equalConst 0 ⟨false, 11⟩)) (by
      apply (Condition.wellFormed_neg_iff _ _).mpr
      apply (Condition.wellFormed_equalConst_iff _ _ _).mpr
      exact ⟨Finset.mem_singleton_self _, rfl⟩)
  (selected.difference (RAExpr.singleton 0 ⟨false, 9⟩) rfl).project ∅
    (Finset.empty_subset _)

/- Whole-query constants permit the projected witness. -/
example : Eval.encodeRelation
    (RelCalc.Eval.answer negativeProjected.toRelCalc emptyDatabase) =
      {∅} := by decide

/- Difference also computes the complete empty relation. -/
example : Eval.encodeRelation
    (RelCalc.Eval.answer (joined.difference joined rfl).toRelCalc
      database) = ∅ := by decide

/- Nullary truth returns its row over empty domains. -/
example : Eval.encodeRelation (RelCalc.Eval.answer
    (RAExpr.top : RAExpr schema carrier).toRelCalc emptyDatabase) = {∅} := by
  decide

/- Nullary union preserves truth over empty domains. -/
example : Eval.encodeRelation (RelCalc.Eval.answer
    ((RAExpr.top : RAExpr schema carrier).union RAExpr.top rfl).toRelCalc
      emptyDatabase) = {∅} := by decide

/- Nullary join preserves truth without domain witnesses. -/
example : Eval.encodeRelation (RelCalc.Eval.answer
    ((RAExpr.top : RAExpr schema carrier).join RAExpr.top
      (Heading.Compatible.refl _)).toRelCalc emptyDatabase) = {∅} := by
  decide

/- Existing active values do not change nullary truth. -/
example : Eval.encodeRelation (RelCalc.Eval.answer
    (RAExpr.top : RAExpr schema carrier).toRelCalc database) = {∅} := by
  decide

/- Nullary falsity remains empty without active values. -/
example : Eval.encodeRelation (RelCalc.Eval.answer
    (RAExpr.empty Heading.empty : RAExpr schema carrier).toRelCalc
      emptyDatabase) = ∅ := by decide

end ForwardAnswerTests

------------------------------------------------------------
-- Checked Empty Sort Universes
------------------------------------------------------------

namespace ForwardEmptySortAnswers

/- Relation names need no inhabited sort universe. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- Attribute ordering is independent of available sorts. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- There is no syntactic sort to assign or enumerate. -/
local instance : Sorts Empty where
  decEq := inferInstance

/- An empty interpretation has no carrier obligations. -/
local instance : Interpretation (Empty.elim : Empty → Type) where
  domain s := nomatch s

/- The empty schema asks for no relation heading. -/
private def schema : Schema Nat Nat Empty :=
  ⟨∅, fun X => False.elim (Finset.notMem_empty X.val X.property)⟩

/- There are no input tables from which to read values. -/
private def database : Instance schema Empty.elim :=
  fun X => False.elim (Finset.notMem_empty X.val X.property)

/- The checked path computes without inventing sorts. -/
example : RelAlg.Eval.encodeRelation (RelCalc.Eval.answer
    (RelAlg.RAExpr.top : RelAlg.RAExpr schema Empty.elim).toRelCalc
      database) = {∅} := by decide

/- Empty nullary answers also need no sort or carrier. -/
example :
    let e : RelAlg.RAExpr schema Empty.elim := .empty Heading.empty
    RelAlg.Eval.encodeRelation
      (RelCalc.Eval.answer e.toRelCalc database) = ∅ := by decide

end ForwardEmptySortAnswers
