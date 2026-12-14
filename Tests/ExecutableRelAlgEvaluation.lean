/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Tests.Support.Heading
import Executable.RelAlg.Evaluation

/-!
Typed execution returns tuples at its computed heading.
These regressions observe complete decoded payloads and
reuse the relation as a database table. A theorem-based
certificate transfers the computed answer to Theory.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Heterogeneous Database
------------------------------------------------------------

namespace RelAlgEvaluationTests

open RelAlg

attribute [local instance] DataValue.decEq

/- Natural relation names have ordinary equality. -/
@[reducible] private def names : RelationNames Nat where
  decEq := inferInstance

/- Natural attribute names have ordinary equality. -/
@[reducible] private def attributes : Attributes Nat where
  decEq := inferInstance

/- Two Boolean tags select genuinely different carriers. -/
@[reducible] private def sorts : Sorts Bool where
  decEq := inferInstance

/- Numbers and text have separate carrier types. -/
private abbrev carrier : Bool → Type
  | false => Nat
  | true => String

/- Concrete defaults make the stored payloads observable. -/
@[reducible] private def interpretation : Interpretation carrier where
  domain s := match s with
    | false => { inhabited := ⟨7⟩, decEq := inferInstance }
    | true => { inhabited := ⟨"hello"⟩, decEq := inferInstance }

attribute [local instance] names attributes sorts interpretation

/- Schema metadata uses the reference heading builders. -/
private abbrev heading : Heading Nat Bool :=
  Heading.join (Heading.singleton 0 false)
    (Heading.rename (Heading.singleton 1 true)
      (source := 1) (target := 2) (by decide) (by decide))

/- One relation has both a numeric and a textual column. -/
private abbrev schema : Schema Nat Nat Bool where
  relations := {0}
  headingOf _ := heading

/- Each column stores the default for its own carrier. -/
private def database : Instance schema carrier :=
  fun _ => {fun _ => default}

/- The checked rename records its computed heading. -/
private def renamed : RAExpr schema carrier :=
  (RAExpr.relation ⟨0, by decide⟩).rename 0 3 (by decide) (by decide)

/- The final joined heading is hidden from the client. -/
private def query : RAExpr schema carrier :=
  let e := renamed.join renamed (Heading.Compatible.refl _)
  { e with
    heading := Tests.hiddenHeading e.heading
    wf := by
      rw [Tests.hiddenHeading_eq]
      exact e.wf }

/- Expected rows state all attributes, sorts, and values. -/
private def expected : Eval.Relation Nat carrier :=
  {{(3, ⟨false, 7⟩), (2, ⟨true, "hello"⟩)}}

end RelAlgEvaluationTests

------------------------------------------------------------
-- Kernel Results And Certificates
------------------------------------------------------------

namespace RelAlgEvaluationTests

open RelAlg

attribute [local instance] names attributes sorts interpretation
attribute [local instance] DataValue.decEq

/- The computed heading exposes its actual attributes. -/
example : (Eval.evaluate query database).1.attrs = {2, 3} := by
  decide

/- Encoding demands every decoded heterogeneous payload. -/
example : Eval.encodeRelation
    (Eval.evaluate query database).2 = expected := by decide

/- Computation and soundness certify the Theory answer. -/
example : Eval.encodeRelation (query.eval database) = expected := by
  have hComputed : Eval.encodeRelation
      (Eval.evaluate query database).2 = expected := by decide
  have hSound := congrArg
    (fun result : Σ H : Heading Nat Bool, SortedRelation H carrier =>
      Eval.encodeRelation result.2)
    (Eval.evaluate_eq query database)
  exact hSound.symm.trans hComputed

/- A computed heading can describe a materialized table. -/
private abbrev materializedSchema : Schema Nat Nat Bool where
  relations := {0}
  headingOf _ := (Eval.evaluate query database).1

/- The decoded relation is itself a valid instance table. -/
private def materialized : Instance materializedSchema carrier :=
  fun _ => (Eval.evaluate query database).2

/- A subsequent query reads the materialized relation. -/
private def nextQuery : RAExpr materializedSchema carrier :=
  RAExpr.relation ⟨0, by decide⟩

/- Repeated typed evaluation preserves the full payloads. -/
example : Eval.encodeRelation
    (Eval.evaluate nextQuery materialized).2 = expected := by decide

/- Empty constants also retain nonempty output headings. -/
example : Eval.encodeRelation
    (Eval.evaluate (RAExpr.empty heading) database).2 = ∅ := by
  decide

/- Difference also decodes an empty result relation. -/
example : (Eval.evaluate (query.difference query rfl) database).2.card =
    0 := by decide

/- The public certificate is equality of dependent pairs. -/
example : Eval.evaluate query database =
    ⟨query.heading, query.eval database⟩ :=
  Eval.evaluate_eq query database

end RelAlgEvaluationTests

------------------------------------------------------------
-- Empty Vocabularies
------------------------------------------------------------

namespace RelAlgEmptyVocabularyTests

open RelAlg

/- No relation symbols or attribute names are needed. -/
private instance : RelationNames Empty where
  decEq := inferInstance

/- Empty attribute vocabularies still support truth. -/
private instance : Attributes Empty where
  decEq := inferInstance

/- Truth does not require a syntactic sort. -/
private instance : Sorts Empty where
  decEq := inferInstance

/- There are no domain types to interpret. -/
private abbrev carrier : Empty → Type := Empty.elim

/- The empty sort interpretation has no obligations. -/
private instance : Interpretation carrier where
  domain s := Empty.elim s

/- No relation headings need to be assigned. -/
private abbrev schema : Schema Empty Empty Empty where
  relations := ∅
  headingOf X := Empty.elim X.1

/- The database has no relations or values. -/
private def database : Instance schema carrier :=
  fun X => Empty.elim X.1

/- Nullary truth checks and converts in an empty schema. -/
example : Option.isSome
    ((RawRAExpr.top : RawRAExpr Empty Empty Empty carrier).toRAExpr? schema) =
      true := by decide

/- Truth computes the complete singleton empty row. -/
example : Eval.encodeRelation
    (Eval.evaluate (RAExpr.top : RAExpr schema carrier) database).2 =
      {∅} := by decide

/- Falsity computes no rows at the same empty heading. -/
example : Eval.encodeRelation
    (Eval.evaluate (RAExpr.empty Heading.empty) database).2 =
      ∅ := by decide

/- Both new constructors compose through difference. -/
example : Eval.encodeRelation
    (Eval.evaluate
      ((RAExpr.top : RAExpr schema carrier).difference
        (RAExpr.empty Heading.empty) rfl) database).2 = {∅} := by
  decide

end RelAlgEmptyVocabularyTests
