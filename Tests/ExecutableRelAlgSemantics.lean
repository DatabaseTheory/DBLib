/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Tests.Support.Heading
import Executable.RelAlg.Semantics

/-!
Kernel regressions execute the reference interpreter
through ordinary imports. They cover every operator,
condition constructor, tagged values, finite instance
inputs, nullary results, and nested checked syntax with
hidden mathematical headings.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

attribute [local instance] DataValue.decEq

------------------------------------------------------------
-- Concrete Database
------------------------------------------------------------

namespace RelAlgEvalTests

open RelAlg

/- Names and attributes use infinite identifier types. -/
@[reducible] private def natNames : RelationNames Nat where
  decEq := inferInstance

/- Attribute equality is ordinary natural equality. -/
@[reducible] private def natAttributes : Attributes Nat where
  decEq := inferInstance

/- Two number sorts share a carrier; flags differ. -/
private inductive SortName
  | number | otherNumber | flag
  deriving DecidableEq

/- Sort equality preserves the syntactic sort tags. -/
@[reducible] private def sortNames : Sorts SortName where
  decEq := inferInstance

/- Number carriers are infinite; flags are Boolean. -/
private abbrev carrier : SortName → Type
  | .number => Nat
  | .otherNumber => Nat
  | .flag => Bool

/- Concrete dictionaries support kernel execution. -/
@[reducible] private def interpretation : Interpretation carrier where
  domain s := by
    cases s <;> exact { inhabited := inferInstance, decEq := inferInstance }

attribute [local instance] natNames natAttributes sortNames interpretation

/- The left relation stores two numeric coordinates. -/
private abbrev leftHeading : Heading Nat SortName :=
  ⟨{0, 1}, fun _ => .number⟩

/- The right relation overlaps the second coordinate. -/
private abbrev rightHeading : Heading Nat SortName :=
  ⟨{1, 2}, fun _ => .number⟩

/- The schema includes false and true nullary relations. -/
private abbrev schema : Schema Nat Nat SortName where
  relations := {0, 1, 2, 3, 4}
  headingOf X := match X.1 with
    | 0 => leftHeading
    | 1 => rightHeading
    | 4 => Heading.singleton 0 .flag
    | _ => Heading.empty

/- The left relation has matching and nonmatching rows. -/
private def leftFirst : SortedTuple leftHeading carrier :=
  fun a => if a.1 = 0 then 1 else 2

/- The second row does not join with the right input. -/
private def leftSecond : SortedTuple leftHeading carrier :=
  fun a => if a.1 = 0 then 3 else 4

/- The right input matches the first row on attribute 1. -/
private def rightTuple : SortedTuple rightHeading carrier :=
  fun a => if a.1 = 1 then 2 else 5

/- An executable dependent instance supplies each table. -/
private def database : Instance schema carrier
  | ⟨0, _⟩ => {leftFirst, leftSecond}
  | ⟨1, _⟩ => {rightTuple}
  | ⟨2, _⟩ => {fun a => False.elim (Finset.notMem_empty a.1 a.2)}
  | ⟨4, _⟩ => {fun _ => true}
  | _ => ∅

/- A direct constant in the ordinary number sort. -/
private def one : Constant SortName carrier := ⟨.number, 1⟩

/- An equal payload in a distinct syntactic sort. -/
private def otherOne : Constant SortName carrier := ⟨.otherNumber, 1⟩

/- The first tuple represented independently as a graph. -/
private def firstRow : Eval.Row Nat carrier :=
  {(0, ⟨.number, 1⟩), (1, ⟨.number, 2⟩)}

/- The second tuple represented independently as a graph. -/
private def secondRow : Eval.Row Nat carrier :=
  {(0, ⟨.number, 3⟩), (1, ⟨.number, 4⟩)}

/- Execute raw inputs against the fixed finite instance. -/
private def run (e : RawRAExpr Nat Nat SortName carrier) :=
  Eval.evalRaw e database

end RelAlgEvalTests

------------------------------------------------------------
-- Unordered Value Carriers
------------------------------------------------------------

namespace RelAlgEvalTests.UnorderedValues

open RelAlg

attribute [local instance] natNames natAttributes

/- Boolean sort tags retain their ordinary equality. -/
@[reducible] private def sorts : Sorts Bool where
  decEq := inferInstance

/- Payloads are finite sets with unordered equality. -/
private abbrev carrier : Bool → Type := fun _ => Finset Nat

/- Carrier dictionaries compute ordinary set equality. -/
@[reducible] private def interpretation : Interpretation carrier where
  domain _ := { inhabited := inferInstance, decEq := inferInstance }

attribute [local instance] sorts interpretation

/- Constant queries need no base relations. -/
private abbrev schema : Schema Nat Nat Bool where
  relations := ∅
  headingOf X := False.elim (Finset.notMem_empty X.1 X.2)

/- The empty schema has its unique database instance. -/
private def database : Instance schema carrier :=
  fun X => False.elim (Finset.notMem_empty X.1 X.2)

/- One constant stores two elements in insertion order. -/
private abbrev first : Constant Bool carrier := ⟨false, {0, 1}⟩

/- The other constant stores the same unordered value. -/
private abbrev second : Constant Bool carrier := ⟨false, {1, 0}⟩

/- Both checked inputs have the same singleton heading. -/
private def left : RAExpr schema carrier := RAExpr.singleton 0 first

/- The second input uses the other payload presentation. -/
private def right : RAExpr schema carrier := RAExpr.singleton 0 second

/- Equal payloads satisfy a tagged constant comparison. -/
example : Eval.condition (.equalConst 0 second)
    ({(0, ⟨false, {0, 1}⟩)} : Eval.Row Nat carrier) = true := by
  decide

/- A genuinely different payload fails the comparison. -/
example : Eval.condition (.equalConst 0 ⟨false, {0}⟩)
    ({(0, ⟨false, {0, 1}⟩)} : Eval.Row Nat carrier) = false := by
  decide

/- Union removes equal rows in different presentations. -/
example : (Eval.eval (left.union right rfl) database).card = 1 := by
  decide

/- Difference removes a differently stored equal row. -/
example : Eval.eval (left.difference right rfl) database = ∅ := by
  decide

end RelAlgEvalTests.UnorderedValues

------------------------------------------------------------
-- Kernel Execution
------------------------------------------------------------

namespace RelAlgEvalTests

open RelAlg

attribute [local instance] natNames natAttributes sortNames interpretation

/- Encoding computes the graph of a dependent tuple. -/
example : Eval.encodeTuple leftFirst = firstRow := by decide

/- Base relations retain both rows without duplication. -/
example : run (.relation 0) = {firstRow, secondRow} := by decide

/- Missing relation names have the documented fallback. -/
example : run (.relation 9) = ∅ := by decide

/- Direct singleton data retain their attribute names. -/
example : run (.singleton 7 one) = {{(7, ⟨.number, 1⟩)}} := by decide

/- Selection keeps exactly the satisfying input. -/
example : run (.select (.equalConst 0 one) (.relation 0)) =
    {firstRow} := by decide

/- Projection eliminates duplicate rows, including zero. -/
example : run (.project ∅ (.relation 0)) = {∅} := by decide

/- Projection preserves just the selected coordinates. -/
example : run (.project {0} (.relation 0)) =
    {{(0, ⟨.number, 1⟩)}, {(0, ⟨.number, 3⟩)}} := by decide

/- Renaming computes fresh names without heading casts. -/
example : run (.rename 0 7 (.relation 0)) =
    {{(7, ⟨.number, 1⟩), (1, ⟨.number, 2⟩)},
      {(7, ⟨.number, 3⟩), (1, ⟨.number, 4⟩)}} := by decide

/- Join keeps matching overlaps and rejects conflicts. -/
example : run (.join (.relation 0) (.relation 1)) =
    {{(0, ⟨.number, 1⟩), (1, ⟨.number, 2⟩),
      (2, ⟨.number, 5⟩)}} := by decide

/- Union uses unordered set semantics. -/
example : run (.union (.relation 0) (.relation 0)) =
    {firstRow, secondRow} := by decide

/- Difference removes only rows in its right input. -/
example : run (.difference (.relation 0)
    (.select (.equalConst 0 one) (.relation 0))) = {secondRow} := by decide

/- A true nullary relation contains the empty tuple. -/
example : run (.relation 2) = {∅} := by decide

/- A false nullary relation contains no tuples. -/
example : run (.relation 3) = ∅ := by decide

/- Joining with truth preserves rows. -/
example : run (.join (.relation 0) (.relation 2)) =
    {firstRow, secondRow} := by decide

/- Joining with falsity removes all rows. -/
example : run (.join (.relation 0) (.relation 3)) = ∅ := by decide

/- Projection of an empty relation remains empty. -/
example : run (.project ∅ (.relation 3)) = ∅ := by decide

/- Removing truth from truth gives false. -/
example : run (.difference (.relation 2) (.relation 2)) = ∅ := by decide

/- A different interpreted carrier also executes. -/
example : run (.relation 4) = {{(0, ⟨.flag, true⟩)}} := by decide

/- Truth and falsity evaluate on the empty tuple. -/
example : Eval.condition (δ := carrier) .top (∅ : Eval.Row Nat
    carrier) = true ∧ Eval.condition .bot firstRow = false := by decide

/- Missing attributes do not compare equal to themselves. -/
example : Eval.condition (.equalAttrs 7 7) firstRow = false := by decide

/- Equal live values compare successfully. -/
example : Eval.condition (.equalAttrs 0 0) firstRow = true := by decide

/- Unequal payloads make attribute equality false. -/
example : Eval.condition (.equalAttrs 0 1) firstRow = false := by decide

/- The same payload in another sort is unequal. -/
example : Eval.condition (.equalConst 0 otherOne) firstRow = false := by
  decide

/- Attribute equality retains sort tags as well. -/
example : Eval.condition (.equalAttrs 0 1)
    ({(0, ⟨.number, 1⟩), (1, ⟨.otherNumber, 1⟩)} :
      Eval.Row Nat carrier) = false := by decide

/- Boolean connectives compose both truth outcomes. -/
example : Eval.condition
    (.conj (.neg (.equalConst 0 otherOne))
      (.disj .bot (.equalConst 0 one))) firstRow = true := by decide

/- Negation and disjunction also compute false outcomes. -/
example : Eval.condition (.neg .top) firstRow = false ∧
    Eval.condition (.conj .top .bot) firstRow = false ∧
    Eval.condition (.disj .bot .bot) firstRow = false := by decide

end RelAlgEvalTests

------------------------------------------------------------
-- Checked Composition And Semantic Agreement
------------------------------------------------------------

namespace RelAlgEvalTests

open RelAlg

attribute [local instance] natNames natAttributes sortNames interpretation

/- Checked syntax records the renamed heading. -/
private def renamed : RAExpr schema carrier :=
  (RAExpr.singleton 0 one).rename 0 7 (by decide) (by decide)

/- The final joined heading is hidden from the client. -/
private def nested : RAExpr schema carrier :=
  let e := renamed.join renamed (Heading.Compatible.refl _)
  { e with
    heading := Tests.hiddenHeading e.heading
    wf := by
      rw [Tests.hiddenHeading_eq]
      exact e.wf }

/- Evaluation does not demand that hidden heading. -/
example : Eval.eval nested database =
    {{(7, ⟨.number, 1⟩)}} := by decide

/- Clients can use the evaluator inside another program. -/
private def nestedCount : Nat := (Eval.eval nested database).card

/- The composed client's observable result reduces. -/
example : nestedCount = 1 := by decide

/- Membership of a computed row also reduces. -/
example : {(7, ⟨.number, 1⟩)} ∈ Eval.eval nested database := by decide

/- The bridge applies to checked nested syntax unchanged. -/
example : Eval.eval nested database =
    Eval.encodeRelation (nested.eval database) :=
  Eval.eval_eq_encode nested database

/- Generic clients transfer membership to the theory API. -/
example {Rel α ι : Type} [RelationNames Rel] [Attributes α] [Sorts ι]
    {δ : ι → Type} [Interpretation δ] {Γ : Schema Rel α ι}
    (e : RAExpr Γ δ) (I : Instance Γ δ) (t : SortedTuple e.heading δ) :
    Eval.encodeTuple t ∈ Eval.eval e I ↔ t ∈ e.eval I :=
  Eval.mem_eval_iff e I t

end RelAlgEvalTests
