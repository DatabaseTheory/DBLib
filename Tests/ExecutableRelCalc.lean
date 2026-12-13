/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Executable.RelCalc.AdomSemantics

/-!
Ordinary-import checks exercise finite formula evaluation,
whole-query active domains, and concrete finite answers.
All execution checks use kernel reduction with `decide`.
-/

/-
This test module intentionally exports no declarations.
-/
set_option linter.privateModule false

open RelCalc

/- Relation identifiers have ordinary natural equality. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- Attribute identifiers have ordinary natural equality. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Two distinct syntactic sorts share one carrier. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- Natural data has a default and executable equality. -/
local instance : Domain Nat where
  inhabited := inferInstance
  decEq := inferInstance

/- Both sort interpretations use natural data. -/
local instance : Interpretation (fun _ : Bool => Nat) where
  domain := fun _ => inferInstance

/- The two nonnullary relations use distinct sorts. -/
private def schema : Schema Nat Nat Bool where
  relations := {0, 1, 2}
  headingOf := fun X => match X.val with
    | 0 => Heading.singleton 0 false
    | 1 => Heading.singleton 0 true
    | _ => Heading.empty

/-
The third relation is nullary and may be true or false.
-/
private def db (b : Bool) : Instance schema (fun _ => Nat) :=
  fun X => match X with
    | ⟨0, _⟩ => {fun _ => 2, fun _ => 3}
    | ⟨1, _⟩ => {fun _ => 7}
    | ⟨_ + 2, _⟩ => if b then {Tuple.empty} else ∅

/- One name belongs to the first syntactic sort. -/
private def x : SortedVar Bool := ⟨0, false⟩

/-
The same name at the other sort denotes another variable.
-/
private def y : SortedVar Bool := ⟨0, true⟩

/-
A second first-sort variable exercises free assignments.
-/
private def z : SortedVar Bool := ⟨1, false⟩

/-
Every initially assigned value is outside the test domains.
-/
private def initial : Assignment (fun _ : Bool => Nat) := fun _ => 9

/-
Finite quantifier domains retain their sort distinction.
-/
private def domains (s : Bool) : Finset Nat :=
  if s then {7} else {2, 3}

/- Truth computes independently of domain emptiness. -/
example : Eval.eval .top (fun _ => ∅) (db false) initial = true := by
  decide

/- Falsity computes independently of domain emptiness. -/
example : Eval.eval .bot domains (db true) initial = false := by
  decide

/- Empty existential domains have no witness. -/
example : Eval.eval (.exists x .top)
    (fun _ => ∅) (db true) initial = false := by
  decide

/- Empty universal domains make falsity vacuously true. -/
example : Eval.eval (.forall x .bot)
    (fun _ => ∅) (db true) initial = true := by
  decide

/-
Nonempty existential domains supply equality witnesses.
-/
example : Eval.eval (.exists x (.eq (.var x) (.const ⟨false, 2⟩)))
    domains (db true) initial = true := by
  decide

/- A missing witness makes the existential false. -/
example : Eval.eval (.exists x (.eq (.var x) (.const ⟨false, 4⟩)))
    domains (db true) initial = false := by
  decide

/- Every chosen value is equal to itself. -/
example : Eval.eval (.forall x (.eq (.var x) (.var x)))
    domains (db true) initial = true := by
  decide

/-
A universal equality fails when a different value occurs.
-/
example : Eval.eval (.forall x (.eq (.var x) (.const ⟨false, 2⟩)))
    domains (db true) initial = false := by
  decide

/- Nested binders shadow the complete variable identity. -/
example : Eval.eval
    (.exists x (.conj (.eq (.var x) (.const ⟨false, 2⟩))
      (.exists x (.eq (.var x) (.const ⟨false, 3⟩)))))
    domains (db true) initial = true := by
  decide

/- Binding one sort leaves its same-named peer unchanged. -/
example : Eval.eval (.exists x (.eq (.var y) (.const ⟨true, 9⟩)))
    domains (db true) initial = true := by
  decide

/-
Equal carrier values retain distinct syntactic sort tags.
-/
example : Eval.eval (.eq (.const ⟨false, 2⟩) (.const ⟨true, 2⟩))
    domains (db true) initial = false := by
  decide

/-
A constant outside the domains still denotes its value.
-/
example : Eval.evalIn (.eq (.const ⟨false, 9⟩) (.const ⟨false, 9⟩))
    (fun _ => ∅) (db true) initial = true := by
  decide

/- The free-value guard stays outside recursive negation. -/
example : Eval.eval (.neg (.conj (.eq (.var x) (.var x)) .bot))
    domains (db true) initial = true ∧
    Eval.evalIn (.neg (.conj (.eq (.var x) (.var x)) .bot))
      domains (db true) initial = false := by
  decide

/- Disjunction succeeds through either branch. -/
example : Eval.eval (.disj .bot (.neg .bot))
    domains (db true) initial = true := by
  decide

/- Material implication computes its full truth table. -/
example : Eval.eval (.implies .top .top) domains (db true) initial = true ∧
    Eval.eval (.implies .top .bot) domains (db true) initial = false ∧
    Eval.eval (.implies .bot .top) domains (db true) initial = true ∧
    Eval.eval (.implies .bot .bot) domains (db true) initial = true := by
  decide

/- An out-of-domain antecedent still has ordinary truth. -/
example : Eval.eval (.implies (.eq (.var x) (.var x)) .bot)
    domains (db true) initial = false := by
  decide

/- A true implication still checks all free values. -/
example : Eval.eval (.implies .bot (.eq (.var x) (.var x)))
    domains (db true) initial = true ∧
    Eval.evalIn (.implies .bot (.eq (.var x) (.var x)))
      domains (db true) initial = false := by
  decide

/- Implication under binders respects empty domains. -/
example : Eval.eval (.forall x (.implies .top .bot))
    (fun _ => ∅) (db true) initial = true ∧
    Eval.eval (.exists x (.implies .bot .top))
      (fun _ => ∅) (db true) initial = false := by
  decide

/- Computed implication transfers to its semantic law. -/
example : (RawFormula.implies .bot (.eq (.var x) (.var x))).Sat
    (fun s => ↑(domains s)) (db true) initial := by
  apply (Eval.eval_eq_true _ domains (db true) initial).mp
  decide

/-
A relation atom finds a tuple matching its named argument.
-/
example : Eval.eval (.rel 0 [(0, .const ⟨false, 2⟩)])
    domains (db true) initial = true := by
  decide

/- A relation atom rejects an absent value. -/
example : Eval.eval (.rel 0 [(0, .const ⟨false, 4⟩)])
    domains (db true) initial = false := by
  decide

/- Raw atoms reject names absent from the schema. -/
example : Eval.eval (.rel 8 []) domains (db true) initial = false := by
  decide

/- Raw atoms reject absent attributes and wrong sorts. -/
example : Eval.eval (.rel 0 [(1, .const ⟨false, 2⟩)])
    domains (db true) initial = false ∧
    Eval.eval (.rel 0 [(0, .const ⟨true, 2⟩)])
      domains (db true) initial = false := by
  decide

/- A true nullary relation satisfies its atom. -/
example : Eval.eval (.rel 2 []) domains (db true) initial = true := by
  decide

/- A false nullary relation falsifies its atom. -/
example : Eval.eval (.rel 2 []) domains (db false) initial = false := by
  decide

/-
A client composes the evaluator into another computation.
-/
private def clientEvaluator (n : Nat) : Bool :=
  Eval.eval (.exists x (.eq (.var x) (.const ⟨false, n⟩)))
    domains (db true) initial

/-
Exported bodies still reduce inside a client subroutine.
-/
example : clientEvaluator 2 = true ∧ clientEvaluator 4 = false := by
  decide

/-
Computed truth transfers to the hidden satisfaction API.
-/
example : (RawFormula.exists x (.eq (.var x) (.const ⟨false, 2⟩))).Sat
    (fun s => ↑(domains s)) (db true) initial := by
  apply (Eval.eval_eq_true _ domains (db true) initial).mp
  decide

/- A closed query tests nullary answer enumeration. -/
private def nullary : Query schema (fun _ => Nat) where
  raw := ⟨.rel 2 [], []⟩
  heading := Heading.empty
  hasHeading := {
    wellFormed := .rel ⟨2, by decide⟩ [] List.nodup_nil rfl
      (fun _ _ h => False.elim (List.not_mem_nil h))
    distinct := List.nodup_nil
    attrs := rfl
    sorts := fun _ _ h => False.elim (List.not_mem_nil h)
    freeVars := rfl }

/-
The true nullary answer contains the unique empty tuple.
-/
example : Tuple.empty ∈ Eval.answer nullary (db true) := by
  decide

/- The false nullary answer contains no tuple. -/
example : Tuple.empty ∉ Eval.answer nullary (db false) := by
  decide

/- Repeated named outputs share one free variable. -/
private def repeated : Query schema (fun _ => Nat) where
  raw := ⟨.disj (.eq (.var x) (.const ⟨false, 1⟩))
    (.eq (.var x) (.const ⟨false, 2⟩)), [(0, x), (1, x)]⟩
  heading := ⟨{0, 1}, fun _ => false⟩
  hasHeading := {
    wellFormed := .disj (.eq _ _ rfl) (.eq _ _ rfl)
    distinct := by decide
    attrs := by decide
    sorts := by
      intro a v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by decide, rfl⟩
      · exact ⟨by decide, rfl⟩
    freeVars := by decide }

/-
All constants and all relations contribute active values.
-/
example : Eval.adom repeated (db true) false = {1, 2, 3} ∧
    Eval.adom repeated (db true) true = {7} := by
  decide

/-
A satisfying assignment produces the repeated constant row.
-/
example : (fun _ => 1) ∈ Eval.answer repeated (db true) := by
  decide

/-
The other disjunct produces a second finite answer row.
-/
example : (fun _ => 2) ∈ Eval.answer repeated (db true) := by
  decide

/-
Repeated outputs cannot disagree even at active values.
-/
example : (fun a => if a.val = 0 then 1 else 2) ∉
    Eval.answer repeated (db true) := by
  decide

/- An active value alone does not satisfy the query body. -/
example : (fun _ => 3) ∉ Eval.answer repeated (db true) := by
  decide

/-
Computation supplies a proof of mathematical membership.
-/
example : (fun _ => 1) ∈ repeated.answer (db true) := by
  rw [← Eval.answer_eq]
  decide

/- A second free variable is updated independently. -/
example : Eval.evalIn (.eq (.var x) (.var z)) domains (db true)
    (Eval.update (Eval.update initial x 2) z 3) = false := by
  decide

/- An empty instance supplies no active data values. -/
private def emptyDb : Instance schema (fun _ => Nat) := fun _ => ∅

/-
A constant-free open query requires an active free value.
-/
private def openTautology : Query schema (fun _ => Nat) where
  raw := ⟨.eq (.var x) (.var x), [(0, x)]⟩
  heading := Heading.singleton 0 false
  hasHeading := {
    wellFormed := .eq _ _ rfl
    distinct := by decide
    attrs := by decide
    sorts := by
      intro a v hv
      have h := List.mem_singleton.mp hv
      cases h
      exact ⟨by decide, rfl⟩
    freeVars := by decide }

/-
An empty active domain gives an empty nonnullary answer.
-/
example : Eval.answer openTautology emptyDb = ∅ := by
  decide

/- Closed truth has a well-formed nullary output. -/
private def closedTruth : Query schema (fun _ => Nat) where
  raw := ⟨.top, []⟩
  heading := Heading.empty
  hasHeading := {
    wellFormed := .top
    distinct := List.nodup_nil
    attrs := rfl
    sorts := fun _ _ h => False.elim (List.not_mem_nil h)
    freeVars := rfl }

/- Empty active domains still admit the empty true tuple. -/
example : Tuple.empty ∈ Eval.answer closedTruth emptyDb := by
  decide

/- Here distinct sorts have genuinely different carriers. -/
private abbrev mixed : Bool → Type
  | false => Nat
  | true => Bool

/- Boolean data has executable default and equality. -/
local instance : Domain Bool where
  inhabited := inferInstance
  decEq := inferInstance

/- The heterogeneous interpretation follows the sort. -/
local instance : Interpretation mixed where
  domain := fun s => match s with
    | false => inferInstanceAs (Domain Nat)
    | true => inferInstanceAs (Domain Bool)

/- The heterogeneous instance is empty. -/
private def mixedDb : Instance schema mixed := fun _ => ∅

/-
Heterogeneous assignment defaults also compute by sort.
-/
private def mixedInitial : Assignment mixed := fun v => match v.sort with
  | false => 0
  | true => false

/- Heterogeneous finite domains contain one value each. -/
private def mixedDomains : (s : Bool) → Finset (mixed s)
  | false => {3}
  | true => {true}

/-
Quantifier updates reduce with dependent payload types.
-/
example : Eval.eval
    (.conj (.exists x (.eq (.var x) (.const ⟨false, 3⟩)))
      (.exists y (.eq (.var y) (.const ⟨true, true⟩))))
    mixedDomains mixedDb mixedInitial = true := by
  decide

/-
Runtime sort extraction transports heterogeneous values.
-/
example : Eval.valuesOfSort
    ({⟨false, 3⟩, ⟨true, true⟩} : Finset (DataValue mixed)) false = {3} ∧
    Eval.valuesOfSort
      ({⟨false, 3⟩, ⟨true, true⟩} : Finset (DataValue mixed))
      true = {true} := by
  decide

/-
A closed Boolean constant contributes its separate sort.
-/
private def mixedQuery : Query schema mixed where
  raw := ⟨.conj (.eq (.var x) (.const ⟨false, 3⟩))
    (.eq (.const ⟨true, true⟩) (.const ⟨true, true⟩)), [(0, x)]⟩
  heading := Heading.singleton 0 false
  hasHeading := {
    wellFormed := .conj (.eq _ _ rfl) (.eq _ _ rfl)
    distinct := by decide
    attrs := by decide
    sorts := by
      intro a v hv
      have h := List.mem_singleton.mp hv
      cases h
      exact ⟨by decide, rfl⟩
    freeVars := by decide }

/-
Heterogeneous query constants form distinct active sets.
-/
example : Eval.adom mixedQuery mixedDb false = {3} ∧
    Eval.adom mixedQuery mixedDb true = {true} := by
  decide

/-
A finite answer still computes with heterogeneous domains.
-/
example : (fun _ => (3 : Nat)) ∈ Eval.answer mixedQuery mixedDb := by
  decide

/- The entire repeated-output answer computes exactly. -/
example : Eval.answer repeated (db true) =
    {fun _ => 1, fun _ => 2} := by
  decide

/- A sibling constant supplies an existential's domain. -/
private def siblingConstant : Query schema (fun _ => Nat) where
  raw := ⟨.conj (.exists x .top)
    (.eq (.const ⟨false, 1⟩) (.const ⟨false, 1⟩)), []⟩
  heading := Heading.empty
  hasHeading := {
    wellFormed := .conj (.exists x .top) (.eq _ _ rfl)
    distinct := List.nodup_nil
    attrs := rfl
    sorts := fun _ _ h => False.elim (List.not_mem_nil h)
    freeVars := by decide }

/- A subformula uses the whole query's constants. -/
example : Tuple.empty ∈ Eval.answer siblingConstant emptyDb := by
  decide

/- A closed existential mentions no relation or constant. -/
private def closedExists : Query schema (fun _ => Nat) where
  raw := ⟨.exists x .top, []⟩
  heading := Heading.empty
  hasHeading := {
    wellFormed := .exists x .top
    distinct := List.nodup_nil
    attrs := rfl
    sorts := fun _ _ h => False.elim (List.not_mem_nil h)
    freeVars := by decide }

/- Unreferenced relations still supply active values. -/
example : Tuple.empty ∈ Eval.answer closedExists (db false) ∧
    Tuple.empty ∉ Eval.answer closedExists emptyDb := by
  decide

------------------------------------------------------------
-- Equivalent Identifier Representations
------------------------------------------------------------

namespace FoldedIdentifiers

/- Unquoted names are compared after case folding. -/
private def spelling : Setoid String where
  r a b := a.toList.map Char.toLower = b.toList.map Char.toLower
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

/- A name retains its spelling behind semantic equality. -/
private abbrev Name := Quotient spelling

/- Name equality computes before constructing its proof. -/
local instance : DecidableEq Name := fun a b =>
  Quotient.recOnSubsingleton₂ a b fun s t =>
    decidable_of_iff
      (s.toList.map Char.toLower = t.toList.map Char.toLower)
      ⟨fun h => @Quotient.sound String spelling s t h,
        fun h => @Quotient.exact String spelling s t h⟩

/- Attributes use executable semantic equality. -/
local instance : Attributes Name where
  decEq := inferInstance

/- The output uses the capitalized spelling. -/
private def upper : Name := Quotient.mk _ "ID"

/- The stored heading uses the lowercase spelling. -/
private def lower : Name := Quotient.mk _ "id"

/- The query needs no input relation. -/
private def schema : Schema Nat Name Bool :=
  ⟨∅, fun _ => Heading.empty⟩

/- The empty database has a concrete representation. -/
private def db : Instance schema (fun _ => Nat) := fun _ => ∅

/- Equivalent output names select one constant value. -/
private def query : Query schema (fun _ => Nat) where
  raw := ⟨.eq (.var x) (.const ⟨false, 42⟩), [(upper, x)]⟩
  heading := Heading.singleton lower false
  hasHeading := {
    wellFormed := .eq _ _ rfl
    distinct := by decide
    attrs := by decide
    sorts := by
      intro a v hv
      cases List.mem_singleton.mp hv
      exact ⟨by decide, rfl⟩
    freeVars := by decide }

/- Generated tuple lookups accept equivalent spellings. -/
example : Eval.answer query db = {fun _ => 42} := by
  decide

/- The generated output still rejects a different value. -/
example : (fun _ => 43) ∉ Eval.answer query db := by
  decide

/- The same representation tests sort transport as well. -/
local instance : Sorts Name where
  decEq := inferInstance

/- Equivalent sort names select one ordinary carrier. -/
local instance : Interpretation (fun _ : Name => Nat) where
  domain := fun _ => inferInstance

/- Updates transport the carrier rather than the index. -/
example : Eval.update (δ := fun _ : Name => Nat)
    (fun _ => 0) ⟨0, upper⟩ 42
    ⟨0, lower⟩ = 42 := by
  decide

/- Active domains accept equivalent sort names. -/
example : Eval.valuesOfSort
    ({⟨upper, 42⟩} : Finset (DataValue (fun _ : Name => Nat)))
    lower = {42} := by
  decide

end FoldedIdentifiers

------------------------------------------------------------
-- Bounded Heterogeneous Values
------------------------------------------------------------

namespace BoundedValues

/- One carrier has a checked text-length bound. -/
private abbrev Text := {s : String // s.length ≤ 5}

/- Empty text gives the bounded carrier its default. -/
local instance : Inhabited Text := ⟨⟨"", by decide⟩⟩

/- Bounded text compares its ordinary string payload. -/
local instance : Domain Text where
  inhabited := inferInstance
  decEq := inferInstance

/- The two sorts have genuinely different carriers. -/
private abbrev carrier : Bool → Type
  | false => Nat
  | true => Text

/- Both carrier dictionaries compute on concrete values. -/
local instance : Interpretation carrier where
  domain := fun s => match s with
    | false => inferInstanceAs (Domain Nat)
    | true => inferInstanceAs (Domain Text)

/- The query's two values are concrete data constructors. -/
private def cell (s : Bool) : carrier s := match s with
  | false => 3
  | true => ⟨"Ada", by decide⟩

/- This query constructs a mixed tuple from constants. -/
private def query : Query schema carrier where
  raw := ⟨.conj (.eq (.var x) (.const ⟨false, cell false⟩))
    (.eq (.var y) (.const ⟨true, cell true⟩)), [(0, x), (1, y)]⟩
  heading := ⟨{0, 1}, fun a => decide (a.val ≠ 0)⟩
  hasHeading := {
    wellFormed := .conj (.eq _ _ rfl) (.eq _ _ rfl)
    distinct := by decide
    attrs := by decide
    sorts := by
      intro a v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals exact ⟨by decide, rfl⟩
    freeVars := by decide }

/- The input is empty, so constants supply both domains. -/
private def db : Instance schema carrier := fun _ => ∅

/- The expected row follows its heterogeneous heading. -/
private def row : SortedTuple query.heading carrier :=
  fun a => cell (query.heading.sort a)

/- Complete enumeration preserves bounded mixed values. -/
example : Eval.answer query db = {row} := by
  decide

/- Quantifiers update both dependent carrier types. -/
example : Eval.eval (.forall x (.exists y query.raw.body))
    (fun s => {cell s}) db (fun v => cell v.sort) = true := by
  decide

end BoundedValues
