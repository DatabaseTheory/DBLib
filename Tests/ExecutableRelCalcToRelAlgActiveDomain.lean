/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Tests.Support.Freshness
import Theory.Core.FreshNames
import Theory.RelAlg.ActiveDomain
import Theory.RelCalc.ToRelAlg
import Executable.RelAlg.Evaluation

/-!
Ordinary-import domain construction and execution tests.
The tests inspect full syntax, computed headings, and
decoded values, with empty and nonempty product factors.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

open RelAlg

------------------------------------------------------------
-- Generic Public Clients
------------------------------------------------------------

section

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α] {δ : ι → Type}

/- Whole-query domain construction preserves typing. -/
example (Γ : Schema Rel α ι) (q : RelCalc.RawQuery Rel α ι δ)
    (H : Heading α ι) (h : q.HasHeading Γ H)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A) :
    (q.toRelAlg Γ fresh).HasHeading Γ H :=
  q.toRelAlg_hasHeading fresh hFresh h

variable [Interpretation δ]

/- The algebra and calculus use the same fixed domains. -/
example {Γ : Schema Rel α ι} (q : RelCalc.Query Γ δ)
    (I : Instance Γ δ) :
    activeDomain q.raw.body.constants I = q.adom I :=
  q.activeDomain_eq_adom I

/- Every answer column lies in the whole-query domain. -/
example {Γ : Schema Rel α ι} (q : RelCalc.Query Γ δ)
    (I : Instance Γ δ) (t : SortedTuple q.heading δ)
    (hMem : t ∈ q.answer I) :
    ∀ b : q.heading.attrs,
      t b ∈ activeDomain q.raw.body.constants I (q.heading.sort b) := by
  rw [q.activeDomain_eq_adom I]
  exact ((q.mem_answer I t).mp hMem).mem_adom

end

------------------------------------------------------------
-- Complete Syntax And Data
------------------------------------------------------------

namespace ReverseDomainTests

/- Natural relation names have ordinary equality. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- Natural attributes supply an executable order. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- The two sorts remain distinct at a shared carrier. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- Concrete natural payloads support typed evaluation. -/
local instance : Interpretation (fun _ : Bool => Nat) where
  domain _ := { inhabited := inferInstance, decEq := inferInstance }

attribute [local instance] DataValue.decEq

/- Relation-local sorts differ at the same column name. -/
private def schema : Schema Nat Nat Bool where
  relations := {1, 0}
  headingOf X := Heading.singleton 0 (X.val = 1)

/- Every relation contributes a distinct stored value. -/
private def database : Instance schema (fun _ => Nat) :=
  fun X => {fun _ => if X.val = 0 then 3 else 4}

/- Constants retain duplicates and their syntactic tags. -/
private def constants : List (DataValue (fun _ : Bool => Nat)) :=
  [⟨false, 7⟩, ⟨true, 11⟩, ⟨false, 7⟩]

/- A finite view observes every generated syntax field. -/
private inductive SyntaxView where
  | relation (name : Nat)
  | empty (columns : List (Nat × Bool))
  | top
  | singleton (attr : Nat) (sort : Bool) (value : Nat)
  | project (attrs : List Nat) (body : SyntaxView)
  | join (left right : SyntaxView)
  | rename (source target : Nat) (body : SyntaxView)
  | union (left right : SyntaxView)
  | other
  deriving DecidableEq

/- Observe all columns and their local sort assignments. -/
private def headingView (H : Heading Nat Bool) : List (Nat × Bool) :=
  (Enumeration.elements H.attrs.attach).map fun a => (a.val, H.sort a)

/- Traverse each constructor used by domain generation. -/
private def syntaxView : RawRAExpr Nat Nat Bool (fun _ => Nat) → SyntaxView
  | .relation X => .relation X
  | .empty H => .empty (headingView H)
  | .top => .top
  | .singleton a c => .singleton a c.sort c.value
  | .project A e => .project (Enumeration.elements A) (syntaxView e)
  | .join e f => .join (syntaxView e) (syntaxView f)
  | .rename a b e => .rename a b (syntaxView e)
  | .union e f => .union (syntaxView e) (syntaxView f)
  | _ => .other

/- Matching constants and identity projection compute. -/
example : syntaxView (unaryDomainRaw schema constants 0 false) =
    .union (.singleton 0 false 7)
      (.union (.empty [(0, false)])
        (.union (.singleton 0 false 7)
          (.union (.project [0] (.relation 0))
            (.union (.empty [(0, false)]) (.empty [(0, false)]))))) := by
  decide

/- A distinct requested name computes the actual rename. -/
example : syntaxView (unaryDomainRaw schema [] 5 false) =
    .union (.rename 0 5 (.project [0] (.relation 0)))
      (.union (.empty [(5, false)]) (.empty [(5, false)])) := by decide

/- Product factors have different syntactic sorts. -/
private def target : Heading Nat Bool :=
  ⟨{6, 5}, fun a => a.val = 6⟩

/- The checked product stores a computational heading. -/
private def product :=
  ((domainProductRaw schema constants target).toRAExpr? schema).get
    (by decide)

/- Checking the complete generated product computes. -/
example : (product.raw.heading? schema).map headingView =
    some [(5, false), (6, true)] := by decide

/- Expected tuples contain both constant and cell values. -/
private def expected : Eval.Relation Nat (fun _ : Bool => Nat) :=
  {{(5, ⟨false, 3⟩), (6, ⟨true, 4⟩)},
   {(5, ⟨false, 3⟩), (6, ⟨true, 11⟩)},
   {(5, ⟨false, 7⟩), (6, ⟨true, 4⟩)},
   {(5, ⟨false, 7⟩), (6, ⟨true, 11⟩)}}

/- Decoding exposes all four full product tuples. -/
example : Eval.encodeRelation
    (Eval.evaluate product database).2 = expected := by decide

/- A relation outside any queried atom still contributes. -/
example : Eval.encodeRelation
    (Eval.evaluate (((unaryDomainRaw schema [] 8 true).toRAExpr? schema).get
      (by decide)) database).2 =
      {{(8, ⟨true, 4⟩)}} := by decide

/- The public execution certificate transfers the data. -/
example : Eval.encodeRelation (product.eval database) = expected := by
  have hComputed : Eval.encodeRelation
      (Eval.evaluate product database).2 = expected := by decide
  have hSound := congrArg
    (fun r : Σ H : Heading Nat Bool, SortedRelation H (fun _ => Nat) =>
      Eval.encodeRelation r.2)
    (Eval.evaluate_eq product database)
  exact hSound.symm.trans hComputed

/- Empty factors and unused binders. -/

/- The empty vocabulary contains no stored cells. -/
private def emptySchema : Schema Nat Nat Bool :=
  ⟨∅, fun _ => Heading.empty⟩

/- Its instance needs no relation payloads. -/
private def emptyDatabase : Instance emptySchema (fun _ => Nat) :=
  fun X => False.elim (Finset.notMem_empty _ X.property)

/- A missing sort empties a nonempty product heading. -/
example : Eval.encodeRelation
    (Eval.evaluate (((domainProductRaw emptySchema [⟨false, 7⟩]
      (Heading.singleton 2 true)).toRAExpr? emptySchema).get (by decide))
        emptyDatabase).2 = ∅ := by decide

/- The empty product contains its unique empty tuple. -/
example : Eval.encodeRelation
    (Eval.evaluate (((domainProductRaw emptySchema [] Heading.empty).toRAExpr?
      emptySchema).get (by decide))
      emptyDatabase).2 = {∅} := by decide

/- The binder is unused but still has a sorted identity. -/
private def bound : SortedVar Bool := ⟨0, true⟩

/- A raw quantified query retains the unused binder. -/
private def quantified : RelCalc.RawQuery Nat Nat Bool (fun _ => Nat) :=
  ⟨.exists bound .top, []⟩

/- Its nonempty context requires the missing sort. -/
private def boundContext : Heading Nat Bool :=
  VariableContext.heading
    (FreshNames.assign Tests.Freshness.fresh ∅ quantified.variablesList)
    quantified.variablesList {bound}

/- The unused factor remains in syntax and evaluation. -/
example : headingView boundContext = [(1, true)] ∧
    Eval.encodeRelation
      (Eval.evaluate (((domainProductRaw emptySchema [⟨false, 7⟩]
        boundContext).toRAExpr? emptySchema).get (by decide))
          emptyDatabase).2 = ∅ := by decide

/- Function payloads need no carrier equality. -/
example : (match unaryDomainRaw (δ := fun _ => Nat → Nat)
      emptySchema [⟨false, fun n => n + 1⟩] 2 false with
    | .union (.singleton a c) (.empty _) => (a, c.sort, c.value 8)
    | _ => (0, true, 0)) = (2, false, 9) := by decide

end ReverseDomainTests

------------------------------------------------------------
-- Empty Sort Universe
------------------------------------------------------------

namespace ReverseEmptySortTests

/- Natural relation names retain ordinary equality. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- Natural attributes retain ordinary equality. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- There are no syntactic sorts to interpret. -/
local instance : Sorts Empty where
  decEq := inferInstance

/- An empty sort family needs no domain dictionary. -/
local instance : Interpretation (fun _ : Empty => Nat) where
  domain s := nomatch s

/- The vocabulary and all headings are empty. -/
private def schema : Schema Nat Nat Empty := ⟨∅, fun _ => Heading.empty⟩

/- No stored table is needed for this empty vocabulary. -/
private def database : Instance schema (fun _ => Nat) :=
  fun X => False.elim (Finset.notMem_empty _ X.property)

/- Nullary products compute even without any sort value. -/
example : Eval.encodeRelation
    (Eval.evaluate (((domainProductRaw schema [] Heading.empty).toRAExpr?
      schema).get (by decide))
      database).2 = {∅} := by decide

end ReverseEmptySortTests
