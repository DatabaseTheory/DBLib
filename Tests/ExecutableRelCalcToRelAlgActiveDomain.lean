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

/-!
Ordinary-import domain construction tests.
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

/- Relation-local sorts differ at the same column name. -/
private def schema : Schema Nat Nat Bool where
  relations := {1, 0}
  headingOf X := Heading.singleton 0 (X.val = 1)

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

/- The empty vocabulary contains no stored cells. -/
private def emptySchema : Schema Nat Nat Bool :=
  ⟨∅, fun _ => Heading.empty⟩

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

/- The unused factor remains in syntax. -/
example : headingView boundContext = [(1, true)] := by decide

/- Function payloads need no carrier equality. -/
example : (match unaryDomainRaw (δ := fun _ => Nat → Nat)
      emptySchema [⟨false, fun n => n + 1⟩] 2 false with
    | .union (.singleton a c) (.empty _) => (a, c.sort, c.value 8)
    | _ => (0, true, 0)) = (2, false, 9) := by decide

end ReverseDomainTests
