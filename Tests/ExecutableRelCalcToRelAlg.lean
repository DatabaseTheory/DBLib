/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Tests.Support.Freshness
import Theory.RelCalc.ToRelAlg
import Theory.RelAlg.Syntax

/-!
Raw reverse translation computes through ordinary imports.
These checks inspect complete syntax and heading fields;
semantic and checked-query regressions follow separately.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

open RelAlg RelCalc.ToRelAlg

------------------------------------------------------------
-- Generic Typing
------------------------------------------------------------

section

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α] {δ : ι → Type}

/- Raw translation typing needs no interpretation. -/
example (q : RelCalc.RawQuery Rel α ι δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    {Γ : Schema Rel α ι} {H : Heading α ι} (h : q.HasHeading Γ H) :
    (q.toRelAlg Γ fresh).HasHeading Γ H :=
  q.toRelAlg_hasHeading fresh hFresh h

/- Checked sources supply evidence without executing it. -/
example {Γ : Schema Rel α ι} (q : RelCalc.Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A) :
    (q.raw.toRelAlg Γ fresh).HasHeading Γ q.heading :=
  q.raw.toRelAlg_hasHeading fresh hFresh q.hasHeading

end

------------------------------------------------------------
-- Full Syntax Observations
------------------------------------------------------------

namespace ReverseCompilerTests

/- Natural relation names have ordinary equality. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- Natural attributes support ordered finite listings. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Boolean tags distinguish same-named variables. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- The empty vocabulary contributes no domain values. -/
private def schema : Schema Nat Nat Bool :=
  ⟨∅, fun _ => Heading.empty⟩

/- A nullary relation supplies syntax without any sort. -/
private def nullarySchema : Schema Nat Nat Bool :=
  ⟨{0}, fun _ => Heading.empty⟩

/- One variable has the first Boolean sort. -/
private def x : SortedVar Bool := ⟨0, false⟩

/- The same name at a different sort remains distinct. -/
private def y : SortedVar Bool := ⟨0, true⟩

/- Finite syntax views inspect every condition field. -/
private inductive ConditionView where
  | top
  | bot
  | attrs (left right : Nat)
  | value (attr : Nat) (sort : Bool) (payload : Nat)
  | neg (body : ConditionView)
  | conj (left right : ConditionView)
  | disj (left right : ConditionView)
  deriving DecidableEq

/- Algebra views preserve all constructor arguments. -/
private inductive SyntaxView where
  | relation (name : Nat)
  | empty (columns : List (Nat × Bool))
  | top
  | singleton (attr : Nat) (sort : Bool) (value : Nat)
  | select (condition : ConditionView) (body : SyntaxView)
  | project (attrs : List Nat) (body : SyntaxView)
  | join (left right : SyntaxView)
  | rename (source target : Nat) (body : SyntaxView)
  | union (left right : SyntaxView)
  | difference (left right : SyntaxView)
  deriving DecidableEq

/- Observe all columns and their local sort assignments. -/
private def headingView (H : Heading Nat Bool) : List (Nat × Bool) :=
  (Enumeration.elements H.attrs.attach).map fun a => (a.val, H.sort a)

/- Observe every constant payload inside a condition. -/
private def conditionView : Condition Nat Bool (fun _ => Nat) → ConditionView
  | .top => .top
  | .bot => .bot
  | .equalAttrs a b => .attrs a b
  | .equalConst a c => .value a c.sort c.value
  | .neg φ => .neg (conditionView φ)
  | .conj φ ψ => .conj (conditionView φ) (conditionView ψ)
  | .disj φ ψ => .disj (conditionView φ) (conditionView ψ)

/- Traverse every field of the generated raw expression. -/
private def syntaxView : RawRAExpr Nat Nat Bool (fun _ => Nat) → SyntaxView
  | .relation X => .relation X
  | .empty H => .empty (headingView H)
  | .top => .top
  | .singleton a c => .singleton a c.sort c.value
  | .select φ e => .select (conditionView φ) (syntaxView e)
  | .project A e => .project (Enumeration.elements A) (syntaxView e)
  | .join e f => .join (syntaxView e) (syntaxView f)
  | .rename a b e => .rename a b (syntaxView e)
  | .union e f => .union (syntaxView e) (syntaxView f)
  | .difference e f => .difference (syntaxView e) (syntaxView f)

/- One allocated variable has an empty unary domain. -/
private def box : SyntaxView := .join (.empty [(1, false)]) .top

/- Nullary truth survives the complete output packaging. -/
example : syntaxView ((RelCalc.RawQuery.mk .top []).toRelAlg
    schema Tests.Freshness.fresh) =
    .project [] (.select .top (.join .top .top)) := by
  decide

/- Nullary falsehood remains distinct after packaging. -/
example : syntaxView ((RelCalc.RawQuery.mk .bot []).toRelAlg
    schema Tests.Freshness.fresh) =
      .project [] (.select .top (.join .top (.empty []))) := by decide

/- Equality copies a full direct payload into selection. -/
example : syntaxView (compileFormula schema [] Tests.Freshness.fresh ∅ [x]
    (.eq (.var x) (.const ⟨false, 7⟩))) =
      .select (.value 1 false 7) box := by decide

/- Relation syntax follows the existing schema branch. -/
example : syntaxView (compileFormula nullarySchema [] Tests.Freshness.fresh ∅ []
    (.rel 0 [])) = .project [] (.select .top (.join (.relation 0) .top)) := by
  decide

/- Missing relations use a total empty-context fallback. -/
example : syntaxView (compileFormula schema [] Tests.Freshness.fresh ∅ [x]
    (.rel 9 [(0, .var x)])) = .empty [(1, false)] := by decide

/- Negation retains the free-variable domain product. -/
example : syntaxView (compileFormula schema [] Tests.Freshness.fresh ∅ [x]
    (.neg (.eq (.var x) (.var x)))) =
      .difference box (.select (.attrs 1 1) box) := by decide

/- Conjunction pads both branches before their join. -/
example : syntaxView (compileFormula schema [] Tests.Freshness.fresh ∅ []
    (.conj .top .bot)) =
      .join (.join .top .top) (.join (.empty []) .top) := by decide

/- Disjunction similarly aligns branches before union. -/
example : syntaxView (compileFormula schema [] Tests.Freshness.fresh ∅ []
    (.disj .top .bot)) =
      .union (.join .top .top) (.join (.empty []) .top) := by decide

/- Implication complements the padded antecedent. -/
example : syntaxView (compileFormula schema [] Tests.Freshness.fresh ∅ []
    (.implies .top .bot)) =
      .union (.difference .top (.join .top .top))
        (.join (.empty []) .top) := by decide

/- An unused existential still adds its domain factor. -/
example : syntaxView (compileFormula schema [] Tests.Freshness.fresh ∅ [x]
    (.exists x .top)) = .project [] (.join .top box) := by decide

/- Universals complement the violating witnesses. -/
example : syntaxView (compileFormula schema [] Tests.Freshness.fresh ∅ [x]
    (.forall x .top)) =
      .difference .top (.project [] (.difference box (.join .top box))) := by
  decide

/- Distinct output names may alias one variable. -/
private def aliased : RelCalc.RawQuery Nat Nat Bool (fun _ => Nat) :=
  ⟨.eq (.var x) (.const ⟨false, 7⟩), [(9, x), (3, x)]⟩

/- The actual translated heading contains both aliases. -/
example : ((aliased.toRelAlg schema Tests.Freshness.fresh).heading? schema).map
    headingView = some [(3, false), (9, false)] := by decide

/- Shadowing binds only the matching sorted identity. -/
private def shadowed : RelCalc.RawQuery Nat Nat Bool (fun _ => Nat) :=
  ⟨.forall x (.exists x (.eq (.var y) (.const ⟨true, 9⟩))), [(8, y)]⟩

/- Nested binders preserve the other sort's output type. -/
example : ((shadowed.toRelAlg schema Tests.Freshness.fresh).heading? schema).map
    headingView = some [(8, true)] := by decide

/- Invalid duplicate labels have deterministic data. -/
private def malformed : RelCalc.RawQuery Nat Nat Bool (fun _ => Nat) :=
  ⟨.top, [(5, x), (5, y)]⟩

/- Malformed syntax computes without typing evidence. -/
example : (match malformed.toRelAlg schema Tests.Freshness.fresh with
    | .project A (.select φ _) =>
      (Enumeration.elements A, conditionView φ)
    | _ => ([], .bot)) =
      ([5], .conj (.attrs 5 6) (.conj (.attrs 5 7) .top)) ∧
    headingView (VariableContext.outputHeading malformed.output) =
      [(5, false)] := by decide

/- Carrier functions need no interpretation dictionary. -/
private def functions : RelCalc.RawQuery Nat Nat Bool (fun _ => Nat → Nat) :=
  ⟨.eq (.const ⟨false, fun n => n + 1⟩)
    (.const ⟨false, fun n => n + 2⟩), []⟩

/- Complete translation retains uncomparable payloads. -/
example : (match functions.toRelAlg schema Tests.Freshness.fresh with
    | .project _ (.select _ (.join _
        (.project _ (.select (.equalConst _ d) (.singleton _ c))))) =>
      (c.sort, c.value 8, d.sort, d.value 8)
    | _ => (true, 0, true, 0)) = (false, 9, false, 10) := by decide

end ReverseCompilerTests

------------------------------------------------------------
-- Empty Sort Universe
------------------------------------------------------------

namespace ReverseEmptyCompilerTests

/- Empty vocabularies still permit natural naming. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- The fresh operation uses natural attributes. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Nullary syntax permits an empty sort type. -/
local instance : Sorts Empty where
  decEq := inferInstance

/- There are no schema columns or interpreted payloads. -/
private def schema : Schema Nat Nat Empty :=
  ⟨∅, fun _ => Heading.empty⟩

/- Raw truth requires no invented sort or default value. -/
example : (match (RelCalc.RawQuery.mk (δ := Empty.elim) .top []).toRelAlg
      schema Tests.Freshness.fresh with
    | .project A (.select .top (.join .top .top)) => decide (A = ∅)
    | _ => false) = true := by decide

end ReverseEmptyCompilerTests
