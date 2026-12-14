/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Tests.Support.Freshness
import Theory.Core.FreshNames
import Theory.RelCalc.ToRelAlg
import Executable.RelAlg.Evaluation

/-!
Padding checks observe named columns and decoded values.
The fixed domain guards both old and added variables,
including unused binders and empty contexts.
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
variable {Γ : Schema Rel α ι}

/- Quantified query typing covers padding and projection. -/
example (x : SortedVar ι) (φ : RelCalc.RawFormula Rel α ι δ)
    (out : List (α × SortedVar ι)) (H : Heading α ι)
    (h : (⟨.exists x φ, out⟩ : RelCalc.RawQuery Rel α ι δ).HasHeading Γ H)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A) :
    ((⟨.exists x φ, out⟩ : RelCalc.RawQuery Rel α ι δ).toRelAlg
      Γ fresh).HasHeading Γ H :=
  RelCalc.RawQuery.toRelAlg_hasHeading _ fresh hFresh h

variable [Interpretation δ]

/- Failed output guards exclude translated tuples. -/
example (q : RelCalc.Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (I : Instance Γ δ) (σ : Assignment δ)
    (t : SortedTuple q.heading δ)
    (hMatches : VariableContext.OutputMatches q.raw.output σ t)
    (x : SortedVar ι) (hx : x ∈ q.raw.output.map Prod.snd)
    (hOutside : σ x ∉ q.adom I x.sort) :
    t ∉ (⟨q.raw.toRelAlg Γ fresh, q.heading,
      q.raw.toRelAlg_hasHeading fresh hFresh q.hasHeading⟩ :
        RAExpr Γ δ).eval I := by
  let e : RAExpr Γ δ := ⟨q.raw.toRelAlg Γ fresh, q.heading,
    q.raw.toRelAlg_hasHeading fresh hFresh q.hasHeading⟩
  have hView : q.toRelAlg fresh hFresh = e := RAExpr.ext rfl
  have hEqual := QueryDenotation.eval_eq
    (q.toRelAlg_correct fresh hFresh) I
  rw [hView] at hEqual
  have hEval : e.eval I = q.answer I := eq_of_heq (Sigma.mk.inj hEqual).2
  intro hMem
  have hSource : t ∈ q.answer I := hEval ▸ hMem
  have hRange := ((q.mem_answer I t).mp hSource).mem_adom
  exact hOutside ((VariableContext.OutputMatches.range_iff
    q.hasHeading.attrs hMatches (q.adom I)).mpr hRange x hx)

end

------------------------------------------------------------
-- Computed Context Extensions
------------------------------------------------------------

namespace ReversePaddingTests

/- Relation names use natural-number equality. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- Attribute names support explicit fresh allocation. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Syntactic sorts retain their full Boolean identity. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- Both sorts have ordinary natural-number payloads. -/
local instance : Interpretation (fun _ : Bool => Nat) where
  domain _ := { inhabited := inferInstance, decEq := inferInstance }

attribute [local instance] DataValue.decEq

/- The source variable inhabits the first sort. -/
private def x : SortedVar Bool := ⟨0, false⟩

/- The unused target variable has the same name. -/
private def y : SortedVar Bool := ⟨0, true⟩

/- One fixed list allocates both sorted identities. -/
private def allocated : List (SortedVar Bool) := [x, y]

/- One supplied map identifies both context columns. -/
private abbrev nameMap : SortedVar Bool → Nat :=
  FreshNames.assign Tests.Freshness.fresh ∅ allocated

/- Source and target share a fixed empty vocabulary. -/
private def schema : Schema Nat Nat Bool := ⟨∅, fun _ => Heading.empty⟩

/- Empty metadata needs no relation payloads. -/
private def database : Instance schema (fun _ => Nat) :=
  fun X => False.elim (Finset.notMem_empty _ X.property)

/- Whole-query constants provide both target domains. -/
private def constants : List (DataValue (fun _ : Bool => Nat)) :=
  [⟨false, 3⟩, ⟨true, 5⟩, ⟨true, 7⟩]

/- The source exposes the allocated first-sort column. -/
private def source : RawRAExpr Nat Nat Bool (fun _ => Nat) :=
  .singleton 1 ⟨false, 3⟩

/- Its ordinary checker verifies the computed context. -/
private theorem source_wf :
    source.HasHeading schema
      (VariableContext.heading nameMap allocated {x}) := by
  obtain ⟨hSame⟩ := (Heading.same?_isSome_iff
    (Heading.singleton 1 false)
    (VariableContext.heading nameMap allocated {x})).mp (by decide)
  exact hSame.eq ▸ RawRAExpr.HasHeading.singleton 1 ⟨false, 3⟩

/- Checked padding computes its larger target heading. -/
private def padded : RAExpr schema (fun _ => Nat) :=
  ((padRaw schema constants
    (VariableContext.heading nameMap allocated {x, y}) source).toRAExpr?
      schema).get (by decide)

/- Stored and recomputed headings expose the new column. -/
example : padded.heading.attrs = {1, 2} ∧
    Heading.lookup padded.heading 1 = some false ∧
    Heading.lookup padded.heading 2 = some true ∧
    (padded.raw.heading? schema).map (fun H => H.attrs) = some {1, 2} := by
  decide

/- Joining adds each value of the previously unused sort. -/
example : Eval.encodeRelation (Eval.evaluate padded database).2 =
    {{(1, ⟨false, 3⟩), (2, ⟨true, 5⟩)},
      {(1, ⟨false, 3⟩), (2, ⟨true, 7⟩)}} := by decide

/- A missing unused-binder domain removes all results. -/
example : Eval.evalRaw
    (padRaw schema [⟨false, 3⟩]
      (VariableContext.heading nameMap allocated {x, y}) source)
        database = ∅ := by
  decide

/- Already-present variables also obey the fixed domain. -/
example : Eval.evalRaw
    (padRaw schema [⟨false, 4⟩, ⟨true, 5⟩]
      (VariableContext.heading nameMap allocated {x, y}) source)
        database = ∅ := by
  decide

/- Same-context padding preserves exactly active values. -/
example : Eval.evalRaw
    (padRaw schema constants
      (VariableContext.heading nameMap allocated {x})
      source) database = {{(1, ⟨false, 3⟩)}} := by decide

/- Nullary truth persists when every domain is empty. -/
example : Eval.evalRaw
    (padRaw schema [] (VariableContext.heading nameMap allocated ∅) .top)
      database = {∅} := by decide

/- Nullary falsehood remains empty after padding. -/
example : Eval.evalRaw
    (padRaw schema [] (VariableContext.heading nameMap allocated ∅)
      (.empty Heading.empty)) database = ∅ := by decide

end ReversePaddingTests
