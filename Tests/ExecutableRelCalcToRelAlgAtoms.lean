/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Tests.Support.Freshness
import Theory.Core.FreshNames
import Theory.RelCalc.ToRelAlg

/-!
Atom construction preserves direct values and sorted
variable contexts. Small ordinary-import regressions
observe actual syntax, headings, and payloads.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

open RelAlg RelCalc.AlgebraicAtoms

------------------------------------------------------------
-- Generic Construction And Typing
------------------------------------------------------------

section

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α] {δ : ι → Type}
variable (Γ : Schema Rel α ι)
variable (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)

/- Whole equality queries type without interpretation. -/
example (t u : RelCalc.Term ι δ) (out : List (α × SortedVar ι))
    (H : Heading α ι)
    (h : (⟨.eq t u, out⟩ : RelCalc.RawQuery Rel α ι δ).HasHeading Γ H) :
    ((⟨.eq t u, out⟩ : RelCalc.RawQuery Rel α ι δ).toRelAlg
      Γ fresh).HasHeading Γ H :=
  RelCalc.RawQuery.toRelAlg_hasHeading _ fresh hFresh h

/- Whole relation queries also accept arbitrary carriers. -/
example (X : Rel) (args : List (α × RelCalc.Term ι δ))
    (out : List (α × SortedVar ι)) (H : Heading α ι)
    (h : (⟨.rel X args, out⟩ : RelCalc.RawQuery Rel α ι δ).HasHeading Γ H) :
    ((⟨.rel X args, out⟩ : RelCalc.RawQuery Rel α ι δ).toRelAlg
      Γ fresh).HasHeading Γ H :=
  RelCalc.RawQuery.toRelAlg_hasHeading _ fresh hFresh h

variable [Interpretation δ]

/- The certificate recovers the matching assignment. -/
private theorem translated_sat (q : RelCalc.Query Γ δ)
    (I : Instance Γ δ) (σ : Assignment δ)
    (v : SortedTuple q.heading δ)
    (hMatches : VariableContext.OutputMatches q.raw.output σ v)
    (hMem : v ∈ (⟨q.raw.toRelAlg Γ fresh, q.heading,
      q.raw.toRelAlg_hasHeading fresh hFresh q.hasHeading⟩ :
        RAExpr Γ δ).eval I) : q.raw.body.SatIn (q.adom I) I σ := by
  let e : RAExpr Γ δ := ⟨q.raw.toRelAlg Γ fresh, q.heading,
    q.raw.toRelAlg_hasHeading fresh hFresh q.hasHeading⟩
  have hView : q.toRelAlg fresh hFresh = e := RAExpr.ext rfl
  have hEqual := QueryDenotation.eval_eq
    (q.toRelAlg_correct fresh hFresh) I
  rw [hView] at hEqual
  have hEval : e.eval I = q.answer I := eq_of_heq (Sigma.mk.inj hEqual).2
  have hSource : v ∈ q.answer I := hEval ▸ hMem
  obtain ⟨σ', hSat, hMatches'⟩ :=
    (q.adomSat_iff_outputMatches I v).mp ((q.mem_answer I v).mp hSource)
  apply (q.raw.body.satIn_congr (q.adom I) I ?_).mp hSat
  intro x hx
  rw [← q.hasHeading.freeVars] at hx
  obtain ⟨⟨a, y⟩, hPair, hEq⟩ :=
    List.mem_map.mp (List.mem_toFinset.mp hx)
  change y = x at hEq
  subst y
  have hValue :=
    ((VariableContext.outputMatches_iff _ _ _).mp
      hMatches' a x hPair).symm.trans
        ((VariableContext.outputMatches_iff _ _ _).mp hMatches a x hPair)
  exact sigma_mk_injective (Option.some.inj hValue)

/- Equality-query membership certifies equal term values. -/
example (q : RelCalc.Query Γ δ) (t u : RelCalc.Term ι δ)
    (hBody : q.raw.body = .eq t u)
    (I : Instance Γ δ) (σ : Assignment δ)
    (v : SortedTuple q.heading δ)
    (hMatches : VariableContext.OutputMatches q.raw.output σ v)
    (hMem : v ∈ (⟨q.raw.toRelAlg Γ fresh, q.heading,
      q.raw.toRelAlg_hasHeading fresh hFresh q.hasHeading⟩ :
        RAExpr Γ δ).eval I) : t.value σ = u.value σ := by
  have hSat := translated_sat Γ fresh hFresh q I σ v hMatches hMem
  rw [hBody, RelCalc.RawFormula.satIn_iff,
    RelCalc.RawFormula.sat_eq] at hSat
  exact hSat.2

/- A matching result satisfies its relation query. -/
example (q : RelCalc.Query Γ δ) (X : Rel)
    (args : List (α × RelCalc.Term ι δ))
    (hBody : q.raw.body = .rel X args)
    (I : Instance Γ δ) (σ : Assignment δ)
    (v : SortedTuple q.heading δ)
    (hMatches : VariableContext.OutputMatches q.raw.output σ v)
    (hMem : v ∈ (⟨q.raw.toRelAlg Γ fresh, q.heading,
      q.raw.toRelAlg_hasHeading fresh hFresh q.hasHeading⟩ :
        RAExpr Γ δ).eval I) :
    (RelCalc.RawFormula.rel X args).SatIn (q.adom I) I σ := by
  rw [← hBody]
  exact translated_sat Γ fresh hFresh q I σ v hMatches hMem

end

------------------------------------------------------------
-- Small Kernel Examples
------------------------------------------------------------

namespace ReverseAtomTests

/- Relation names use ordinary natural-number equality. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- Attribute names support ordered fresh allocation. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Two nominal sorts share their underlying carrier. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- The first relation compares two same-sort columns. -/
private def pairHeading : Heading Nat Bool := ⟨{0, 1}, fun _ => false⟩

/- Another relation reuses column zero at another sort. -/
private def schema : Schema Nat Nat Bool where
  relations := {0, 1, 2, 3}
  headingOf X := match X.val with
    | 0 => pairHeading
    | 1 => Heading.singleton 0 true
    | _ => Heading.empty

/- The first variable has a first-sort identity. -/
private def x : SortedVar Bool := ⟨0, false⟩

/- A second variable shares the first syntactic sort. -/
private def y : SortedVar Bool := ⟨1, false⟩

/- A second-sort variable retains the same numeric name. -/
private def z : SortedVar Bool := ⟨0, true⟩

/- Allocation reserves all schema names before variables. -/
private def allocated : List (SortedVar Bool) := [x, y, z]

/- One supplied map assigns the chosen context names. -/
private abbrev nameMap : SortedVar Bool → Nat :=
  FreshNames.assign Tests.Freshness.fresh {0, 1} allocated

/- Closed construction copies function payloads directly. -/
example : (match equalityRaw (δ := fun _ => Nat → Nat)
      schema [] nameMap allocated (Tests.Freshness.fresh ∅)
      (.const ⟨false, fun n => n + 1⟩)
      (.const ⟨false, fun n => n + 3⟩) with
    | .project A (.select (.equalConst a d) (.singleton b c)) =>
        decide (A = ∅) && decide (a = 1) && decide (d.sort = false) &&
          decide (d.value 2 = 5) && decide (b = 1) &&
          decide (c.sort = false) && decide (c.value 2 = 3)
    | _ => false) = true := by decide

/- A repeated argument compares both schema coordinates. -/
private def repeatedArgs : List (Nat × RelCalc.Term Bool (fun _ => Nat)) :=
  [(0, .var x), (1, .var x)]

/- Every argument condition survives recursive traversal. -/
example : (match argumentConditions nameMap
      repeatedArgs with
    | .conj (.equalAttrs a b) (.conj (.equalAttrs c d) .top) =>
        some (a, b, c, d)
    | _ => none) = some (0, 2, 1, 2) := by decide

/- The executable heading checker observes exact columns. -/
example : ((relationRaw schema [] nameMap allocated 0
    repeatedArgs).heading? schema).map
      (fun H => (H.attrs, Heading.lookup H 2)) =
      some ({2}, some false) := by decide

end ReverseAtomTests
