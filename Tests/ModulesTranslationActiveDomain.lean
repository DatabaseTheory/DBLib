/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.Core.AssignmentsAndTuples
import Theory.RelCalc.AdomSemantics

/-!
Ordinary clients of fixed whole-query active domains.
Membership includes all stored cells and query constants,
retains syntactic sorts, and constrains answer tuples.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Whole Instances and Query Constants
------------------------------------------------------------

section

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Every stored cell contributes, for any source query. -/
example (q : RelCalc.Query Γ δ) (I : Instance Γ δ)
    (X : Γ.relations) (u : SortedTuple (Γ.headingOf X) δ)
    (hu : u ∈ I X) (b : Γ.attrs X) :
    u b ∈ q.adom I (Γ.sort X b) :=
  (q.mem_adom I _ _).mpr (Or.inr ⟨X, u, hu, b, rfl⟩)

/- Empty schemas and constant lists supply no values. -/
example (q : RelCalc.Query Γ δ) (hSchema : Γ.relations = ∅)
    (hConstants : q.raw.body.constants = [])
    (I : Instance Γ δ) (s : ι) (d : δ s) : d ∉ q.adom I s := by
  intro hMem
  rcases (q.mem_adom I s d).mp hMem with h | h
  · rw [hConstants] at h
    exact List.not_mem_nil h
  · obtain ⟨X, _⟩ := h
    have hAbsent : ∀ X : Rel, X ∉ Γ.relations := by
      rw [hSchema]
      exact Finset.notMem_empty
    exact hAbsent X.val X.property

/- Constants anywhere in the query give active values. -/
example (q : RelCalc.Query Γ δ) (I : Instance Γ δ)
    (s : ι) (d : δ s)
    (hConstant : (⟨s, d⟩ : DataValue δ) ∈ q.raw.body.constants) :
    d ∈ q.adom I s :=
  (q.mem_adom I s d).mpr (Or.inl hConstant)

/- An empty context imposes no active-range restriction. -/
example (I : Instance Γ δ) (q : RelCalc.Query Γ δ)
    (σ : Assignment δ)
    (t : SortedTuple (Heading.empty : Heading α ι) δ) :
    (∀ x ∈ ([] : List (α × SortedVar ι)).map Prod.snd,
      σ x ∈ q.adom I x.sort) ↔
      ∀ a : (Heading.empty : Heading α ι).attrs,
        t a ∈ q.adom I (Heading.empty.sort a) := by
  have hMatches : VariableContext.OutputMatches [] σ t := by
    rw [VariableContext.outputMatches_iff]
    exact fun _ _ h => False.elim (List.not_mem_nil h)
  exact VariableContext.OutputMatches.range_iff rfl hMatches (q.adom I)

/- An empty output component rules out an answer tuple. -/
example (q : RelCalc.Query Γ δ) (b : q.heading.attrs)
    (I : Instance Γ δ) (hEmpty : q.adom I (q.heading.sort b) = ∅)
    (t : SortedTuple q.heading δ) : t ∉ q.answer I := by
  intro hMem
  have hValue := ((q.mem_answer I t).mp hMem).mem_adom b
  rw [hEmpty] at hValue
  exact hValue

end

------------------------------------------------------------
-- Shared Carriers Preserve Syntactic Sorts
------------------------------------------------------------

section

variable {Rel α : Type} [RelationNames Rel] [Attributes α]

/- Boolean tags denote distinct syntactic sorts. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- Both sorts deliberately share one carrier and default. -/
local instance : Domain Nat where
  inhabited := inferInstance
  decEq := inferInstance

/- A shared carrier does not identify the syntactic tags. -/
local instance : Interpretation (fun _ : Bool => Nat) where
  domain := fun _ => inferInstance

/- A constant of one sort cannot populate the other. -/
example {Γ : Schema Rel α Bool} (q : RelCalc.Query Γ (fun _ => Nat))
    (hSchema : Γ.relations = ∅)
    (hConstants : q.raw.body.constants = [⟨false, 7⟩])
    (I : Instance Γ (fun _ => Nat)) (d : Nat) : d ∉ q.adom I true := by
  intro hMem
  rcases (q.mem_adom I true d).mp hMem with h | h
  · rw [hConstants] at h
    have hTagged := List.mem_singleton.mp h
    have hSort : true = false := congrArg DataValue.sort hTagged
    cases hSort
  · obtain ⟨X, _⟩ := h
    have hAbsent : ∀ X : Rel, X ∉ Γ.relations := by
      rw [hSchema]
      exact Finset.notMem_empty
    exact hAbsent X.val X.property

end
