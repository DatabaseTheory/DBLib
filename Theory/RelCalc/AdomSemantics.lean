/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.Core.AssignmentsAndTuples
public import Theory.RelCalc.Satisfaction
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Range

/-!
Active domains contain the constants of the whole query
and all values of the instance, retaining their sorts.
They remain fixed when interpreting subformulas.

Satisfying output tuples form a finite set because every
output value lies in a finite domain. The answer is the
finite relation specified by that satisfaction predicate.

Key declarations:

* `RelCalc.Query.adom`
* `RelCalc.Query.AdomSat`
* `RelCalc.Query.answer`
-/

noncomputable section

------------------------------------------------------------
-- Active Domains
------------------------------------------------------------

namespace RelCalc.Query

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Every stored value has a relation, tuple, and column. -/
private abbrev ValuePosition (I : Instance Γ δ) : Type :=
  Σ X : Γ.relations, (I X) × (Γ.attrs X)

/- Read the tagged value at a position in an instance. -/
private def valueAt (I : Instance Γ δ)
    (p : ValuePosition I) : DataValue δ :=
  ⟨Γ.sort p.1 p.2.2, p.2.1.val p.2.2⟩

/- The instance contributes all its stored values. -/
private def instanceValues (I : Instance Γ δ) : Set (DataValue δ) :=
  Set.range (valueAt I)

/- An instance has only finitely many value positions. -/
private theorem finite_instanceValues (I : Instance Γ δ) :
    (instanceValues I).Finite := by
  classical
  letI (X : Γ.relations) : Fintype ((I X) × (Γ.attrs X)) := inferInstance
  letI : Fintype (ValuePosition I) := inferInstance
  exact Set.finite_range (valueAt I)

/- Describe a value position without its packaging. -/
private theorem mem_instanceValues (I : Instance Γ δ)
    (v : DataValue δ) :
    v ∈ instanceValues I ↔
      ∃ X : Γ.relations, ∃ t ∈ I X, ∃ a : Γ.attrs X,
        v = ⟨Γ.sort X a, t a⟩ := by
  constructor
  · rintro ⟨⟨X, t, a⟩, h⟩
    exact ⟨X, t.val, t.property, a, h.symm⟩
  · rintro ⟨X, t, ht, a, h⟩
    exact ⟨⟨X, ⟨t, ht⟩, a⟩, h.symm⟩

/--
Values of sort `s` in the instance or query constants.
The whole query contributes constants, under all binders.
-/
public def adom (q : Query Γ δ) (I : Instance Γ δ)
    (s : ι) : Set (δ s) :=
  {d | (⟨s, d⟩ : DataValue δ) ∈
    {v | v ∈ q.raw.body.constants} ∪ instanceValues I}

/-- Active values come from constants or stored tuples. -/
public theorem mem_adom (q : Query Γ δ) (I : Instance Γ δ)
    (s : ι) (d : δ s) :
    d ∈ q.adom I s ↔
      (⟨s, d⟩ : DataValue δ) ∈ q.raw.body.constants ∨
        ∃ X : Γ.relations, ∃ t ∈ I X, ∃ a : Γ.attrs X,
          (⟨s, d⟩ : DataValue δ) = ⟨Γ.sort X a, t a⟩ := by
  change _ ∈ ({v | v ∈ q.raw.body.constants} ∪ instanceValues I) ↔ _
  rw [Set.mem_union, mem_instanceValues]
  rfl

/-- Every sort's active domain is finite. -/
public theorem finite_adom (q : Query Γ δ) (I : Instance Γ δ)
    (s : ι) : (q.adom I s).Finite := by
  have h := q.raw.body.constants.finite_toSet.union (finite_instanceValues I)
  exact h.preimage (fun _ _ _ _ hEq => sigma_mk_injective hEq)

end RelCalc.Query

------------------------------------------------------------
-- Active-Domain Answers
------------------------------------------------------------

namespace RelCalc.Query

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/--
A tuple satisfies the query when an assignment realizes
its outputs and satisfies its body in the active domains.
Repeated output variables must have identical values.
-/
public def AdomSat (q : Query Γ δ) (I : Instance Γ δ)
    (t : SortedTuple q.heading δ) : Prop :=
  ∃ σ : Assignment δ,
    q.raw.body.SatIn (q.adom I) I σ ∧
      ∀ a : q.heading.attrs,
        (⟨q.heading.sort a, t a⟩ : DataValue δ) =
          ⟨(q.output a).sort, σ (q.output a)⟩

/-- Characterize satisfying tuples by an assignment. -/
public theorem adomSat_iff (q : Query Γ δ) (I : Instance Γ δ)
    (t : SortedTuple q.heading δ) :
    q.AdomSat I t ↔
      ∃ σ : Assignment δ,
        q.raw.body.SatIn (q.adom I) I σ ∧
          ∀ a : q.heading.attrs,
            (⟨q.heading.sort a, t a⟩ : DataValue δ) =
              ⟨(q.output a).sort, σ (q.output a)⟩ :=
  Iff.rfl

/-- Every satisfying tuple uses only active values. -/
public theorem AdomSat.mem_adom {q : Query Γ δ}
    {I : Instance Γ δ} {t : SortedTuple q.heading δ}
    (h : q.AdomSat I t) (a : q.heading.attrs) :
    t a ∈ q.adom I (q.heading.sort a) := by
  rcases h with ⟨σ, hSat, hOutput⟩
  have hx : q.output a ∈ q.raw.body.freeVars :=
    (q.mem_freeVars_iff (q.output a)).mpr ⟨a, rfl⟩
  have hd := (RawFormula.satIn_iff _ _ _ _).mp hSat |>.1 _ hx
  change (⟨q.heading.sort a, t a⟩ : DataValue δ) ∈
    {v | v ∈ q.raw.body.constants} ∪ instanceValues I
  rw [hOutput a]
  exact hd

/-- Only finitely many tuples satisfy a query. -/
public theorem finite_adomSat (q : Query Γ δ) (I : Instance Γ δ) :
    {t | q.AdomSat I t}.Finite := by
  apply (Set.Finite.pi' (fun a : q.heading.attrs =>
    q.finite_adom I (q.heading.sort a))).subset
  intro t ht a
  exact ht.mem_adom a

/-- The finite relation of active-domain answers. -/
public def answer (q : Query Γ δ) (I : Instance Γ δ) :
    SortedRelation q.heading δ :=
  (q.finite_adomSat I).toFinset

/-- Answer membership is active-domain satisfaction. -/
public theorem mem_answer (q : Query Γ δ) (I : Instance Γ δ)
    (t : SortedTuple q.heading δ) :
    t ∈ q.answer I ↔ q.AdomSat I t :=
  Set.Finite.mem_toFinset (q.finite_adomSat I)

end RelCalc.Query

------------------------------------------------------------
-- Calculus Answers
------------------------------------------------------------

namespace RelCalc.Query

open VariableContext

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/-- Calculus output satisfaction uses named matching. -/
public theorem adomSat_iff_outputMatches (q : RelCalc.Query Γ δ)
    (I : Instance Γ δ) (t : SortedTuple q.heading δ) :
    q.AdomSat I t ↔
      ∃ σ, q.raw.body.SatIn (q.adom I) I σ ∧
        OutputMatches q.raw.output σ t := by
  rw [RelCalc.Query.adomSat_iff]
  constructor
  · rintro ⟨σ, hSat, hOutput⟩
    refine ⟨σ, hSat, ?_⟩
    apply (outputMatches_iff _ _ _).mpr
    intro a x hPair
    obtain ⟨ha, _⟩ := q.hasHeading.sorts a x hPair
    have hEq : x = q.output ⟨a, ha⟩ :=
      congrArg Prod.snd
        (List.inj_on_of_nodup_map q.hasHeading.distinct
          hPair (q.output_mem ⟨a, ha⟩) rfl)
    rw [SortedTuple.value?_of_mem t a ha]
    exact congrArg some ((hOutput ⟨a, ha⟩).trans
      (congrArg (fun y => (⟨y.sort, σ y⟩ : DataValue δ)) hEq).symm)
  · rintro ⟨σ, hSat, hMatches⟩
    refine ⟨σ, hSat, ?_⟩
    intro a
    have hValue := (outputMatches_iff _ _ _).mp hMatches
      a.val (q.output a) (q.output_mem a)
    rw [SortedTuple.value?_of_mem t a.val a.property] at hValue
    exact Option.some.inj hValue

/--
Body satisfaction determines answers when matching tuples
lie in the active domains and admit output assignments.
Realizability permits repeated output variables while
excluding tuples whose aliased columns disagree.
-/
public theorem answer_eq_of_sat (q : RelCalc.Query Γ δ)
    (I : Instance Γ δ) (R : SortedRelation q.heading δ)
    (hBody : ∀ σ, q.raw.body.Sat (q.adom I) I σ ↔
      ∃ t ∈ R, OutputMatches q.raw.output σ t)
    (hRange : ∀ t ∈ R, ∀ a,
      t a ∈ q.adom I (q.heading.sort a))
    (hRealize : ∀ t ∈ R, ∃ σ,
      OutputMatches q.raw.output σ t) :
    q.answer I = R := by
  apply Finset.ext
  intro t
  rw [RelCalc.Query.mem_answer, adomSat_iff_outputMatches]
  constructor
  · rintro ⟨σ, hSat, hMatches⟩
    have hTruth := (RelCalc.RawFormula.satIn_iff _ _ _ _).mp hSat |>.2
    obtain ⟨u, hu, hMatchesU⟩ := (hBody σ).mp hTruth
    obtain ⟨v, _, hUnique⟩ := existsUnique_tuple q.raw.output σ q.heading
      q.hasHeading.distinct q.hasHeading.attrs q.hasHeading.sorts
    have hEq : u = t :=
      (hUnique u hMatchesU).trans (hUnique t hMatches).symm
    exact hEq ▸ hu
  · intro ht
    obtain ⟨σ, hMatches⟩ := hRealize t ht
    have hRangeVars := (OutputMatches.range_iff q.hasHeading.attrs
      hMatches (q.adom I)).mpr (hRange t ht)
    refine ⟨σ, ?_, hMatches⟩
    apply (RelCalc.RawFormula.satIn_iff _ _ _ _).mpr
    refine ⟨?_, (hBody σ).mpr ⟨t, ht, hMatches⟩⟩
    intro x hx
    rw [← q.hasHeading.freeVars] at hx
    exact hRangeVars x (List.mem_toFinset.mp hx)

end RelCalc.Query
