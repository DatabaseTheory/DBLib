/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import DBLib.RelAlg.Semantics

/-!
Ordinary-import clients reason about hidden relational
semantics through public characterization theorems.
The examples compose operators and cover missing names,
nullary relations, and distinct sorts sharing a carrier.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Condition Boundaries
------------------------------------------------------------

section

open RelAlg

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/- Missing names do not compare equal to themselves. -/
example (H : Heading α ι) (t : SortedTuple H δ)
    (a : α) (ha : a ∉ H.attrs) :
    ¬Condition.Sat H (.equalAttrs a a) t := by
  have hLookup : SortedTuple.value? t a = none := by
    apply SortedTuple.value?_of_not_mem
    exact ha
  rw [Condition.sat_equalAttrs_iff]
  rintro ⟨v, hValue, _⟩
  rw [hLookup] at hValue
  cases hValue

/- Boolean clauses obey De Morgan's law. -/
example (H : Heading α ι) (t : SortedTuple H δ)
    (φ ψ : Condition α ι δ) :
    Condition.Sat H (.neg (.disj φ ψ)) t ↔
      Condition.Sat H (.conj (.neg φ) (.neg ψ)) t := by
  fail_if_success unfold Condition.Sat
  simp only [Condition.sat_neg_iff, Condition.sat_disj_iff,
    Condition.sat_conj_iff, not_or]

end

section

open RelAlg

variable {α ι D : Type} [Attributes α] [Sorts ι] [Domain D]

/- Every syntactic sort deliberately shares one carrier. -/
local instance : Interpretation (fun _ : ι => D) where
  domain := fun _ => inferInstance

/- Equal payloads do not erase distinct syntactic sorts. -/
example (a : α) (s₁ s₂ : ι) (hSort : s₁ ≠ s₂) (v : D) :
    ¬Condition.Sat (δ := fun _ => D) (Heading.singleton a s₁)
      (.equalConst a ⟨s₂, v⟩)
      (fun _ => v : SortedTuple (Heading.singleton a s₁) (fun _ => D)) := by
  rw [Condition.sat_equalConst_iff]
  have hLookup :
      SortedTuple.value?
        (fun _ => v : SortedTuple (Heading.singleton a s₁) (fun _ => D)) a =
        some (⟨s₁, v⟩ : DataValue (fun _ : ι => D)) := by
    apply SortedTuple.value?_of_mem
    exact Finset.mem_singleton_self a
  intro h
  rw [hLookup] at h
  exact hSort (congrArg DataValue.sort (Option.some.inj h))

end

------------------------------------------------------------
-- Composed Checked Semantics
------------------------------------------------------------

section

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Explicit empty relations contain no tuple. -/
example (H : Heading α ι) (I : Instance Γ δ) (t : SortedTuple H δ) :
    t ∉ (RAExpr.empty H).eval I := by
  rw [RAExpr.eval_empty]
  exact Finset.notMem_empty t

/- Every empty-heading tuple witnesses nullary truth. -/
example (I : Instance Γ δ)
    (t : SortedTuple (Heading.empty : Heading α ι) δ) :
    t ∈ RAExpr.top.eval I := by
  rw [RAExpr.eval_top]
  apply Finset.mem_singleton.mpr
  funext a
  exact False.elim (Finset.notMem_empty a.val a.property)

/- A constant singleton supplies a matching value. -/
example (I : Instance Γ δ) (a : α) (c : Constant ι δ) :
    ∃ t ∈ (RAExpr.singleton a c).eval I,
      Condition.Sat (Heading.singleton a c.sort) (.equalConst a c) t := by
  refine ⟨fun _ => c.value, ?_, ?_⟩
  · rw [RAExpr.eval_singleton]
    exact Finset.mem_singleton_self _
  · erw [Condition.sat_equalConst_iff]
    exact SortedTuple.value?_of_mem _ a (Finset.mem_singleton_self a)

/- Selecting truth from a schema relation preserves it. -/
example (I : Instance Γ δ) (X : Γ.relations) :
    ((RAExpr.relation X).select .top (Condition.wellFormed_top _)).eval I =
      I X := by
  fail_if_success unfold RAExpr.eval
  rw [RAExpr.eval_select, RAExpr.eval_relation]
  fail_if_success unfold FinRelation.select
  apply Finset.ext
  intro t
  exact (FinRelation.mem_select .top (I X) t).trans
    ⟨And.left, fun ht => ⟨ht, Condition.sat_top _ _⟩⟩

/- Projection after selection retains exactly witnesses. -/
example (I : Instance Γ δ) (e : RAExpr Γ δ)
    (φ : Condition α ι δ) (hφ : Condition.WellFormed e.heading φ)
    (A : Finset α) (hA : A ⊆ e.heading.attrs)
    (u : SortedTuple (e.heading.project A hA) δ) :
    u ∈ ((e.select φ hφ).project A hA).eval I ↔
      ∃ t ∈ e.eval I,
        Condition.Sat e.heading φ t ∧ Tuple.project t A hA = u := by
  erw [RAExpr.eval_project, RAExpr.eval_select]
  constructor
  · intro h
    obtain ⟨t, ht, hEq⟩ :=
      (FinRelation.mem_project (FinRelation.select φ (e.eval I)) A hA u).mp h
    obtain ⟨ht, hφt⟩ := (FinRelation.mem_select φ (e.eval I) t).mp ht
    exact ⟨t, ht, hφt, hEq⟩
  · rintro ⟨t, ht, hφt, hEq⟩
    exact (FinRelation.mem_project (FinRelation.select φ (e.eval I)) A hA u).mpr
      ⟨t, (FinRelation.mem_select φ (e.eval I) t).mpr ⟨ht, hφt⟩, hEq⟩

/- Duplicate operands do not duplicate union results. -/
example (I : Instance Γ δ) (e : RAExpr Γ δ) :
    (e.union e rfl).eval I = e.eval I := by
  rw [RAExpr.eval_union]
  apply Finset.ext
  intro t
  have h := FinRelation.mem_union rfl (e.eval I) (e.eval I) t
  simpa only [FinRelation.reindex_self, or_self] using h

/- Removing a filtered-out operand leaves every row. -/
example (I : Instance Γ δ) (e : RAExpr Γ δ) :
    (e.difference (e.select .bot (Condition.wellFormed_bot _)) rfl).eval I =
      e.eval I := by
  erw [RAExpr.eval_difference, RAExpr.eval_select]
  apply Finset.ext
  intro t
  have h := FinRelation.mem_difference rfl (e.eval I)
    (FinRelation.select .bot (e.eval I)) t
  rw [FinRelation.reindex_self] at h
  refine h.trans ⟨And.left, fun ht => ⟨ht, ?_⟩⟩
  intro hSelected
  exact Condition.sat_bot _ _
    ((FinRelation.mem_select .bot (e.eval I) t).mp hSelected).2

/- Checked renaming moves an existing source value. -/
example (I : Instance Γ δ) (e : RAExpr Γ δ)
    (t : SortedTuple e.heading δ) (ht : t ∈ e.eval I)
    (source target : α) (hSource : source ∈ e.heading.attrs)
    (hTarget : target ∉ e.heading.attrs) :
    ∃ u ∈ (e.rename source target hSource hTarget).eval I,
      SortedTuple.value? u target = SortedTuple.value? t source := by
  refine ⟨Tuple.rename t hSource hTarget, ?_, ?_⟩
  · rw [RAExpr.eval_rename]
    exact (FinRelation.mem_rename (e.eval I) hSource hTarget _).mpr ⟨t, ht, rfl⟩
  · simpa only [ite_true] using! Tuple.value?_rename t hSource hTarget target

/- Joined rows retain values from the right operand. -/
example (I : Instance Γ δ) (e f : RAExpr Γ δ)
    (hCompatible : Heading.Compatible e.heading f.heading)
    (t : SortedTuple e.heading δ) (u : SortedTuple f.heading δ)
    (ht : t ∈ e.eval I) (hu : u ∈ f.eval I)
    (hAgree : Tuple.Agree hCompatible t u)
    (a : α) (ha : a ∈ f.heading.attrs) :
    ∃ v ∈ (e.join f hCompatible).eval I,
      SortedTuple.value? v a = SortedTuple.value? u a := by
  refine ⟨Tuple.merge t u, ?_, ?_⟩
  · rw [RAExpr.eval_join]
    exact (FinRelation.mem_naturalJoin hCompatible (e.eval I) (f.eval I) _).mpr
      ⟨t, ht, u, hu, hAgree, rfl⟩
  · exact Tuple.value?_merge_right hCompatible t u hAgree ha

end

------------------------------------------------------------
-- Nullary Results
------------------------------------------------------------

section

open RelAlg

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/- Nonempty inputs project to the unique empty tuple. -/
example (H : Heading α ι) (R : SortedRelation H δ) (hR : R.Nonempty) :
    FinRelation.project R ∅ (Finset.empty_subset _) =
      {fun a => nomatch a} := by
  apply Finset.ext
  intro t
  rw [FinRelation.mem_project, Finset.mem_singleton]
  constructor
  · intro _
    funext a
    exact False.elim (Finset.notMem_empty a.val a.property)
  · intro _
    obtain ⟨u, hu⟩ := hR
    refine ⟨u, hu, ?_⟩
    funext a
    exact False.elim (Finset.notMem_empty a.val a.property)

/- Nullary truth and falsity stay distinct under select. -/
example (t : SortedTuple (Heading.empty : Heading α ι) δ) :
    FinRelation.select .top ({t} : SortedRelation Heading.empty δ) = {t} ∧
      FinRelation.select .bot ({t} : SortedRelation Heading.empty δ) = ∅ := by
  constructor <;> apply Finset.ext <;> intro u
  · simp only [FinRelation.mem_select, Condition.sat_top, and_true]
  · simp only [FinRelation.mem_select, Condition.sat_bot, and_false,
      Finset.notMem_empty]

end
