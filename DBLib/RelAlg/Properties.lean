/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import DBLib.RelAlg.Semantics

/-!
Algebra evaluation cannot create new data values. Every
output cell is an input cell or a direct source constant,
with its syntactic sort retained. Constants are collected
from the whole syntax, including negative conditions and
subexpressions that contribute no result tuples.
Column values are tagged values appearing in output
tuples and follow projection, renaming, and union.

Key declarations:

* `RelAlg.RawRAExpr.constants`
* `RelAlg.RAExpr.eval_value_source`
* `RelAlg.RAExpr.ContainsValue`
-/

------------------------------------------------------------
-- Source Constants
------------------------------------------------------------

namespace RelAlg.Condition

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type}

/-- Direct constants, retaining repeated occurrences. -/
@[expose] public def constants : Condition α ι δ → List (DataValue δ)
  | .top => []
  | .bot => []
  | .equalAttrs _ _ => []
  | .equalConst _ c => [⟨c.sort, c.value⟩]
  | .neg φ => φ.constants
  | .conj φ ψ => φ.constants ++ ψ.constants
  | .disj φ ψ => φ.constants ++ ψ.constants

end RelAlg.Condition

namespace RelAlg.RawRAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

/-- All constant occurrences throughout an expression. -/
@[expose] public def constants :
    RawRAExpr Rel α ι δ → List (DataValue δ)
  | .relation _ => []
  | .empty _ => []
  | .top => []
  | .singleton _ c => [⟨c.sort, c.value⟩]
  | .select φ e => φ.constants ++ e.constants
  | .project _ e => e.constants
  | .join e₁ e₂ => e₁.constants ++ e₂.constants
  | .rename _ _ e => e.constants
  | .union e₁ e₂ => e₁.constants ++ e₂.constants
  | .difference e₁ e₂ => e₁.constants ++ e₂.constants

end RelAlg.RawRAExpr

------------------------------------------------------------
-- Sources of Evaluated Values
------------------------------------------------------------

namespace RelAlg.RAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/--
Every output value comes from the active domain of the
instance or the source expression's constants, retaining its
syntactic sort.
-/
public theorem eval_value_source (e : RAExpr Γ δ) (I : Instance Γ δ) :
    ∀ t ∈ e.eval I, ∀ a v, SortedTuple.value? t a = some v →
      (∃ (X : Γ.relations) (u : SortedTuple (Γ.headingOf X) δ),
        u ∈ I X ∧ ∃ b, SortedTuple.value? u b = some v) ∨
      v ∈ e.raw.constants := by
  induction e using RAExpr.induction with
  | hRelation X =>
      intro t ht a v hv
      rw [eval_relation] at ht
      exact Or.inl ⟨X, t, ht, a, hv⟩
  | hEmpty H =>
      intro t ht
      rw [eval_empty] at ht
      exact (Finset.notMem_empty t ht).elim
  | hTop =>
      intro t ht a v hv
      have hNone : SortedTuple.value? t a = none :=
        SortedTuple.value?_of_not_mem t a (Finset.notMem_empty a)
      rw [hNone] at hv
      cases hv
  | hSingleton a c =>
      intro t ht b v hv
      rw [eval_singleton] at ht
      have ht := Finset.mem_singleton.mp ht
      subst t
      obtain ⟨hb, hValue⟩ := (SortedTuple.value?_eq_some_iff _ _ _).mp hv
      exact Or.inr (List.mem_singleton.mpr hValue.symm)
  | hSelect e φ hφ ih =>
      intro t ht a v hv
      rw [eval_select] at ht
      have ht := (FinRelation.mem_select φ (e.eval I) t).mp ht
      rcases ih t ht.1 a v hv with hSource | hConstant
      · exact Or.inl hSource
      · exact Or.inr (List.mem_append.mpr (Or.inr hConstant))
  | hProject e A hA ih =>
      intro t ht a v hv
      rw [eval_project] at ht
      have ht := (FinRelation.mem_project (e.eval I) A hA t).mp ht
      obtain ⟨u, hu, rfl⟩ := ht
      have hv := (Tuple.value?_project (δ := δ) u A hA a).symm.trans hv
      by_cases ha : a ∈ A
      · rw [ite_eq_left ha] at hv
        exact ih u hu a v hv
      · rw [ite_eq_right ha] at hv
        cases hv
  | hJoin e₁ e₂ hCompatible ih₁ ih₂ =>
      intro t ht a v hv
      rw [eval_join] at ht
      have ht := (FinRelation.mem_naturalJoin hCompatible
        (e₁.eval I) (e₂.eval I) t).mp ht
      obtain ⟨u, hu, w, hw, _, rfl⟩ := ht
      by_cases ha : a ∈ e₁.heading.attrs
      · have hv := (Tuple.value?_merge_left (δ := δ) u w ha).symm.trans hv
        rcases ih₁ u hu a v hv with hSource | hConstant
        · exact Or.inl hSource
        · exact Or.inr (List.mem_append.mpr (Or.inl hConstant))
      · have hv := (Tuple.value?_merge_of_not_mem_left
          (δ := δ) u w ha).symm.trans hv
        rcases ih₂ w hw a v hv with hSource | hConstant
        · exact Or.inl hSource
        · exact Or.inr (List.mem_append.mpr (Or.inr hConstant))
  | hRename e source target hSource hTarget ih =>
      intro t ht a v hv
      rw [eval_rename] at ht
      have ht := (FinRelation.mem_rename (e.eval I) hSource hTarget t).mp ht
      obtain ⟨u, hu, rfl⟩ := ht
      have hv := (Tuple.value?_rename
        (δ := δ) u hSource hTarget a).symm.trans hv
      by_cases hTarget : a = target
      · rw [ite_eq_left hTarget] at hv
        exact ih u hu source v hv
      · rw [ite_eq_right hTarget] at hv
        by_cases hSource : a = source
        · rw [ite_eq_left hSource] at hv
          cases hv
        · rw [ite_eq_right hSource] at hv
          exact ih u hu a v hv
  | hUnion e₁ e₂ hHeading ih₁ ih₂ =>
      intro t ht a v hv
      rw [eval_union] at ht
      have ht := (FinRelation.mem_union hHeading
        (e₁.eval I) (e₂.eval I) t).mp ht
      rcases ht with ht | ht
      · rcases ih₁ t ht a v hv with hSource | hConstant
        · exact Or.inl hSource
        · exact Or.inr (List.mem_append.mpr (Or.inl hConstant))
      · obtain ⟨u, hu, rfl⟩ := (FinRelation.mem_reindex _ _ _).mp ht
        have hv := (Tuple.value?_reindex
          (δ := δ) hHeading u a).symm.trans hv
        rcases ih₂ u hu a v hv with hSource | hConstant
        · exact Or.inl hSource
        · exact Or.inr (List.mem_append.mpr (Or.inr hConstant))
  | hDifference e₁ e₂ hHeading ih₁ _ =>
      intro t ht a v hv
      rw [eval_difference] at ht
      have ht := (FinRelation.mem_difference hHeading
        (e₁.eval I) (e₂.eval I) t).mp ht
      rcases ih₁ t ht.1 a v hv with hSource | hConstant
      · exact Or.inl hSource
      · exact Or.inr (List.mem_append.mpr (Or.inl hConstant))

end RelAlg.RAExpr

------------------------------------------------------------
-- Column Values
------------------------------------------------------------

namespace RelAlg.RAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/-- A tagged value occurs in an output column. -/
public def ContainsValue (e : RAExpr Γ δ) (I : Instance Γ δ)
    (a : α) (v : DataValue δ) : Prop :=
  ∃ t ∈ e.eval I, SortedTuple.value? t a = some v

/-- Value occurrence is witnessed by an output tuple. -/
public theorem containsValue_iff (e : RAExpr Γ δ) (I : Instance Γ δ)
    (a : α) (v : DataValue δ) :
    ContainsValue e I a v ↔ ∃ t ∈ e.eval I, SortedTuple.value? t a = some v :=
  Iff.rfl

/-- The empty expression contains no column values. -/
public theorem containsValue_empty (H : Heading α ι) (I : Instance Γ δ)
    (a : α) (v : DataValue δ) :
    ContainsValue (RAExpr.empty H) I a v ↔ False := by
  simp only [ContainsValue, RAExpr.eval_empty, Finset.notMem_empty,
    false_and, exists_false]

/-- Projection retains every selected column's values. -/
public theorem containsValue_project (e : RAExpr Γ δ) (A : Finset α)
    (hA : A ⊆ e.heading.attrs) (I : Instance Γ δ)
    (a : α) (ha : a ∈ A) (v : DataValue δ) :
    ContainsValue (e.project A hA) I a v ↔ ContainsValue e I a v := by
  constructor
  · rintro ⟨u, hu, hValue⟩
    rw [RAExpr.eval_project] at hu
    obtain ⟨t, ht, rfl⟩ :=
      (RelAlg.FinRelation.mem_project (e.eval I) A hA u).mp hu
    have hRead := RelAlg.Tuple.value?_project (δ := δ) t A hA a
    rw [ite_eq_left ha] at hRead
    exact ⟨t, ht, hRead.symm.trans hValue⟩
  · rintro ⟨t, ht, hValue⟩
    refine ⟨RelAlg.Tuple.project t A hA, ?_, ?_⟩
    · rw [RAExpr.eval_project]
      exact (RelAlg.FinRelation.mem_project _ _ _ _).mpr ⟨t, ht, rfl⟩
    · have hRead := RelAlg.Tuple.value?_project (δ := δ) t A hA a
      rw [ite_eq_left ha] at hRead
      exact hRead.trans hValue

/-- Renaming moves every source value to the target. -/
public theorem containsValue_rename (e : RAExpr Γ δ) (source target : α)
    (hSource : source ∈ e.heading.attrs)
    (hTarget : target ∉ e.heading.attrs) (I : Instance Γ δ)
    (v : DataValue δ) :
    ContainsValue (e.rename source target hSource hTarget) I target v ↔
      ContainsValue e I source v := by
  constructor
  · rintro ⟨u, hu, hValue⟩
    rw [RAExpr.eval_rename] at hu
    obtain ⟨t, ht, rfl⟩ :=
      (RelAlg.FinRelation.mem_rename (e.eval I) hSource hTarget u).mp hu
    have hRead := RelAlg.Tuple.value?_rename (δ := δ) t hSource hTarget target
    rw [ite_eq_left rfl] at hRead
    exact ⟨t, ht, hRead.symm.trans hValue⟩
  · rintro ⟨t, ht, hValue⟩
    refine ⟨RelAlg.Tuple.rename t hSource hTarget, ?_, ?_⟩
    · rw [RAExpr.eval_rename]
      exact (RelAlg.FinRelation.mem_rename _ _ _ _).mpr ⟨t, ht, rfl⟩
    · have hRead :=
        RelAlg.Tuple.value?_rename (δ := δ) t hSource hTarget target
      rw [ite_eq_left rfl] at hRead
      exact hRead.trans hValue

/-- Union collects column values from either operand. -/
public theorem containsValue_union (e₁ e₂ : RAExpr Γ δ)
    (h : e₁.heading = e₂.heading) (I : Instance Γ δ)
    (a : α) (v : DataValue δ) :
    ContainsValue (e₁.union e₂ h) I a v ↔
      ContainsValue e₁ I a v ∨ ContainsValue e₂ I a v := by
  rcases e₁ with ⟨raw₁, H, h₁⟩
  rcases e₂ with ⟨raw₂, K, h₂⟩
  change H = K at h
  cases h
  simp only [ContainsValue, RAExpr.eval_union]
  constructor
  · rintro ⟨t, ht, hValue⟩
    rcases (RelAlg.FinRelation.mem_union _ _ _ t).mp ht with hLeft | hRight
    · exact Or.inl ⟨t, hLeft, hValue⟩
    · have hReindex := RelAlg.FinRelation.reindex_self (δ := δ)
        (H := H) rfl ((⟨raw₂, H, h₂⟩ : RAExpr Γ δ).eval I)
      exact Or.inr ⟨t, hReindex ▸ hRight, hValue⟩
  · rintro (⟨t, ht, hValue⟩ | ⟨t, ht, hValue⟩)
    · exact ⟨t, (RelAlg.FinRelation.mem_union _ _ _ t).mpr (Or.inl ht),
        hValue⟩
    · refine ⟨t, (RelAlg.FinRelation.mem_union _ _ _ t).mpr (Or.inr ?_),
        hValue⟩
      rw [RelAlg.FinRelation.reindex_self]
      exact ht

/-- A singleton contributes exactly its tagged constant. -/
public theorem containsValue_singleton (a : α) (c : Constant ι δ)
    (I : Instance Γ δ) (v : DataValue δ) :
    ContainsValue (RAExpr.singleton a c) I a v ↔ v = ⟨c.sort, c.value⟩ := by
  constructor
  · rintro ⟨t, ht, hValue⟩
    rw [RAExpr.eval_singleton] at ht
    obtain rfl := Finset.mem_singleton.mp ht
    have hRead := SortedTuple.value?_of_mem (δ := δ)
      (H := Heading.singleton a c.sort) (fun _ => c.value) a
      (Finset.mem_singleton_self a)
    exact (Option.some.inj (hRead.symm.trans hValue)).symm
  · intro hValue
    refine ⟨fun _ => c.value, ?_, ?_⟩
    · rw [RAExpr.eval_singleton]
      exact Finset.mem_singleton_self _
    · exact (SortedTuple.value?_of_mem (δ := δ)
        (H := Heading.singleton a c.sort) (fun _ => c.value) a
        (Finset.mem_singleton_self a)).trans (congrArg some hValue.symm)

end RelAlg.RAExpr
