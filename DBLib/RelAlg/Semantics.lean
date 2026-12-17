/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import DBLib.Core.Instance
public import DBLib.Core.Tuple
public import DBLib.RelAlg.Syntax
import Mathlib.Data.Finset.Prod

/-!
Conditions express equality and Boolean combinations of
facts about tuple values. Relational operations preserve
finite, unordered sets of tuples at their given headings.
Checked expressions denote finite relations.

Characterizing theorems support reasoning without
unfolding the implementations or running a checker.

Key declarations:

* `RelAlg.Condition.Sat`
* `RelAlg.RAExpr.eval`
-/

noncomputable section

------------------------------------------------------------
-- Tuple Semantics
------------------------------------------------------------

namespace RelAlg.Tuple

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/-
Read a present attribute's sort by deciding membership.
-/
private def headingLookup (H : Heading α ι) (a : α) : Option ι :=
  if h : a ∈ H.attrs then some (H.sort ⟨a, h⟩) else none

/- The concrete lookup agrees with the observation. -/
private theorem headingLookup_eq (H : Heading α ι) (a : α) :
    headingLookup H a = H.lookup a := by
  by_cases h : a ∈ H.attrs
  · rw [headingLookup, dite_eq_left h, Heading.lookup_of_mem H a h]
  · rw [headingLookup, dite_eq_right h, Heading.lookup_of_not_mem H a h]

/-
Replace a live source with a fresh target attribute.
-/
private def renamedHeading (H : Heading α ι)
    {source target : α} (hSource : source ∈ H.attrs)
    (_hTarget : target ∉ H.attrs) : Heading α ι where
  attrs := insert target (H.attrs.erase source)
  sort := fun a =>
    if h : a.val = target then H.sort ⟨source, hSource⟩
    else H.sort ⟨a.val,
      (Finset.mem_erase.mp
        ((Finset.mem_insert.mp a.property).resolve_left h)).2⟩

/- This presentation has the specified renamed heading. -/
private theorem renamedHeading_eq (H : Heading α ι)
    {source target : α} (hSource : source ∈ H.attrs)
    (hTarget : target ∉ H.attrs) :
    renamedHeading H hSource hTarget = H.rename hSource hTarget := by
  apply Heading.eq_of_lookup_eq
  intro a
  rw [← headingLookup_eq]
  by_cases hATarget : a = target
  · subst a
    rw [Heading.lookup_rename_target]
    simp only [headingLookup, renamedHeading, Finset.mem_insert_self,
      dite_eq_left]
  · by_cases hASource : a = source
    · subst a
      rw [Heading.lookup_rename_source]
      simp only [headingLookup, renamedHeading, Finset.mem_insert,
        Finset.mem_erase, hATarget, ne_eq, not_true_eq_false, false_and,
        or_self, dite_eq_right, not_false_eq_true]
    · rw [Heading.lookup_rename_of_ne H hSource hTarget hASource hATarget,
        ← headingLookup_eq]
      by_cases hMem : a ∈ H.attrs
      · simp only [headingLookup, renamedHeading, Finset.mem_insert,
          Finset.mem_erase, hATarget, hASource, ne_eq, hMem,
          not_false_eq_true, true_and, or_true, dite_eq_left, dite_eq_right]
      · simp only [headingLookup, renamedHeading, Finset.mem_insert,
          Finset.mem_erase, hATarget, hMem, and_false, or_self, dite_eq_right,
          not_false_eq_true]

/-
Form the attribute union, preferring the left sort.
-/
private def joinedHeading (H K : Heading α ι) : Heading α ι where
  attrs := H.attrs ∪ K.attrs
  sort := fun a =>
    if hH : a.val ∈ H.attrs then H.sort ⟨a.val, hH⟩
    else K.sort ⟨a.val, (Finset.mem_union.mp a.property).resolve_left hH⟩

/- This presentation has the specified joined heading. -/
private theorem joinedHeading_eq (H K : Heading α ι) :
    joinedHeading H K = H.join K := by
  apply Heading.eq_of_lookup_eq
  intro a
  rw [← headingLookup_eq]
  by_cases hH : a ∈ H.attrs
  · rw [Heading.lookup_join_of_mem_left H K hH, ← headingLookup_eq]
    simp only [headingLookup, joinedHeading, Finset.mem_union,
      hH, true_or, dite_eq_left]
  · rw [Heading.lookup_join_of_not_mem_left H K hH, ← headingLookup_eq]
    by_cases hK : a ∈ K.attrs
    · simp only [headingLookup, joinedHeading, Finset.mem_union,
        hH, hK, or_true, dite_eq_left, not_false_eq_true, dite_eq_right]
    · simp only [headingLookup, joinedHeading, Finset.mem_union,
        hH, hK, or_self, not_false_eq_true, dite_eq_right]


/- Express lookup using the public observation laws. -/
private theorem value?_def {H : Heading α ι}
    (t : SortedTuple H δ) (a : α) :
    SortedTuple.value? t a =
      if h : a ∈ H.attrs then
        some (⟨H.sort ⟨a, h⟩, t ⟨a, h⟩⟩ : DataValue δ)
      else none := by
  by_cases h : a ∈ H.attrs
  · rw [dite_eq_left h]
    exact SortedTuple.value?_of_mem t a h
  · rw [dite_eq_right h]
    exact SortedTuple.value?_of_not_mem t a h

/- Transport a tuple between equal headings. -/
private def transport {H K : Heading α ι} (h : H = K) (t : SortedTuple H δ) :
    SortedTuple K δ := h ▸ t

/- Changing a tuple's heading presentation preserves it. -/
private theorem value?_transport {H K : Heading α ι} (h : H = K)
    (t : SortedTuple H δ) (a : α) :
    SortedTuple.value? (transport h t) a = SortedTuple.value? t a := by
  cases h
  rfl

/-- Project a tuple onto the chosen attributes. -/
public def project {H : Heading α ι} (t : SortedTuple H δ)
    (A : Finset α) (hAH : A ⊆ H.attrs) : SortedTuple (H.project A hAH) δ :=
  Tuple.restrict t hAH

/-- Projection keeps precisely the selected values. -/
public theorem value?_project {H : Heading α ι} (t : SortedTuple H δ)
    (A : Finset α) (hAH : A ⊆ H.attrs) (a : α) :
    SortedTuple.value? (project t A hAH) a =
      if a ∈ A then SortedTuple.value? t a else none := by
  by_cases h : a ∈ A
  · simp only [project, value?_def, Heading.project, dite_eq_left h,
      dite_eq_left (hAH h), ite_eq_left h, Tuple.restrict]
  · simp only [project, value?_def, Heading.project, dite_eq_right h,
      ite_eq_right h]

/-- Rename an attribute while retaining its value. -/
public def rename {H : Heading α ι} (t : SortedTuple H δ)
    {source target : α} (hSource : source ∈ H.attrs)
    (hTarget : target ∉ H.attrs) :
    SortedTuple (H.rename hSource hTarget) δ :=
  transport (renamedHeading_eq H hSource hTarget) (by
    intro a
    by_cases h : a.val = target
    · simpa only [Heading.carrier, renamedHeading, dite_eq_left h] using
        t ⟨source, hSource⟩
    · simpa only [Heading.carrier, renamedHeading, dite_eq_right h] using
        t ⟨a.val,
          (Finset.mem_erase.mp
            ((Finset.mem_insert.mp a.property).resolve_left h)).2⟩)

/-- Renaming moves the source value to the fresh target. -/
public theorem value?_rename {H : Heading α ι} (t : SortedTuple H δ)
    {source target : α} (hSource : source ∈ H.attrs)
    (hTarget : target ∉ H.attrs)
    (a : α) :
    SortedTuple.value? (rename t hSource hTarget) a =
      if a = target then SortedTuple.value? t source
      else if a = source then none else SortedTuple.value? t a := by
  unfold rename
  rw [value?_transport]
  by_cases hATarget : a = target
  · subst a
    simp only [value?_def, renamedHeading, Finset.mem_insert_self, dite_eq_left,
      ite_eq_left, dite_eq_left hSource]
    apply congrArg some
    apply (DataValue.eq_iff _ _).mpr
    exact ⟨by exact dite_eq_left rfl, cast_heq _ _⟩
  · by_cases hASource : a = source
    · subst a
      simp only [value?_def, renamedHeading, Finset.mem_insert,
        Finset.mem_erase, hATarget, ne_eq, not_true_eq_false, false_and,
        or_self, dite_eq_right, not_false_eq_true, ite_false, ite_true]
    · by_cases hMem : a ∈ H.attrs
      · simp only [value?_def, renamedHeading, Finset.mem_insert,
          Finset.mem_erase, hATarget, hASource, ne_eq, hMem,
          not_false_eq_true, true_and, or_true, dite_eq_left,
          dite_eq_right, ite_false]
        apply congrArg some
        apply (DataValue.eq_iff _ _).mpr
        exact ⟨by simp only [DataValue.sort, dite_eq_right hATarget],
          cast_heq _ _⟩
      · simp only [value?_def, renamedHeading, Finset.mem_insert,
          Finset.mem_erase, hATarget, hASource, hMem,
          and_false, or_self, dite_eq_right,
          not_false_eq_true, ite_false]

/-- Present a tuple at an equal heading. -/
public def reindex {H K : Heading α ι} (h : H = K)
    (t : SortedTuple K δ) : SortedTuple H δ := transport h.symm t

/-- Reindexing a tuple preserves its values. -/
public theorem value?_reindex {H K : Heading α ι} (h : H = K)
    (t : SortedTuple K δ) (a : α) :
    SortedTuple.value? (reindex h t) a = SortedTuple.value? t a :=
  value?_transport h.symm t a

/-- Reindexing within one heading leaves a tuple fixed. -/
public theorem reindex_self {H : Heading α ι} (h : H = H)
    (t : SortedTuple H δ) : reindex h t = t := by rfl

/-- Two tuples agree on all shared attribute values. -/
public def Agree {H K : Heading α ι} (_hCompatible : Heading.Compatible H K)
    (t : SortedTuple H δ) (u : SortedTuple K δ) : Prop :=
  ∀ a, a ∈ H.attrs → a ∈ K.attrs →
    SortedTuple.value? t a = SortedTuple.value? u a

/-- Agreement compares values only on shared names. -/
public theorem agree_iff {H K : Heading α ι}
    (hCompatible : Heading.Compatible H K)
    (t : SortedTuple H δ) (u : SortedTuple K δ) :
    Agree hCompatible t u ↔
      ∀ a, a ∈ H.attrs → a ∈ K.attrs →
    SortedTuple.value? t a = SortedTuple.value? u a :=
  Iff.rfl

/-- Merge tuples, retaining the left value on overlap. -/
public def merge {H K : Heading α ι}
    (t : SortedTuple H δ) (u : SortedTuple K δ) :
    SortedTuple (H.join K) δ :=
  transport (joinedHeading_eq H K) (by
    intro a
    by_cases h : a.val ∈ H.attrs
    · simpa only [Heading.carrier, joinedHeading, dite_eq_left h] using
          t ⟨a.val, h⟩
    · simpa only [Heading.carrier, joinedHeading, dite_eq_right h] using
        u ⟨a.val, (Finset.mem_union.mp a.property).resolve_left h⟩)

/-- A merge retains each value from the left tuple. -/
public theorem value?_merge_left {H K : Heading α ι}
    (t : SortedTuple H δ) (u : SortedTuple K δ) {a : α} (h : a ∈ H.attrs) :
    SortedTuple.value? (merge t u) a = SortedTuple.value? t a := by
  unfold merge
  rw [value?_transport]
  simp only [value?_def, joinedHeading, Finset.mem_union, h, true_or,
    dite_eq_left]
  apply congrArg some
  apply (DataValue.eq_iff _ _).mpr
  exact ⟨by simp only [DataValue.sort, dite_eq_left h], cast_heq _ _⟩

/-- Outside the left heading, a merge reads the right. -/
public theorem value?_merge_of_not_mem_left {H K : Heading α ι}
    (t : SortedTuple H δ) (u : SortedTuple K δ) {a : α} (h : a ∉ H.attrs) :
    SortedTuple.value? (merge t u) a = SortedTuple.value? u a := by
  unfold merge
  rw [value?_transport]
  by_cases hK : a ∈ K.attrs
  · simp only [value?_def, joinedHeading, Finset.mem_union, h, hK, or_true,
      not_false_eq_true, dite_eq_left, dite_eq_right]
    apply congrArg some
    apply (DataValue.eq_iff _ _).mpr
    exact ⟨by simp only [DataValue.sort, dite_eq_right h], cast_heq _ _⟩
  · simp only [value?_def, joinedHeading, Finset.mem_union, h, hK, or_self,
      not_false_eq_true, dite_eq_right]

/-- Merging agreeing tuples retains right-hand values. -/
public theorem value?_merge_right {H K : Heading α ι}
    (hCompatible : Heading.Compatible H K)
    (t : SortedTuple H δ) (u : SortedTuple K δ) (hAgree : Agree hCompatible t u)
    {a : α} (h : a ∈ K.attrs) :
    SortedTuple.value? (merge t u) a = SortedTuple.value? u a := by
  by_cases hH : a ∈ H.attrs
  · rw [value?_merge_left t u hH]
    exact hAgree a hH h
  · exact value?_merge_of_not_mem_left t u hH

end RelAlg.Tuple

------------------------------------------------------------
-- Condition Semantics
------------------------------------------------------------

namespace RelAlg.Condition

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/-- Interpret equality atoms and Boolean connectives. -/
public def Sat (H : Heading α ι) (condition : Condition α ι δ)
    (t : SortedTuple H δ) : Prop :=
  match condition with
  | .top => True
  | .bot => False
  | .equalAttrs a b =>
      ∃ v, SortedTuple.value? t a = some v ∧ SortedTuple.value? t b = some v
  | .equalConst a constant =>
      SortedTuple.value? t a = some ⟨constant.sort, constant.value⟩
  | .neg inner => ¬Sat H inner t
  | .conj left right => Sat H left t ∧ Sat H right t
  | .disj left right => Sat H left t ∨ Sat H right t

/-- Truth holds on every tuple. -/
public theorem sat_top (H : Heading α ι) (t : SortedTuple H δ) :
    Sat H .top t := True.intro

/-- Falsity holds on no tuple. -/
public theorem sat_bot (H : Heading α ι) (t : SortedTuple H δ) :
    ¬Sat H .bot t := id

/-- Attribute equality requires a common present value. -/
public theorem sat_equalAttrs_iff (H : Heading α ι) (a b : α)
    (t : SortedTuple H δ) :
    Sat H (.equalAttrs a b) t ↔
      ∃ v, SortedTuple.value? t a = some v ∧
        SortedTuple.value? t b = some v := Iff.rfl

/-- Constant equality compares both sort and payload. -/
public theorem sat_equalConst_iff (H : Heading α ι) (a : α)
    (constant : Constant ι δ)
    (t : SortedTuple H δ) :
    Sat H (.equalConst a constant) t ↔
      SortedTuple.value? t a = some ⟨constant.sort, constant.value⟩ := Iff.rfl

/-- Negation reverses satisfaction. -/
public theorem sat_neg_iff (H : Heading α ι) (condition : Condition α ι δ)
    (t : SortedTuple H δ) :
    Sat H (.neg condition) t ↔ ¬Sat H condition t := Iff.rfl

/-- A conjunction requires both operands. -/
public theorem sat_conj_iff (H : Heading α ι) (left right : Condition α ι δ)
    (t : SortedTuple H δ) :
    Sat H (.conj left right) t ↔ Sat H left t ∧ Sat H right t := Iff.rfl

/-- A disjunction requires at least one operand. -/
public theorem sat_disj_iff (H : Heading α ι) (left right : Condition α ι δ)
    (t : SortedTuple H δ) :
    Sat H (.disj left right) t ↔ Sat H left t ∨ Sat H right t := Iff.rfl

end RelAlg.Condition

------------------------------------------------------------
-- Relation Semantics
------------------------------------------------------------

namespace RelAlg.FinRelation

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/-- Project every tuple onto selected attributes. -/
public def project {H : Heading α ι} (R : SortedRelation H δ)
    (A : Finset α) (hAH : A ⊆ H.attrs) : SortedRelation (H.project A hAH) δ :=
  R.image fun t => Tuple.project t A hAH

/-- Projected tuples arise by restricting input tuples. -/
public theorem mem_project {H : Heading α ι} (R : SortedRelation H δ)
    (A : Finset α) (hAH : A ⊆ H.attrs) (t : SortedTuple (H.project A hAH) δ) :
    t ∈ project R A hAH ↔ ∃ u ∈ R, Tuple.project u A hAH = t :=
  Finset.mem_image

/-- Rename a live attribute in every input tuple. -/
public def rename {H : Heading α ι} (R : SortedRelation H δ)
    {source target : α} (hSource : source ∈ H.attrs)
    (hTarget : target ∉ H.attrs) :
    SortedRelation (H.rename hSource hTarget) δ :=
  R.image fun t => Tuple.rename t hSource hTarget

/-- Renamed tuples arise from input tuples. -/
public theorem mem_rename {H : Heading α ι} (R : SortedRelation H δ)
    {source target : α} (hSource : source ∈ H.attrs)
    (hTarget : target ∉ H.attrs)
    (t : SortedTuple (H.rename hSource hTarget) δ) :
    t ∈ rename R hSource hTarget ↔
      ∃ u ∈ R, Tuple.rename u hSource hTarget = t :=
  Finset.mem_image

/-- Present a relation at an equal heading. -/
public def reindex {H K : Heading α ι} (h : H = K) (R : SortedRelation K δ) :
    SortedRelation H δ := R.image (Tuple.reindex h)

/-- Reindexing changes tuple heading presentations. -/
public theorem mem_reindex {H K : Heading α ι} (h : H = K)
    (R : SortedRelation K δ)
    (t : SortedTuple H δ) :
    t ∈ reindex h R ↔ ∃ u ∈ R, Tuple.reindex h u = t := Finset.mem_image

/-- Reindexing at one heading leaves a relation fixed. -/
public theorem reindex_self {H : Heading α ι} (h : H = H)
    (R : SortedRelation H δ) :
    reindex h R = R := by
  have hId : Tuple.reindex (δ := δ) h = id := funext (Tuple.reindex_self h)
  rw [reindex, hId, Finset.image_id]

/-- Join pairs of tuples agreeing on their overlap. -/
public def naturalJoin {H K : Heading α ι}
    (hCompatible : Heading.Compatible H K)
    (R : SortedRelation H δ) (S : SortedRelation K δ) :
    SortedRelation (H.join K) δ := by
  classical
  exact ((R ×ˢ S).filter fun p => Tuple.Agree hCompatible p.1 p.2).image
    fun p => Tuple.merge p.1 p.2

/-- Joined tuples merge agreeing members of both inputs. -/
public theorem mem_naturalJoin {H K : Heading α ι}
    (hCompatible : Heading.Compatible H K)
    (R : SortedRelation H δ) (S : SortedRelation K δ)
    (v : SortedTuple (H.join K) δ) :
    v ∈ naturalJoin hCompatible R S ↔
      ∃ t ∈ R, ∃ u ∈ S, Tuple.Agree hCompatible t u ∧ Tuple.merge t u = v := by
  classical
  simp only [naturalJoin, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨t, u, ⟨⟨ht, hu⟩, hAgree⟩, hEq⟩
    exact ⟨t, ht, u, hu, hAgree, hEq⟩
  · rintro ⟨t, ht, u, hu, hAgree, hEq⟩
    exact ⟨t, u, ⟨⟨ht, hu⟩, hAgree⟩, hEq⟩

/-- Unite relations whose headings agree. -/
public def union {H K : Heading α ι} (h : H = K)
    (R : SortedRelation H δ) (S : SortedRelation K δ) : SortedRelation H δ :=
  R ∪ reindex h S

/-- A union contains a tuple from either aligned input. -/
public theorem mem_union {H K : Heading α ι} (h : H = K)
    (R : SortedRelation H δ) (S : SortedRelation K δ) (t : SortedTuple H δ) :
    t ∈ union h R S ↔ t ∈ R ∨ t ∈ reindex h S := Finset.mem_union

/-- Remove the aligned right relation from the left. -/
public def difference {H K : Heading α ι} (h : H = K)
    (R : SortedRelation H δ) (S : SortedRelation K δ) : SortedRelation H δ :=
  R \ reindex h S

/-- Difference keeps left members absent from the right. -/
public theorem mem_difference {H K : Heading α ι} (h : H = K)
    (R : SortedRelation H δ) (S : SortedRelation K δ) (t : SortedTuple H δ) :
    t ∈ difference h R S ↔ t ∈ R ∧ t ∉ reindex h S := Finset.mem_sdiff

/-- Keep the tuples satisfying a condition. -/
public def select {H : Heading α ι} (condition : Condition α ι δ)
    (R : SortedRelation H δ) : SortedRelation H δ := by
  classical
  exact R.filter (Condition.Sat H condition)

/-- Selection requires membership and satisfaction. -/
public theorem mem_select {H : Heading α ι} (condition : Condition α ι δ)
    (R : SortedRelation H δ) (t : SortedTuple H δ) :
    t ∈ select condition R ↔ t ∈ R ∧ Condition.Sat H condition t := by
  classical
  exact Finset.mem_filter

end RelAlg.FinRelation

------------------------------------------------------------
-- Checked Expression Semantics
------------------------------------------------------------

namespace RelAlg.RAExpr

variable {Rel α ι : Type} [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ] {Γ : Schema Rel α ι}

/- A private graph of finite relational denotation. -/
private inductive EvalGraph (I : Instance Γ δ) :
    RawRAExpr Rel α ι δ → (Σ H : Heading α ι, SortedRelation H δ) → Prop where
  | relation (name : Rel) (hName : name ∈ Γ.relations) :
      EvalGraph I (.relation name) ⟨Γ.headingOf ⟨name, hName⟩, I ⟨name, hName⟩⟩
  | empty (H : Heading α ι) :
      EvalGraph I (.empty H) ⟨H, ∅⟩
  | top : EvalGraph I .top
      ⟨.empty, {(@Tuple.empty α _ _
        (fun a => Interpretation.domain (Heading.empty.sort a)))}⟩
  | singleton (attr : α) (constant : Constant ι δ) :
      EvalGraph I (.singleton attr constant)
        ⟨Heading.singleton attr constant.sort, {fun _ => constant.value}⟩
  | select {raw : RawRAExpr Rel α ι δ} {H : Heading α ι}
      {R : SortedRelation H δ}
      (condition : Condition α ι δ) (hEval : EvalGraph I raw ⟨H, R⟩) :
      EvalGraph I (.select condition raw) ⟨H, FinRelation.select condition R⟩
  | project {raw : RawRAExpr Rel α ι δ} {H : Heading α ι}
      {R : SortedRelation H δ}
      (A : Finset α) (hA : A ⊆ H.attrs) (hEval : EvalGraph I raw ⟨H, R⟩) :
      EvalGraph I (.project A raw) ⟨H.project A hA, FinRelation.project R A hA⟩
  | join {left right : RawRAExpr Rel α ι δ} {H K : Heading α ι}
      {R : SortedRelation H δ} {S : SortedRelation K δ}
      (hCompatible : Heading.Compatible H K)
      (hLeft : EvalGraph I left ⟨H, R⟩) (hRight : EvalGraph I right ⟨K, S⟩) :
      EvalGraph I (.join left right)
        ⟨H.join K, FinRelation.naturalJoin hCompatible R S⟩
  | rename {raw : RawRAExpr Rel α ι δ} {H : Heading α ι}
      {R : SortedRelation H δ}
      {source target : α} (hSource : source ∈ H.attrs)
      (hTarget : target ∉ H.attrs)
      (hEval : EvalGraph I raw ⟨H, R⟩) :
      EvalGraph I (.rename source target raw)
        ⟨H.rename hSource hTarget, FinRelation.rename R hSource hTarget⟩
  | union {left right : RawRAExpr Rel α ι δ} {H : Heading α ι}
      {R S : SortedRelation H δ}
      (hLeft : EvalGraph I left ⟨H, R⟩) (hRight : EvalGraph I right ⟨H, S⟩) :
      EvalGraph I (.union left right) ⟨H, FinRelation.union rfl R S⟩
  | difference {left right : RawRAExpr Rel α ι δ} {H : Heading α ι}
      {R S : SortedRelation H δ}
      (hLeft : EvalGraph I left ⟨H, R⟩) (hRight : EvalGraph I right ⟨H, S⟩) :
      EvalGraph I (.difference left right) ⟨H, FinRelation.difference rfl R S⟩

/- Each expression has at most one packed denotation. -/
private theorem EvalGraph.unique {I : Instance Γ δ} {raw : RawRAExpr Rel α ι δ}
    {result result' : Σ H : Heading α ι, SortedRelation H δ}
    (h : EvalGraph I raw result) (h' : EvalGraph I raw result') :
    result = result' := by
  induction h generalizing result' with
  | relation name hName => cases h'; rfl
  | empty H => cases h'; rfl
  | top => cases h'; rfl
  | singleton attr constant => cases h'; rfl
  | select condition h ih =>
    cases h' with
    | select _ h' => cases ih h'; rfl
  | project A hA h ih =>
    cases h' with
    | project _ _ h' => cases ih h'; rfl
  | join hc hl hr ihl ihr =>
    cases h' with
    | join hc' hl' hr' => cases ihl hl'; cases ihr hr'; cases hc; cases hc'; rfl
  | rename hs ht h ih =>
    cases h' with
    | rename _ _ h' => cases ih h'; rfl
  | union hl hr ihl ihr =>
    cases h' with
    | union hl' hr' => cases ihl hl'; cases ihr hr'; rfl
  | difference hl hr ihl ihr =>
    cases h' with
    | difference hl' hr' => cases ihl hl'; cases ihr hr'; rfl

/- Typing rules guarantee a finite denotation. -/
private theorem eval_exists (I : Instance Γ δ) {raw : RawRAExpr Rel α ι δ}
    {H : Heading α ι} (hHeading : raw.HasHeading Γ H) :
    ∃ R : SortedRelation H δ, EvalGraph I raw ⟨H, R⟩ := by
  induction hHeading with
  | relation hName => exact ⟨_, .relation _ hName⟩
  | empty H => exact ⟨_, .empty H⟩
  | top => exact ⟨_, .top⟩
  | singleton attr constant => exact ⟨_, .singleton attr constant⟩
  | select condition hExpr hCondition ih =>
      obtain ⟨R, hR⟩ := ih I
      exact ⟨_, .select condition hR⟩
  | project A hExpr hA ih =>
      obtain ⟨R, hR⟩ := ih I
      exact ⟨_, .project A hA hR⟩
  | join hLeft hRight hCompatible ihLeft ihRight =>
      obtain ⟨R, hR⟩ := ihLeft I
      obtain ⟨S, hS⟩ := ihRight I
      exact ⟨_, .join hCompatible hR hS⟩
  | rename hExpr hSource hTarget ih =>
      obtain ⟨R, hR⟩ := ih I
      exact ⟨_, .rename hSource hTarget hR⟩
  | union hLeft hRight ihLeft ihRight =>
      obtain ⟨R, hR⟩ := ihLeft I
      obtain ⟨S, hS⟩ := ihRight I
      exact ⟨_, .union hR hS⟩
  | difference hLeft hRight ihLeft ihRight =>
      obtain ⟨R, hR⟩ := ihLeft I
      obtain ⟨S, hS⟩ := ihRight I
      exact ⟨_, .difference hR hS⟩

/-- Interpret a checked expression in an instance. -/
public noncomputable def eval (expr : RAExpr Γ δ) (I : Instance Γ δ) :
    SortedRelation expr.heading δ := Classical.choose (eval_exists I expr.wf)

/- The chosen denotation satisfies its defining graph. -/
private theorem eval_graph (expr : RAExpr Γ δ) (I : Instance Γ δ) :
    EvalGraph I expr.raw ⟨expr.heading, expr.eval I⟩ :=
  Classical.choose_spec (eval_exists I expr.wf)

/- Any graph derivation identifies the chosen result. -/
private theorem eval_eq_of_graph {expr : RAExpr Γ δ} {I : Instance Γ δ}
    {R : SortedRelation expr.heading δ}
    (h : EvalGraph I expr.raw ⟨expr.heading, R⟩) :
    expr.eval I = R := by
  have hEq := EvalGraph.unique (eval_graph expr I) h
  exact eq_of_heq (Sigma.mk.inj hEq).2

/-- A relation expression reads its instance relation. -/
public theorem eval_relation (X : Γ.relations) (I : Instance Γ δ) :
    (relation X).eval I = I X :=
  eval_eq_of_graph (.relation X.val X.property)

/-- An empty expression has no result tuples. -/
public theorem eval_empty (H : Heading α ι) (I : Instance Γ δ) :
    (empty H).eval I = ∅ :=
  eval_eq_of_graph (.empty H)

/-- Truth denotes the singleton empty tuple. -/
public theorem eval_top (I : Instance Γ δ) :
    top.eval I = {fun a => nomatch a} := by
  refine (eval_eq_of_graph (expr := top) (I := I) .top).trans ?_
  apply congrArg (fun t : SortedTuple (Heading.empty : Heading α ι) δ =>
    ({t} : SortedRelation Heading.empty δ))
  funext a
  nomatch a

/-- A singleton denotes its one constant-valued tuple. -/
public theorem eval_singleton (attr : α) (constant : Constant ι δ)
    (I : Instance Γ δ) :
    (singleton attr constant).eval I = {fun _ => constant.value} :=
  eval_eq_of_graph (.singleton attr constant)

/-- Selection retains tuples satisfying its condition. -/
public theorem eval_select (expr : RAExpr Γ δ) (condition : Condition α ι δ)
    (hCondition : Condition.WellFormed expr.heading condition)
    (I : Instance Γ δ) :
    (select expr condition hCondition).eval I =
      FinRelation.select condition (expr.eval I) :=
  eval_eq_of_graph (.select condition (eval_graph expr I))

/-- Projection restricts the input relation. -/
public theorem eval_project (expr : RAExpr Γ δ) (A : Finset α)
    (hA : A ⊆ expr.heading.attrs) (I : Instance Γ δ) :
    (project expr A hA).eval I = FinRelation.project (expr.eval I) A hA :=
  eval_eq_of_graph (.project A hA (eval_graph expr I))

/-- Join denotes the natural join of its operands. -/
public theorem eval_join (left right : RAExpr Γ δ)
    (hCompatible : Heading.Compatible left.heading right.heading)
    (I : Instance Γ δ) :
    (join left right hCompatible).eval I =
      FinRelation.naturalJoin hCompatible (left.eval I) (right.eval I) :=
  eval_eq_of_graph (.join hCompatible (eval_graph left I) (eval_graph right I))

/-- Renaming relabels the input relation. -/
public theorem eval_rename (expr : RAExpr Γ δ) (source target : α)
    (hSource : source ∈ expr.heading.attrs)
    (hTarget : target ∉ expr.heading.attrs)
    (I : Instance Γ δ) :
    (rename expr source target hSource hTarget).eval I =
      FinRelation.rename (expr.eval I) hSource hTarget :=
  eval_eq_of_graph (.rename hSource hTarget (eval_graph expr I))

/-- Union denotes the union of its aligned operands. -/
public theorem eval_union (left right : RAExpr Γ δ)
    (hHeading : left.heading = right.heading) (I : Instance Γ δ) :
    (union left right hHeading).eval I =
      FinRelation.union hHeading (left.eval I) (right.eval I) := by
  rcases left with ⟨left, H, hLeft⟩
  rcases right with ⟨right, K, hRight⟩
  change H = K at hHeading
  cases hHeading
  exact eval_eq_of_graph (.union (eval_graph ⟨left, H, hLeft⟩ I)
    (eval_graph ⟨right, H, hRight⟩ I))

/-- Difference subtracts its aligned right operand. -/
public theorem eval_difference (left right : RAExpr Γ δ)
    (hHeading : left.heading = right.heading) (I : Instance Γ δ) :
    (difference left right hHeading).eval I =
      FinRelation.difference hHeading (left.eval I) (right.eval I) := by
  rcases left with ⟨left, H, hLeft⟩
  rcases right with ⟨right, K, hRight⟩
  change H = K at hHeading
  cases hHeading
  exact eval_eq_of_graph (.difference (eval_graph ⟨left, H, hLeft⟩ I)
    (eval_graph ⟨right, H, hRight⟩ I))

end RelAlg.RAExpr
