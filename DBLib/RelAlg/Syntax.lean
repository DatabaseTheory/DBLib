/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import DBLib.Core.Schema
public import Mathlib.Data.Finset.Basic

/-!
Named relational algebra separates proof-free syntax
from schema-relative heading judgments. Constants carry
values tagged with their syntactic sorts. The heading
judgment follows the mathematical typing rules. Checked
constructors package those rules for ordinary clients.
Their raw syntax is exposed. Supplied headings may contain
opaque metadata.

Condition checks, heading inference, and raw-to-checked
conversion compute independently of the typing judgments.
Correctness laws relate the procedures to those judgments.

Key declarations:

* `RelAlg.Constant`
* `RelAlg.Condition`
* `RelAlg.RawRAExpr`
* `RelAlg.RawRAExpr.HasHeading`
* `RelAlg.RAExpr`
-/

------------------------------------------------------------
-- Sorted Constants
------------------------------------------------------------

namespace RelAlg

/--
A constant packages its domain sort together with a
value in that sort's interpreted domain.
-/
public structure Constant
    (ι : Type)
    [Sorts ι]
    (δ : ι → Type) where
  /-- The syntactic domain sort of the constant. -/
  sort : ι
  /--
  The constant's value in the Lean type interpreting
  its sort.
  -/
  value : δ sort

end RelAlg

------------------------------------------------------------
-- Selection Conditions
------------------------------------------------------------

namespace RelAlg

/--
A condition combines equality tests; external checks
ensure that compared sorts agree.
-/
public inductive Condition
    (α ι : Type)
    [Attributes α]
    [Sorts ι]
    (δ : ι → Type) where
  /-- Accept every tuple. -/
  | top
  /-- Reject every tuple. -/
  | bot
  /-- Test two attributes for equal values. -/
  | equalAttrs (left right : α)
  /-- Compare an attribute with a constant. -/
  | equalConst (attr : α) (constant : Constant ι δ)
  /-- Negate the condition. -/
  | neg (condition : Condition α ι δ)
  /-- Require both conditions to hold. -/
  | conj (left right : Condition α ι δ)
  /-- Require at least one condition to hold. -/
  | disj (left right : Condition α ι δ)

end RelAlg

------------------------------------------------------------
-- Relational-Algebra Expressions
------------------------------------------------------------

namespace RelAlg

/--
A raw relational-algebra expression records operators
and names without heading evidence.
-/
public inductive RawRAExpr
    (Rel α ι : Type)
    [RelationNames Rel]
    [Attributes α]
    [Sorts ι]
    (δ : ι → Type) where
  /-- Look up a relation by name in the instance. -/
  | relation (name : Rel)
  /-- The empty relation with the given heading. -/
  | empty (heading : Heading α ι)
  /-- The relation containing only the empty tuple. -/
  | top
  /-- One tuple with one specified attribute value. -/
  | singleton (attr : α) (constant : Constant ι δ)
  /-- Keep the tuples satisfying the condition. -/
  | select
      (condition : Condition α ι δ)
      (expr : RawRAExpr Rel α ι δ)
  /-- Restrict tuples to the listed attributes. -/
  | project
      (attrs : Finset α)
      (expr : RawRAExpr Rel α ι δ)
  /-- Join tuples agreeing on shared attributes. -/
  | join
      (left right : RawRAExpr Rel α ι δ)
  /-- Replace the source name with the target name. -/
  | rename
      (source target : α)
      (expr : RawRAExpr Rel α ι δ)
  /-- Take the tuples in either relation. -/
  | union
      (left right : RawRAExpr Rel α ι δ)
  /-- Keep the left tuples absent from the right. -/
  | difference
      (left right : RawRAExpr Rel α ι δ)

end RelAlg

------------------------------------------------------------
-- Condition Well-Formedness
------------------------------------------------------------

namespace RelAlg.Condition

variable {α ι : Type}
variable [Attributes α] [Sorts ι]
variable {δ : ι → Type}

/--
Every compared attribute must be present, and the sorts
in each comparison must agree.
-/
public def WellFormed (H : Heading α ι) : Condition α ι δ → Prop
  | .top => True
  | .bot => True
  | .equalAttrs a b =>
      ∃ (ha : a ∈ H.attrs) (hb : b ∈ H.attrs), H.sort ⟨a, ha⟩ = H.sort ⟨b, hb⟩
  | .equalConst a constant =>
      ∃ ha : a ∈ H.attrs, H.sort ⟨a, ha⟩ = constant.sort
  | .neg condition => WellFormed H condition
  | .conj left right => WellFormed H left ∧ WellFormed H right
  | .disj left right => WellFormed H left ∧ WellFormed H right

/-- Truth is well formed at every heading. -/
public theorem wellFormed_top (H : Heading α ι) :
    WellFormed H (.top : Condition α ι δ) :=
  True.intro

/-- Falsity is well formed at every heading. -/
public theorem wellFormed_bot (H : Heading α ι) :
    WellFormed H (.bot : Condition α ι δ) :=
  True.intro

/-- Attribute comparison requires present, equal sorts. -/
public theorem wellFormed_equalAttrs_iff (H : Heading α ι) (a b : α) :
    WellFormed H (.equalAttrs a b : Condition α ι δ) ↔
      ∃ (ha : a ∈ H.attrs) (hb : b ∈ H.attrs),
        H.sort ⟨a, ha⟩ = H.sort ⟨b, hb⟩ := Iff.rfl

/-- Constant comparison requires its attribute's sort. -/
public theorem wellFormed_equalConst_iff (H : Heading α ι) (a : α)
    (constant : Constant ι δ) :
    WellFormed H (.equalConst a constant) ↔
      ∃ ha : a ∈ H.attrs, H.sort ⟨a, ha⟩ = constant.sort := Iff.rfl

/-- Negation preserves the attribute requirements. -/
public theorem wellFormed_neg_iff (H : Heading α ι)
    (condition : Condition α ι δ) :
    WellFormed H (.neg condition) ↔ WellFormed H condition := Iff.rfl

/-- Both conjuncts must be well formed. -/
public theorem wellFormed_conj_iff (H : Heading α ι)
    (left right : Condition α ι δ) :
    WellFormed H (.conj left right) ↔
      WellFormed H left ∧ WellFormed H right := Iff.rfl

/-- Both disjuncts must be well formed. -/
public theorem wellFormed_disj_iff (H : Heading α ι)
    (left right : Condition α ι δ) :
    WellFormed H (.disj left right) ↔
      WellFormed H left ∧ WellFormed H right := Iff.rfl

end RelAlg.Condition

------------------------------------------------------------
-- Condition Checking
------------------------------------------------------------

namespace RelAlg.Condition

variable {α ι : Type}
variable [Attributes α] [Sorts ι]
variable {δ : ι → Type}

/--
Check condition attributes and sorts by heading lookup.
The check ignores constant payloads.
-/
@[expose] public def wellFormed (H : Heading α ι) : Condition α ι δ → Bool
  | .top => true
  | .bot => true
  | .equalAttrs a b =>
      match Heading.lookup H a, Heading.lookup H b with
      | some s, some t => decide (s = t)
      | _, _ => false
  | .equalConst a constant =>
      match Heading.lookup H a with
      | some s => decide (s = constant.sort)
      | none => false
  | .neg condition => wellFormed H condition
  | .conj left right => wellFormed H left && wellFormed H right
  | .disj left right => wellFormed H left && wellFormed H right

/-- The Boolean check agrees with the judgment. -/
public theorem wellFormed_eq_true_iff
    (H : Heading α ι) (condition : Condition α ι δ) :
    wellFormed H condition = true ↔ Condition.WellFormed H condition := by
  induction condition with
  | top => exact iff_of_true rfl (Condition.wellFormed_top H)
  | bot => exact iff_of_true rfl (Condition.wellFormed_bot H)
  | equalAttrs a b =>
      rw [Condition.wellFormed_equalAttrs_iff]
      cases hA : Heading.lookup H a with
      | none =>
          have hNot := (Heading.lookup_eq_none_iff H a).mp hA
          simp only [wellFormed, hA, Bool.false_eq_true]
          exact ⟨False.elim, fun ⟨ha, _, _⟩ => hNot ha⟩
      | some s =>
          obtain ⟨ha, hSortA⟩ := (Heading.lookup_eq_some_iff H a s).mp hA
          cases hB : Heading.lookup H b with
          | none =>
              have hNot := (Heading.lookup_eq_none_iff H b).mp hB
              simp only [wellFormed, hA, hB, Bool.false_eq_true]
              exact ⟨False.elim, fun ⟨_, hb, _⟩ => hNot hb⟩
          | some t =>
              obtain ⟨hb, hSortB⟩ := (Heading.lookup_eq_some_iff H b t).mp hB
              simp only [wellFormed, hA, hB, decide_eq_true_eq]
              exact ⟨fun h => ⟨ha, hb, hSortA.trans (h.trans hSortB.symm)⟩,
                fun ⟨_, _, h⟩ => hSortA.symm.trans (h.trans hSortB)⟩
  | equalConst a constant =>
      rw [Condition.wellFormed_equalConst_iff]
      cases hA : Heading.lookup H a with
      | none =>
          have hNot := (Heading.lookup_eq_none_iff H a).mp hA
          simp only [wellFormed, hA, Bool.false_eq_true]
          exact ⟨False.elim, fun ⟨ha, _⟩ => hNot ha⟩
      | some s =>
          obtain ⟨ha, hSort⟩ := (Heading.lookup_eq_some_iff H a s).mp hA
          simp only [wellFormed, hA, decide_eq_true_eq]
          exact ⟨fun h => ⟨ha, hSort.trans h⟩, fun ⟨_, h⟩ => hSort.symm.trans h⟩
  | neg condition ih =>
      exact ih.trans (Condition.wellFormed_neg_iff H condition).symm
  | conj left right ihLeft ihRight =>
      simp only [wellFormed, Bool.and_eq_true, ihLeft, ihRight,
        Condition.wellFormed_conj_iff]
  | disj left right ihLeft ihRight =>
      simp only [wellFormed, Bool.and_eq_true, ihLeft, ihRight,
        Condition.wellFormed_disj_iff]

/--
Decide condition well-formedness with its Boolean check.
The check ignores constant payloads.
-/
@[reducible] public instance wellFormedDecidable
    (H : Heading α ι) (condition : Condition α ι δ) :
    Decidable (WellFormed H condition) :=
  decidable_of_iff (wellFormed H condition = true)
    (wellFormed_eq_true_iff H condition)

end RelAlg.Condition

------------------------------------------------------------
-- Expression Heading Judgment
------------------------------------------------------------

namespace RelAlg.RawRAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel]
variable [Attributes α]
variable [Sorts ι]
variable {δ : ι → Type}

/--
An expression has a heading when its operands and local
attribute sorts satisfy the relational typing rules.
-/
public inductive HasHeading :
    RawRAExpr Rel α ι δ → Schema Rel α ι → Heading α ι → Prop where
  /-- The schema supplies the relation's heading. -/
  | relation {Γ : Schema Rel α ι} {name : Rel}
      (hName : name ∈ Γ.relations) :
      HasHeading (.relation name) Γ (Γ.headingOf ⟨name, hName⟩)
  /-- An empty relation carries its stated heading. -/
  | empty {Γ : Schema Rel α ι} (H : Heading α ι) :
      HasHeading (.empty H) Γ H
  /-- The empty tuple has no attributes. -/
  | top {Γ : Schema Rel α ι} :
      HasHeading .top Γ .empty
  /-- The attribute takes the sort of the constant. -/
  | singleton {Γ : Schema Rel α ι} (attr : α) (constant : Constant ι δ) :
      HasHeading (.singleton attr constant) Γ
        (Heading.singleton attr constant.sort)
  /-- A well-typed selection preserves the heading. -/
  | select {Γ : Schema Rel α ι} {expr : RawRAExpr Rel α ι δ}
      {H : Heading α ι} (condition : Condition α ι δ)
      (hExpr : HasHeading expr Γ H)
      (hCondition : Condition.WellFormed H condition) :
      HasHeading (.select condition expr) Γ H
  /-- Projection restricts the heading to a subset. -/
  | project {Γ : Schema Rel α ι} {expr : RawRAExpr Rel α ι δ}
      {H : Heading α ι} (A : Finset α)
      (hExpr : HasHeading expr Γ H) (hAH : A ⊆ H.attrs) :
      HasHeading (.project A expr) Γ (H.project A hAH)
  /-- Compatible headings combine by union. -/
  | join {Γ : Schema Rel α ι} {left right : RawRAExpr Rel α ι δ}
      {H K : Heading α ι}
      (hLeft : HasHeading left Γ H) (hRight : HasHeading right Γ K)
      (hCompatible : Heading.Compatible H K) :
      HasHeading (.join left right) Γ (H.join K)
  /-- Renaming requires a fresh target attribute. -/
  | rename {Γ : Schema Rel α ι} {expr : RawRAExpr Rel α ι δ}
      {H : Heading α ι} {source target : α}
      (hExpr : HasHeading expr Γ H)
      (hSource : source ∈ H.attrs) (hTarget : target ∉ H.attrs) :
      HasHeading (.rename source target expr) Γ (H.rename hSource hTarget)
  /-- Union preserves the common heading. -/
  | union {Γ : Schema Rel α ι} {left right : RawRAExpr Rel α ι δ}
      {H : Heading α ι}
      (hLeft : HasHeading left Γ H) (hRight : HasHeading right Γ H) :
      HasHeading (.union left right) Γ H
  /-- Difference preserves the common heading. -/
  | difference {Γ : Schema Rel α ι} {left right : RawRAExpr Rel α ι δ}
      {H : Heading α ι}
      (hLeft : HasHeading left Γ H) (hRight : HasHeading right Γ H) :
      HasHeading (.difference left right) Γ H

/-- An expression is well formed when it has a heading. -/
@[expose] public def WellFormed
    (Γ : Schema Rel α ι) (expr : RawRAExpr Rel α ι δ) : Prop :=
  ∃ H, expr.HasHeading Γ H

end RelAlg.RawRAExpr

namespace RelAlg.RawRAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

/-- The typing rules assign at most one heading. -/
public theorem HasHeading.unique
    {Γ : Schema Rel α ι} {expr : RawRAExpr Rel α ι δ} {H K : Heading α ι}
    (hH : expr.HasHeading Γ H) (hK : expr.HasHeading Γ K) : H = K := by
  induction hH generalizing K with
  | relation => cases hK; rfl
  | empty => cases hK; rfl
  | top => cases hK; rfl
  | singleton => cases hK; rfl
  | select condition _ _ ih =>
      cases hK with
      | select _ hExpr _ => exact ih hExpr
  | project A _ _ ih =>
      cases hK with
      | project _ hExpr _ => cases ih hExpr; rfl
  | join _ _ _ ihLeft ihRight =>
      cases hK with
      | join hLeft hRight _ => cases ihLeft hLeft; cases ihRight hRight; rfl
  | rename _ _ _ ih =>
      cases hK with
      | rename hExpr _ _ => cases ih hExpr; rfl
  | union _ _ ihLeft _ =>
      cases hK with
      | union hLeft _ => exact ihLeft hLeft
  | difference _ _ ihLeft _ =>
      cases hK with
      | difference hLeft _ => exact ihLeft hLeft

end RelAlg.RawRAExpr

------------------------------------------------------------
-- Checked Expressions
------------------------------------------------------------

namespace RelAlg

/-- Raw syntax with a heading justified by typing rules. -/
public structure RAExpr
    {Rel α ι : Type}
    [RelationNames Rel] [Attributes α] [Sorts ι]
    (Γ : Schema Rel α ι) (δ : ι → Type) where
  /-- The underlying proof-free expression. -/
  raw : RawRAExpr Rel α ι δ
  /-- The relation heading assigned to the expression. -/
  heading : Heading α ι
  /-- The expression satisfies its heading judgment. -/
  wf : raw.HasHeading Γ heading

end RelAlg

namespace RelAlg.RAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/-- Read one relation from the schema. -/
@[expose] public def relation (X : Γ.relations) : RAExpr Γ δ :=
  ⟨.relation X.val, Γ.headingOf X, .relation X.property⟩

/-- Form the empty relation at a specified heading. -/
@[expose] public def empty (H : Heading α ι) : RAExpr Γ δ :=
  ⟨.empty H, H, .empty H⟩

/-- Form the relation containing the empty tuple. -/
@[expose] public def top : RAExpr Γ δ :=
  ⟨.top, .empty, .top⟩

/-- Form a singleton relation containing a constant. -/
@[expose] public def singleton (attr : α) (constant : Constant ι δ) :
    RAExpr Γ δ :=
  ⟨.singleton attr constant, Heading.singleton attr constant.sort,
    .singleton attr constant⟩

/-- Select with a condition on the input heading. -/
@[expose] public def select (expr : RAExpr Γ δ) (condition : Condition α ι δ)
    (hCondition : Condition.WellFormed expr.heading condition) : RAExpr Γ δ :=
  ⟨.select condition expr.raw, expr.heading,
    .select condition expr.wf hCondition⟩

/-- Project to a subset of the input attributes. -/
@[expose] public def project (expr : RAExpr Γ δ) (A : Finset α)
    (hA : A ⊆ expr.heading.attrs) :
    RAExpr Γ δ :=
  ⟨.project A expr.raw, expr.heading.project A hA, .project A expr.wf hA⟩

/-- Join inputs with matching shared sorts. -/
@[expose] public def join (left right : RAExpr Γ δ)
    (hCompatible : Heading.Compatible left.heading right.heading) :
    RAExpr Γ δ :=
  ⟨.join left.raw right.raw, left.heading.join right.heading,
    .join left.wf right.wf hCompatible⟩

/-- Rename a live attribute to a fresh target. -/
@[expose] public def rename (expr : RAExpr Γ δ) (source target : α)
    (hSource : source ∈ expr.heading.attrs)
    (hTarget : target ∉ expr.heading.attrs) :
    RAExpr Γ δ :=
  ⟨.rename source target expr.raw, expr.heading.rename hSource hTarget,
    .rename expr.wf hSource hTarget⟩

/-- Unite inputs with the same heading. -/
@[expose] public def union (left right : RAExpr Γ δ)
    (hHeading : left.heading = right.heading) :
    RAExpr Γ δ :=
  ⟨.union left.raw right.raw, left.heading,
    .union left.wf (hHeading.symm ▸ right.wf)⟩

/-- Subtract an input with the same heading. -/
@[expose] public def difference (left right : RAExpr Γ δ)
    (hHeading : left.heading = right.heading) :
    RAExpr Γ δ :=
  ⟨.difference left.raw right.raw, left.heading,
    .difference left.wf (hHeading.symm ▸ right.wf)⟩

/-- Equal raw syntax determines a checked expression. -/
public theorem ext {left right : RAExpr Γ δ}
    (hRaw : left.raw = right.raw) : left = right := by
  cases left with
  | mk leftRaw H hH =>
      cases right with
      | mk rightRaw K hK =>
          dsimp only at hRaw
          subst rightRaw
          cases hH.unique hK
          rfl

/-- Prove a property by checked expression induction. -/
public theorem induction {motive : RAExpr Γ δ → Prop}
    (hRelation : ∀ X, motive (relation X))
    (hEmpty : ∀ H, motive (empty H))
    (hTop : motive top)
    (hSingleton : ∀ attr constant, motive (singleton attr constant))
    (hSelect : ∀ expr condition hCondition, motive expr →
      motive (select expr condition hCondition))
    (hProject : ∀ expr A hA, motive expr → motive (project expr A hA))
    (hJoin : ∀ left right hCompatible, motive left → motive right →
      motive (join left right hCompatible))
    (hRename : ∀ expr source target hSource hTarget, motive expr →
      motive (rename expr source target hSource hTarget))
    (hUnion : ∀ left right hHeading, motive left → motive right →
      motive (union left right hHeading))
    (hDifference : ∀ left right hHeading, motive left → motive right →
      motive (difference left right hHeading))
    (expr : RAExpr Γ δ) : motive expr := by
  rcases expr with ⟨raw, H, hHeading⟩
  induction raw generalizing H with
  | relation name =>
      cases hHeading with
      | relation hName => exact hRelation ⟨name, hName⟩
  | empty H =>
      cases hHeading
      exact hEmpty H
  | top =>
      cases hHeading
      exact hTop
  | singleton attr constant =>
      cases hHeading
      exact hSingleton attr constant
  | select condition raw ih =>
      cases hHeading with
      | select _ hRaw hCondition =>
          exact hSelect ⟨raw, _, hRaw⟩ condition hCondition (ih _ hRaw)
  | project A raw ih =>
      cases hHeading with
      | project _ hRaw hA => exact hProject ⟨raw, _, hRaw⟩ A hA (ih _ hRaw)
  | join left right ihLeft ihRight =>
      cases hHeading with
      | join hLeft hRight hCompatible =>
          exact hJoin ⟨left, _, hLeft⟩ ⟨right, _, hRight⟩ hCompatible
            (ihLeft _ hLeft) (ihRight _ hRight)
  | rename source target raw ih =>
      cases hHeading with
      | rename hRaw hSource hTarget =>
          exact hRename ⟨raw, _, hRaw⟩ source target hSource hTarget (ih _ hRaw)
  | union left right ihLeft ihRight =>
      cases hHeading with
      | union hLeft hRight =>
          exact hUnion ⟨left, _, hLeft⟩ ⟨right, _, hRight⟩ rfl
            (ihLeft _ hLeft) (ihRight _ hRight)
  | difference left right ihLeft ihRight =>
      cases hHeading with
      | difference hLeft hRight =>
          exact hDifference ⟨left, _, hLeft⟩ ⟨right, _, hRight⟩ rfl
            (ihLeft _ hLeft) (ihRight _ hRight)

end RelAlg.RAExpr

------------------------------------------------------------
-- Heading Computation
------------------------------------------------------------

namespace RelAlg.RawRAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel]
variable [Attributes α]
variable [Sorts ι]
variable {δ : ι → Type}

/--
Compute an expression's heading while checking every
schema-relative side condition.
-/
@[expose] public def heading?
    (expr : RawRAExpr Rel α ι δ)
    (Γ : Schema Rel α ι) :
    Option (Heading α ι) :=
  match expr with
  | .relation name =>
      if hName : name ∈ Γ.relations then
        some (Γ.headingOf ⟨name, hName⟩)
      else
        none
  | .empty H => some H
  | .top => some .empty
  | .singleton attr constant =>
      some (Heading.singleton attr constant.sort)
  | .select condition expr =>
      match expr.heading? Γ with
      | some H =>
          if Condition.WellFormed H condition then
            some H
          else
            none
      | none => none
  | .project attrs expr =>
      match expr.heading? Γ with
      | some H =>
          if hSubset : attrs ⊆ H.attrs then
            some (Heading.project H attrs hSubset)
          else
            none
      | none => none
  | .join left right =>
      match left.heading? Γ, right.heading? Γ with
      | some H, some K =>
          match Heading.compatible? H K with
          | some _ =>
              some (Heading.join H K)
          | none => none
      | _, _ => none
  | .rename source target expr =>
      match expr.heading? Γ with
      | some H =>
          if hSource : source ∈ H.attrs then
            if hTarget : target ∉ H.attrs then
              some (Heading.rename H hSource hTarget)
            else
              none
          else
            none
      | none => none
  | .union left right =>
      match left.heading? Γ, right.heading? Γ with
      | some H, some K =>
          match Heading.same? H K with
          | some _ => some H
          | none => none
      | _, _ => none
  | .difference left right =>
      match left.heading? Γ, right.heading? Γ with
      | some H, some K =>
          match Heading.same? H K with
          | some _ => some H
          | none => none
      | _, _ => none

/- Successful computation satisfies the typing rules. -/
private theorem heading?_sound
    {Γ : Schema Rel α ι} {expr : RawRAExpr Rel α ι δ} {H : Heading α ι}
    (hHeading : expr.heading? Γ = some H) : expr.HasHeading Γ H := by
  induction expr generalizing H with
  | relation name =>
      by_cases hName : name ∈ Γ.relations
      · simp only [heading?, dite_eq_left hName, Option.some.injEq] at hHeading
        cases hHeading
        exact .relation hName
      · simp only [heading?, dite_eq_right hName, reduceCtorEq] at hHeading
  | empty K =>
      simp only [heading?, Option.some.injEq] at hHeading
      cases hHeading
      exact .empty K
  | top =>
      simp only [heading?, Option.some.injEq] at hHeading
      cases hHeading
      exact .top
  | singleton attr constant =>
      simp only [heading?, Option.some.injEq] at hHeading
      cases hHeading
      exact .singleton attr constant
  | select condition expr ih =>
      cases hExpr : expr.heading? Γ with
      | none => simp only [heading?, hExpr, reduceCtorEq] at hHeading
      | some K =>
          by_cases hCondition : Condition.WellFormed K condition
          · simp only [heading?, hExpr, ite_eq_left hCondition,
              Option.some.injEq]
              at hHeading
            cases hHeading
            exact .select condition (ih hExpr) hCondition
          · simp only [heading?, hExpr, ite_eq_right hCondition, reduceCtorEq]
              at hHeading
  | project A expr ih =>
      cases hExpr : expr.heading? Γ with
      | none => simp only [heading?, hExpr, reduceCtorEq] at hHeading
      | some K =>
          by_cases hAK : A ⊆ K.attrs
          · simp only [heading?, hExpr, dite_eq_left hAK, Option.some.injEq]
              at hHeading
            cases hHeading
            exact .project A (ih hExpr) hAK
          · simp only [heading?, hExpr, dite_eq_right hAK,
              reduceCtorEq] at hHeading
  | join left right ihLeft ihRight =>
      cases hLeft : left.heading? Γ with
      | none => simp only [heading?, hLeft, reduceCtorEq] at hHeading
      | some K =>
          cases hRight : right.heading? Γ with
          | none =>
              simp only [heading?, hLeft, hRight, reduceCtorEq] at hHeading
          | some L =>
              cases hCheck : Heading.compatible? K L with
              | none =>
                  simp only [heading?, hLeft, hRight, hCheck, reduceCtorEq]
                    at hHeading
              | some hCompatible =>
                  simp only [heading?, hLeft, hRight, hCheck,
                    Option.some.injEq] at hHeading
                  cases hHeading
                  exact .join (ihLeft hLeft) (ihRight hRight) hCompatible
  | rename source target expr ih =>
      cases hExpr : expr.heading? Γ with
      | none => simp only [heading?, hExpr, reduceCtorEq] at hHeading
      | some K =>
          by_cases hSource : source ∈ K.attrs
          · by_cases hTarget : target ∉ K.attrs
            · simp only [heading?, hExpr, dite_eq_left hSource,
                dite_eq_left hTarget,
                Option.some.injEq] at hHeading
              cases hHeading
              exact .rename (ih hExpr) hSource hTarget
            · simp only [heading?, hExpr, dite_eq_left hSource,
                dite_eq_right hTarget,
                reduceCtorEq] at hHeading
          · simp only [heading?, hExpr, dite_eq_right hSource, reduceCtorEq]
              at hHeading
  | union left right ihLeft ihRight =>
      cases hLeft : left.heading? Γ with
      | none => simp only [heading?, hLeft, reduceCtorEq] at hHeading
      | some K =>
          cases hRight : right.heading? Γ with
          | none =>
              simp only [heading?, hLeft, hRight, reduceCtorEq] at hHeading
          | some L =>
              cases hCheck : Heading.same? K L with
              | none =>
                  simp only [heading?, hLeft, hRight, hCheck, reduceCtorEq]
                    at hHeading
              | some hSame =>
                  simp only [heading?, hLeft, hRight, hCheck,
                    Option.some.injEq] at hHeading
                  cases hHeading
                  have hKL := hSame.eq
                  subst L
                  exact .union (ihLeft hLeft) (ihRight hRight)
  | difference left right ihLeft ihRight =>
      cases hLeft : left.heading? Γ with
      | none => simp only [heading?, hLeft, reduceCtorEq] at hHeading
      | some K =>
          cases hRight : right.heading? Γ with
          | none =>
              simp only [heading?, hLeft, hRight, reduceCtorEq] at hHeading
          | some L =>
              cases hCheck : Heading.same? K L with
              | none =>
                  simp only [heading?, hLeft, hRight, hCheck, reduceCtorEq]
                    at hHeading
              | some hSame =>
                  simp only [heading?, hLeft, hRight, hCheck,
                    Option.some.injEq] at hHeading
                  cases hHeading
                  have hKL := hSame.eq
                  subst L
                  exact .difference (ihLeft hLeft) (ihRight hRight)

/- Every derivable heading is returned by computation. -/
private theorem heading?_complete
    {Γ : Schema Rel α ι} {expr : RawRAExpr Rel α ι δ} {H : Heading α ι}
    (hHeading : expr.HasHeading Γ H) : expr.heading? Γ = some H := by
  induction hHeading with
  | relation hName => simp only [heading?, dite_eq_left hName]
  | empty H => rfl
  | top => rfl
  | singleton attr constant => rfl
  | select condition _ hCondition ih =>
      simp only [heading?, ih, ite_eq_left hCondition]
  | project A _ hAH ih => simp only [heading?, ih, dite_eq_left hAH]
  | @join Γ left right H K _ _ hCompatible ihLeft ihRight =>
      obtain ⟨hChecked, hCheck⟩ := Option.isSome_iff_exists.mp
        ((Heading.compatible?_isSome_iff H K).mpr ⟨hCompatible⟩)
      simp only [heading?, ihLeft, ihRight, hCheck]
  | rename _ hSource hTarget ih =>
      simp only [heading?, ih, dite_eq_left hSource, dite_eq_left hTarget]
  | @union Γ left right H _ _ ihLeft ihRight =>
      obtain ⟨hChecked, hCheck⟩ := Option.isSome_iff_exists.mp
        (Heading.same?_complete (Heading.Same.refl H))
      simp only [heading?, ihLeft, ihRight, hCheck]
  | @difference Γ left right H _ _ ihLeft ihRight =>
      obtain ⟨hChecked, hCheck⟩ := Option.isSome_iff_exists.mp
        (Heading.same?_complete (Heading.Same.refl H))
      simp only [heading?, ihLeft, ihRight, hCheck]

/-- Heading computation agrees with the typing judgment. -/
public theorem heading?_eq_some_iff
    (expr : RawRAExpr Rel α ι δ) (Γ : Schema Rel α ι) (H : Heading α ι) :
    expr.heading? Γ = some H ↔ expr.HasHeading Γ H :=
  ⟨heading?_sound, heading?_complete⟩

/--
Decide expression well-formedness by inspecting the
computed heading and applying checker correctness.
-/
@[reducible] public instance wellFormedDecidable
    (Γ : Schema Rel α ι) (expr : RawRAExpr Rel α ι δ) :
    Decidable (WellFormed Γ expr) :=
  match hHeading : expr.heading? Γ with
  | none => isFalse fun ⟨H, hH⟩ => by
      have hSome := (heading?_eq_some_iff expr Γ H).mpr hH
      rw [hHeading] at hSome
      cases hSome
  | some H => isTrue ⟨H, (heading?_eq_some_iff expr Γ H).mp hHeading⟩

end RelAlg.RawRAExpr

------------------------------------------------------------
-- Raw Expression Conversion
------------------------------------------------------------

namespace RelAlg.RawRAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel]
variable [Attributes α]
variable [Sorts ι]
variable {δ : ι → Type}

/--
Convert raw syntax to a checked expression when heading
computation succeeds.
-/
@[expose] public def toRAExpr?
    (expr : RawRAExpr Rel α ι δ)
    (Γ : Schema Rel α ι) :
    Option (RAExpr Γ δ) :=
  (expr.heading? Γ).attach.map fun result =>
    ⟨expr, result.val,
      (heading?_eq_some_iff expr Γ result.val).mp result.property⟩

/--
Every successful conversion packages the exact raw
expression supplied for conversion.
-/
public theorem raw_eq_of_toRAExpr?_eq_some
    {Γ : Schema Rel α ι}
    {expr : RawRAExpr Rel α ι δ}
    {checked : RAExpr Γ δ}
    (hConversion : expr.toRAExpr? Γ = some checked) :
    checked.raw = expr := by
  unfold toRAExpr? at hConversion
  cases hAttached : (expr.heading? Γ).attach with
  | none =>
      simp only [hAttached, Option.map_none, reduceCtorEq]
        at hConversion
  | some result =>
      simp only [hAttached, Option.map_some,
        Option.some.injEq] at hConversion
      cases hConversion
      rfl

/--
Conversion success is equivalent to expression
well-formedness.
-/
public theorem toRAExpr?_isSome_iff
    (expr : RawRAExpr Rel α ι δ)
    (Γ : Schema Rel α ι) :
    (expr.toRAExpr? Γ).isSome = true ↔
      WellFormed Γ expr := by
  simp only [toRAExpr?, Option.isSome_map,
    Option.isSome_attach]
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨H, hHeading⟩
    exact ⟨H, (heading?_eq_some_iff expr Γ H).mp hHeading⟩
  · rintro ⟨H, hHeading⟩
    exact ⟨H, (heading?_eq_some_iff expr Γ H).mpr hHeading⟩

end RelAlg.RawRAExpr
