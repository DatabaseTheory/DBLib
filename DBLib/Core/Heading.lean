/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import DBLib.Core.Interpretation
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Sets

/-!
Relation headings assign syntactic sorts locally to finite
attribute sets. Their transformations support named
relational operations. Evidence records matching or
compatible sort assignments independently of a checker.

Lookup characterizations describe the transformations;
extensionality identifies headings with equal lookups.
Exposed operations compute heading transformations, and
checks retain evidence of matching or compatible sorts.

Key declarations:

* `Heading`
-/

------------------------------------------------------------
-- Relation Headings
------------------------------------------------------------

/--
A heading assigns a syntactic domain sort to each
attribute in a finite attribute set.
-/
public structure Heading
    (α ι : Type)
    [Attributes α]
    [Sorts ι] where
  /-- The heading's finite attribute set. -/
  attrs : Finset α
  /-- The sort assigned to each heading attribute. -/
  sort : attrs → ι

namespace Heading

variable {α ι : Type}
variable [Attributes α]
variable [Sorts ι]

/--
Look up an ambient attribute's sort when it belongs to
the heading.
-/
@[expose] public def lookup (H : Heading α ι) (a : α) : Option ι :=
  if h : a ∈ H.attrs then some (H.sort ⟨a, h⟩) else none

/-- Lookup returns the sort of a present attribute. -/
public theorem lookup_of_mem (H : Heading α ι) (a : α)
    (h : a ∈ H.attrs) :
    H.lookup a = some (H.sort ⟨a, h⟩) := by
  simp only [lookup, dite_eq_left h]

/-- Lookup returns nothing for an absent attribute. -/
public theorem lookup_of_not_mem (H : Heading α ι) (a : α)
    (h : a ∉ H.attrs) :
    H.lookup a = none := by
  simp only [lookup, dite_eq_right h]

/-- Missing lookup results characterize absent names. -/
public theorem lookup_eq_none_iff (H : Heading α ι) (a : α) :
    H.lookup a = none ↔ a ∉ H.attrs := by
  by_cases h : a ∈ H.attrs
  · simp only [lookup_of_mem H a h, Option.some_ne_none, h, not_true_eq_false]
  · simp only [lookup_of_not_mem H a h, h, not_false_eq_true]

/-- A returned sort belongs to the named attribute. -/
public theorem lookup_eq_some_iff (H : Heading α ι) (a : α) (s : ι) :
    H.lookup a = some s ↔ ∃ h : a ∈ H.attrs, H.sort ⟨a, h⟩ = s := by
  constructor
  · intro hLookup
    by_cases h : a ∈ H.attrs
    · exact ⟨h, Option.some.inj ((lookup_of_mem H a h).symm.trans hLookup)⟩
    · rw [lookup_of_not_mem H a h] at hLookup
      cases hLookup
  · rintro ⟨h, hSort⟩
    exact (lookup_of_mem H a h).trans (congrArg some hSort)

/--
Interpret a heading's sorts as a local map of Lean
value types.
-/
public abbrev carrier (H : Heading α ι) (δ : ι → Type) : H.attrs → Type :=
  fun a => δ (H.sort a)

/--
A domain interpretation makes every attribute carrier
of a heading a database value domain.
-/
@[reducible] public instance carrierInterpretation
    (H : Heading α ι)
    (δ : ι → Type)
    [Interpretation δ] :
    Interpretation (H.carrier δ) where
  domain := fun a => Interpretation.domain (H.sort a)

/-- The empty heading needs no sort assignments. -/
@[expose] public def empty : Heading α ι where
  attrs := ∅
  sort := fun a => nomatch a

/-- Give one attribute the specified domain sort. -/
@[expose] public def singleton (a : α) (s : ι) : Heading α ι where
  attrs := {a}
  sort := fun _ => s

/-- The empty heading has no attributes. -/
public theorem empty_attrs : (empty : Heading α ι).attrs = ∅ := rfl

/-- Every lookup in the empty heading is absent. -/
public theorem lookup_empty (a : α) :
    (empty : Heading α ι).lookup a = none :=
  lookup_of_not_mem empty a (Finset.notMem_empty a)

/-- A singleton heading has its one named attribute. -/
public theorem singleton_attrs (a : α) (s : ι) :
    (singleton a s).attrs = {a} := rfl

/-- Singleton lookup tests the chosen attribute name. -/
public theorem lookup_singleton (a b : α) (s : ι) :
    (singleton a s).lookup b = if b = a then some s else none := by
  by_cases h : b = a
  · subst b
    rw [lookup_of_mem, ite_eq_left rfl]
    · rfl
    · exact Finset.mem_singleton_self _
  · rw [lookup_of_not_mem, ite_eq_right h]
    exact fun hMem => h (Finset.mem_singleton.mp hMem)

/-- The singleton's named attribute has its given sort. -/
public theorem lookup_singleton_self (a : α) (s : ι) :
    (singleton a s).lookup a = some s := by
  simp only [lookup_singleton, ite_true]

/--
Restrict a heading's sort assignment to a finite subset
of its attributes.
-/
@[expose] public def project
    (H : Heading α ι)
    (A : Finset α)
    (hAH : A ⊆ H.attrs) :
    Heading α ι where
  attrs := A
  sort := fun a => H.sort ⟨a.val, hAH a.property⟩

/-- Projection has exactly the selected attributes. -/
public theorem project_attrs (H : Heading α ι) (A : Finset α)
    (hAH : A ⊆ H.attrs) : (H.project A hAH).attrs = A := rfl

/-- Projection preserves each selected attribute sort. -/
public theorem project_sort (H : Heading α ι) (A : Finset α)
    (hAH : A ⊆ H.attrs) (a : A) :
    (H.project A hAH).sort a = H.sort ⟨a.val, hAH a.property⟩ := rfl

/-- Projection retains only lookups in the selected set. -/
public theorem lookup_project (H : Heading α ι) (A : Finset α)
    (hAH : A ⊆ H.attrs) (a : α) :
    (H.project A hAH).lookup a = if a ∈ A then H.lookup a else none := by
  by_cases h : a ∈ A
  · rw [lookup_of_mem _ _ h, ite_eq_left h, lookup_of_mem _ _ (hAH h)]
    rfl
  · rw [lookup_of_not_mem _ _ h, ite_eq_right h]

/-- Selecting every attribute leaves the heading intact. -/
public theorem project_self (H : Heading α ι) :
    H.project H.attrs (Finset.Subset.refl _) = H := by
  cases H
  rfl

/-- Successive projections retain the final selection. -/
public theorem project_project (H : Heading α ι) (A B : Finset α)
    (hAH : A ⊆ H.attrs) (hBA : B ⊆ A) :
    (H.project A hAH).project B hBA = H.project B (hBA.trans hAH) := rfl

/--
Rename a live attribute to a fresh target while
preserving its domain sort.
-/
@[expose] public def rename
    (H : Heading α ι)
    {source target : α}
    (hSource : source ∈ H.attrs)
    (_hTarget : target ∉ H.attrs) :
    Heading α ι where
  attrs := insert target (H.attrs.erase source)
  sort := fun a =>
    if h : a.val = target then H.sort ⟨source, hSource⟩
    else H.sort ⟨a.val,
      (Finset.mem_erase.mp
        ((Finset.mem_insert.mp a.property).resolve_left h)).2⟩

/--
Form the union heading, taking the left sort on shared
attributes.
-/
@[expose] public def join (H K : Heading α ι) : Heading α ι where
  attrs := H.attrs ∪ K.attrs
  sort := fun a =>
    if hH : a.val ∈ H.attrs then
      H.sort ⟨a.val, hH⟩
    else
      K.sort ⟨a.val, (Finset.mem_union.mp a.property).resolve_left hH⟩

/--
Evidence that two headings have matching attributes
and assigned sorts.
-/
public structure Same (H K : Heading α ι) : Type where
  /-- Every left attribute occurs on the right. -/
  left_subset : H.attrs ⊆ K.attrs
  /-- Every right attribute occurs on the left. -/
  right_subset : K.attrs ⊆ H.attrs
  /-- Corresponding attributes have the same sort. -/
  sort_eq :
    ∀ a : H.attrs,
      H.sort a = K.sort ⟨a.val, left_subset a.property⟩

/--
Evidence that shared attribute names have the same sort
in both headings.
-/
public structure Compatible (H K : Heading α ι) : Type where
  /-- Shared attributes have equal sorts. -/
  sort_eq :
    ∀ a : {a : α // a ∈ H.attrs ∩ K.attrs},
      H.sort ⟨a.val, (Finset.mem_inter.mp a.property).1⟩ =
        K.sort ⟨a.val, (Finset.mem_inter.mp a.property).2⟩

/-- Matching attributes and sorts make headings equal. -/
public theorem Same.eq
    {H K : Heading α ι}
    (hSame : Same H K) :
    H = K := by
  cases H with
  | mk A sortH =>
      cases K with
      | mk B sortK =>
          have hAttrs : A = B :=
            Finset.Subset.antisymm hSame.left_subset hSame.right_subset
          subst B
          congr
          funext a
          simpa only [Subtype.coe_eta] using hSame.sort_eq a

/-- Agreement on every lookup determines a heading. -/
public theorem eq_of_lookup_eq {H K : Heading α ι}
    (hLookup : ∀ a, H.lookup a = K.lookup a) : H = K := by
  have hHK : H.attrs ⊆ K.attrs := by
    intro a h
    exact ((lookup_eq_some_iff K a (H.sort ⟨a, h⟩)).mp
      ((hLookup a).symm.trans (lookup_of_mem H a h))).choose
  have hKH : K.attrs ⊆ H.attrs := by
    intro a h
    exact ((lookup_eq_some_iff H a (K.sort ⟨a, h⟩)).mp
      ((hLookup a).trans (lookup_of_mem K a h))).choose
  apply Same.eq ⟨hHK, hKH, ?_⟩
  intro a
  exact Option.some.inj ((lookup_of_mem H a.val a.property).symm.trans
    ((hLookup a.val).trans (lookup_of_mem K a.val (hHK a.property))))

/-- Every heading has sameness evidence with itself. -/
public def Same.refl (H : Heading α ι) : Same H H where
  left_subset := Finset.Subset.refl _
  right_subset := Finset.Subset.refl _
  sort_eq := fun _ => rfl

/-- Sameness evidence can be used in either direction. -/
public def Same.symm {H K : Heading α ι} (hSame : Same H K) : Same K H where
  left_subset := hSame.right_subset
  right_subset := hSame.left_subset
  sort_eq := fun a =>
    (hSame.sort_eq ⟨a.val, hSame.right_subset a.property⟩).symm

/-- Sameness evidence composes across three headings. -/
public def Same.trans {H K H₁ : Heading α ι}
    (hHK : Same H K) (hKH₁ : Same K H₁) : Same H H₁ where
  left_subset := hHK.left_subset.trans hKH₁.left_subset
  right_subset := hKH₁.right_subset.trans hHK.right_subset
  sort_eq := fun a => (hHK.sort_eq a).trans
    (hKH₁.sort_eq ⟨a.val, hHK.left_subset a.property⟩)

/-- Every heading agrees with itself on shared sorts. -/
public def Compatible.refl (H : Heading α ι) : Compatible H H where
  sort_eq := fun _ => rfl

/-- Agreement on shared sorts is symmetric. -/
public def Compatible.symm {H K : Heading α ι}
    (hCompatible : Compatible H K) : Compatible K H where
  sort_eq := fun a => (hCompatible.sort_eq
    ⟨a.val, Finset.mem_inter.mpr (Finset.mem_inter.mp a.property).symm⟩).symm

/--
A renamed heading replaces its source attribute name.
-/
public theorem rename_attrs
    (H : Heading α ι) {source target : α}
    (hSource : source ∈ H.attrs) (hTarget : target ∉ H.attrs) :
    (H.rename hSource hTarget).attrs =
      insert target (H.attrs.erase source) := by rfl

/-- Rename membership distinguishes the new target name. -/
public theorem mem_rename
    (H : Heading α ι) {source target : α}
    (hSource : source ∈ H.attrs) (hTarget : target ∉ H.attrs) (a : α) :
    a ∈ (H.rename hSource hTarget).attrs ↔
      a = target ∨ (a ≠ source ∧ a ∈ H.attrs) := by
  simp only [rename, Finset.mem_insert, Finset.mem_erase]

/--
The renamed target carries the source's original sort.
-/
public theorem lookup_rename_target
    (H : Heading α ι) {source target : α}
    (hSource : source ∈ H.attrs) (hTarget : target ∉ H.attrs) :
    (H.rename hSource hTarget).lookup target =
      some (H.sort ⟨source, hSource⟩) := by
  simp only [lookup, rename, Finset.mem_insert_self, dite_eq_left]

/--
The old source is absent after renaming to a fresh name.
-/
public theorem lookup_rename_source
    (H : Heading α ι) {source target : α}
    (hSource : source ∈ H.attrs) (hTarget : target ∉ H.attrs) :
    (H.rename hSource hTarget).lookup source = none := by
  have hNe : source ≠ target := by
    intro hEq
    exact hTarget (hEq ▸ hSource)
  simp only [lookup, rename, Finset.mem_insert, Finset.mem_erase,
    hNe, ne_eq, not_true_eq_false, false_and, or_self, dite_eq_right,
    not_false_eq_true]

/--
Renaming leaves every other attribute lookup unchanged.
-/
public theorem lookup_rename_of_ne
    (H : Heading α ι) {source target a : α}
    (hSource : source ∈ H.attrs) (hTarget : target ∉ H.attrs)
    (hSourceNe : a ≠ source) (hTargetNe : a ≠ target) :
    (H.rename hSource hTarget).lookup a = H.lookup a := by
  by_cases hMem : a ∈ H.attrs
  · simp only [lookup, rename, Finset.mem_insert,
      Finset.mem_erase, hTargetNe, ne_eq, hSourceNe, hMem, not_false_eq_true,
      true_and, or_true, dite_eq_left, dite_eq_right]
  · simp only [lookup, rename, Finset.mem_insert,
      Finset.mem_erase, hTargetNe, hMem, and_false, or_self, dite_eq_right,
      not_false_eq_true]

/-- Join uses the union of its headings' attribute sets. -/
public theorem join_attrs (H K : Heading α ι) :
    (H.join K).attrs = H.attrs ∪ K.attrs := by rfl

/-- Every left attribute remains present in the join. -/
public theorem left_subset_join (H K : Heading α ι) :
    H.attrs ⊆ (H.join K).attrs := by
  rw [join_attrs]
  exact Finset.subset_union_left

/-- Every right attribute remains present in the join. -/
public theorem right_subset_join (H K : Heading α ι) :
    K.attrs ⊆ (H.join K).attrs := by
  rw [join_attrs]
  exact Finset.subset_union_right

/--
An attribute occurs in a join when either input has it.
-/
public theorem mem_join (H K : Heading α ι) (a : α) :
    a ∈ (H.join K).attrs ↔ a ∈ H.attrs ∨ a ∈ K.attrs := by
  exact Finset.mem_union

/--
Join retains the sort from its left input when present.
-/
public theorem lookup_join_of_mem_left
    (H K : Heading α ι) {a : α} (hMem : a ∈ H.attrs) :
    (H.join K).lookup a = H.lookup a := by
  simp only [lookup, join, Finset.mem_union, hMem, true_or, dite_eq_left]

/-- Outside the left input, join reads the right input. -/
public theorem lookup_join_of_not_mem_left
    (H K : Heading α ι) {a : α} (hMem : a ∉ H.attrs) :
    (H.join K).lookup a = K.lookup a := by
  by_cases hK : a ∈ K.attrs
  · simp only [lookup, join, Finset.mem_union, hMem, hK, or_true, dite_eq_left,
      not_false_eq_true, dite_eq_right]
  · simp only [lookup, join, Finset.mem_union, hMem, hK, or_self,
      not_false_eq_true, dite_eq_right]

/-- A compatible join retains every right input sort. -/
public theorem lookup_join_of_mem_right
    (H K : Heading α ι) (hCompatible : Compatible H K)
    {a : α} (hMem : a ∈ K.attrs) :
    (H.join K).lookup a = K.lookup a := by
  by_cases hH : a ∈ H.attrs
  · rw [lookup_join_of_mem_left H K hH]
    simp only [lookup, dite_eq_left hH, dite_eq_left hMem]
    exact congrArg some
      (hCompatible.sort_eq ⟨a, Finset.mem_inter.mpr ⟨hH, hMem⟩⟩)
  · exact lookup_join_of_not_mem_left H K hH

end Heading

------------------------------------------------------------
-- Heading Checks
------------------------------------------------------------

namespace Heading

variable {α ι : Type} [Attributes α] [Sorts ι]

/--
Compare headings while retaining evidence that their
attributes and sorts match.
-/
@[expose] public def same? (H K : Heading α ι) : Option (Same H K) :=
  if hHK : H.attrs ⊆ K.attrs then
    if hKH : K.attrs ⊆ H.attrs then
      if hSort :
          ∀ a : H.attrs,
            H.sort a = K.sort ⟨a.val, hHK a.property⟩ then
        some ⟨hHK, hKH, hSort⟩
      else
        none
    else
      none
  else
    none

/--
Check natural-join compatibility while retaining
shared-sort equalities.
-/
@[expose] public def compatible? (H K : Heading α ι) :
    Option (Compatible H K) :=
  if hSort :
      ∀ a : {a : α // a ∈ H.attrs ∩ K.attrs},
        H.sort ⟨a.val, (Finset.mem_inter.mp a.property).1⟩ =
          K.sort ⟨a.val, (Finset.mem_inter.mp a.property).2⟩ then
    some ⟨hSort⟩
  else
    none

/--
The deterministic comparison accepts retained
sameness evidence.
-/
public theorem same?_complete
    {H K : Heading α ι}
    (hSame : Same H K) :
    (same? H K).isSome = true := by
  simp only [same?, dite_eq_left hSame.left_subset,
    dite_eq_left hSame.right_subset,
    dite_eq_left hSame.sort_eq, Option.isSome_some]

/--
Comparison succeeds exactly when the headings have
matching attributes and sorts.
-/
public theorem same?_isSome_iff
    (H K : Heading α ι) :
    (same? H K).isSome = true ↔ Nonempty (Same H K) := by
  constructor
  · intro hSome
    cases hCheck : same? H K with
    | none =>
        simp only [hCheck, Option.isSome_none, Bool.false_eq_true] at hSome
    | some hSame => exact ⟨hSame⟩
  · rintro ⟨hSame⟩
    exact same?_complete hSame

/--
Compatibility checking succeeds exactly when shared
attributes have the same sort.
-/
public theorem compatible?_isSome_iff
    (H K : Heading α ι) :
    (compatible? H K).isSome = true ↔ Nonempty (Compatible H K) := by
  constructor
  · intro hSome
    cases hCheck : compatible? H K with
    | none =>
        simp only [hCheck, Option.isSome_none, Bool.false_eq_true] at hSome
    | some hCompatible => exact ⟨hCompatible⟩
  · rintro ⟨hCompatible⟩
    simp only [compatible?, dite_eq_left hCompatible.sort_eq,
      Option.isSome_some]

end Heading

------------------------------------------------------------
-- Heading Identities
------------------------------------------------------------

namespace Heading

variable {α ι : Type} [Attributes α] [Sorts ι]

/-- Projecting to zero columns gives the empty heading. -/
public theorem project_empty (H : Heading α ι) :
    H.project ∅ (Finset.empty_subset _) = Heading.empty := by
  apply eq_of_lookup_eq
  intro a
  rw [lookup_project, lookup_empty, ite_eq_right (Finset.notMem_empty a)]

/-- A singleton projection keeps the column's local sort. -/
public theorem project_singleton (H : Heading α ι) (b : H.attrs) :
    H.project {b.val} (Finset.singleton_subset_iff.mpr b.property) =
      Heading.singleton b.val (H.sort b) := by
  apply Heading.eq_of_lookup_eq
  intro a
  rw [Heading.lookup_project, Heading.lookup_singleton]
  by_cases h : a = b.val
  · subst a
    rw [ite_eq_left (Finset.mem_singleton_self _), ite_eq_left rfl,
      Heading.lookup_of_mem _ _ b.property]
  · rw [ite_eq_right (fun hMem => h (Finset.mem_singleton.mp hMem)),
      ite_eq_right h]

/-- A renamed unary heading has only the target column. -/
public theorem rename_singleton (b a : α) (s : ι)
    (hNe : a ≠ b) :
    (Heading.singleton b s).rename
      (Finset.mem_singleton_self b)
      (fun hMem => hNe (Finset.mem_singleton.mp hMem)) =
        Heading.singleton a s := by
  apply Heading.eq_of_lookup_eq
  intro c
  by_cases hca : c = a
  · subst c
    erw [Heading.lookup_rename_target, Heading.lookup_singleton_self]
    rfl
  · rw [Heading.lookup_of_not_mem, Heading.lookup_of_not_mem]
    · exact fun hMem => hca (Finset.mem_singleton.mp hMem)
    · erw [Heading.mem_rename]
      rintro (h | ⟨hNe', hMem⟩)
      · exact hca h
      · exact hNe' (Finset.mem_singleton.mp hMem)

/-- A compatible larger heading absorbs a left join. -/
public theorem join_eq_right (H K : Heading α ι)
    (hCompatible : Compatible H K) (hSubset : H.attrs ⊆ K.attrs) :
    H.join K = K := by
  apply eq_of_lookup_eq
  intro a
  by_cases ha : a ∈ H.attrs
  · exact lookup_join_of_mem_right H K hCompatible (hSubset ha)
  · exact lookup_join_of_not_mem_left H K ha

/-- A join projects back to its left input heading. -/
public theorem project_join_left (H K : Heading α ι) :
    (H.join K).project H.attrs (left_subset_join H K) = H := by
  apply eq_of_lookup_eq
  intro a
  rw [lookup_project]
  by_cases ha : a ∈ H.attrs
  · rw [ite_eq_left ha, lookup_join_of_mem_left H K ha]
  · rw [ite_eq_right ha, lookup_of_not_mem _ _ ha]

/-- A compatible join projects back to its right input. -/
public theorem project_join_right (H K : Heading α ι)
    (hCompatible : Compatible H K) :
    (H.join K).project K.attrs (right_subset_join H K) = K := by
  apply eq_of_lookup_eq
  intro a
  rw [lookup_project]
  by_cases ha : a ∈ K.attrs
  · rw [ite_eq_left ha, lookup_join_of_mem_right H K hCompatible ha]
  · rw [ite_eq_right ha, lookup_of_not_mem _ _ ha]

end Heading
