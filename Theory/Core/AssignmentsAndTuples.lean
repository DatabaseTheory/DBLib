/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.Core.Assignment
public import Theory.Core.Tuple

/-!
Named outputs connect assignments and tuples.
Ordered lookup determines each named output's sort.
Output matching applies to arbitrary named lists,
including aliases, independently of a query language.
Realization, uniqueness, and range laws characterize
this correspondence.
-/

noncomputable section

------------------------------------------------------------
-- Named Output Lookup
------------------------------------------------------------

namespace VariableContext

variable {α ι : Type} [Attributes α]

/--
Find the first output variable for a known attribute.

API tags: `kernel-reducible`.
Reduction requires a reducing list and attribute equality.
-/
@[expose] public def outputVariable (out : List (α × SortedVar ι))
    (a : (out.map Prod.fst).toFinset) : SortedVar ι :=
  let found := out.find? fun p => decide (p.1 = a.val)
  have hSome : found.isSome = true := by
    apply List.find?_isSome.mpr
    obtain ⟨p, hp, ha⟩ := List.mem_map.mp (List.mem_toFinset.mp a.property)
    exact ⟨p, hp, decide_eq_true ha⟩
  (found.get hSome).2

/-- Lookup returns an entry from the output list. -/
public theorem outputVariable_mem (out : List (α × SortedVar ι))
    (a : (out.map Prod.fst).toFinset) :
    (a.val, outputVariable out a) ∈ out := by
  let found := out.find? fun p => decide (p.1 = a.val)
  have hSome : found.isSome = true := by
    apply List.find?_isSome.mpr
    obtain ⟨p, hp, ha⟩ := List.mem_map.mp (List.mem_toFinset.mp a.property)
    exact ⟨p, hp, decide_eq_true ha⟩
  have hFound := (Option.some_get hSome).symm
  have hTest := List.find?_some
    (p := fun p : α × SortedVar ι => decide (p.1 = a.val))
    (l := out) hFound
  have hName : (found.get hSome).1 = a.val := of_decide_eq_true hTest
  change (a.val, (found.get hSome).2) ∈ out
  rw [← hName]
  exact List.mem_of_find?_eq_some hFound

end VariableContext

------------------------------------------------------------
-- Output Headings
------------------------------------------------------------

namespace VariableContext

variable {α ι : Type} [Attributes α] [Sorts ι]

/--
Build the heading described by a named output list.
The first occurrence determines a repeated name's sort.

API tags: `kernel-reducible`.
Reduction requires a reducing list and attribute equality.
-/
@[expose] public def outputHeading (out : List (α × SortedVar ι)) :
    Heading α ι where
  attrs := (out.map Prod.fst).toFinset
  sort := fun a => (outputVariable out a).sort

/-- Unique output names have their listed sorts. -/
public theorem outputHeading_sort (out : List (α × SortedVar ι))
    (hDistinct : (out.map Prod.fst).Nodup)
    {a : α} {x : SortedVar ι} (hx : (a, x) ∈ out)
    (ha : a ∈ (outputHeading out).attrs) :
    (outputHeading out).sort ⟨a, ha⟩ = x.sort := by
  have hPair := List.inj_on_of_nodup_map hDistinct
    (outputVariable_mem out ⟨a, ha⟩) hx rfl
  exact congrArg (fun p : α × SortedVar ι => p.2.sort) hPair

/-- The computed heading agrees with a typed output list. -/
public theorem outputHeading_eq
    (out : List (α × SortedVar ι)) (H : Heading α ι)
    (hDistinct : (out.map Prod.fst).Nodup)
    (hAttrs : (out.map Prod.fst).toFinset = H.attrs)
    (hSorts : ∀ a x, (a, x) ∈ out →
      ∃ ha : a ∈ H.attrs, x.sort = H.sort ⟨a, ha⟩) :
    outputHeading out = H := by
  apply Heading.Same.eq
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    exact hAttrs ▸ ha
  · intro a ha
    change a ∈ (out.map Prod.fst).toFinset
    exact hAttrs.symm ▸ ha
  · intro a
    obtain ⟨⟨b, x⟩, hx, hb⟩ :=
      List.mem_map.mp (List.mem_toFinset.mp a.property)
    change b = a.val at hb
    subst b
    obtain ⟨_, hSort⟩ := hSorts a.val x hx
    exact (outputHeading_sort out hDistinct hx a.property).trans hSort

end VariableContext

namespace VariableContext

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/-- Listed variables give the corresponding tuple values. -/
public def OutputMatches (out : List (α × SortedVar ι))
    (σ : Assignment δ) {H : Heading α ι}
    (t : SortedTuple H δ) : Prop :=
  ∀ a x, (a, x) ∈ out →
    SortedTuple.value? t a = some ⟨x.sort, σ x⟩

/-- Matching is pointwise equality of tagged values. -/
public theorem outputMatches_iff (out : List (α × SortedVar ι))
    (σ : Assignment δ) {H : Heading α ι}
    (t : SortedTuple H δ) :
    OutputMatches out σ t ↔
      ∀ a x, (a, x) ∈ out →
        SortedTuple.value? t a = some ⟨x.sort, σ x⟩ :=
  Iff.rfl

/- A sort transport leaves the tagged value unchanged. -/
omit [Sorts ι] [Interpretation δ] in
private theorem tagged_cast {s s' : ι} (h : s = s') (d : δ s) :
    (⟨s', cast (congrArg δ h) d⟩ : DataValue δ) = ⟨s, d⟩ := by
  cases h
  rfl

end VariableContext

------------------------------------------------------------
-- Assignment Extension
------------------------------------------------------------

namespace VariableContext

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/-- Realize a tuple while preserving unlisted variables. -/
public theorem exists_assignment (out : List (α × SortedVar ι))
    {H : Heading α ι} (t : SortedTuple H δ)
    (σ₀ : Assignment δ)
    (hSorts : ∀ a x, (a, x) ∈ out →
      ∃ ha : a ∈ H.attrs, x.sort = H.sort ⟨a, ha⟩)
    (hVars : (out.map Prod.snd).Nodup) :
    ∃ σ, OutputMatches out σ t ∧
      ∀ x, x ∉ out.map Prod.snd → σ x = σ₀ x := by
  induction out with
  | nil =>
    exact ⟨σ₀, fun _ _ h => False.elim (List.not_mem_nil h),
      fun _ _ => rfl⟩
  | cons p out ih =>
    rcases p with ⟨a, x⟩
    obtain ⟨hNot, hNodup⟩ := List.nodup_cons.mp hVars
    obtain ⟨σ, hMatches, hAgree⟩ := ih
      (fun b y h => hSorts b y (List.mem_cons_of_mem _ h)) hNodup
    obtain ⟨ha, hSort⟩ := hSorts a x (List.mem_cons_self)
    let d : δ x.sort := cast (congrArg δ hSort.symm) (t ⟨a, ha⟩)
    refine ⟨σ.update x d, ?_, ?_⟩
    · intro b y hMem
      rcases List.mem_cons.mp hMem with hPair | hPair
      · cases hPair
        rw [Assignment.update_same,
          SortedTuple.value?_of_mem t a ha]
        apply congrArg some
        change (⟨H.sort ⟨a, ha⟩, t ⟨a, ha⟩⟩ : DataValue δ) =
          ⟨x.sort, cast (congrArg δ hSort.symm) (t ⟨a, ha⟩)⟩
        exact (tagged_cast hSort.symm (t ⟨a, ha⟩)).symm
      · have hNe : y ≠ x := by
          intro hEq
          apply hNot
          exact List.mem_map.mpr ⟨(b, y), hPair, hEq⟩
        rw [Assignment.update_ne σ d hNe]
        exact hMatches b y hPair
    · intro y hOutside
      have hNe : y ≠ x := by
        intro hEq
        apply hOutside
        exact List.mem_cons.mpr (Or.inl hEq)
      rw [Assignment.update_ne σ d hNe]
      apply hAgree y
      intro hMem
      exact hOutside (List.mem_cons_of_mem _ hMem)

end VariableContext

------------------------------------------------------------
-- Tuple Construction
------------------------------------------------------------

namespace VariableContext

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/-- An assignment determines a unique covered tuple. -/
public theorem existsUnique_tuple (out : List (α × SortedVar ι))
    (σ : Assignment δ) (H : Heading α ι)
    (hDistinct : (out.map Prod.fst).Nodup)
    (hAttrs : (out.map Prod.fst).toFinset = H.attrs)
    (hSorts : ∀ a x, (a, x) ∈ out →
      ∃ ha : a ∈ H.attrs, x.sort = H.sort ⟨a, ha⟩) :
    ∃! t : SortedTuple H δ, OutputMatches out σ t := by
  classical
  have hOutput : ∀ a : H.attrs, ∃ x, (a.val, x) ∈ out := by
    intro a
    have hMem : a.val ∈ out.map Prod.fst := by
      apply List.mem_toFinset.mp
      rw [hAttrs]
      exact a.property
    obtain ⟨⟨b, x⟩, hPair, hEq⟩ := List.mem_map.mp hMem
    exact ⟨x, hEq ▸ hPair⟩
  let variableAt (a : H.attrs) := Classical.choose (hOutput a)
  have hVariable (a : H.attrs) : (a.val, variableAt a) ∈ out :=
    Classical.choose_spec (hOutput a)
  have hSort (a : H.attrs) : (variableAt a).sort = H.sort a := by
    obtain ⟨ha, h⟩ := hSorts a.val (variableAt a) (hVariable a)
    exact h
  let t : SortedTuple H δ := fun a =>
    cast (congrArg δ (hSort a)) (σ (variableAt a))
  have hMatches : OutputMatches out σ t := by
    intro a x hPair
    obtain ⟨ha, _⟩ := hSorts a x hPair
    have hEq : variableAt ⟨a, ha⟩ = x := by
      exact congrArg Prod.snd
        (List.inj_on_of_nodup_map hDistinct
          (hVariable ⟨a, ha⟩) hPair rfl)
    rw [SortedTuple.value?_of_mem t a ha]
    apply congrArg some
    change (⟨H.sort ⟨a, ha⟩,
      cast (congrArg δ (hSort ⟨a, ha⟩))
        (σ (variableAt ⟨a, ha⟩))⟩ : DataValue δ) = _
    have hTagged := tagged_cast (hSort ⟨a, ha⟩)
      (σ (variableAt ⟨a, ha⟩))
    exact hTagged.trans
      (congrArg (fun y => (⟨y.sort, σ y⟩ : DataValue δ)) hEq)
  refine ⟨t, hMatches, ?_⟩
  intro u hMatchesU
  apply SortedTuple.eq_of_value?_eq
  intro a
  by_cases ha : a ∈ H.attrs
  · exact (hMatchesU a (variableAt ⟨a, ha⟩) (hVariable ⟨a, ha⟩)).trans
      (hMatches a (variableAt ⟨a, ha⟩) (hVariable ⟨a, ha⟩)).symm
  · rw [SortedTuple.value?_of_not_mem u a ha,
      SortedTuple.value?_of_not_mem t a ha]

end VariableContext

------------------------------------------------------------
-- Range Guards
------------------------------------------------------------

namespace VariableContext.OutputMatches

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {out : List (α × SortedVar ι)} {H : Heading α ι}
variable {σ : Assignment δ} {t : SortedTuple H δ}

/-- Variable ranges and covered tuple ranges coincide. -/
public theorem range_iff
    (hAttrs : (out.map Prod.fst).toFinset = H.attrs)
    (hMatches : OutputMatches out σ t)
    (Q : (s : ι) → Set (δ s)) :
    (∀ x ∈ out.map Prod.snd, σ x ∈ Q x.sort) ↔
      ∀ a : H.attrs, t a ∈ Q (H.sort a) := by
  constructor
  · intro hRange a
    have hMem : a.val ∈ out.map Prod.fst := by
      apply List.mem_toFinset.mp
      rw [hAttrs]
      exact a.property
    obtain ⟨⟨b, x⟩, hPair, hEq⟩ := List.mem_map.mp hMem
    change b = a.val at hEq
    subst b
    have hValue := hMatches a.val x hPair
    rw [SortedTuple.value?_of_mem t a.val a.property] at hValue
    have hDomain := congrArg
      (fun v : DataValue δ => v.value ∈ Q v.sort)
      (Option.some.inj hValue)
    exact (Iff.of_eq hDomain).mpr
      (hRange x (List.mem_map.mpr ⟨(a.val, x), hPair, rfl⟩))
  · intro hRange x hMem
    obtain ⟨⟨a, y⟩, hPair, hEq⟩ := List.mem_map.mp hMem
    change y = x at hEq
    subst y
    obtain ⟨ha, hValue⟩ :=
      (SortedTuple.value?_eq_some_iff t a _).mp
        (hMatches a x hPair)
    have hDomain := congrArg
      (fun v : DataValue δ => v.value ∈ Q v.sort) hValue
    exact (Iff.of_eq hDomain).mp (hRange ⟨a, ha⟩)

end VariableContext.OutputMatches
