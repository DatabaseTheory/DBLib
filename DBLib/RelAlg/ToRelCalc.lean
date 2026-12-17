/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import DBLib.RelAlg.Semantics
public import DBLib.RelCalc.Quantifiers
import DBLib.RelCalc.Renaming
import DBLib.RelAlg.Properties
public import DBLib.Core.Enumeration
public import DBLib.Core.AssignmentsAndTuples
public import DBLib.Core.Query
public import DBLib.RelCalc.AdomSemantics
public import DBLib.RelCalc.Syntax
import Mathlib.SetTheory.Cardinal.Order

/-!
Translate algebra syntax to calculus using ordered
attribute lists and consecutive natural-number variables.
Raw construction takes syntax and a schema, without an
instance or a source well-formedness certificate.

The construction is total on malformed syntax. Separate
typing and correctness proofs show that checked sources
preserve headings and answers on every input instance.
The generated formula retains every source constant.
Calculus uses fixed whole-instance and whole-query active
domains, including constants under negation. Algebra
includes arbitrary empty relations and nullary truth;
calculus outputs may alias variables.

The checked translator computes its own output heading.
Its correctness certificate aligns the heading and
active-domain denotation with the source. The final
existence theorem chooses an attribute order classically,
so its statement requires no order assumption.

Key declarations:

* `RelAlg.RawRAExpr.toRelCalc`
* `RelAlg.RAExpr.toRelCalc`
* `RelAlg.RAExpr.toRelCalc_correct`
* `RelAlg.RAExpr.exists_relCalc`
-/

------------------------------------------------------------
-- Private Assignment and Tuple Witnesses
------------------------------------------------------------

namespace VariableContext.OutputMatches

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {out : List (α × SortedVar ι)} {H : Heading α ι}
variable {σ σ' : Assignment δ} {t : SortedTuple H δ}

/- Agreement on the listed variables preserves matching. -/
private theorem congr_assignment
    (hAgree : ∀ x ∈ out.map Prod.snd, σ x = σ' x) :
    OutputMatches out σ t ↔ OutputMatches out σ' t := by
  rw [outputMatches_iff, outputMatches_iff]
  constructor
  · intro h a x hMem
    rw [← hAgree x (List.mem_map.mpr ⟨(a, x), hMem, rfl⟩)]
    exact h a x hMem
  · intro h a x hMem
    rw [hAgree x (List.mem_map.mpr ⟨(a, x), hMem, rfl⟩)]
    exact h a x hMem

end VariableContext.OutputMatches


------------------------------------------------------------
-- Alignment of Named Views
------------------------------------------------------------

namespace VariableContext

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/- Updating disjoint names preserves observations. -/
omit [Attributes α] [Interpretation δ] in
private theorem agree_outside
    (left right : List (SortedVar ι))
    (hDisjoint : Disjoint left.toFinset right.toFinset)
    (σ σ' : Assignment δ)
    (hOutside : ∀ x, x ∉ right → σ' x = σ x) :
    ∀ x ∈ left, σ' x = σ x := by
  intro x hx
  apply hOutside x
  intro hRight
  exact Finset.disjoint_left.mp hDisjoint
    (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hRight)

/-
Align two views of one tuple by extending only the right
variables within fixed domains. The right variables are
distinct and disjoint from the left; left aliases are
permitted, and every unbound variable retains its value.
-/
private theorem exists_assignment_align_iff
    (left right : List (α × SortedVar ι)) {H : Heading α ι}
    (t : SortedTuple H δ) (σ : Assignment δ)
    (Q : (s : ι) → Set (δ s))
    (hAttrs : (right.map Prod.fst).toFinset = H.attrs)
    (hSorts : ∀ a x, (a, x) ∈ right →
      ∃ ha : a ∈ H.attrs, x.sort = H.sort ⟨a, ha⟩)
    (hVars : (right.map Prod.snd).Nodup)
    (hDisjoint : Disjoint (left.map Prod.snd).toFinset
      (right.map Prod.snd).toFinset)
    (hRange : ∀ a, t a ∈ Q (H.sort a)) :
    OutputMatches left σ t ↔
      ∃ σ', (∀ x, x ∉ right.map Prod.snd → σ' x = σ x) ∧
        (∀ x ∈ right.map Prod.snd, σ' x ∈ Q x.sort) ∧
        OutputMatches left σ' t ∧ OutputMatches right σ' t := by
  constructor
  · intro hMatches
    obtain ⟨σ', hRight, hOutside⟩ :=
      exists_assignment right t σ hSorts hVars
    have hAgree := agree_outside _ _ hDisjoint σ σ' hOutside
    exact ⟨σ', hOutside,
      (OutputMatches.range_iff hAttrs hRight Q).mpr hRange,
      (OutputMatches.congr_assignment hAgree).mpr hMatches, hRight⟩
  · rintro ⟨σ', hOutside, _, hLeft, _⟩
    have hAgree := agree_outside _ _ hDisjoint σ σ' hOutside
    exact (OutputMatches.congr_assignment hAgree).mp hLeft


end VariableContext


------------------------------------------------------------
-- Projection and Alignment Witnesses
------------------------------------------------------------

namespace VariableContext.OutputMatches

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/- Projection leaves every kept observation unchanged. -/
private theorem project_iff (out : List (α × SortedVar ι))
    {H : Heading α ι} (σ : Assignment δ)
    (t : SortedTuple H δ) (A : Finset α) (hA : A ⊆ H.attrs) :
    OutputMatches (out.filter fun p => p.1 ∈ A) σ
      (RelAlg.Tuple.project t A hA) ↔
        OutputMatches (out.filter fun p => p.1 ∈ A) σ t := by
  constructor <;> intro hMatches
  · apply (outputMatches_iff _ _ _).mpr
    intro a x hx
    have ha : a ∈ A := of_decide_eq_true (List.mem_filter.mp hx).2
    have hValue := RelAlg.Tuple.value?_project (δ := δ) t A hA a
    rw [ite_eq_left ha] at hValue
    exact hValue.symm.trans ((outputMatches_iff _ _ _).mp hMatches a x hx)
  · apply (outputMatches_iff _ _ _).mpr
    intro a x hx
    have ha : a ∈ A := of_decide_eq_true (List.mem_filter.mp hx).2
    have hValue := RelAlg.Tuple.value?_project (δ := δ) t A hA a
    rw [ite_eq_left ha] at hValue
    exact hValue.trans ((outputMatches_iff _ _ _).mp hMatches a x hx)

end VariableContext.OutputMatches

namespace VariableContext

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/- Restrict matching to a selection of observed pairs. -/
private theorem matching_subset
    {left right : List (α × SortedVar ι)} {H : Heading α ι}
    {σ : Assignment δ} {t : SortedTuple H δ}
    (hSubset : left ⊆ right) (hMatches : OutputMatches right σ t) :
    OutputMatches left σ t := by
  apply (outputMatches_iff _ _ _).mpr
  intro a x hx
  exact (outputMatches_iff _ _ _).mp hMatches a x (hSubset hx)

/- Kept and omitted observations recover the full list. -/
private theorem matching_partition (A : Finset α)
    (out : List (α × SortedVar ι)) {H : Heading α ι}
    (σ : Assignment δ) (t : SortedTuple H δ) :
    OutputMatches out σ t ↔
      OutputMatches (out.filter fun p => p.1 ∈ A) σ t ∧
        OutputMatches (out.filter fun p => p.1 ∉ A) σ t := by
  rw [outputMatches_iff, outputMatches_iff, outputMatches_iff]
  constructor
  · intro h
    exact ⟨fun a x hx => h a x (List.mem_filter.mp hx).1,
      fun a x hx => h a x (List.mem_filter.mp hx).1⟩
  · rintro ⟨hKeep, hOmit⟩ a x h
    by_cases ha : a ∈ A
    · exact hKeep a x (List.mem_filter.mpr ⟨h, decide_eq_true ha⟩)
    · exact hOmit a x (List.mem_filter.mpr ⟨h, decide_eq_true ha⟩)

/- Distinct variables keep the column partition disjoint. -/
private theorem filtered_names_disjoint (A : Finset α)
    (out : List (α × SortedVar ι)) (h : (out.map Prod.snd).Nodup) :
    Disjoint ((out.filter fun p => p.1 ∈ A).map Prod.snd).toFinset
      ((out.filter fun p => p.1 ∉ A).map Prod.snd).toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hKeep hOmit
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp (List.mem_toFinset.mp hKeep)
  obtain ⟨q, hq, hqx⟩ := List.mem_map.mp (List.mem_toFinset.mp hOmit)
  have hPair : p = q := List.inj_on_of_nodup_map h
    (List.mem_filter.mp hp).1 (List.mem_filter.mp hq).1
    (hpx.trans hqx.symm)
  have ha : p.1 ∈ A := of_decide_eq_true (List.mem_filter.mp hp).2
  have hb : q.1 ∉ A := of_decide_eq_true (List.mem_filter.mp hq).2
  exact hb (hPair ▸ ha)

/-
Matching a projected tuple is equivalent to extending the
assignment on omitted variables within the fixed domains.
The listed variables must be distinct; outside variables,
including all kept outputs, retain their original values.
-/
private theorem exists_assignment_project_iff
    (out : List (α × SortedVar ι)) {H : Heading α ι}
    (t : SortedTuple H δ) (σ : Assignment δ)
    (A : Finset α) (hA : A ⊆ H.attrs)
    (Q : (s : ι) → Set (δ s))
    (hAttrs : (out.map Prod.fst).toFinset = H.attrs)
    (hSorts : ∀ a x, (a, x) ∈ out →
      ∃ ha : a ∈ H.attrs, x.sort = H.sort ⟨a, ha⟩)
    (hVars : (out.map Prod.snd).Nodup)
    (hRange : ∀ a, t a ∈ Q (H.sort a)) :
    OutputMatches (out.filter fun p => p.1 ∈ A) σ
      (RelAlg.Tuple.project t A hA) ↔
      ∃ σ',
        (∀ x, x ∉ (out.filter fun p => p.1 ∉ A).map Prod.snd →
          σ' x = σ x) ∧
        (∀ x ∈ (out.filter fun p => p.1 ∉ A).map Prod.snd,
          σ' x ∈ Q x.sort) ∧ OutputMatches out σ' t := by
  have hDisjoint := filtered_names_disjoint A out hVars
  constructor
  · intro hMatches
    have hOmitVars :
        ((out.filter fun p => p.1 ∉ A).map Prod.snd).Nodup :=
      (List.filter_sublist.map Prod.snd).nodup hVars
    obtain ⟨σ', hOmit, hOutside⟩ := exists_assignment
      (out.filter fun p => p.1 ∉ A) t σ
      (fun a x hx => hSorts a x (List.mem_filter.mp hx).1) hOmitVars
    have hAgree := agree_outside _ _ hDisjoint σ σ' hOutside
    have hKeep : OutputMatches (out.filter fun p => p.1 ∈ A) σ' t :=
      (OutputMatches.congr_assignment hAgree).mpr
        ((OutputMatches.project_iff out σ t A hA).mp hMatches)
    have hFull := (matching_partition A out σ' t).mpr ⟨hKeep, hOmit⟩
    have hRangeVars := (OutputMatches.range_iff hAttrs hFull Q).mpr hRange
    refine ⟨σ', hOutside, ?_, hFull⟩
    intro x hx
    obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hx
    exact hRangeVars x
      (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, hpx⟩)
  · rintro ⟨σ', hOutside, _, hFull⟩
    have hAgree := agree_outside _ _ hDisjoint σ σ' hOutside
    apply (OutputMatches.project_iff out σ t A hA).mpr
    exact (OutputMatches.congr_assignment hAgree).mp
      ((matching_partition A out σ' t).mp hFull).1


end VariableContext


------------------------------------------------------------
-- Agreement and Merge Witnesses
------------------------------------------------------------

namespace VariableContext.OutputMatches

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/- A listed attribute belongs to the covered heading. -/
omit [Interpretation δ] in
private theorem listed_attr_mem
    {out : List (α × SortedVar ι)} {H : Heading α ι}
    (hAttrs : (out.map Prod.fst).toFinset = H.attrs)
    {a : α} {x : SortedVar ι} (hx : (a, x) ∈ out) : a ∈ H.attrs := by
  rw [← hAttrs]
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, x), hx, rfl⟩)

/-
Merged output reads the left tuple and unshared right
columns. This observation allows output aliases and does
not require the two tuples to agree on shared columns.
-/
private theorem merge_iff (left right : List (α × SortedVar ι))
    {H K : Heading α ι}
    (hLeftAttrs : (left.map Prod.fst).toFinset = H.attrs)
    (σ : Assignment δ) (t : SortedTuple H δ)
    (u : SortedTuple K δ) :
    OutputMatches (left ++ right.filter fun p => p.1 ∉ H.attrs) σ
      (RelAlg.Tuple.merge t u) ↔
      OutputMatches left σ t ∧
        OutputMatches (right.filter fun p => p.1 ∉ H.attrs) σ u := by
  simp only [outputMatches_iff]
  constructor
  · intro hMatches
    constructor
    · intro a x hx
      exact (RelAlg.Tuple.value?_merge_left t u
        (listed_attr_mem hLeftAttrs hx)).symm.trans
          (hMatches a x (List.mem_append.mpr (Or.inl hx)))
    · intro a x hx
      have ha : a ∉ H.attrs := of_decide_eq_true (List.mem_filter.mp hx).2
      exact (RelAlg.Tuple.value?_merge_of_not_mem_left t u ha).symm.trans
        (hMatches a x (List.mem_append.mpr (Or.inr hx)))
  · rintro ⟨hLeft, hRight⟩ a x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (RelAlg.Tuple.value?_merge_left t u
        (listed_attr_mem hLeftAttrs hx)).trans (hLeft a x hx)
    · have ha : a ∉ H.attrs := of_decide_eq_true (List.mem_filter.mp hx).2
      exact (RelAlg.Tuple.value?_merge_of_not_mem_left t u ha).trans
        (hRight a x hx)

end VariableContext.OutputMatches

namespace VariableContext

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/-
Match both source tuples by assigning only shared right
variables within fixed domains. The merged output and all
unbound variables retain their values. Left aliases are
permitted; right variables are distinct and disjoint.
Tuple agreement remains a separate condition for joins.
-/
private theorem exists_assignment_merge_iff
    (left right : List (α × SortedVar ι)) {H K : Heading α ι}
    (t : SortedTuple H δ) (u : SortedTuple K δ)
    (σ : Assignment δ) (Q : (s : ι) → Set (δ s))
    (hLeftAttrs : (left.map Prod.fst).toFinset = H.attrs)
    (hRightAttrs : (right.map Prod.fst).toFinset = K.attrs)
    (hRightSorts : ∀ a x, (a, x) ∈ right →
      ∃ ha : a ∈ K.attrs, x.sort = K.sort ⟨a, ha⟩)
    (hVars : (right.map Prod.snd).Nodup)
    (hDisjoint : Disjoint (left.map Prod.snd).toFinset
      (right.map Prod.snd).toFinset)
    (hRange : ∀ a, u a ∈ Q (K.sort a)) :
    OutputMatches (left ++ right.filter fun p => p.1 ∉ H.attrs) σ
      (RelAlg.Tuple.merge t u) ↔
      ∃ σ',
        (∀ x, x ∉ (right.filter fun p => p.1 ∈ H.attrs).map Prod.snd →
          σ' x = σ x) ∧
        (∀ x ∈ (right.filter fun p => p.1 ∈ H.attrs).map Prod.snd,
          σ' x ∈ Q x.sort) ∧
        OutputMatches left σ' t ∧ OutputMatches right σ' u := by
  have hShared :
      ((right.filter fun p => p.1 ∈ H.attrs).map Prod.snd).toFinset ⊆
        (right.map Prod.snd).toFinset := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨p, (List.mem_filter.mp hp).1, hpx⟩)
  have hLeftDisjoint := hDisjoint.mono_right hShared
  have hRightDisjoint := (filtered_names_disjoint H.attrs right hVars).symm
  constructor
  · intro hMatches
    obtain ⟨hLeft, hOmit⟩ :=
      (OutputMatches.merge_iff left right hLeftAttrs σ t u).mp hMatches
    have hSharedVars :
        ((right.filter fun p => p.1 ∈ H.attrs).map Prod.snd).Nodup :=
      (List.filter_sublist.map Prod.snd).nodup hVars
    obtain ⟨σ', hKeep, hOutside⟩ := exists_assignment
      (right.filter fun p => p.1 ∈ H.attrs) u σ
      (fun a x hx => hRightSorts a x (List.mem_filter.mp hx).1) hSharedVars
    have hLeft' : OutputMatches left σ' t :=
      (OutputMatches.congr_assignment
        (agree_outside _ _ hLeftDisjoint σ σ' hOutside)).mpr hLeft
    have hOmit' :
        OutputMatches (right.filter fun p => p.1 ∉ H.attrs) σ' u :=
      (OutputMatches.congr_assignment
        (agree_outside _ _ hRightDisjoint σ σ' hOutside)).mpr hOmit
    have hRight := (matching_partition H.attrs right σ' u).mpr
      ⟨hKeep, hOmit'⟩
    have hRangeVars :=
      (OutputMatches.range_iff hRightAttrs hRight Q).mpr hRange
    refine ⟨σ', hOutside, ?_, hLeft', hRight⟩
    intro x hx
    exact hRangeVars x
      (List.mem_toFinset.mp (hShared (List.mem_toFinset.mpr hx)))
  · rintro ⟨σ', hOutside, _, hLeft, hRight⟩
    apply (OutputMatches.merge_iff left right hLeftAttrs σ t u).mpr
    constructor
    · exact (OutputMatches.congr_assignment
        (agree_outside _ _ hLeftDisjoint σ σ' hOutside)).mp hLeft
    · exact (OutputMatches.congr_assignment
        (agree_outside _ _ hRightDisjoint σ σ' hOutside)).mp
          (matching_subset (fun _ hp => (List.mem_filter.mp hp).1) hRight)

end VariableContext


namespace RelAlg.ToRelCalc

open RelAlg RelCalc Enumeration

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

/- List a heading's columns with their local sorts. -/
private def columns [LinearOrder α] (H : Heading α ι) : List (α × ι) :=
  (elements H.attrs.attach).map fun a => (a.val, H.sort a)

/-- Give consecutive variable names to listed columns. -/
@[expose] public def allocate : List (α × ι) → Nat → List (α × SortedVar ι)
  | [], _ => []
  | (a, s) :: cols, n => (a, ⟨n, s⟩) :: allocate cols (n + 1)

/- Read the first variable listed for an attribute. -/
private def lookup (out : List (α × SortedVar ι)) (a : α) :
    Option (SortedVar ι) :=
  (out.find? fun p => p.1 = a).map Prod.snd

/- Mention every output variable without restricting it. -/
private def guardOutput (out : List (α × SortedVar ι)) :
    RawFormula Rel α ι δ :=
  out.foldr (fun p φ => .conj (.eq (.var p.2) (.var p.2)) φ) .top

/--
Translate a condition using its named output variables.
Missing attribute lookups produce falsehood.
-/
@[expose] public def condition (out : List (α × SortedVar ι)) :
    Condition α ι δ → RawFormula Rel α ι δ
  | .top => .top
  | .bot => .bot
  | .equalAttrs a b =>
      match (out.find? fun p => p.1 = a).map Prod.snd,
        (out.find? fun p => p.1 = b).map Prod.snd with
      | some x, some y => .eq (.var x) (.var y)
      | _, _ => .bot
  | .equalConst a c =>
      match (out.find? fun p => p.1 = a).map Prod.snd with
      | some x => .eq (.var x) (.const ⟨c.sort, c.value⟩)
      | none => .bot
  | .neg φ => .neg (condition out φ)
  | .conj φ ψ => .conj (condition out φ) (condition out ψ)
  | .disj φ ψ => .disj (condition out φ) (condition out ψ)

/--
Equate right variables to their same-named left columns.
Missing attribute lookups produce falsehood.
-/
@[expose] public def equalColumns (left : List (α × SortedVar ι)) :
    List (α × SortedVar ι) → RawFormula Rel α ι δ
  | [] => .top
  | (a, y) :: right =>
      .conj (match (left.find? fun p => p.1 = a).map Prod.snd with
        | some x => .eq (.var x) (.var y)
        | none => .bot) (equalColumns left right)

/- Restrict listed columns to selected attribute names. -/
private def keep (A : Finset α) (out : List (α × SortedVar ι)) :
    List (α × SortedVar ι) :=
  out.filter fun p => p.1 ∈ A

/- List the columns whose attribute names are omitted. -/
private def omitColumns (A : Finset α) (out : List (α × SortedVar ι)) :
    List (α × SortedVar ι) :=
  out.filter fun p => p.1 ∉ A

/- Relabel a source attribute without changing variables. -/
private def relabel (source target : α)
    (out : List (α × SortedVar ι)) : List (α × SortedVar ι) :=
  out.map fun p => (if p.1 = source then target else p.1, p.2)

/- Present the right query using the left output names. -/
private def aligned (left : List (α × SortedVar ι))
    (right : RawQuery Rel α ι δ) : RawFormula Rel α ι δ :=
  .existsMany (right.output.map Prod.snd)
    (.conj right.body (equalColumns left right.output))

/--
Compile raw syntax from a supplied variable-name bound.
The result records the next unused name for composition.
-/
@[expose] public def compileFrom [LinearOrder α] (Γ : Schema Rel α ι) :
    RawRAExpr Rel α ι δ → Nat → RawQuery Rel α ι δ × Nat
  | .relation X, n =>
      if hX : X ∈ Γ.relations then
        let cols := ((elements (Γ.headingOf ⟨X, hX⟩).attrs.attach).map
          fun a => (a.val, (Γ.headingOf ⟨X, hX⟩).sort a))
        let out := allocate cols n
        (⟨.rel X (out.map fun p => (p.1, .var p.2)), out⟩,
          n + cols.length)
      else (⟨.bot, []⟩, n)
  | .empty H, n =>
      let cols := ((elements H.attrs.attach).map fun a => (a.val, H.sort a))
      let out := allocate cols n
      (⟨.conj .bot (out.foldr
        (fun p φ => .conj (.eq (.var p.2) (.var p.2)) φ) .top), out⟩,
        n + cols.length)
  | .top, n => (⟨.top, []⟩, n)
  | .singleton a c, n =>
      let x : SortedVar ι := ⟨n, c.sort⟩
      (⟨.eq (.var x) (.const ⟨c.sort, c.value⟩), [(a, x)]⟩, n + 1)
  | .select φ e, n =>
      let (q, m) := compileFrom Γ e n
      (⟨.conj q.body (condition q.output φ), q.output⟩, m)
  | .project A e, n =>
      let (q, m) := compileFrom Γ e n
      (⟨.existsMany ((q.output.filter fun p => p.1 ∉ A).map Prod.snd) q.body,
        q.output.filter fun p => p.1 ∈ A⟩, m)
  | .join e₁ e₂, n =>
      let (q₁, m) := compileFrom Γ e₁ n
      let (q₂, k) := compileFrom Γ e₂ m
      let A := (q₁.output.map Prod.fst).toFinset
      let shared := q₂.output.filter fun p => p.1 ∈ A
      (⟨.existsMany (shared.map Prod.snd)
        (.conj q₁.body (.conj q₂.body (equalColumns q₁.output shared))),
        q₁.output ++ (q₂.output.filter fun p => p.1 ∉ A)⟩, k)
  | .rename source target e, n =>
      let (q, m) := compileFrom Γ e n
      (⟨q.body, q.output.map fun p =>
        (if p.1 = source then target else p.1, p.2)⟩, m)
  | .union e₁ e₂, n =>
      let (q₁, m) := compileFrom Γ e₁ n
      let (q₂, k) := compileFrom Γ e₂ m
      (⟨.disj q₁.body (.existsMany (q₂.output.map Prod.snd)
        (.conj q₂.body (equalColumns q₁.output q₂.output))), q₁.output⟩, k)
  | .difference e₁ e₂, n =>
      let (q₁, m) := compileFrom Γ e₁ n
      let (q₂, k) := compileFrom Γ e₂ m
      (⟨.conj q₁.body (.neg (.existsMany (q₂.output.map Prod.snd)
        (.conj q₂.body (equalColumns q₁.output q₂.output)))), q₁.output⟩, k)

/- Lookup returns a variable from the named output list. -/
omit [Sorts ι] in
private theorem lookup_mem {out : List (α × SortedVar ι)} {a : α}
    {x : SortedVar ι} (h : lookup out a = some x) : (a, x) ∈ out := by
  unfold lookup at h
  obtain ⟨p, hp, hpx⟩ := Option.map_eq_some_iff.mp h
  have hName : p.1 = a := of_decide_eq_true
    (List.find?_some (p := fun q : α × SortedVar ι => decide (q.1 = a)) hp)
  have hMem := List.mem_of_find?_eq_some hp
  cases p
  cases hName
  cases hpx
  exact hMem

/- All generated variable identities satisfy a predicate. -/
private def UsesOnly (P : SortedVar ι → Prop)
    (φ : RawFormula Rel α ι δ) : Prop :=
  ∀ x ∈ φ.allVars, P x

/- Truth introduces no variables. -/
omit [RelationNames Rel] [Attributes α] in
private theorem usesOnly_top (P : SortedVar ι → Prop) :
    UsesOnly P (.top : RawFormula Rel α ι δ) := by
  intro x hx
  exact (Finset.notMem_empty x hx).elim

/- Falsehood introduces no variables. -/
omit [RelationNames Rel] [Attributes α] in
private theorem usesOnly_bot (P : SortedVar ι → Prop) :
    UsesOnly P (.bot : RawFormula Rel α ι δ) := by
  intro x hx
  exact (Finset.notMem_empty x hx).elim

/- A variable equality uses only its two operands. -/
omit [RelationNames Rel] [Attributes α] in
private theorem usesOnly_eq_vars {P : SortedVar ι → Prop}
    {x y : SortedVar ι} (hx : P x) (hy : P y) :
    UsesOnly P (.eq (.var x) (.var y) : RawFormula Rel α ι δ) := by
  intro z hz
  simp only [RawFormula.allVars, Term.freeVars, Finset.mem_union,
    Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact hx
  · exact hy

/- Comparing a constant introduces no extra variables. -/
omit [RelationNames Rel] [Attributes α] in
private theorem usesOnly_eq_const {P : SortedVar ι → Prop}
    {x : SortedVar ι} (hx : P x) (v : DataValue δ) :
    UsesOnly P (.eq (.var x) (.const v) : RawFormula Rel α ι δ) := by
  intro z hz
  simp only [RawFormula.allVars, Term.freeVars, Finset.union_empty,
    Finset.mem_singleton] at hz
  exact hz ▸ hx

/- Conjunction preserves a shared variable predicate. -/
omit [RelationNames Rel] [Attributes α] in
private theorem usesOnly_conj {P : SortedVar ι → Prop}
    {φ ψ : RawFormula Rel α ι δ} (hφ : UsesOnly P φ)
    (hψ : UsesOnly P ψ) : UsesOnly P (.conj φ ψ) := by
  intro x hx
  exact (Finset.mem_union.mp hx).elim (hφ x) (hψ x)

/- Disjunction preserves a shared variable predicate. -/
omit [RelationNames Rel] [Attributes α] in
private theorem usesOnly_disj {P : SortedVar ι → Prop}
    {φ ψ : RawFormula Rel α ι δ} (hφ : UsesOnly P φ)
    (hψ : UsesOnly P ψ) : UsesOnly P (.disj φ ψ) := by
  intro x hx
  exact (Finset.mem_union.mp hx).elim (hφ x) (hψ x)

/- Bindings add only the explicitly listed variables. -/
omit [RelationNames Rel] [Attributes α] in
private theorem usesOnly_existsMany {P : SortedVar ι → Prop}
    (xs : List (SortedVar ι)) {φ : RawFormula Rel α ι δ}
    (hxs : ∀ x ∈ xs, P x) (hφ : UsesOnly P φ) :
    UsesOnly P (.existsMany xs φ) := by
  induction xs with
  | nil => exact hφ
  | cons x xs ih =>
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hxs y List.mem_cons_self
      · exact ih (fun z hz => hxs z (List.mem_cons_of_mem x hz)) y hy

/- Output guards use precisely their supplied variables. -/
omit [RelationNames Rel] [Attributes α] in
private theorem usesOnly_guardOutput {P : SortedVar ι → Prop}
    (out : List (α × SortedVar ι)) (h : ∀ p ∈ out, P p.2) :
    UsesOnly P (guardOutput (Rel := Rel) (δ := δ) out) := by
  induction out with
  | nil => exact usesOnly_top P
  | cons p out ih =>
      exact usesOnly_conj
        (usesOnly_eq_vars (h p List.mem_cons_self) (h p List.mem_cons_self))
        (ih fun q hq => h q (List.mem_cons_of_mem p hq))

/- Condition variables are selected from output names. -/
omit [RelationNames Rel] in
private theorem usesOnly_condition {P : SortedVar ι → Prop}
    (out : List (α × SortedVar ι)) (φ : Condition α ι δ)
    (h : ∀ p ∈ out, P p.2) : UsesOnly P (condition (Rel := Rel) out φ) := by
  induction φ with
  | top => exact usesOnly_top P
  | bot => exact usesOnly_bot P
  | equalAttrs a b =>
      unfold condition
      split
      · rename_i x y hx hy
        exact usesOnly_eq_vars (h _ (lookup_mem hx)) (h _ (lookup_mem hy))
      · exact usesOnly_bot P
  | equalConst a c =>
      unfold condition
      split
      · rename_i x hx
        exact usesOnly_eq_const (h _ (lookup_mem hx)) _
      · exact usesOnly_bot P
  | neg φ ih => exact ih
  | conj φ ψ ihφ ihψ => exact usesOnly_conj ihφ ihψ
  | disj φ ψ ihφ ihψ => exact usesOnly_disj ihφ ihψ

/- Column equalities use only their two output lists. -/
omit [RelationNames Rel] in
private theorem usesOnly_equalColumns {P : SortedVar ι → Prop}
    (left right : List (α × SortedVar ι))
    (hLeft : ∀ p ∈ left, P p.2) (hRight : ∀ p ∈ right, P p.2) :
    UsesOnly P (equalColumns (Rel := Rel) (δ := δ) left right) := by
  induction right with
  | nil => exact usesOnly_top P
  | cons p right ih =>
      apply usesOnly_conj
      · split
        · rename_i x hx
          exact usesOnly_eq_vars (hLeft _ (lookup_mem hx))
            (hRight p List.mem_cons_self)
        · exact usesOnly_bot P
      · exact ih fun q hq => hRight q (List.mem_cons_of_mem p hq)

/- A relation atom reads only its listed variables. -/
omit [RelationNames Rel] [Attributes α] in
private theorem usesOnly_relation {P : SortedVar ι → Prop}
    (X : Rel) (out : List (α × SortedVar ι))
    (h : ∀ p ∈ out, P p.2) :
    UsesOnly P (.rel X (out.map fun p => (p.1, .var p.2)) :
      RawFormula Rel α ι δ) := by
  induction out with
  | nil =>
      intro x hx
      exact (Finset.notMem_empty x hx).elim
  | cons p out ih =>
      intro x hx
      change x ∈ ({p.2} : Finset (SortedVar ι)) ∪ _ at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (Finset.mem_singleton.mp hx) ▸ h p List.mem_cons_self
      · exact ih (fun q hq => h q (List.mem_cons_of_mem p hq)) x hx

/- Each allocated name is in its consecutive interval. -/
omit [Attributes α] [Sorts ι] in
private theorem allocate_range (cols : List (α × ι)) (n : Nat) :
    ∀ p ∈ allocate cols n, n ≤ p.2.name ∧ p.2.name < n + cols.length := by
  induction cols generalizing n with
  | nil =>
      intro p hp
      exact (List.not_mem_nil hp).elim
  | cons col cols ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · change n ≤ n ∧ n < n + (cols.length + 1)
        omega
      · have h := ih (n + 1) p hp
        refine ⟨(Nat.le_succ n).trans h.1, ?_⟩
        simpa only [List.length_cons, Nat.add_right_comm] using! h.2

/- Consecutive allocation does not repeat a name. -/
omit [Attributes α] [Sorts ι] in
private theorem allocate_nodup (cols : List (α × ι)) (n : Nat) :
    ((allocate cols n).map fun p => p.2.name).Nodup := by
  induction cols generalizing n with
  | nil => exact List.nodup_nil
  | cons col cols ih =>
      apply List.nodup_cons.mpr
      refine ⟨?_, ih (n + 1)⟩
      intro hMem
      obtain ⟨p, hp, hName⟩ := List.mem_map.mp hMem
      have h := (allocate_range cols (n + 1) p hp).1
      change p.2.name = n at hName
      exact Nat.not_succ_le_self n (hName ▸ h)

/- Selected columns remain members of the original list. -/
omit [Sorts ι] in
private theorem mem_keep {A : Finset α} {out : List (α × SortedVar ι)}
    {p : α × SortedVar ι} (h : p ∈ keep A out) : p ∈ out :=
  (List.mem_filter.mp h).1

/- Omitted columns remain members of the original list. -/
omit [Sorts ι] in
private theorem mem_omitColumns {A : Finset α}
    {out : List (α × SortedVar ι)} {p : α × SortedVar ι}
    (h : p ∈ omitColumns A out) : p ∈ out :=
  (List.mem_filter.mp h).1

/- Alignment adds only the two queries' output names. -/
omit [RelationNames Rel] in
private theorem usesOnly_aligned {P : SortedVar ι → Prop}
    (left : List (α × SortedVar ι)) (right : RawQuery Rel α ι δ)
    (hLeft : ∀ p ∈ left, P p.2) (hRight : ∀ p ∈ right.output, P p.2)
    (hBody : UsesOnly P right.body) : UsesOnly P (aligned left right) := by
  apply usesOnly_existsMany
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact hRight p hp
  · exact usesOnly_conj hBody (usesOnly_equalColumns _ _ hLeft hRight)

/- Widen a predicate controlling all formula variables. -/
omit [RelationNames Rel] [Attributes α] in
private theorem usesOnly_mono {P Q : SortedVar ι → Prop}
    {φ : RawFormula Rel α ι δ} (h : UsesOnly P φ)
    (hPQ : ∀ x, P x → Q x) : UsesOnly Q φ :=
  fun x hx => hPQ x (h x hx)

/- Filtering columns preserves distinct variable names. -/
omit [Sorts ι] in
private theorem keep_nodup (A : Finset α)
    (out : List (α × SortedVar ι))
    (h : (out.map fun p => p.2.name).Nodup) :
    ((keep A out).map fun p => p.2.name).Nodup :=
  (List.filter_sublist.map (fun p : α × SortedVar ι => p.2.name)).nodup h

/- Removing columns preserves distinct variable names. -/
omit [Sorts ι] in
private theorem omitColumns_nodup (A : Finset α)
    (out : List (α × SortedVar ι))
    (h : (out.map fun p => p.2.name).Nodup) :
    ((omitColumns A out).map fun p => p.2.name).Nodup :=
  (List.filter_sublist.map (fun p : α × SortedVar ι => p.2.name)).nodup h

/- Relabeling attributes leaves variable names fixed. -/
omit [Sorts ι] in
private theorem relabel_names (source target : α)
    (out : List (α × SortedVar ι)) :
    (relabel source target out).map (fun p => p.2.name) =
      out.map (fun p => p.2.name) := by
  simp only [relabel, List.map_map, Function.comp_def]

/- Separate allocated intervals cannot share a name. -/
omit [RelationNames Rel] [Attributes α] [Sorts ι] in
private theorem disjoint_names {left right : List (α × SortedVar ι)}
    {n m k : Nat}
    (hLeft : ∀ p ∈ left, n ≤ p.2.name ∧ p.2.name < m)
    (hRight : ∀ p ∈ right, m ≤ p.2.name ∧ p.2.name < k) :
    List.Disjoint (left.map fun p => p.2.name)
      (right.map fun p => p.2.name) := by
  intro j hjLeft hjRight
  obtain ⟨p, hp, hpj⟩ := List.mem_map.mp hjLeft
  obtain ⟨q, hq, hqj⟩ := List.mem_map.mp hjRight
  have hLess := (hLeft p hp).2
  have hGreater := (hRight q hq).1
  have hEq : p.2.name = q.2.name := hpj.trans hqj.symm
  exact Nat.not_lt_of_ge hGreater (hEq ▸ hLess)

/- Compilation confines every name to its fresh interval. -/
private theorem compileFrom_fresh [LinearOrder α] (Γ : Schema Rel α ι)
    (e : RawRAExpr Rel α ι δ) (n : Nat) :
    let result := compileFrom Γ e n
    n ≤ result.2 ∧
    UsesOnly (fun x => n ≤ x.name ∧ x.name < result.2) result.1.body ∧
    (∀ p ∈ result.1.output, n ≤ p.2.name ∧ p.2.name < result.2) ∧
    (result.1.output.map fun p => p.2.name).Nodup := by
  induction e generalizing n with
  | relation X =>
      by_cases hX : X ∈ Γ.relations
      · simp only [compileFrom, dite_eq_left hX]
        exact ⟨Nat.le_add_right _ _, usesOnly_relation _ _
          (allocate_range _ _), allocate_range _ _, allocate_nodup _ _⟩
      · simp only [compileFrom, dite_eq_right hX]
        exact ⟨Nat.le_refl _, usesOnly_bot _,
          fun _ h => (List.not_mem_nil h).elim, List.nodup_nil⟩
  | empty H =>
      simp only [compileFrom]
      exact ⟨Nat.le_add_right _ _, usesOnly_conj (usesOnly_bot _)
        (usesOnly_guardOutput _ (allocate_range _ _)),
        allocate_range _ _, allocate_nodup _ _⟩
  | top =>
      exact ⟨Nat.le_refl _, usesOnly_top _,
        fun _ h => (List.not_mem_nil h).elim, List.nodup_nil⟩
  | singleton a c =>
      refine ⟨Nat.le_succ _, usesOnly_eq_const ?_ _, ?_, ?_⟩
      · exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      · intro p hp
        have hp : p = (a, ⟨n, c.sort⟩) := List.mem_singleton.mp hp
        cases hp
        exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      · exact List.nodup_singleton _
  | select φ e ih =>
      rcases hResult : compileFrom Γ e n with ⟨q, m⟩
      have ih := ih n
      rw [hResult] at ih
      obtain ⟨hNm, hBody, hOutput, hDistinct⟩ := ih
      simp only [compileFrom, hResult]
      exact ⟨hNm, usesOnly_conj hBody (usesOnly_condition _ _ hOutput),
        hOutput, hDistinct⟩
  | project A e ih =>
      rcases hResult : compileFrom Γ e n with ⟨q, m⟩
      have ih := ih n
      rw [hResult] at ih
      obtain ⟨hNm, hBody, hOutput, hDistinct⟩ := ih
      simp only [compileFrom, hResult]
      refine ⟨hNm, usesOnly_existsMany _ ?_ hBody,
        fun p hp => hOutput p (mem_keep hp), keep_nodup _ _ hDistinct⟩
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact hOutput p (mem_omitColumns hp)
  | rename source target e ih =>
      rcases hResult : compileFrom Γ e n with ⟨q, m⟩
      have ih := ih n
      rw [hResult] at ih
      obtain ⟨hNm, hBody, hOutput, hDistinct⟩ := ih
      simp only [compileFrom, hResult]
      refine ⟨hNm, hBody, ?_, ?_⟩
      · intro p hp
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
        exact hOutput u hu
      · change ((relabel source target q.output).map
          (fun p => p.2.name)).Nodup
        rw [relabel_names]
        exact hDistinct
  | join e₁ e₂ ih₁ ih₂ =>
      rcases hLeft : compileFrom Γ e₁ n with ⟨q₁, m⟩
      rcases hRight : compileFrom Γ e₂ m with ⟨q₂, k⟩
      have ih₁ := ih₁ n
      have ih₂ := ih₂ m
      rw [hLeft] at ih₁
      rw [hRight] at ih₂
      obtain ⟨hNm, hBody₁, hOut₁, hDistinct₁⟩ := ih₁
      obtain ⟨hMk, hBody₂, hOut₂, hDistinct₂⟩ := ih₂
      have hOut₁' : ∀ p ∈ q₁.output,
          n ≤ p.2.name ∧ p.2.name < k :=
        fun p hp => ⟨(hOut₁ p hp).1, (hOut₁ p hp).2.trans_le hMk⟩
      have hOut₂' : ∀ p ∈ q₂.output,
          n ≤ p.2.name ∧ p.2.name < k :=
        fun p hp => ⟨hNm.trans (hOut₂ p hp).1, (hOut₂ p hp).2⟩
      have hBody₁' := usesOnly_mono hBody₁
        (fun x hx => And.intro hx.1 (hx.2.trans_le hMk))
      have hBody₂' := usesOnly_mono hBody₂
        (fun x hx => And.intro (hNm.trans hx.1) hx.2)
      simp only [compileFrom, hLeft, hRight]
      refine ⟨hNm.trans hMk, usesOnly_existsMany _ ?_ ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact hOut₂' p (mem_keep hp)
      · exact usesOnly_conj hBody₁' (usesOnly_conj hBody₂'
          (usesOnly_equalColumns _ _ hOut₁'
            (fun p hp => hOut₂' p (mem_keep hp))))
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hOut₁' p hp
        · exact hOut₂' p (mem_omitColumns hp)
      · rw [List.map_append]
        exact hDistinct₁.append (omitColumns_nodup _ _ hDistinct₂)
          (disjoint_names hOut₁ (fun p hp => hOut₂ p (mem_omitColumns hp)))
  | union e₁ e₂ ih₁ ih₂ | difference e₁ e₂ ih₁ ih₂ =>
      rcases hLeft : compileFrom Γ e₁ n with ⟨q₁, m⟩
      rcases hRight : compileFrom Γ e₂ m with ⟨q₂, k⟩
      have ih₁ := ih₁ n
      have ih₂ := ih₂ m
      rw [hLeft] at ih₁
      rw [hRight] at ih₂
      obtain ⟨hNm, hBody₁, hOut₁, hDistinct₁⟩ := ih₁
      obtain ⟨hMk, hBody₂, hOut₂, _⟩ := ih₂
      have hOut₁' : ∀ p ∈ q₁.output,
          n ≤ p.2.name ∧ p.2.name < k :=
        fun p hp => ⟨(hOut₁ p hp).1, (hOut₁ p hp).2.trans_le hMk⟩
      have hOut₂' : ∀ p ∈ q₂.output,
          n ≤ p.2.name ∧ p.2.name < k :=
        fun p hp => ⟨hNm.trans (hOut₂ p hp).1, (hOut₂ p hp).2⟩
      have hBody₁' := usesOnly_mono hBody₁
        (fun x hx => And.intro hx.1 (hx.2.trans_le hMk))
      have hBody₂' := usesOnly_mono hBody₂
        (fun x hx => And.intro (hNm.trans hx.1) hx.2)
      have hAligned := usesOnly_aligned q₁.output q₂
        hOut₁' hOut₂' hBody₂'
      simp only [compileFrom, hLeft, hRight]
      refine ⟨hNm.trans hMk, ?_, hOut₁', hDistinct₁⟩
      intro x hx
      exact (Finset.mem_union.mp hx).elim (hBody₁' x) (hAligned x)

end RelAlg.ToRelCalc

------------------------------------------------------------
-- Output Heading Invariants
------------------------------------------------------------

namespace RelAlg.ToRelCalc

open RelAlg RelCalc Enumeration

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

/- Named outputs have distinct, correctly sorted columns. -/
private structure OutputHeading (out : List (α × SortedVar ι))
    (H : Heading α ι) : Prop where
  /- Output attribute names do not repeat. -/
  distinct : (out.map Prod.fst).Nodup
  /- Output attributes cover exactly the heading. -/
  attrs : (out.map Prod.fst).toFinset = H.attrs
  /- Each variable has its column's local sort. -/
  sorts : ∀ a x, (a, x) ∈ out →
    ∃ ha : a ∈ H.attrs, x.sort = H.sort ⟨a, ha⟩

/- Allocation preserves every column's attribute name. -/
omit [Attributes α] [Sorts ι] in
private theorem allocate_attrs (cols : List (α × ι)) (n : Nat) :
    (allocate cols n).map Prod.fst = cols.map Prod.fst := by
  induction cols generalizing n with
  | nil => rfl
  | cons p cols ih =>
      change p.1 :: (allocate cols (n + 1)).map Prod.fst = _
      rw [ih]
      rfl

/- Every allocated variable retains its column's sort. -/
omit [Attributes α] [Sorts ι] in
private theorem allocate_mem {cols : List (α × ι)} {n : Nat}
    {a : α} {x : SortedVar ι} (h : (a, x) ∈ allocate cols n) :
    (a, x.sort) ∈ cols := by
  induction cols generalizing n with
  | nil => exact (List.not_mem_nil h).elim
  | cons p cols ih =>
      rcases List.mem_cons.mp h with h | h
      · cases p
        cases h
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem p (ih h)

/- Heading enumeration does not repeat an attribute. -/
private theorem columns_distinct [LinearOrder α] (H : Heading α ι) :
    ((columns H).map Prod.fst).Nodup := by
  simp only [columns, List.map_map, Function.comp_def]
  exact (elements_nodup H.attrs.attach).map Subtype.val_injective

/- Enumerated attributes cover the original heading. -/
private theorem columns_attrs [LinearOrder α] (H : Heading α ι) :
    ((columns H).map Prod.fst).toFinset = H.attrs := by
  apply Finset.ext
  intro a
  simp only [columns, List.map_map, Function.comp_def,
    List.mem_toFinset, List.mem_map, mem_elements,
    Finset.mem_attach, true_and]
  exact ⟨fun ⟨b, h⟩ => h ▸ b.property,
    fun ha => ⟨⟨a, ha⟩, rfl⟩⟩

/- Enumerated columns retain their exact local sorts. -/
private theorem columns_sort [LinearOrder α] {H : Heading α ι} {a : α} {s : ι}
    (h : (a, s) ∈ columns H) :
    ∃ ha : a ∈ H.attrs, s = H.sort ⟨a, ha⟩ := by
  obtain ⟨b, _, hPair⟩ := List.mem_map.mp h
  have hName := congrArg Prod.fst hPair
  have hSort := congrArg Prod.snd hPair
  change b.val = a at hName
  change H.sort b = s at hSort
  subst a
  exact ⟨b.property, hSort.symm⟩

/- Allocating a heading gives exactly its sorted outputs. -/
private theorem allocate_heading [LinearOrder α] (H : Heading α ι) (n : Nat) :
    OutputHeading (allocate (columns H) n) H := by
  refine ⟨?_, ?_, ?_⟩
  · rw [allocate_attrs]
    exact columns_distinct H
  · rw [allocate_attrs]
    exact columns_attrs H
  · intro a x h
    exact columns_sort (allocate_mem h)

/- Generated output variables inherit name distinctness. -/
private theorem compileFrom_output_distinct [LinearOrder α]
    (Γ : Schema Rel α ι) (e : RawRAExpr Rel α ι δ) (n : Nat) :
    ((compileFrom Γ e n).1.output.map Prod.snd).Nodup := by
  apply List.Nodup.of_map SortedVar.name
  simpa only [List.map_map, Function.comp_def] using
    (compileFrom_fresh Γ e n).2.2.2

/- Consecutive compilations have disjoint output names. -/
private theorem compileFrom_outputs_disjoint [LinearOrder α]
    (Γ : Schema Rel α ι) (e₁ e₂ : RawRAExpr Rel α ι δ) (n : Nat) :
    Disjoint ((compileFrom Γ e₁ n).1.output.map Prod.snd).toFinset
      ((compileFrom Γ e₂ (compileFrom Γ e₁ n).2).1.output.map
        Prod.snd).toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  obtain ⟨q, hq, hqx⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  have hLeft := ((compileFrom_fresh Γ e₁ n).2.2.1 p hp).2
  have hRight := ((compileFrom_fresh Γ e₂
    (compileFrom Γ e₁ n).2).2.2.1 q hq).1
  have hEq : p.2.name = q.2.name :=
    congrArg SortedVar.name (hpx.trans hqx.symm)
  exact Nat.not_lt_of_ge hRight (hEq ▸ hLeft)

end RelAlg.ToRelCalc

namespace RelAlg.ToRelCalc

open RelAlg RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

/- Every heading attribute has a listed output variable. -/
private theorem OutputHeading.exists_mem
    {out : List (α × SortedVar ι)} {H : Heading α ι}
    (hOut : OutputHeading out H) {a : α} (ha : a ∈ H.attrs) :
    ∃ x, (a, x) ∈ out := by
  rw [← hOut.attrs] at ha
  obtain ⟨⟨b, x⟩, hPair, hName⟩ :=
    List.mem_map.mp (List.mem_toFinset.mp ha)
  change b = a at hName
  subst b
  exact ⟨x, hPair⟩

/- Unique output attributes make lookup complete. -/
omit [Sorts ι] in
private theorem lookup_eq_some {out : List (α × SortedVar ι)}
    (hDistinct : (out.map Prod.fst).Nodup) {a : α} {x : SortedVar ι}
    (hMem : (a, x) ∈ out) : lookup out a = some x := by
  induction out with
  | nil => exact (List.not_mem_nil hMem).elim
  | cons p out ih =>
      have hDistinct := List.nodup_cons.mp hDistinct
      rcases List.mem_cons.mp hMem with hPair | hPair
      · cases p
        cases hPair
        simp only [lookup, List.find?_cons, decide_true,
          Option.map_some]
      · have hNe : p.1 ≠ a := by
          intro hEq
          exact hDistinct.1 (hEq ▸ List.mem_map.mpr ⟨(a, x), hPair, rfl⟩)
        simp only [lookup, List.find?_cons, hNe, decide_false]
        exact ih hDistinct.2 hPair

/- Lookup succeeds precisely at a listed output pair. -/
omit [Sorts ι] in
private theorem lookup_eq_some_iff {out : List (α × SortedVar ι)}
    (hDistinct : (out.map Prod.fst).Nodup) (a : α) (x : SortedVar ι) :
    lookup out a = some x ↔ (a, x) ∈ out :=
  ⟨lookup_mem, lookup_eq_some hDistinct⟩

/- Heading members have successful, typed lookups. -/
private theorem OutputHeading.lookup_of_mem
    {out : List (α × SortedVar ι)} {H : Heading α ι}
    (hOut : OutputHeading out H) (a : α) (ha : a ∈ H.attrs) :
    ∃ x, lookup out a = some x ∧ x.sort = H.sort ⟨a, ha⟩ := by
  obtain ⟨x, hx⟩ := hOut.exists_mem ha
  obtain ⟨_, hSort⟩ := hOut.sorts a x hx
  exact ⟨x, lookup_eq_some hOut.distinct hx, hSort⟩

/- Empty outputs have exactly the empty heading. -/
private theorem outputHeading_nil :
    OutputHeading ([] : List (α × SortedVar ι)) Heading.empty :=
  ⟨List.nodup_nil, rfl, fun _ _ h => (List.not_mem_nil h).elim⟩

/- A one-column output has its variable's sort. -/
private theorem outputHeading_singleton (a : α) (x : SortedVar ι) :
    OutputHeading [(a, x)] (Heading.singleton a x.sort) := by
  refine ⟨List.nodup_singleton _, ?_, ?_⟩
  · rfl
  · intro b y h
    cases List.mem_singleton.mp h
    exact ⟨Finset.mem_singleton_self _, rfl⟩

end RelAlg.ToRelCalc

------------------------------------------------------------
-- Formula Typing Helpers
------------------------------------------------------------

namespace RelAlg.ToRelCalc

open RelAlg RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- Reflexive output guards are well formed at any schema. -/
private theorem guardOutput_wellFormed
    (out : List (α × SortedVar ι)) :
    (guardOutput (δ := δ) out).WellFormed Γ := by
  induction out with
  | nil => exact .top
  | cons p out ih => exact .conj (.eq _ _ rfl) ih

/- Output guards mention exactly the listed variables. -/
omit [RelationNames Rel] [Attributes α] in
private theorem guardOutput_freeVars (out : List (α × SortedVar ι)) :
    (guardOutput (Rel := Rel) (δ := δ) out).freeVars =
      (out.map Prod.snd).toFinset := by
  induction out with
  | nil => rfl
  | cons p out ih =>
      change ({p.2} ∪ {p.2}) ∪ (guardOutput out).freeVars = _
      rw [ih]
      simp only [Finset.union_self, Finset.singleton_union,
        List.map_cons, List.toFinset_cons]

/- Relation atoms mention exactly their argument names. -/
omit [RelationNames Rel] [Attributes α] in
private theorem relation_freeVars (X : Rel)
    (out : List (α × SortedVar ι)) :
    (RawFormula.rel X (out.map fun p => (p.1, .var p.2)) :
      RawFormula Rel α ι δ).freeVars = (out.map Prod.snd).toFinset := by
  induction out with
  | nil => rfl
  | cons p out ih =>
      change {p.2} ∪ (RawFormula.rel X
        (out.map fun p => (p.1, .var p.2)) :
          RawFormula Rel α ι δ).freeVars = _
      rw [ih]
      simp only [Finset.singleton_union, List.map_cons, List.toFinset_cons]

/- Correctly shaped relation outputs give a typed atom. -/
private theorem relation_wellFormed (X : Γ.relations)
    (out : List (α × SortedVar ι))
    (hOut : OutputHeading out (Γ.headingOf X)) :
    (RawFormula.rel X.val (out.map fun p => (p.1, .var p.2)) :
      RawFormula Rel α ι δ).WellFormed Γ := by
  refine .rel X _ ?_ ?_ ?_
  · simpa only [List.map_map, Function.comp_def] using hOut.distinct
  · simpa only [List.map_map, Function.comp_def] using hOut.attrs
  · intro a t ht
    obtain ⟨⟨b, x⟩, hPair, hEq⟩ := List.mem_map.mp ht
    cases hEq
    exact hOut.sorts b x hPair

/- Typed conditions translate to well-formed formulas. -/
private theorem condition_wellFormed
    {out : List (α × SortedVar ι)} {H : Heading α ι}
    (hOut : OutputHeading out H) (φ : Condition α ι δ) :
    φ.WellFormed H → (condition out φ).WellFormed Γ := by
  induction φ with
  | top => exact fun _ => .top
  | bot => exact fun _ => .bot
  | equalAttrs a b =>
      intro h
      obtain ⟨ha, hb, hSort⟩ := (Condition.wellFormed_equalAttrs_iff H a b).mp h
      obtain ⟨x, hx, hxs⟩ := hOut.lookup_of_mem a ha
      obtain ⟨y, hy, hys⟩ := hOut.lookup_of_mem b hb
      simp only [lookup] at hx hy
      simp only [condition, hx, hy]
      exact .eq _ _ (hxs.trans (hSort.trans hys.symm))
  | equalConst a c =>
      intro h
      obtain ⟨ha, hSort⟩ := (Condition.wellFormed_equalConst_iff H a c).mp h
      obtain ⟨x, hx, hxs⟩ := hOut.lookup_of_mem a ha
      simp only [lookup] at hx
      simp only [condition, hx]
      exact .eq _ _ (hxs.trans hSort)
  | neg φ ih =>
      intro h
      exact .neg (ih ((Condition.wellFormed_neg_iff H φ).mp h))
  | conj φ ψ ihφ ihψ =>
      intro h
      obtain ⟨hφ, hψ⟩ := (Condition.wellFormed_conj_iff H φ ψ).mp h
      exact .conj (ihφ hφ) (ihψ hψ)
  | disj φ ψ ihφ ihψ =>
      intro h
      obtain ⟨hφ, hψ⟩ := (Condition.wellFormed_disj_iff H φ ψ).mp h
      exact .disj (ihφ hφ) (ihψ hψ)

/- A translated condition only reads operand variables. -/
omit [RelationNames Rel] in
private theorem condition_freeVars
    (out : List (α × SortedVar ι)) (φ : Condition α ι δ) :
    (condition (Rel := Rel) out φ).freeVars ⊆
      (out.map Prod.snd).toFinset := by
  intro x hx
  exact usesOnly_condition out φ
    (fun p hp => List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩)) x
    ((condition out φ).freeVars_subset_allVars hx)

/- Selected outputs cover precisely a projected heading. -/
private theorem OutputHeading.project
    {out : List (α × SortedVar ι)} {H : Heading α ι}
    (hOut : OutputHeading out H) (A : Finset α) (hA : A ⊆ H.attrs) :
    OutputHeading (keep A out) (H.project A hA) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (List.filter_sublist.map Prod.fst).nodup hOut.distinct
  · apply Finset.ext
    intro a
    change a ∈ ((keep A out).map Prod.fst).toFinset ↔ a ∈ A
    constructor
    · intro h
      obtain ⟨p, hp, hName⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact hName ▸ of_decide_eq_true (List.mem_filter.mp hp).2
    · intro ha
      obtain ⟨x, hx⟩ := hOut.exists_mem (hA ha)
      apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨(a, x),
        List.mem_filter.mpr ⟨hx, decide_eq_true ha⟩, rfl⟩
  · intro a x h
    have ha : a ∈ A := of_decide_eq_true (List.mem_filter.mp h).2
    obtain ⟨_, hSort⟩ := hOut.sorts a x (mem_keep h)
    exact ⟨ha, hSort⟩

/- Selected and omitted columns partition output names. -/
omit [RelationNames Rel] in
private theorem keep_omit_variables (A : Finset α)
    (out : List (α × SortedVar ι)) :
    ((keep A out).map Prod.snd).toFinset ∪
      ((omitColumns A out).map Prod.snd).toFinset =
      (out.map Prod.snd).toFinset := by
  apply Finset.ext
  intro x
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨p, hp, hpx⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨p, mem_keep hp, hpx⟩)
    · obtain ⟨p, hp, hpx⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
      exact List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨p, mem_omitColumns hp, hpx⟩)
  · intro h
    obtain ⟨p, hp, hpx⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    by_cases ha : p.1 ∈ A
    · apply Finset.mem_union_left
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true ha⟩, hpx⟩)
    · apply Finset.mem_union_right
      exact List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨p, List.mem_filter.mpr ⟨hp, decide_eq_true ha⟩, hpx⟩)

/- Distinct output variables keep the partition disjoint. -/
omit [RelationNames Rel] in
private theorem keep_omit_disjoint (A : Finset α)
    (out : List (α × SortedVar ι)) (h : (out.map Prod.snd).Nodup) :
    Disjoint ((keep A out).map Prod.snd).toFinset
      ((omitColumns A out).map Prod.snd).toFinset := by
  apply Finset.disjoint_left.mpr
  intro x hKeep hOmit
  obtain ⟨p, hp, hpx⟩ := List.mem_map.mp (List.mem_toFinset.mp hKeep)
  obtain ⟨q, hq, hqx⟩ := List.mem_map.mp (List.mem_toFinset.mp hOmit)
  have hPair : p = q := List.inj_on_of_nodup_map h
    (mem_keep hp) (mem_omitColumns hq) (hpx.trans hqx.symm)
  have ha : p.1 ∈ A := of_decide_eq_true (List.mem_filter.mp hp).2
  have hb : q.1 ∉ A := of_decide_eq_true (List.mem_filter.mp hq).2
  exact hb (hPair ▸ ha)

/- Projection removes exactly the omitted variables. -/
omit [RelationNames Rel] in
private theorem keep_variables_eq_sdiff (A : Finset α)
    (out : List (α × SortedVar ι)) (h : (out.map Prod.snd).Nodup) :
    ((keep A out).map Prod.snd).toFinset =
      (out.map Prod.snd).toFinset \
        ((omitColumns A out).map Prod.snd).toFinset := by
  rw [← keep_omit_variables A out, Finset.union_sdiff_right]
  exact (Finset.sdiff_eq_self_of_disjoint (keep_omit_disjoint A out h)).symm

/- Equal-column tests are typed when matched sorts agree. -/
private theorem equalColumns_wellFormed
    (left right : List (α × SortedVar ι))
    (hSort : ∀ a y, (a, y) ∈ right → ∀ x,
      lookup left a = some x → x.sort = y.sort) :
    (equalColumns (δ := δ) left right).WellFormed Γ := by
  induction right with
  | nil => exact .top
  | cons p right ih =>
      apply RawFormula.WellFormed.conj
      · split
        · rename_i x hx
          exact .eq _ _ (hSort _ _ List.mem_cons_self x hx)
        · exact .bot
      · exact ih fun a y hy x hx =>
          hSort a y (List.mem_cons_of_mem p hy) x hx

/- Column equalities introduce no unlisted variables. -/
omit [RelationNames Rel] in
private theorem equalColumns_freeVars
    (left right : List (α × SortedVar ι)) :
    (equalColumns (Rel := Rel) (δ := δ) left right).freeVars ⊆
      (left.map Prod.snd).toFinset ∪ (right.map Prod.snd).toFinset := by
  intro x hx
  apply usesOnly_equalColumns left right ?_ ?_ x
    ((equalColumns left right).freeVars_subset_allVars hx)
  · intro p hp
    exact Finset.mem_union_left _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
  · intro p hp
    exact Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))

/- Aligning a typed right query preserves formula typing. -/
private theorem aligned_wellFormed (left : List (α × SortedVar ι))
    (right : RawQuery Rel α ι δ) (hBody : right.body.WellFormed Γ)
    (hSort : ∀ a y, (a, y) ∈ right.output → ∀ x,
      lookup left a = some x → x.sort = y.sort) :
    (aligned left right).WellFormed Γ :=
  (RawFormula.WellFormed.conj hBody
    (equalColumns_wellFormed left right.output hSort)).existsMany _

/- Binding right outputs leaves only left output names. -/
omit [RelationNames Rel] in
private theorem aligned_freeVars (left : List (α × SortedVar ι))
    (right : RawQuery Rel α ι δ)
    (hBody : right.body.freeVars ⊆ (right.output.map Prod.snd).toFinset) :
    (aligned left right).freeVars ⊆ (left.map Prod.snd).toFinset := by
  intro x hx
  change x ∈ (RawFormula.existsMany (right.output.map Prod.snd)
    (.conj right.body (equalColumns left right.output))).freeVars at hx
  rw [RawFormula.freeVars_existsMany] at hx
  obtain ⟨hUnion, hNot⟩ := Finset.mem_sdiff.mp hx
  rcases Finset.mem_union.mp hUnion with hRight | hEqual
  · exact (hNot (hBody hRight)).elim
  · exact Or.resolve_right
      (Finset.mem_union.mp
        (equalColumns_freeVars left right.output hEqual)) hNot

/- A listed output has the heading's lookup sort. -/
private theorem OutputHeading.lookup_eq
    {out : List (α × SortedVar ι)} {H : Heading α ι}
    (hOut : OutputHeading out H) {a : α} {x : SortedVar ι}
    (h : (a, x) ∈ out) : H.lookup a = some x.sort := by
  obtain ⟨ha, hSort⟩ := hOut.sorts a x h
  exact (Heading.lookup_eq_some_iff H a x.sort).mpr ⟨ha, hSort.symm⟩

/- Compatible headings align the sorts of shared outputs. -/
private theorem output_sort_eq_of_compatible
    {left right : List (α × SortedVar ι)} {H K : Heading α ι}
    (hLeft : OutputHeading left H) (hRight : OutputHeading right K)
    (hCompatible : H.Compatible K) {a : α} {x y : SortedVar ι}
    (hx : lookup left a = some x) (hy : (a, y) ∈ right) :
    x.sort = y.sort := by
  obtain ⟨ha, hxs⟩ := hLeft.sorts a x (lookup_mem hx)
  obtain ⟨hb, hys⟩ := hRight.sorts a y hy
  exact hxs.trans ((hCompatible.sort_eq
    ⟨a, Finset.mem_inter.mpr ⟨ha, hb⟩⟩).trans hys.symm)

/- A join lists left columns and fresh right columns. -/
private theorem OutputHeading.join
    {left right : List (α × SortedVar ι)} {H K : Heading α ι}
    (hLeft : OutputHeading left H) (hRight : OutputHeading right K) :
    OutputHeading (left ++ omitColumns H.attrs right) (H.join K) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append]
    apply hLeft.distinct.append
    · exact (List.filter_sublist.map Prod.fst).nodup hRight.distinct
    · intro a ha hb
      have ha : a ∈ H.attrs := by
        rw [← hLeft.attrs]
        exact List.mem_toFinset.mpr ha
      obtain ⟨p, hp, hpa⟩ := List.mem_map.mp hb
      have hpNot : p.1 ∉ H.attrs :=
        of_decide_eq_true (List.mem_filter.mp hp).2
      exact hpNot (hpa ▸ ha)
  · apply Finset.ext
    intro a
    rw [Heading.join_attrs, Finset.mem_union]
    simp only [List.map_append, List.mem_toFinset, List.mem_append]
    constructor
    · rintro (ha | ha)
      · exact Or.inl (hLeft.attrs ▸ List.mem_toFinset.mpr ha)
      · obtain ⟨p, hp, hpa⟩ := List.mem_map.mp ha
        exact Or.inr (hRight.attrs ▸ List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨p, mem_omitColumns hp, hpa⟩))
    · rintro (ha | ha)
      · exact Or.inl (List.mem_toFinset.mp (hLeft.attrs.symm ▸ ha))
      · by_cases hH : a ∈ H.attrs
        · exact Or.inl (List.mem_toFinset.mp (hLeft.attrs.symm ▸ hH))
        · obtain ⟨x, hx⟩ := hRight.exists_mem ha
          exact Or.inr (List.mem_map.mpr
            ⟨(a, x), List.mem_filter.mpr ⟨hx, decide_eq_true hH⟩, rfl⟩)
  · intro a x hx
    have hLookup : (H.join K).lookup a = some x.sort := by
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨ha, _⟩ := hLeft.sorts a x hx
        rw [Heading.lookup_join_of_mem_left H K ha]
        exact hLeft.lookup_eq hx
      · have hNot : a ∉ H.attrs :=
          of_decide_eq_true (List.mem_filter.mp hx).2
        rw [Heading.lookup_join_of_not_mem_left H K hNot]
        exact hRight.lookup_eq (mem_omitColumns hx)
    obtain ⟨ha, hSort⟩ :=
      (Heading.lookup_eq_some_iff (H.join K) a x.sort).mp hLookup
    exact ⟨ha, hSort.symm⟩

/- Fresh-target relabeling is injective on live names. -/
omit [RelationNames Rel] in
private theorem relabel_injective {H : Heading α ι}
    {source target : α} (hTarget : target ∉ H.attrs)
    {a b : α} (ha : a ∈ H.attrs) (hb : b ∈ H.attrs)
    (hEq : (if a = source then target else a) =
      (if b = source then target else b)) : a = b := by
  by_cases hA : a = source
  · by_cases hB : b = source
    · exact hA.trans hB.symm
    · rw [ite_eq_left hA, ite_eq_right hB] at hEq
      exact (hTarget (hEq ▸ hb)).elim
  · by_cases hB : b = source
    · rw [ite_eq_right hA, ite_eq_left hB] at hEq
      exact (hTarget (hEq ▸ ha)).elim
    · simpa only [ite_eq_right hA, ite_eq_right hB] using hEq

/- Renaming labels preserves the renamed heading. -/
private theorem OutputHeading.rename
    {out : List (α × SortedVar ι)} {H : Heading α ι}
    (hOut : OutputHeading out H) (source target : α)
    (hSource : source ∈ H.attrs) (hTarget : target ∉ H.attrs) :
    OutputHeading (relabel source target out) (H.rename hSource hTarget) := by
  refine ⟨?_, ?_, ?_⟩
  · have hMap : ((out.map Prod.fst).map
        (fun a => if a = source then target else a)).Nodup := by
      apply hOut.distinct.map_on
      intro a ha b hb hEq
      exact relabel_injective hTarget
        (hOut.attrs ▸ List.mem_toFinset.mpr ha)
        (hOut.attrs ▸ List.mem_toFinset.mpr hb) hEq
    simpa only [relabel, List.map_map, Function.comp_def] using hMap
  · apply Finset.ext
    intro a
    rw [Heading.mem_rename]
    constructor
    · intro ha
      obtain ⟨p, hp, hpa⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      change (if q.1 = source then target else q.1) = a at hpa
      by_cases hqSource : q.1 = source
      · exact Or.inl ((ite_eq_left hqSource).symm.trans hpa).symm
      · rw [ite_eq_right hqSource] at hpa
        exact Or.inr ⟨hpa ▸ hqSource,
          hpa ▸ (hOut.sorts q.1 q.2 hq).choose⟩
    · intro ha
      rcases ha with hEq | ⟨hNe, ha⟩
      · subst a
        obtain ⟨x, hx⟩ := hOut.exists_mem hSource
        exact List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨(target, x), List.mem_map.mpr
            ⟨(source, x), hx, by simp only [ite_true]⟩, rfl⟩)
      · obtain ⟨x, hx⟩ := hOut.exists_mem ha
        exact List.mem_toFinset.mpr (List.mem_map.mpr
          ⟨(a, x), List.mem_map.mpr
            ⟨(a, x), hx, by simp only [ite_eq_right hNe]⟩, rfl⟩)
  · intro a x hx
    obtain ⟨⟨b, y⟩, hPair, hEq⟩ := List.mem_map.mp hx
    cases hEq
    obtain ⟨hb, hSort⟩ := hOut.sorts b y hPair
    have hLookup : (H.rename hSource hTarget).lookup
        (if b = source then target else b) = some y.sort := by
      by_cases hB : b = source
      · subst b
        rw [ite_eq_left rfl, Heading.lookup_rename_target]
        exact congrArg some hSort.symm
      · have hTargetNe : b ≠ target := fun h => hTarget (h ▸ hb)
        rw [ite_eq_right hB, Heading.lookup_rename_of_ne H hSource hTarget
          hB hTargetNe]
        exact hOut.lookup_eq hPair
    obtain ⟨ha, hs⟩ := (Heading.lookup_eq_some_iff _ _ _).mp hLookup
    exact ⟨ha, hs.symm⟩

end RelAlg.ToRelCalc

------------------------------------------------------------
-- Preservation of Query Headings
------------------------------------------------------------

namespace RelAlg.ToRelCalc

open RelAlg RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- A query heading contains its output-shape evidence. -/
private theorem outputHeading_of_hasHeading
    {q : RawQuery Rel α ι δ} {H : Heading α ι}
    (h : q.HasHeading Γ H) : OutputHeading q.output H :=
  ⟨h.distinct, h.attrs, h.sorts⟩

/- A typed body and exact free names complete a query. -/
private theorem query_hasHeading
    {out : List (α × SortedVar ι)} {H : Heading α ι}
    {φ : RawFormula Rel α ι δ} (hOut : OutputHeading out H)
    (hφ : φ.WellFormed Γ)
    (hVars : (out.map Prod.snd).toFinset = φ.freeVars) :
    (⟨φ, out⟩ : RawQuery Rel α ι δ).HasHeading Γ H :=
  ⟨hφ, hOut.distinct, hOut.attrs, hOut.sorts, hVars⟩

/- Join binding removes only the repeated right columns. -/
omit [RelationNames Rel] in
private theorem join_freeVars
    (q₁ q₂ : RawQuery Rel α ι δ) (A : Finset α)
    (hVars₁ : (q₁.output.map Prod.snd).toFinset = q₁.body.freeVars)
    (hVars₂ : (q₂.output.map Prod.snd).toFinset = q₂.body.freeVars)
    (hDisjoint : Disjoint (q₁.output.map Prod.snd).toFinset
      (q₂.output.map Prod.snd).toFinset)
    (hDistinct₂ : (q₂.output.map Prod.snd).Nodup) :
    ((q₁.output ++ omitColumns A q₂.output).map Prod.snd).toFinset =
      (RawFormula.existsMany ((keep A q₂.output).map Prod.snd)
        (.conj q₁.body (.conj q₂.body
          (equalColumns q₁.output (keep A q₂.output))))).freeVars := by
  have hKeep : ((keep A q₂.output).map Prod.snd).toFinset ⊆
      (q₂.output.map Prod.snd).toFinset := by
    intro x hx
    obtain ⟨p, hp, hpx⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨p, mem_keep hp, hpx⟩)
  have hEqual : (equalColumns (Rel := Rel) (δ := δ) q₁.output
      (keep A q₂.output)).freeVars ⊆
      (q₁.output.map Prod.snd).toFinset ∪
        (q₂.output.map Prod.snd).toFinset :=
    (equalColumns_freeVars _ _).trans
      (Finset.union_subset_union (Finset.Subset.refl _) hKeep)
  rw [RawFormula.freeVars_existsMany]
  change _ = (q₁.body.freeVars ∪ (q₂.body.freeVars ∪ _)) \ _
  rw [← hVars₁, ← hVars₂, ← Finset.union_assoc,
    Finset.union_eq_left.mpr hEqual, Finset.union_sdiff_distrib]
  rw [Finset.sdiff_eq_self_of_disjoint (hDisjoint.mono_right hKeep)]
  have hRest : (q₂.output.map Prod.snd).toFinset \
      ((keep A q₂.output).map Prod.snd).toFinset =
        ((omitColumns A q₂.output).map Prod.snd).toFinset := by
    rw [← keep_omit_variables A q₂.output, Finset.union_sdiff_left]
    exact Finset.sdiff_eq_self_of_disjoint
      (keep_omit_disjoint A q₂.output hDistinct₂).symm
  rw [hRest]
  simp only [List.map_append, List.toFinset_append]

/- Typed algebra expressions keep their exact heading. -/
private theorem compileFrom_hasHeading [LinearOrder α]
    {e : RawRAExpr Rel α ι δ} {H : Heading α ι}
    (h : e.HasHeading Γ H) (n : Nat) :
    (compileFrom Γ e n).1.HasHeading Γ H := by
  induction h generalizing n with
  | relation hName =>
      rename_i Γ X
      simp only [compileFrom, dite_eq_left hName]
      apply query_hasHeading (allocate_heading _ n)
      · exact relation_wellFormed ⟨X, hName⟩ _
          (allocate_heading (Γ.headingOf ⟨X, hName⟩) n)
      · exact (relation_freeVars (δ := δ) X _).symm
  | empty H =>
      simp only [compileFrom]
      apply query_hasHeading (allocate_heading H n)
      · exact .conj .bot (guardOutput_wellFormed _)
      · change _ = ∅ ∪ (guardOutput _).freeVars
        rw [Finset.empty_union, guardOutput_freeVars]
        rfl
  | top =>
      exact query_hasHeading outputHeading_nil .top rfl
  | singleton a c =>
      apply query_hasHeading (outputHeading_singleton a ⟨n, c.sort⟩)
      · exact .eq _ _ rfl
      · change ({⟨n, c.sort⟩} : Finset (SortedVar ι)) =
          {⟨n, c.sort⟩} ∪ ∅
        exact (Finset.union_empty _).symm
  | select φ hExpr hφ ih =>
      rename_i Γ e H
      rcases hResult : compileFrom Γ e n with ⟨q, m⟩
      have hq := ih n
      rw [hResult] at hq
      have hOut := outputHeading_of_hasHeading hq
      simp only [compileFrom, hResult]
      apply query_hasHeading hOut
      · exact .conj hq.wellFormed (condition_wellFormed hOut φ hφ)
      · change _ = q.body.freeVars ∪ _
        rw [← hq.freeVars, Finset.union_eq_left.mpr (condition_freeVars _ _)]
  | project A hExpr hA ih =>
      rename_i Γ e H
      rcases hResult : compileFrom Γ e n with ⟨q, m⟩
      have hq := ih n
      rw [hResult] at hq
      have hOut := outputHeading_of_hasHeading hq
      have hDistinct := compileFrom_output_distinct Γ e n
      rw [hResult] at hDistinct
      simp only [compileFrom, hResult]
      apply query_hasHeading (hOut.project A hA)
      · exact hq.wellFormed.existsMany _
      · rw [RawFormula.freeVars_existsMany, ← hq.freeVars]
        exact keep_variables_eq_sdiff A q.output hDistinct
  | rename hExpr hSource hTarget ih =>
      rename_i Γ e H source target
      rcases hResult : compileFrom Γ e n with ⟨q, m⟩
      have hq := ih n
      rw [hResult] at hq
      have hOut := outputHeading_of_hasHeading hq
      simp only [compileFrom, hResult]
      apply query_hasHeading (hOut.rename source target hSource hTarget)
      · exact hq.wellFormed
      · simpa only [relabel, List.map_map, Function.comp_def] using hq.freeVars
  | join hLeft hRight hCompatible ih₁ ih₂ =>
      rename_i Γ e₁ e₂ H K
      rcases hResult₁ : compileFrom Γ e₁ n with ⟨q₁, m⟩
      rcases hResult₂ : compileFrom Γ e₂ m with ⟨q₂, k⟩
      have hq₁ := ih₁ n
      have hq₂ := ih₂ m
      rw [hResult₁] at hq₁
      rw [hResult₂] at hq₂
      have hOut₁ := outputHeading_of_hasHeading hq₁
      have hOut₂ := outputHeading_of_hasHeading hq₂
      have hDistinct := compileFrom_output_distinct Γ e₂ m
      rw [hResult₂] at hDistinct
      have hDisjoint := compileFrom_outputs_disjoint Γ e₁ e₂ n
      rw [hResult₁] at hDisjoint
      change Disjoint (q₁.output.map Prod.snd).toFinset
        ((compileFrom Γ e₂ m).1.output.map Prod.snd).toFinset at hDisjoint
      rw [hResult₂] at hDisjoint
      simp only [compileFrom, hResult₁, hResult₂]
      rw [hq₁.attrs]
      apply query_hasHeading (hOut₁.join hOut₂)
      · apply RawFormula.WellFormed.existsMany
        apply RawFormula.WellFormed.conj hq₁.wellFormed
        apply RawFormula.WellFormed.conj hq₂.wellFormed
        exact equalColumns_wellFormed _ _ fun a y hy x hx =>
          output_sort_eq_of_compatible hOut₁ hOut₂ hCompatible
            hx (mem_keep hy)
      · exact join_freeVars q₁ q₂ H.attrs hq₁.freeVars hq₂.freeVars
          hDisjoint hDistinct
  | union hLeft hRight ih₁ ih₂ | difference hLeft hRight ih₁ ih₂ =>
      rename_i Γ e₁ e₂ H
      rcases hResult₁ : compileFrom Γ e₁ n with ⟨q₁, m⟩
      rcases hResult₂ : compileFrom Γ e₂ m with ⟨q₂, k⟩
      have hq₁ := ih₁ n
      have hq₂ := ih₂ m
      rw [hResult₁] at hq₁
      rw [hResult₂] at hq₂
      have hOut₁ := outputHeading_of_hasHeading hq₁
      have hOut₂ := outputHeading_of_hasHeading hq₂
      have hAligned : (aligned q₁.output q₂).WellFormed Γ :=
        aligned_wellFormed _ _ hq₂.wellFormed fun a y hy x hx =>
          output_sort_eq_of_compatible hOut₁ hOut₂
            (Heading.Compatible.refl H) hx hy
      have hSubset := aligned_freeVars q₁.output q₂ hq₂.freeVars.ge
      simp only [compileFrom, hResult₁, hResult₂]
      apply query_hasHeading hOut₁
      · first
        | exact .disj hq₁.wellFormed hAligned
        | exact .conj hq₁.wellFormed (.neg hAligned)
      · change _ = q₁.body.freeVars ∪ (aligned q₁.output q₂).freeVars
        rw [← hq₁.freeVars, Finset.union_eq_left.mpr hSubset]

end RelAlg.ToRelCalc

------------------------------------------------------------
-- Retention of Source Constants
------------------------------------------------------------

namespace RelAlg.ToRelCalc

open RelAlg RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- Output guards contain no direct constants. -/
omit [RelationNames Rel] [Attributes α] [Sorts ι] in
private theorem guardOutput_constants (out : List (α × SortedVar ι)) :
    (guardOutput (Rel := Rel) (δ := δ) out).constants = [] := by
  induction out with
  | nil => rfl
  | cons p out ih =>
      exact ih

/- Matching columns introduces no direct constants. -/
omit [RelationNames Rel] [Sorts ι] in
private theorem equalColumns_constants
    (left right : List (α × SortedVar ι)) :
    (equalColumns (Rel := Rel) (δ := δ) left right).constants = [] := by
  induction right with
  | nil => rfl
  | cons p right ih =>
      change (match lookup left p.1 with
        | some x => RawFormula.eq (.var x) (.var p.2)
        | none => RawFormula.bot).constants ++ _ = []
      split <;> exact ih

/- Alignment retains exactly its right body's constants. -/
omit [RelationNames Rel] [Sorts ι] in
private theorem aligned_constants (left : List (α × SortedVar ι))
    (right : RawQuery Rel α ι δ) :
    (aligned left right).constants = right.body.constants := by
  rw [aligned, RawFormula.constants_existsMany]
  change right.body.constants ++ _ = _
  rw [equalColumns_constants, List.append_nil]

/- Well-formed condition translation retains literals. -/
omit [RelationNames Rel] in
private theorem condition_constants
    {out : List (α × SortedVar ι)} {H : Heading α ι}
    (hOut : OutputHeading out H) (φ : Condition α ι δ) :
    φ.WellFormed H →
      (condition (Rel := Rel) out φ).constants = φ.constants := by
  induction φ with
  | top | bot => exact fun _ => rfl
  | equalAttrs a b =>
      intro h
      obtain ⟨ha, hb, _⟩ := (Condition.wellFormed_equalAttrs_iff H a b).mp h
      obtain ⟨x, hx, _⟩ := hOut.lookup_of_mem a ha
      obtain ⟨y, hy, _⟩ := hOut.lookup_of_mem b hb
      simp only [lookup] at hx hy
      simp only [condition, hx, hy, RawFormula.constants, Term.constants,
        List.nil_append, Condition.constants]
  | equalConst a c =>
      intro h
      obtain ⟨ha, _⟩ := (Condition.wellFormed_equalConst_iff H a c).mp h
      obtain ⟨x, hx, _⟩ := hOut.lookup_of_mem a ha
      simp only [lookup] at hx
      simp only [condition, hx, RawFormula.constants, Term.constants,
        List.nil_append, Condition.constants]
  | neg φ ih =>
      intro h
      exact ih ((Condition.wellFormed_neg_iff H φ).mp h)
  | conj φ ψ ihφ ihψ | disj φ ψ ihφ ihψ =>
      intro h
      have hBoth : φ.WellFormed H ∧ ψ.WellFormed H := by
        first
        | exact (Condition.wellFormed_conj_iff H φ ψ).mp h
        | exact (Condition.wellFormed_disj_iff H φ ψ).mp h
      change (condition out φ).constants ++ (condition out ψ).constants = _
      rw [ihφ hBoth.1, ihψ hBoth.2]
      rfl

/- Every source literal remains in the translated body. -/
private theorem compileFrom_constants_subset [LinearOrder α]
    {e : RawRAExpr Rel α ι δ} {H : Heading α ι}
    (h : e.HasHeading Γ H) (n : Nat) :
    e.constants ⊆ (compileFrom Γ e n).1.body.constants := by
  induction h generalizing n with
  | relation | empty | top =>
      exact List.nil_subset _
  | singleton a c =>
      exact List.Subset.refl _
  | select φ hExpr hφ ih =>
      rename_i Γ e H
      rcases hResult : compileFrom Γ e n with ⟨q, m⟩
      have hq := compileFrom_hasHeading hExpr n
      have ih := ih n
      rw [hResult] at hq ih
      have hConstants := condition_constants (Rel := Rel)
        (outputHeading_of_hasHeading hq) φ hφ
      simp only [compileFrom, hResult]
      change φ.constants ++ e.constants ⊆
        q.body.constants ++ (condition q.output φ).constants
      rw [hConstants]
      intro v hv
      rcases List.mem_append.mp hv with hv | hv
      · exact List.mem_append.mpr (Or.inr hv)
      · exact List.mem_append.mpr (Or.inl (ih hv))
  | project A hExpr hA ih =>
      rename_i Γ e H
      rcases hResult : compileFrom Γ e n with ⟨q, m⟩
      have ih := ih n
      rw [hResult] at ih
      simp only [compileFrom, hResult]
      rw [RawFormula.constants_existsMany]
      exact ih
  | rename hExpr hSource hTarget ih =>
      rename_i Γ e H source target
      rcases hResult : compileFrom Γ e n with ⟨q, m⟩
      have ih := ih n
      rw [hResult] at ih
      simpa only [compileFrom, hResult] using! ih
  | join hLeft hRight hCompatible ih₁ ih₂ =>
      rename_i Γ e₁ e₂ H K
      rcases hResult₁ : compileFrom Γ e₁ n with ⟨q₁, m⟩
      rcases hResult₂ : compileFrom Γ e₂ m with ⟨q₂, k⟩
      have ih₁ := ih₁ n
      have ih₂ := ih₂ m
      rw [hResult₁] at ih₁
      rw [hResult₂] at ih₂
      simp only [compileFrom, hResult₁, hResult₂]
      rw [RawFormula.constants_existsMany]
      change e₁.constants ++ e₂.constants ⊆
        q₁.body.constants ++ (q₂.body.constants ++ _)
      rw [equalColumns_constants, List.append_nil]
      intro v hv
      exact (List.mem_append.mp hv).elim
        (fun h => List.mem_append.mpr (Or.inl (ih₁ h)))
        (fun h => List.mem_append.mpr (Or.inr (ih₂ h)))
  | union hLeft hRight ih₁ ih₂ | difference hLeft hRight ih₁ ih₂ =>
      rename_i Γ e₁ e₂ H
      rcases hResult₁ : compileFrom Γ e₁ n with ⟨q₁, m⟩
      rcases hResult₂ : compileFrom Γ e₂ m with ⟨q₂, k⟩
      have ih₁ := ih₁ n
      have ih₂ := ih₂ m
      rw [hResult₁] at ih₁
      rw [hResult₂] at ih₂
      simp only [compileFrom, hResult₁, hResult₂]
      change e₁.constants ++ e₂.constants ⊆
        q₁.body.constants ++ (aligned q₁.output q₂).constants
      rw [aligned_constants]
      intro v hv
      exact (List.mem_append.mp hv).elim
        (fun h => List.mem_append.mpr (Or.inl (ih₁ h)))
        (fun h => List.mem_append.mpr (Or.inr (ih₂ h)))

end RelAlg.ToRelCalc

------------------------------------------------------------
-- Semantic Correspondence
------------------------------------------------------------

namespace RelAlg.ToRelCalc

open RelAlg RelCalc VariableContext RelCalc.Query

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Matching one assignment determines a covered tuple. -/
private theorem outputMatches_unique
    {out : List (α × SortedVar ι)} {H : Heading α ι}
    (hOut : OutputHeading out H) {σ : Assignment δ}
    {t u : SortedTuple H δ} (ht : OutputMatches out σ t)
    (hu : OutputMatches out σ u) : t = u := by
  obtain ⟨v, _, hUnique⟩ := existsUnique_tuple out σ H
    hOut.distinct hOut.attrs hOut.sorts
  exact (hUnique t ht).trans (hUnique u hu).symm

/- Lookup reads the tuple value of a matching assignment. -/
private theorem outputMatches_lookup
    {out : List (α × SortedVar ι)} {H : Heading α ι}
    {σ : Assignment δ} {t : SortedTuple H δ}
    (hMatches : OutputMatches out σ t) {a : α} {x : SortedVar ι}
    (hLookup : lookup out a = some x) :
    SortedTuple.value? t a = some ⟨x.sort, σ x⟩ :=
  (outputMatches_iff out σ t).mp hMatches a x (lookup_mem hLookup)

/- A renamed label reads its original tuple cell. -/
private theorem value?_rename_label {H : Heading α ι}
    (t : SortedTuple H δ) {source target : α}
    (hSource : source ∈ H.attrs) (hTarget : target ∉ H.attrs)
    (a : α) (ha : a ∈ H.attrs) :
    SortedTuple.value? (RelAlg.Tuple.rename t hSource hTarget)
        (if a = source then target else a) = SortedTuple.value? t a := by
  by_cases hSourceEq : a = source
  · subst a
    have h := RelAlg.Tuple.value?_rename (δ := δ) t hSource hTarget target
    simpa only [ite_eq_left rfl] using! h
  · have hTargetNe : a ≠ target := fun h => hTarget (h ▸ ha)
    have h := RelAlg.Tuple.value?_rename (δ := δ) t hSource hTarget a
    simpa only [ite_eq_right hSourceEq, ite_eq_right hTargetNe] using h

/- Renaming output labels preserves tuple matching. -/
private theorem outputMatches_rename
    {out : List (α × SortedVar ι)} {H : Heading α ι}
    (hOut : OutputHeading out H) (σ : Assignment δ)
    (t : SortedTuple H δ) (source target : α)
    (hSource : source ∈ H.attrs) (hTarget : target ∉ H.attrs) :
    OutputMatches (relabel source target out) σ
      (RelAlg.Tuple.rename t hSource hTarget) ↔ OutputMatches out σ t := by
  constructor
  · intro hMatches
    apply (outputMatches_iff _ _ _).mpr
    intro a x hx
    obtain ⟨ha, _⟩ := hOut.sorts a x hx
    have hValue := (outputMatches_iff _ _ _).mp hMatches
      (if a = source then target else a) x
      (List.mem_map.mpr ⟨(a, x), hx, rfl⟩)
    exact (value?_rename_label t hSource hTarget a ha).symm.trans hValue
  · intro hMatches
    apply (outputMatches_iff _ _ _).mpr
    intro a x hx
    obtain ⟨⟨b, y⟩, hy, hEq⟩ := List.mem_map.mp hx
    cases hEq
    obtain ⟨hb, _⟩ := hOut.sorts b y hy
    exact (value?_rename_label t hSource hTarget b hb).trans
      ((outputMatches_iff _ _ _).mp hMatches b y hy)

/- Typed conditions agree on corresponding observations. -/
private theorem condition_sat
    {out : List (α × SortedVar ι)} {H : Heading α ι}
    (hOut : OutputHeading out H) (φ : Condition α ι δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ) (σ : Assignment δ)
    (t : SortedTuple H δ) (hMatches : OutputMatches out σ t) :
    φ.WellFormed H →
      ((condition out φ).Sat Q I σ ↔ Condition.Sat H φ t) := by
  induction φ with
  | top =>
      intro _
      rw [condition, RawFormula.sat_top]
      exact ⟨fun _ => Condition.sat_top H t, fun _ => trivial⟩
  | bot =>
      intro _
      rw [condition, RawFormula.sat_bot]
      exact ⟨False.elim, Condition.sat_bot H t⟩
  | equalAttrs a b =>
      intro hφ
      obtain ⟨ha, hb, _⟩ := (Condition.wellFormed_equalAttrs_iff H a b).mp hφ
      obtain ⟨x, hx, _⟩ := hOut.lookup_of_mem a ha
      obtain ⟨y, hy, _⟩ := hOut.lookup_of_mem b hb
      have htx := outputMatches_lookup hMatches hx
      have hty := outputMatches_lookup hMatches hy
      simp only [lookup] at hx hy
      simp only [condition, hx, hy, RawFormula.sat_eq,
        Term.value_var, Condition.sat_equalAttrs_iff]
      constructor
      · intro hEq
        exact ⟨⟨x.sort, σ x⟩, htx, hty.trans (congrArg some hEq.symm)⟩
      · rintro ⟨v, hav, hbv⟩
        exact Option.some.inj
          (htx.symm.trans (hav.trans (hbv.symm.trans hty)))
  | equalConst a c =>
      intro hφ
      obtain ⟨ha, _⟩ := (Condition.wellFormed_equalConst_iff H a c).mp hφ
      obtain ⟨x, hx, _⟩ := hOut.lookup_of_mem a ha
      have htx := outputMatches_lookup hMatches hx
      simp only [lookup] at hx
      simp only [condition, hx, RawFormula.sat_eq,
        Term.value_var, Term.value_const, Condition.sat_equalConst_iff]
      exact ⟨fun h => htx.trans (congrArg some h),
        fun h => Option.some.inj (htx.symm.trans h)⟩
  | neg φ ih =>
      intro hφ
      rw [condition, RawFormula.sat_neg, Condition.sat_neg_iff]
      exact not_congr (ih ((Condition.wellFormed_neg_iff H φ).mp hφ))
  | conj φ ψ ihφ ihψ =>
      intro h
      obtain ⟨hφ, hψ⟩ := (Condition.wellFormed_conj_iff H φ ψ).mp h
      rw [condition, RawFormula.sat_conj, Condition.sat_conj_iff]
      exact and_congr (ihφ hφ) (ihψ hψ)
  | disj φ ψ ihφ ihψ =>
      intro h
      obtain ⟨hφ, hψ⟩ := (Condition.wellFormed_disj_iff H φ ψ).mp h
      rw [condition, RawFormula.sat_disj, Condition.sat_disj_iff]
      exact or_congr (ihφ hφ) (ihψ hψ)

/- Column alignment compares the assigned tagged values. -/
private theorem equalColumns_sat
    (left right : List (α × SortedVar ι))
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ) (σ : Assignment δ) :
    (equalColumns left right).Sat Q I σ ↔
      ∀ a y, (a, y) ∈ right → ∃ x, lookup left a = some x ∧
        (⟨x.sort, σ x⟩ : DataValue δ) = ⟨y.sort, σ y⟩ := by
  induction right with
  | nil =>
      constructor
      · intro _ a y h
        exact (List.not_mem_nil h).elim
      · intro _
        exact (RawFormula.sat_top Q I σ).mpr trivial
  | cons p right ih =>
      rcases p with ⟨a, y⟩
      change (RawFormula.conj (match lookup left a with
        | some x => .eq (.var x) (.var y)
        | none => .bot) (equalColumns left right)).Sat Q I σ ↔ _
      rw [RawFormula.sat_conj, ih]
      cases hLookup : lookup left a with
      | none =>
          rw [RawFormula.sat_bot]
          constructor
          · rintro ⟨h, _⟩
            exact h.elim
          · intro h
            obtain ⟨x, hx, _⟩ := h a y List.mem_cons_self
            rw [hLookup] at hx
            cases hx
      | some x =>
          simp only [RawFormula.sat_eq, Term.value_var]
          constructor
          · rintro ⟨hEq, hTail⟩ b z hMem
            rcases List.mem_cons.mp hMem with hPair | hMem
            · cases hPair
              exact ⟨x, hLookup, hEq⟩
            · exact hTail b z hMem
          · intro h
            obtain ⟨x', hx', hEq⟩ := h a y List.mem_cons_self
            have hX : x' = x := Option.some.inj (hx'.symm.trans hLookup)
            subst x'
            exact ⟨hEq, fun b z hz => h b z (List.mem_cons_of_mem _ hz)⟩

/- Evaluated tuple cells stay within the source domains. -/
private theorem eval_tuple_range (e : RAExpr Γ δ) (I : Instance Γ δ)
    (Q : (s : ι) → Set (δ s))
    (hI : ∀ X u, u ∈ I X → ∀ a, u a ∈ Q ((Γ.headingOf X).sort a))
    (hConstants : ∀ v ∈ e.raw.constants, v.value ∈ Q v.sort)
    (t : SortedTuple e.heading δ) (ht : t ∈ e.eval I) :
    ∀ a, t a ∈ Q (e.heading.sort a) := by
  intro a
  have hSource := e.eval_value_source I t ht a.val
    ⟨e.heading.sort a, t a⟩ (SortedTuple.value?_of_mem t a.val a.property)
  rcases hSource with hCell | hConstant
  · obtain ⟨X, u, hu, b, hb⟩ := hCell
    obtain ⟨hMem, hValue⟩ :=
      (SortedTuple.value?_eq_some_iff u b _).mp hb
    have hDomain := congrArg
      (fun v : DataValue δ => v.value ∈ Q v.sort) hValue
    exact (Iff.of_eq hDomain).mp (hI X u hu ⟨b, hMem⟩)
  · exact hConstants _ hConstant


/- One matching tuple identifies existential membership. -/
private theorem exists_matching_iff_mem
    {out : List (α × SortedVar ι)} {H : Heading α ι}
    (hOut : OutputHeading out H) (σ : Assignment δ)
    (R : SortedRelation H δ) (t : SortedTuple H δ)
    (hMatches : OutputMatches out σ t) :
    (∃ u ∈ R, OutputMatches out σ u) ↔ t ∈ R := by
  constructor
  · rintro ⟨u, hu, hMatchingU⟩
    exact outputMatches_unique hOut hMatchingU hMatches ▸ hu
  · intro ht
    exact ⟨t, ht, hMatches⟩

/- Column equations align two complete views of a tuple. -/
private theorem equalColumns_matches
    {left right : List (α × SortedVar ι)} {H : Heading α ι}
    (hLeft : OutputHeading left H) (hRight : OutputHeading right H)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ) (σ : Assignment δ)
    (t : SortedTuple H δ) (hMatches : OutputMatches right σ t) :
    (equalColumns left right).Sat Q I σ ↔ OutputMatches left σ t := by
  rw [equalColumns_sat]
  constructor
  · intro hEqual
    apply (outputMatches_iff _ _ _).mpr
    intro a x hx
    obtain ⟨ha, _⟩ := hLeft.sorts a x hx
    obtain ⟨y, hy⟩ := hRight.exists_mem ha
    obtain ⟨x', hx', hValue⟩ := hEqual a y hy
    have hX : x' = x := Option.some.inj
      (hx'.symm.trans (lookup_eq_some hLeft.distinct hx))
    subst x'
    exact ((outputMatches_iff _ _ _).mp hMatches a y hy).trans
      (congrArg some hValue.symm)
  · intro hMatchingLeft a y hy
    obtain ⟨ha, _⟩ := hRight.sorts a y hy
    obtain ⟨x, hx⟩ := hLeft.exists_mem ha
    refine ⟨x, lookup_eq_some hLeft.distinct hx, ?_⟩
    exact Option.some.inj
      (((outputMatches_iff _ _ _).mp hMatchingLeft a x hx).symm.trans
        ((outputMatches_iff _ _ _).mp hMatches a y hy))

/- Alignment binds right names while retaining the left. -/
private theorem aligned_sat
    (left : List (α × SortedVar ι)) (right : RawQuery Rel α ι δ)
    {H : Heading α ι} (hLeft : OutputHeading left H)
    (hRight : OutputHeading right.output H)
    (hDistinct : (right.output.map Prod.snd).Nodup)
    (hDisjoint : Disjoint (left.map Prod.snd).toFinset
      (right.output.map Prod.snd).toFinset)
    (R : SortedRelation H δ) (Q : (s : ι) → Set (δ s))
    (I : Instance Γ δ)
    (hRange : ∀ t ∈ R, ∀ a, t a ∈ Q (H.sort a))
    (hBody : ∀ σ, right.body.Sat Q I σ ↔
      ∃ t ∈ R, OutputMatches right.output σ t)
    (σ : Assignment δ) :
    (aligned left right).Sat Q I σ ↔ ∃ t ∈ R, OutputMatches left σ t := by
  rw [aligned, RawFormula.sat_existsMany]
  constructor
  · rintro ⟨σ', hOutside, hDomain, hSat⟩
    obtain ⟨hSat, hEqual⟩ := (RawFormula.sat_conj _ _ Q I σ').mp hSat
    obtain ⟨t, ht, hRightMatch⟩ := (hBody σ').mp hSat
    have hLeftMatch :=
      (equalColumns_matches hLeft hRight Q I σ' t hRightMatch).mp hEqual
    refine ⟨t, ht, ?_⟩
    exact (exists_assignment_align_iff left right.output t σ Q
      hRight.attrs hRight.sorts hDistinct hDisjoint (hRange t ht)).mpr
        ⟨σ', hOutside, hDomain, hLeftMatch, hRightMatch⟩
  · rintro ⟨t, ht, hMatches⟩
    obtain ⟨σ', hOutside, hDomain, hLeftMatch, hRightMatch⟩ :=
      (exists_assignment_align_iff left right.output t σ Q
        hRight.attrs hRight.sorts hDistinct hDisjoint (hRange t ht)).mp
          hMatches
    refine ⟨σ', hOutside, hDomain, ?_⟩
    exact (RawFormula.sat_conj _ _ Q I σ').mpr
      ⟨(hBody σ').mpr ⟨t, ht, hRightMatch⟩,
        (equalColumns_matches hLeft hRight Q I σ' t hRightMatch).mpr
          hLeftMatch⟩

/- Projection binds only the removed output variables. -/
private theorem projected_sat
    (q : RawQuery Rel α ι δ) {H : Heading α ι}
    (hOut : OutputHeading q.output H)
    (hDistinct : (q.output.map Prod.snd).Nodup)
    (A : Finset α) (hA : A ⊆ H.attrs)
    (R : SortedRelation H δ) (Q : (s : ι) → Set (δ s))
    (I : Instance Γ δ)
    (hRange : ∀ t ∈ R, ∀ a, t a ∈ Q (H.sort a))
    (hBody : ∀ σ, q.body.Sat Q I σ ↔
      ∃ t ∈ R, OutputMatches q.output σ t)
    (σ : Assignment δ) :
    (RawFormula.existsMany ((omitColumns A q.output).map Prod.snd)
      q.body).Sat Q I σ ↔
      ∃ t ∈ RelAlg.FinRelation.project R A hA,
        OutputMatches (keep A q.output) σ t := by
  rw [RawFormula.sat_existsMany]
  constructor
  · rintro ⟨σ', hOutside, hDomain, hSat⟩
    obtain ⟨t, ht, hMatches⟩ := (hBody σ').mp hSat
    refine ⟨RelAlg.Tuple.project t A hA, ?_, ?_⟩
    · exact (RelAlg.FinRelation.mem_project R A hA _).mpr ⟨t, ht, rfl⟩
    · exact (exists_assignment_project_iff q.output t σ A hA Q
        hOut.attrs hOut.sorts hDistinct (hRange t ht)).mpr
          ⟨σ', hOutside, hDomain, hMatches⟩
  · rintro ⟨u, hu, hMatches⟩
    obtain ⟨t, ht, rfl⟩ := (RelAlg.FinRelation.mem_project R A hA u).mp hu
    obtain ⟨σ', hOutside, hDomain, hFull⟩ :=
      (exists_assignment_project_iff q.output t σ A hA Q
        hOut.attrs hOut.sorts hDistinct (hRange t ht)).mp hMatches
    exact ⟨σ', hOutside, hDomain, (hBody σ').mpr ⟨t, ht, hFull⟩⟩

/- Shared-column equations express tuple agreement. -/
private theorem equalColumns_agree
    {left right : List (α × SortedVar ι)} {H K : Heading α ι}
    (hLeft : OutputHeading left H) (hRight : OutputHeading right K)
    (hCompatible : Heading.Compatible H K)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ) (σ : Assignment δ)
    (t : SortedTuple H δ) (u : SortedTuple K δ)
    (hMatchesLeft : OutputMatches left σ t)
    (hMatchesRight : OutputMatches right σ u) :
    (equalColumns left (keep H.attrs right)).Sat Q I σ ↔
      RelAlg.Tuple.Agree hCompatible t u := by
  rw [equalColumns_sat, RelAlg.Tuple.agree_iff]
  constructor
  · intro hEqual a ha hb
    obtain ⟨y, hy⟩ := hRight.exists_mem hb
    have hyKeep : (a, y) ∈ keep H.attrs right :=
      List.mem_filter.mpr ⟨hy, decide_eq_true ha⟩
    obtain ⟨x, hx, hValue⟩ := hEqual a y hyKeep
    exact (outputMatches_lookup hMatchesLeft hx).trans
      ((congrArg some hValue).trans
        ((outputMatches_iff _ _ _).mp hMatchesRight a y hy).symm)
  · intro hAgree a y hy
    have ha : a ∈ H.attrs := of_decide_eq_true (List.mem_filter.mp hy).2
    obtain ⟨hb, _⟩ := hRight.sorts a y (mem_keep hy)
    obtain ⟨x, hx⟩ := hLeft.exists_mem ha
    refine ⟨x, lookup_eq_some hLeft.distinct hx, ?_⟩
    exact Option.some.inj
      (((outputMatches_iff _ _ _).mp hMatchesLeft a x hx).symm.trans
        ((hAgree a ha hb).trans
          ((outputMatches_iff _ _ _).mp hMatchesRight a y (mem_keep hy))))

/- Join binds only the right names on shared columns. -/
private theorem joined_sat
    (q₁ q₂ : RawQuery Rel α ι δ) {H K : Heading α ι}
    (hLeft : OutputHeading q₁.output H)
    (hRight : OutputHeading q₂.output K)
    (hCompatible : Heading.Compatible H K)
    (hDistinct : (q₂.output.map Prod.snd).Nodup)
    (hDisjoint : Disjoint (q₁.output.map Prod.snd).toFinset
      (q₂.output.map Prod.snd).toFinset)
    (R : SortedRelation H δ) (S : SortedRelation K δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (hRange : ∀ u ∈ S, ∀ a, u a ∈ Q (K.sort a))
    (hBodyLeft : ∀ σ, q₁.body.Sat Q I σ ↔
      ∃ t ∈ R, OutputMatches q₁.output σ t)
    (hBodyRight : ∀ σ, q₂.body.Sat Q I σ ↔
      ∃ u ∈ S, OutputMatches q₂.output σ u)
    (σ : Assignment δ) :
    (RawFormula.existsMany ((keep H.attrs q₂.output).map Prod.snd)
      (.conj q₁.body (.conj q₂.body
        (equalColumns q₁.output (keep H.attrs q₂.output))))).Sat Q I σ ↔
      ∃ t ∈ RelAlg.FinRelation.naturalJoin hCompatible R S,
        OutputMatches (q₁.output ++ omitColumns H.attrs q₂.output) σ t := by
  rw [RawFormula.sat_existsMany]
  constructor
  · rintro ⟨σ', hOutside, hDomain, hSat⟩
    obtain ⟨hSatLeft, hSat⟩ := (RawFormula.sat_conj _ _ Q I σ').mp hSat
    obtain ⟨hSatRight, hEqual⟩ := (RawFormula.sat_conj _ _ Q I σ').mp hSat
    obtain ⟨t, ht, hLeftMatch⟩ := (hBodyLeft σ').mp hSatLeft
    obtain ⟨u, hu, hRightMatch⟩ := (hBodyRight σ').mp hSatRight
    have hAgree := (equalColumns_agree hLeft hRight hCompatible Q I σ'
      t u hLeftMatch hRightMatch).mp hEqual
    refine ⟨RelAlg.Tuple.merge t u, ?_, ?_⟩
    · exact (RelAlg.FinRelation.mem_naturalJoin hCompatible R S _).mpr
        ⟨t, ht, u, hu, hAgree, rfl⟩
    · exact (exists_assignment_merge_iff q₁.output q₂.output t u σ Q
        hLeft.attrs hRight.attrs hRight.sorts hDistinct hDisjoint
        (hRange u hu)).mpr
          ⟨σ', hOutside, hDomain, hLeftMatch, hRightMatch⟩
  · rintro ⟨v, hv, hMatches⟩
    obtain ⟨t, ht, u, hu, hAgree, rfl⟩ :=
      (RelAlg.FinRelation.mem_naturalJoin hCompatible R S v).mp hv
    obtain ⟨σ', hOutside, hDomain, hLeftMatch, hRightMatch⟩ :=
      (exists_assignment_merge_iff q₁.output q₂.output t u σ Q
        hLeft.attrs hRight.attrs hRight.sorts hDistinct hDisjoint
        (hRange u hu)).mp hMatches
    refine ⟨σ', hOutside, hDomain, ?_⟩
    apply (RawFormula.sat_conj _ _ Q I σ').mpr
    refine ⟨(hBodyLeft σ').mpr ⟨t, ht, hLeftMatch⟩, ?_⟩
    exact (RawFormula.sat_conj _ _ Q I σ').mpr
      ⟨(hBodyRight σ').mpr ⟨u, hu, hRightMatch⟩,
        (equalColumns_agree hLeft hRight hCompatible Q I σ'
          t u hLeftMatch hRightMatch).mpr hAgree⟩

/- Relation atoms read tuples through their output list. -/
private theorem relation_sat (X : Γ.relations)
    (out : List (α × SortedVar ι))
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ) (σ : Assignment δ) :
    (RawFormula.rel X.val (out.map fun p => (p.1, .var p.2))).Sat Q I σ ↔
      ∃ t ∈ I X, OutputMatches out σ t := by
  rw [RawFormula.sat_rel]
  constructor
  · rintro ⟨Y, hY, t, ht, hValues⟩
    have hYX : Y = X := Subtype.ext hY
    subst Y
    refine ⟨t, ht, (outputMatches_iff _ _ _).mpr ?_⟩
    intro a x hx
    obtain ⟨ha, hValue⟩ := hValues a (.var x)
      (List.mem_map.mpr ⟨(a, x), hx, rfl⟩)
    exact (SortedTuple.value?_eq_some_iff t a _).mpr
      ⟨ha, (Term.value_var x σ).symm.trans hValue |>.symm⟩
  · rintro ⟨t, ht, hMatches⟩
    refine ⟨X, rfl, t, ht, ?_⟩
    intro a v hv
    obtain ⟨⟨b, x⟩, hx, hPair⟩ := List.mem_map.mp hv
    cases hPair
    obtain ⟨ha, hValue⟩ := (SortedTuple.value?_eq_some_iff t b _).mp
      ((outputMatches_iff _ _ _).mp hMatches b x hx)
    exact ⟨ha, (Term.value_var x σ).trans hValue.symm⟩

/- Difference removes tuples in the right operand. -/
private theorem compileFrom_difference_sat [LinearOrder α]
    {e₁ e₂ : RawRAExpr Rel α ι δ} {H : Heading α ι}
    (hLeft : e₁.HasHeading Γ H) (hRight : e₂.HasHeading Γ H) (n : Nat)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (hI : ∀ X u, u ∈ I X → ∀ a, u a ∈ Q ((Γ.headingOf X).sort a))
    (hConstants : ∀ v ∈ e₁.constants ++ e₂.constants, v.value ∈ Q v.sort)
    (σ : Assignment δ)
    (ih₁ : (∀ v ∈ e₁.constants, v.value ∈ Q v.sort) →
      ((compileFrom Γ e₁ n).1.body.Sat Q I σ ↔
        ∃ t ∈ (RAExpr.mk e₁ H hLeft).eval I,
          OutputMatches (compileFrom Γ e₁ n).1.output σ t))
    (ih₂ : ∀ m, (∀ v ∈ e₂.constants, v.value ∈ Q v.sort) →
      ∀ τ, (compileFrom Γ e₂ m).1.body.Sat Q I τ ↔
        ∃ t ∈ (RAExpr.mk e₂ H hRight).eval I,
          OutputMatches (compileFrom Γ e₂ m).1.output τ t) :
    (compileFrom Γ (.difference e₁ e₂) n).1.body.Sat Q I σ ↔
      ∃ t ∈ (RAExpr.mk (.difference e₁ e₂) H (.difference hLeft hRight)).eval I,
        OutputMatches (compileFrom Γ (.difference e₁ e₂) n).1.output σ t := by
  rcases hResult₁ : compileFrom Γ e₁ n with ⟨q₁, m⟩
  rcases hResult₂ : compileFrom Γ e₂ m with ⟨q₂, k⟩
  have hq₁ := compileFrom_hasHeading hLeft n
  have hq₂ := compileFrom_hasHeading hRight m
  have hDistinct := compileFrom_output_distinct Γ e₂ m
  rw [hResult₁] at hq₁
  rw [hResult₂] at hq₂ hDistinct
  have hOut := outputHeading_of_hasHeading hq₁
  have hDisjoint := compileFrom_outputs_disjoint Γ e₁ e₂ n
  rw [hResult₁] at hDisjoint
  change Disjoint (q₁.output.map Prod.snd).toFinset
    ((compileFrom Γ e₂ m).1.output.map Prod.snd).toFinset at hDisjoint
  rw [hResult₂] at hDisjoint
  have hC₁ : ∀ v ∈ e₁.constants, v.value ∈ Q v.sort :=
    fun v hv => hConstants v (List.mem_append.mpr (Or.inl hv))
  have hC₂ : ∀ v ∈ e₂.constants, v.value ∈ Q v.sort :=
    fun v hv => hConstants v (List.mem_append.mpr (Or.inr hv))
  have hBody₁ := ih₁ hC₁
  have hBody₂ := ih₂ m hC₂
  rw [hResult₁] at hBody₁
  rw [hResult₂] at hBody₂
  have hAligned := aligned_sat q₁.output q₂ hOut
    (outputHeading_of_hasHeading hq₂) hDistinct hDisjoint
    (RAExpr.mk e₂ H hRight |>.eval I) Q I
    (eval_tuple_range ⟨e₂, H, hRight⟩ I Q hI hC₂) hBody₂ σ
  change _ ↔ ∃ t ∈
    (RAExpr.difference ⟨e₁, H, hLeft⟩ ⟨e₂, H, hRight⟩ rfl).eval I, _
  rw [RAExpr.eval_difference]
  unfold aligned at hAligned
  simp only [compileFrom, hResult₁, hResult₂, RawFormula.sat_conj,
    RawFormula.sat_neg, hBody₁, hAligned]
  have hMem (t : SortedTuple H δ) := RelAlg.FinRelation.mem_difference
    (δ := δ) rfl (RAExpr.mk e₁ H hLeft |>.eval I)
      (RAExpr.mk e₂ H hRight |>.eval I) t
  rw [RelAlg.FinRelation.reindex_self] at hMem
  constructor
  · rintro ⟨⟨t, ht, hMatches⟩, hNot⟩
    exact ⟨t, (hMem t).mpr
      ⟨ht, fun hMem => hNot ⟨t, hMem, hMatches⟩⟩, hMatches⟩
  · rintro ⟨t, ht, hMatches⟩
    obtain ⟨ht, hNot⟩ := (hMem t).mp ht
    refine ⟨⟨t, ht, hMatches⟩, ?_⟩
    intro hExists
    exact hNot ((exists_matching_iff_mem hOut σ _ t hMatches).mp hExists)

/- Compilation preserves truth in fixed source domains. -/
private theorem compileFrom_sat [LinearOrder α]
    {e : RawRAExpr Rel α ι δ} {H : Heading α ι}
    (h : e.HasHeading Γ H) (n : Nat)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (hI : ∀ X u, u ∈ I X → ∀ a, u a ∈ Q ((Γ.headingOf X).sort a))
    (hConstants : ∀ v ∈ e.constants, v.value ∈ Q v.sort)
    (σ : Assignment δ) :
    (compileFrom Γ e n).1.body.Sat Q I σ ↔
      ∃ t ∈ (RAExpr.mk e H h).eval I,
        OutputMatches (compileFrom Γ e n).1.output σ t := by
  induction h generalizing n Q σ with
  | relation hX =>
      rename_i Γ X
      simp only [compileFrom, dite_eq_left hX]
      change _ ↔ ∃ t ∈ (RAExpr.relation ⟨X, hX⟩).eval I, _
      rw [RAExpr.eval_relation]
      exact relation_sat ⟨X, hX⟩ _ Q I σ
  | empty H =>
      change _ ↔ ∃ t ∈ (RAExpr.empty H).eval I, _
      simp only [compileFrom, RawFormula.sat_conj, RawFormula.sat_bot,
        RAExpr.eval_empty, Finset.notMem_empty, false_and, exists_false]
  | top =>
      rename_i Γ
      change _ ↔ ∃ t ∈ (RAExpr.top (Γ := Γ) (δ := δ)).eval I, _
      rw [RAExpr.eval_top]
      constructor
      · intro _
        refine ⟨(fun a => nomatch a), Finset.mem_singleton_self _, ?_⟩
        exact (outputMatches_iff _ _ _).mpr fun _ _ h =>
          (List.not_mem_nil h).elim
      · intro _
        exact (RawFormula.sat_top Q I σ).mpr trivial
  | singleton a c =>
      change _ ↔ ∃ t ∈ (RAExpr.singleton a c).eval I, _
      rw [RAExpr.eval_singleton]
      simp only [compileFrom, RawFormula.sat_eq, Term.value_var,
        Term.value_const]
      constructor
      · intro hValue
        refine ⟨fun _ => c.value, Finset.mem_singleton_self _, ?_⟩
        apply (outputMatches_iff _ _ _).mpr
        intro b x hx
        cases List.mem_singleton.mp hx
        exact (SortedTuple.value?_of_mem _ a
          (Finset.mem_singleton_self a)).trans (congrArg some hValue.symm)
      · rintro ⟨t, ht, hMatches⟩
        have ht := Finset.mem_singleton.mp ht
        subst t
        have hValue := (outputMatches_iff _ _ _).mp hMatches
          a ⟨n, c.sort⟩ List.mem_cons_self
        erw [SortedTuple.value?_of_mem (H := Heading.singleton a c.sort) _ a
          (Finset.mem_singleton_self a)] at hValue
        exact (Option.some.inj hValue).symm
  | select φ hExpr hφ ih =>
      rename_i Γ e H
      rcases hResult : compileFrom Γ e n with ⟨q, m⟩
      have hq := compileFrom_hasHeading hExpr n
      rw [hResult] at hq
      have hOut := outputHeading_of_hasHeading hq
      have hC : ∀ v ∈ e.constants, v.value ∈ Q v.sort :=
        fun v hv => hConstants v (List.mem_append.mpr (Or.inr hv))
      have ih := ih n Q I hI hC σ
      rw [hResult] at ih
      change _ ↔ ∃ t ∈ (RAExpr.select ⟨e, H, hExpr⟩ φ hφ).eval I, _
      rw [RAExpr.eval_select]
      simp only [compileFrom, hResult, RawFormula.sat_conj]
      constructor
      · rintro ⟨hSat, hCondition⟩
        obtain ⟨t, ht, hMatches⟩ := ih.mp hSat
        exact ⟨t, (RelAlg.FinRelation.mem_select φ _ t).mpr
          ⟨ht, (condition_sat hOut φ Q I σ t hMatches hφ).mp hCondition⟩,
          hMatches⟩
      · rintro ⟨t, ht, hMatches⟩
        obtain ⟨ht, hCondition⟩ := (RelAlg.FinRelation.mem_select φ _ t).mp ht
        exact ⟨ih.mpr ⟨t, ht, hMatches⟩,
          (condition_sat hOut φ Q I σ t hMatches hφ).mpr hCondition⟩
  | project A hExpr hA ih =>
      rename_i Γ e H
      rcases hResult : compileFrom Γ e n with ⟨q, m⟩
      have hq := compileFrom_hasHeading hExpr n
      have hDistinct := compileFrom_output_distinct Γ e n
      rw [hResult] at hq hDistinct
      have hBody := ih n Q I hI hConstants
      rw [hResult] at hBody
      change _ ↔ ∃ t ∈ (RAExpr.project ⟨e, H, hExpr⟩ A hA).eval I, _
      rw [RAExpr.eval_project]
      simp only [compileFrom, hResult]
      exact projected_sat q (outputHeading_of_hasHeading hq) hDistinct A hA
        (RAExpr.mk e H hExpr |>.eval I) Q I
        (eval_tuple_range ⟨e, H, hExpr⟩ I Q hI hConstants) hBody σ
  | rename hExpr hSource hTarget ih =>
      rename_i Γ e H source target
      rcases hResult : compileFrom Γ e n with ⟨q, m⟩
      have hq := compileFrom_hasHeading hExpr n
      rw [hResult] at hq
      have hOut := outputHeading_of_hasHeading hq
      have ih := ih n Q I hI hConstants σ
      rw [hResult] at ih
      change _ ↔ ∃ t ∈
        (RAExpr.rename ⟨e, H, hExpr⟩ source target hSource hTarget).eval I, _
      rw [RAExpr.eval_rename]
      simp only [compileFrom, hResult]
      constructor
      · intro hSat
        obtain ⟨t, ht, hMatches⟩ := ih.mp hSat
        refine ⟨RelAlg.Tuple.rename t hSource hTarget, ?_, ?_⟩
        · exact (RelAlg.FinRelation.mem_rename _ hSource hTarget _).mpr
            ⟨t, ht, rfl⟩
        · exact (outputMatches_rename hOut σ t source target
            hSource hTarget).mpr hMatches
      · rintro ⟨t, ht, hMatches⟩
        obtain ⟨u, hu, rfl⟩ :=
          (RelAlg.FinRelation.mem_rename _ hSource hTarget t).mp ht
        exact ih.mpr ⟨u, hu, (outputMatches_rename hOut σ u source target
          hSource hTarget).mp hMatches⟩
  | join hLeft hRight hCompatible ih₁ ih₂ =>
      rename_i Γ e₁ e₂ H K
      rcases hResult₁ : compileFrom Γ e₁ n with ⟨q₁, m⟩
      rcases hResult₂ : compileFrom Γ e₂ m with ⟨q₂, k⟩
      have hq₁ := compileFrom_hasHeading hLeft n
      have hq₂ := compileFrom_hasHeading hRight m
      have hDistinct := compileFrom_output_distinct Γ e₂ m
      rw [hResult₁] at hq₁
      rw [hResult₂] at hq₂ hDistinct
      have hDisjoint := compileFrom_outputs_disjoint Γ e₁ e₂ n
      rw [hResult₁] at hDisjoint
      change Disjoint (q₁.output.map Prod.snd).toFinset
        ((compileFrom Γ e₂ m).1.output.map Prod.snd).toFinset at hDisjoint
      rw [hResult₂] at hDisjoint
      have hC₁ : ∀ v ∈ e₁.constants, v.value ∈ Q v.sort :=
        fun v hv => hConstants v (List.mem_append.mpr (Or.inl hv))
      have hC₂ : ∀ v ∈ e₂.constants, v.value ∈ Q v.sort :=
        fun v hv => hConstants v (List.mem_append.mpr (Or.inr hv))
      have hBody₁ := ih₁ n Q I hI hC₁
      have hBody₂ := ih₂ m Q I hI hC₂
      rw [hResult₁] at hBody₁
      rw [hResult₂] at hBody₂
      change _ ↔ ∃ t ∈
        (RAExpr.join ⟨e₁, H, hLeft⟩ ⟨e₂, K, hRight⟩ hCompatible).eval I, _
      rw [RAExpr.eval_join]
      simp only [compileFrom, hResult₁, hResult₂]
      rw [hq₁.attrs]
      exact joined_sat q₁ q₂ (outputHeading_of_hasHeading hq₁)
        (outputHeading_of_hasHeading hq₂) hCompatible hDistinct hDisjoint
        (RAExpr.mk e₁ H hLeft |>.eval I) (RAExpr.mk e₂ K hRight |>.eval I)
        Q I (eval_tuple_range ⟨e₂, K, hRight⟩ I Q hI hC₂)
        hBody₁ hBody₂ σ
  | union hLeft hRight ih₁ ih₂ =>
      rename_i Γ e₁ e₂ H
      rcases hResult₁ : compileFrom Γ e₁ n with ⟨q₁, m⟩
      rcases hResult₂ : compileFrom Γ e₂ m with ⟨q₂, k⟩
      have hq₁ := compileFrom_hasHeading hLeft n
      have hq₂ := compileFrom_hasHeading hRight m
      have hDistinct := compileFrom_output_distinct Γ e₂ m
      rw [hResult₁] at hq₁
      rw [hResult₂] at hq₂ hDistinct
      have hDisjoint := compileFrom_outputs_disjoint Γ e₁ e₂ n
      rw [hResult₁] at hDisjoint
      change Disjoint (q₁.output.map Prod.snd).toFinset
        ((compileFrom Γ e₂ m).1.output.map Prod.snd).toFinset at hDisjoint
      rw [hResult₂] at hDisjoint
      have hC₁ : ∀ v ∈ e₁.constants, v.value ∈ Q v.sort :=
        fun v hv => hConstants v (List.mem_append.mpr (Or.inl hv))
      have hC₂ : ∀ v ∈ e₂.constants, v.value ∈ Q v.sort :=
        fun v hv => hConstants v (List.mem_append.mpr (Or.inr hv))
      have hBody₁ := ih₁ n Q I hI hC₁ σ
      have hBody₂ := ih₂ m Q I hI hC₂
      rw [hResult₁] at hBody₁
      rw [hResult₂] at hBody₂
      have hAligned := aligned_sat q₁.output q₂
        (outputHeading_of_hasHeading hq₁) (outputHeading_of_hasHeading hq₂)
        hDistinct hDisjoint (RAExpr.mk e₂ H hRight |>.eval I) Q I
        (eval_tuple_range ⟨e₂, H, hRight⟩ I Q hI hC₂) hBody₂ σ
      change _ ↔ ∃ t ∈
        (RAExpr.union ⟨e₁, H, hLeft⟩ ⟨e₂, H, hRight⟩ rfl).eval I, _
      rw [RAExpr.eval_union]
      unfold aligned at hAligned
      simp only [compileFrom, hResult₁, hResult₂, RawFormula.sat_disj,
        hBody₁, hAligned]
      have hMem (t : SortedTuple H δ) := RelAlg.FinRelation.mem_union
        (δ := δ) rfl (RAExpr.mk e₁ H hLeft |>.eval I)
          (RAExpr.mk e₂ H hRight |>.eval I) t
      rw [RelAlg.FinRelation.reindex_self] at hMem
      constructor
      · rintro (⟨t, ht, hMatches⟩ | ⟨t, ht, hMatches⟩)
        · exact ⟨t, (hMem t).mpr (Or.inl ht), hMatches⟩
        · exact ⟨t, (hMem t).mpr (Or.inr ht), hMatches⟩
      · rintro ⟨t, ht, hMatches⟩
        rcases (hMem t).mp ht with ht | ht
        · exact Or.inl ⟨t, ht, hMatches⟩
        · exact Or.inr ⟨t, ht, hMatches⟩
  | difference hLeft hRight ih₁ ih₂ =>
      exact compileFrom_difference_sat hLeft hRight n Q I hI hConstants σ
        (fun hC => ih₁ n Q I hI hC σ) (fun m => ih₂ m Q I hI)


end RelAlg.ToRelCalc

------------------------------------------------------------
-- Raw Translation
------------------------------------------------------------

namespace RelAlg.RawRAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder α]
variable {δ : ι → Type}

/--
Translate raw algebra syntax using ordered attributes and
fresh sorted variables, beginning at variable name zero.
The translation accepts malformed inputs. The typing and
correctness theorems apply to well-formed expressions.
-/
@[expose] public def toRelCalc (e : RawRAExpr Rel α ι δ)
    (Γ : Schema Rel α ι) : RelCalc.RawQuery Rel α ι δ :=
  (RelAlg.ToRelCalc.compileFrom Γ e 0).1

/-- Translation preserves every justified source heading. -/
public theorem toRelCalc_hasHeading (e : RawRAExpr Rel α ι δ)
    {Γ : Schema Rel α ι} {H : Heading α ι} (h : e.HasHeading Γ H) :
    (e.toRelCalc Γ).HasHeading Γ H :=
  RelAlg.ToRelCalc.compileFrom_hasHeading h 0

end RelAlg.RawRAExpr

------------------------------------------------------------
-- Checked Translation
------------------------------------------------------------

namespace RelAlg.RAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder α]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/--
Translate a checked expression at its computed heading.
The stored source heading is used only in proofs.
-/
@[expose] public def toRelCalc (e : RAExpr Γ δ) : RelCalc.Query Γ δ :=
  let q : RelCalc.Query Γ δ :=
    ⟨e.raw.toRelCalc Γ, e.heading, e.raw.toRelCalc_hasHeading e.wf⟩
  { raw := q.raw
    heading := VariableContext.outputHeading q.raw.output
    hasHeading := by
      rw [VariableContext.outputHeading_eq q.raw.output q.heading
        q.hasHeading.distinct q.hasHeading.attrs q.hasHeading.sorts]
      exact q.hasHeading }

end RelAlg.RAExpr

------------------------------------------------------------
-- Active-Domain Correctness
------------------------------------------------------------

namespace RelAlg.ToRelCalc

open RelAlg RelCalc VariableContext RelCalc.Query

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder α]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Align answers at the source heading only in a proof. -/
private theorem answer_eq (e : RAExpr Γ δ) (I : Instance Γ δ) :
    (⟨e.raw.toRelCalc Γ, e.heading,
      e.raw.toRelCalc_hasHeading e.wf⟩ : Query Γ δ).answer I = e.eval I := by
  let q : Query Γ δ :=
    ⟨e.raw.toRelCalc Γ, e.heading, e.raw.toRelCalc_hasHeading e.wf⟩
  have hOut := outputHeading_of_hasHeading q.hasHeading
  have hDistinct : (q.raw.output.map Prod.snd).Nodup :=
    compileFrom_output_distinct Γ e.raw 0
  have hI : ∀ X u, u ∈ I X → ∀ a,
      u a ∈ q.adom I ((Γ.headingOf X).sort a) := by
    intro X u hu a
    exact (Query.mem_adom q I _ _).mpr
      (Or.inr ⟨X, u, hu, a, rfl⟩)
  have hConstants : ∀ v ∈ e.raw.constants,
      v.value ∈ q.adom I v.sort := by
    intro v hv
    exact (Query.mem_adom q I _ _).mpr
      (Or.inl (compileFrom_constants_subset e.wf 0 hv))
  change q.answer I = e.eval I
  apply answer_eq_of_sat q I (e.eval I)
  · exact compileFrom_sat e.wf 0 (q.adom I) I hI hConstants
  · exact eval_tuple_range e I (q.adom I) hI hConstants
  · intro t _
    obtain ⟨σ, hMatches, _⟩ := exists_assignment q.raw.output t
      (fun _ => default) hOut.sorts hDistinct
    exact ⟨σ, hMatches⟩

end RelAlg.ToRelCalc

namespace RelAlg.RAExpr

open VariableContext RelCalc.Query

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder α]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/--
The computed query has the source heading and denotation
on every instance under whole-query active domains.
The correspondence aligns headings propositionally.
-/
public theorem toRelCalc_correct (e : RAExpr Γ δ) :
    (⟨e.heading, fun I => e.eval I⟩ : QueryDenotation Γ δ) =
      ⟨e.toRelCalc.heading, fun I => e.toRelCalc.answer I⟩ := by
  let q : RelCalc.Query Γ δ :=
    ⟨e.raw.toRelCalc Γ, e.heading, e.raw.toRelCalc_hasHeading e.wf⟩
  have hChecked : e.toRelCalc = q := by
    unfold toRelCalc
    rw [RelCalc.Query.mk.injEq]
    exact ⟨rfl, VariableContext.outputHeading_eq q.raw.output q.heading
      q.hasHeading.distinct q.hasHeading.attrs q.hasHeading.sorts⟩
  rw [hChecked]
  exact QueryDenotation.of_eval_eq fun I => (ToRelCalc.answer_eq e I).symm

end RelAlg.RAExpr

------------------------------------------------------------
-- Expressive Completeness
------------------------------------------------------------

namespace RelAlg.RAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/--
One calculus query preserves the heading and answers of
the algebra expression on every instance. Active domains
contain whole-instance values and whole-query constants.
A classically chosen attribute order instantiates the
reference translator.
-/
public theorem exists_relCalc (e : RAExpr Γ δ) :
    ∃ q : RelCalc.Query Γ δ,
      (⟨e.heading, fun I => e.eval I⟩ : QueryDenotation Γ δ) =
        ⟨q.heading, fun I => q.answer I⟩ := by
  obtain ⟨_, _⟩ := exists_wellFoundedLT α
  exact ⟨e.toRelCalc, e.toRelCalc_correct⟩

end RelAlg.RAExpr
