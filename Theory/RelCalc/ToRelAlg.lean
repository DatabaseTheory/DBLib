/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.Core.FreshNames
public import Theory.Core.Schema
public import Theory.Core.Query
public import Theory.RelAlg.Properties
public import Theory.RelAlg.ActiveDomain
public import Theory.RelCalc.AdomSemantics
import Mathlib.Data.List.Dedup
import Mathlib.SetTheory.Cardinal.Order

/-!
Translate sorted calculus syntax to relational algebra.
Formula recursion keeps whole-query constants fixed and
uses finite contexts of sorted variables. Unused binders
receive a domain factor before projection, preserving
possibly empty quantifier domains.

Raw construction needs neither a source typing proof nor
an instance. Output columns may alias one variable.
Heading preservation is proved separately. Formula
correctness observes arbitrary matching tuples in the
fixed whole-query domains. Named-output correctness
identifies the computed target with the query answer
on every instance, at the same output heading.

The caller supplies a fresh-attribute operation and law.
The final existence theorem chooses both identifier
orders classically, without adding order assumptions.
Semantic correspondence does not prescribe target syntax.

Raw construction, computed headings, and the checked
wrapper have qualified kernel-reduction contracts for
reducing syntax, metadata, dictionaries, and freshness.
The existence theorem promises no kernel reduction.

Key declarations:

* `RelCalc.RawQuery.toRelAlg`
* `RelCalc.RawQuery.toRelAlg_hasHeading`
* `RelCalc.Query.toRelAlg`
* `RelCalc.Query.toRelAlg_correct`
* `RelCalc.Query.exists_relAlg`
-/


noncomputable section

------------------------------------------------------------
-- Named Variable Contexts
------------------------------------------------------------

namespace VariableContext

variable {α ι : Type} [Attributes α] [Sorts ι]

/--
Keep named variables lying in the requested context.
Variables outside the supplied list are omitted.

API tags: `kernel-reducible`.
Requires reducing lists, sets, equality, and naming.
-/
@[expose] public def output (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) : List (α × SortedVar ι) :=
  (xs.filter fun x => decide (x ∈ ys)).map fun x =>
    (name x, x)

omit [Attributes α] in
/- Context entries name exactly the retained variables. -/
private theorem mem_output (name : SortedVar ι → α)
    (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι))
    (a : α) (x : SortedVar ι) :
    (a, x) ∈ output name xs ys ↔
      x ∈ xs ∧ x ∈ ys ∧ a = name x := by
  constructor
  · intro h
    obtain ⟨y, hMem, hPair⟩ := List.mem_map.mp h
    have hxy := (Prod.mk.inj hPair).2
    subst y
    exact ⟨(List.mem_filter.mp hMem).1,
      of_decide_eq_true (List.mem_filter.mp hMem).2,
      (Prod.mk.inj hPair).1.symm⟩
  · rintro ⟨hx, hy, rfl⟩
    exact List.mem_map.mpr ⟨x,
      List.mem_filter.mpr ⟨hx, decide_eq_true hy⟩, rfl⟩

omit [Attributes α] in
/- Context variables retain their supplied list order. -/
private theorem output_variables (name : SortedVar ι → α)
    (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι)) :
    (output name xs ys).map Prod.snd =
      xs.filter (fun x => decide (x ∈ ys)) := by
  rw [output, List.map_map]
  exact List.map_id _

/- Distinct variables give distinct context columns. -/
omit [Attributes α] in
private theorem output_distinct
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι))
    (hxs : xs.Nodup) :
    ((output name xs ys).map Prod.fst).Nodup := by
  rw [output, List.map_map]
  apply (List.nodup_map_iff_inj_on (List.Nodup.filter _ hxs)).mpr
  intro x hx y hy hEqual
  exact hName
    (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 hEqual

/--
Compute a heading for the retained variable context.

API tags: `kernel-reducible`.
Requires reducing lists, sets, equality, and naming.
-/
@[expose] public def heading (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) : Heading α ι :=
  outputHeading (output name xs ys)

/- A covered context contains its assigned names. -/
private theorem heading_attrs (name : SortedVar ι → α)
    (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset) :
    (heading name xs ys).attrs =
      ys.image name := by
  apply Finset.ext
  intro a
  constructor
  · intro ha
    obtain ⟨⟨b, x⟩, hx, hName⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    change b = a at hName
    subst b
    obtain ⟨_, hy, hAttr⟩ := (mem_output name xs ys a x).mp hx
    exact Finset.mem_image.mpr ⟨x, hy, hAttr.symm⟩
  · intro ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨(name x, x), ?_, rfl⟩
    exact (mem_output _ _ _ _ _).mpr
      ⟨List.mem_toFinset.mp (hys hx), hx, rfl⟩

/- Every covered variable supplies a context attribute. -/
private theorem name_mem_heading (name : SortedVar ι → α)
    (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset) {x : SortedVar ι} (hx : x ∈ ys) :
    name x ∈ (heading name xs ys).attrs := by
  rw [heading_attrs name xs ys hys]
  exact Finset.mem_image_of_mem _ hx

/- Context columns retain the source variable's sort. -/
private theorem heading_sort
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset) {x : SortedVar ι} (hx : x ∈ ys)
    (ha : name x ∈ (heading name xs ys).attrs) :
    (heading name xs ys).sort ⟨name x, ha⟩ =
      x.sort := by
  let y := outputVariable (output name xs ys)
    ⟨name x, ha⟩
  have hMem := outputVariable_mem
    (output name xs ys) ⟨name x, ha⟩
  obtain ⟨hy, _, hAttr⟩ := (mem_output _ _ _ _ y).mp hMem
  have hEq := hName hy
    (List.mem_toFinset.mp (hys hx)) hAttr.symm
  exact congrArg SortedVar.sort hEq

/- Lookup observes the context variable's sort. -/
private theorem heading_lookup
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset) {x : SortedVar ι} (hx : x ∈ ys) :
    (heading name xs ys).lookup (name x) =
      some x.sort := by
  rw [Heading.lookup_of_mem _ _
    (name_mem_heading _ _ _ hys hx)]
  exact congrArg some (heading_sort name xs hName ys hys hx _)

/- Context columns avoid the specified attributes. -/
private theorem heading_disjoint
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (A : Finset α) (hAvoid : ∀ x ∈ xs, name x ∉ A)
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset) :
    Disjoint (heading name xs ys).attrs A := by
  rw [heading_attrs name xs ys hys]
  apply Finset.disjoint_left.mpr
  intro a ha hA
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
  exact hAvoid x (List.mem_toFinset.mp (hys hx)) hA

end VariableContext

------------------------------------------------------------
-- Context Inclusion And Combination
------------------------------------------------------------

namespace VariableContext

variable {α ι : Type} [Attributes α] [Sorts ι]

/- Enlarging the requested context retains every column. -/
private theorem heading_attrs_mono (name : SortedVar ι → α)
    (xs : List (SortedVar ι))
    (ys zs : Finset (SortedVar ι)) (h : ys ⊆ zs) :
    (heading name xs ys).attrs ⊆
      (heading name xs zs).attrs := by
  intro a ha
  obtain ⟨⟨b, x⟩, hx, hName⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  change b = a at hName
  subst b
  obtain ⟨hx, hy, hAttr⟩ := (mem_output _ _ _ _ _).mp hx
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨(a, x), (mem_output _ _ _ _ _).mpr
      ⟨hx, h hy, hAttr⟩, rfl⟩)

/- Named contexts agree on every shared sort. -/
private def heading_compatible
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys zs : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset) (hzs : zs ⊆ xs.toFinset) :
    Heading.Compatible (heading name xs ys)
      (heading name xs zs) where
  sort_eq := by
    intro ⟨a, ha⟩
    have hLeft := (Finset.mem_inter.mp ha).1
    have hRight := (Finset.mem_inter.mp ha).2
    rw [heading_attrs name xs ys hys] at hLeft
    rw [heading_attrs name xs zs hzs] at hRight
    obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp hLeft
    obtain ⟨y, hy, hya⟩ := Finset.mem_image.mp hRight
    have hxy := hName
      (List.mem_toFinset.mp (hys hx)) (List.mem_toFinset.mp (hzs hy))
      (hxa.trans hya.symm)
    subst y
    subst a
    rw [heading_sort name xs hName ys hys hx,
      heading_sort name xs hName zs hzs hy]

/- Projection retains precisely the smaller context. -/
private theorem heading_project
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys zs : Finset (SortedVar ι))
    (hzs : zs ⊆ xs.toFinset) (hys : ys ⊆ zs) :
    (heading name xs zs).project
      (heading name xs ys).attrs
      (heading_attrs_mono name xs ys zs hys) =
        heading name xs ys := by
  apply Heading.eq_of_lookup_eq
  intro a
  rw [Heading.lookup_project]
  by_cases ha : a ∈ (heading name xs ys).attrs
  · rw [if_pos ha]
    rw [heading_attrs name xs ys (hys.trans hzs)] at ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    rw [heading_lookup name xs hName zs hzs (hys hx),
      heading_lookup name xs hName ys (hys.trans hzs) hx]
  · rw [if_neg ha, Heading.lookup_of_not_mem _ _ ha]

/- Context joins follow union of their variables. -/
private theorem heading_union
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys zs : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset) (hzs : zs ⊆ xs.toFinset) :
    heading name xs (ys ∪ zs) =
      (heading name xs ys).join (heading name xs zs) := by
  apply Heading.eq_of_lookup_eq
  intro a
  by_cases hy : a ∈ (heading name xs ys).attrs
  · have hy' := hy
    rw [heading_attrs name xs ys hys] at hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy'
    rw [Heading.lookup_join_of_mem_left _ _ hy,
      heading_lookup name xs hName ys hys hx,
      heading_lookup name xs hName (ys ∪ zs)
        (Finset.union_subset hys hzs) (Finset.mem_union_left _ hx)]
  · rw [Heading.lookup_join_of_not_mem_left _ _ hy]
    by_cases hz : a ∈ (heading name xs zs).attrs
    · have hz' := hz
      rw [heading_attrs name xs zs hzs] at hz'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz'
      rw [heading_lookup name xs hName zs hzs hx,
        heading_lookup name xs hName (ys ∪ zs)
          (Finset.union_subset hys hzs) (Finset.mem_union_right _ hx)]
    · rw [Heading.lookup_of_not_mem _ _ hz,
        Heading.lookup_of_not_mem]
      rw [heading_attrs name xs ys hys] at hy
      rw [heading_attrs name xs zs hzs] at hz
      rw [heading_attrs name xs (ys ∪ zs)
        (Finset.union_subset hys hzs), Finset.image_union]
      exact fun ha => (Finset.mem_union.mp ha).elim hy hz

/- The empty variable context has the empty heading. -/
private theorem heading_empty (name : SortedVar ι → α)
    (xs : List (SortedVar ι)) :
    heading name xs ∅ = Heading.empty := by
  apply Heading.eq_of_lookup_eq
  intro a
  rw [Heading.lookup_empty, Heading.lookup_of_not_mem]
  rw [heading_attrs name xs ∅ (Finset.empty_subset _),
    Finset.image_empty]
  exact Finset.notMem_empty _

end VariableContext
------------------------------------------------------------
-- Assignment Observations
------------------------------------------------------------

namespace VariableContext

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/- Read an assignment at each named context variable. -/
private def tuple (name : SortedVar ι → α)
    (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι))
    (σ : Assignment δ) : SortedTuple (heading name xs ys) δ :=
  fun a => σ (outputVariable (output name xs ys) a)

/- Every context column observes its assigned value. -/
private theorem tuple_matches
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι))
    (σ : Assignment δ) :
    OutputMatches (output name xs ys) σ
      (tuple name xs ys σ) := by
  apply (outputMatches_iff _ _ _).mpr
  intro a x hx
  have ha : a ∈ (heading name xs ys).attrs :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, x), hx, rfl⟩)
  have hFound := outputVariable_mem
    (output name xs ys) ⟨a, ha⟩
  obtain ⟨hy, _, hay⟩ := (mem_output _ _ _ _ _).mp hFound
  obtain ⟨hx, _, hax⟩ := (mem_output _ _ _ _ _).mp hx
  have hxy := hName hy hx
    (hay.symm.trans hax)
  rw [SortedTuple.value?_of_mem _ _ ha]
  exact congrArg
    (fun y : SortedVar ι => some (⟨y.sort, σ y⟩ : DataValue δ)) hxy

/- Context agreement preserves its induced tuple. -/
private theorem tuple_congr (name : SortedVar ι → α)
    (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι))
    {σ σ' : Assignment δ} (h : ∀ x ∈ ys, σ x = σ' x) :
    tuple name xs ys σ = tuple name xs ys σ' := by
  funext a
  exact h _ ((mem_output _ _ _ _ _).mp
    (outputVariable_mem (output name xs ys) a)).2.1

/- A matching tuple equals the induced context tuple. -/
private theorem tuple_eq_of_matches
    (name : SortedVar ι → α)
    (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι))
    (σ : Assignment δ) (t : SortedTuple (heading name xs ys) δ)
    (hMatches : OutputMatches
      (output name xs ys) σ t) :
    tuple name xs ys σ = t := by
  funext a
  have hRead := (outputMatches_iff _ _ _).mp hMatches
    a.val _ (outputVariable_mem (output name xs ys) a)
  rw [SortedTuple.value?_of_mem t a.val a.property] at hRead
  exact (eq_of_heq (Sigma.mk.inj (Option.some.inj hRead)).2).symm

/- Variable observations identify context tuples. -/
private theorem tuple_value
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset) (σ : Assignment δ)
    {x : SortedVar ι} (hx : x ∈ ys) :
    SortedTuple.value? (tuple name xs ys σ)
      (name x) = some ⟨x.sort, σ x⟩ :=
  (outputMatches_iff _ _ _).mp
    (tuple_matches name xs hName ys σ) _ _
    ((mem_output _ _ _ _ _).mpr
      ⟨List.mem_toFinset.mp (hys hx), hx, rfl⟩)

/- Tuple equality means agreement on its variables. -/
private theorem tuple_eq_iff
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset) (σ σ' : Assignment δ) :
    tuple name xs ys σ = tuple name xs ys σ' ↔
      ∀ x ∈ ys, σ x = σ' x := by
  constructor
  · intro h x hx
    have hValue := congrArg (fun t =>
      SortedTuple.value? t (name x)) h
    dsimp only at hValue
    rw [tuple_value name xs hName ys hys σ hx,
      tuple_value name xs hName ys hys σ' hx] at hValue
    exact sigma_mk_injective (Option.some.inj hValue)
  · exact tuple_congr name xs ys

/- Every context tuple extends to a full assignment. -/
private theorem exists_assignment_tuple
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (hxs : xs.Nodup)
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (t : SortedTuple (heading name xs ys) δ)
    (σ₀ : Assignment δ) :
    ∃ σ, tuple name xs ys σ = t ∧
      ∀ x ∉ ys, σ x = σ₀ x := by
  have hSorts : ∀ a x, (a, x) ∈ output name xs ys →
      ∃ ha : a ∈ (heading name xs ys).attrs,
        x.sort = (heading name xs ys).sort ⟨a, ha⟩ := by
    intro a x hx
    obtain ⟨_, hy, rfl⟩ := (mem_output _ _ _ _ _).mp hx
    exact ⟨name_mem_heading _ _ _ hys hy,
      (heading_sort name xs hName ys hys hy _).symm⟩
  have hVars : ((output name xs ys).map Prod.snd).Nodup := by
    rw [output_variables]
    exact hxs.filter _
  obtain ⟨σ, hMatches, hOutside⟩ := exists_assignment
    (output name xs ys) t σ₀ hSorts hVars
  refine ⟨σ, tuple_eq_of_matches name xs ys σ t hMatches, ?_⟩
  intro x hx
  apply hOutside x
  rw [output_variables]
  exact fun h => hx (of_decide_eq_true (List.mem_filter.mp h).2)

end VariableContext

end

------------------------------------------------------------
-- Formula Variable Occurrences
------------------------------------------------------------

namespace RelCalc.RawFormula

variable {Rel α ι : Type} {δ : ι → Type}

/- Collect a term's variable without any enumeration. -/
private def termVariables : Term ι δ → List (SortedVar ι)
  | .var x => [x]
  | .const _ => []

/--
List every variable occurrence, including unused binders.

API tags: `kernel-reducible`.
Requires reducing syntax.
-/
@[expose] public def variablesList :
    RawFormula Rel α ι δ → List (SortedVar ι)
  | .top | .bot => []
  | .eq t u =>
    (match t with | .var x => [x] | .const _ => []) ++
      (match u with | .var x => [x] | .const _ => [])
  | .rel _ args => args.flatMap fun p =>
    match p.2 with | .var x => [x] | .const _ => []
  | .neg φ => variablesList φ
  | .conj φ ψ | .disj φ ψ | .implies φ ψ =>
    variablesList φ ++ variablesList ψ
  | .exists x φ | .forall x φ => x :: variablesList φ

variable [Sorts ι]

/- Term listing agrees with its variable set. -/
private theorem mem_termVariables (t : Term ι δ) (x : SortedVar ι) :
    x ∈ termVariables t ↔ x ∈ t.freeVars := by
  cases t <;> simp only [termVariables, Term.freeVars,
    List.mem_singleton, Finset.mem_singleton, List.not_mem_nil,
    Finset.notMem_empty]

/- Formula listing includes precisely all sorted names. -/
private theorem mem_variablesList (φ : RawFormula Rel α ι δ)
    (x : SortedVar ι) : x ∈ variablesList φ ↔ x ∈ φ.allVars := by
  induction φ with
  | eq t u =>
    change x ∈ termVariables t ++ termVariables u ↔
      x ∈ t.freeVars ∪ u.freeVars
    rw [List.mem_append, Finset.mem_union, mem_termVariables,
      mem_termVariables]
  | rel X args =>
    induction args with
    | nil => simp only [variablesList, RawFormula.allVars,
        List.flatMap_nil, List.map_nil, List.foldr_nil,
        List.not_mem_nil, Finset.notMem_empty]
    | cons p args ih =>
      change x ∈ termVariables p.2 ++
        variablesList (.rel X args) ↔
          x ∈ p.2.freeVars ∪ (RawFormula.rel X args).allVars
      rw [List.mem_append, Finset.mem_union, mem_termVariables, ih]
  | _ => simp only [variablesList, RawFormula.allVars,
      List.mem_append, List.mem_cons, List.not_mem_nil,
      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty,
      *]

end RelCalc.RawFormula

------------------------------------------------------------
-- Distinct Query Variables
------------------------------------------------------------

namespace RelCalc.RawQuery

variable {Rel α ι : Type} {δ : ι → Type} [Sorts ι]

/--
List distinct full variable identities from the raw query.
Unused binders and malformed extra outputs are included.
Deduplication keeps each identity's last occurrence.

API tags: `kernel-reducible`.
Requires reducing syntax and supplied sort equality.
-/
@[expose] public def variablesList (q : RawQuery Rel α ι δ) :
    List (SortedVar ι) :=
  (q.body.variablesList ++ q.output.map Prod.snd).dedup

/- Listed variables occur in the formula or raw outputs. -/
private theorem mem_variablesList (q : RawQuery Rel α ι δ)
    (x : SortedVar ι) :
    x ∈ variablesList q ↔
      x ∈ q.body.allVars ∨ x ∈ q.output.map Prod.snd := by
  simp only [variablesList, List.mem_dedup, List.mem_append,
    RawFormula.mem_variablesList]

/- The query listing has no repeated identities. -/
private theorem variablesList_nodup (q : RawQuery Rel α ι δ) :
    (variablesList q).Nodup :=
  List.nodup_dedup _

/- Every formula variable appears in the query listing. -/
private theorem allVars_subset_variablesList (q : RawQuery Rel α ι δ) :
    q.body.allVars ⊆ (variablesList q).toFinset := by
  intro x hx
  exact List.mem_toFinset.mpr ((mem_variablesList q x).mpr (Or.inl hx))

/- Raw output variables need no well-formedness premise. -/
private theorem output_subset_variablesList (q : RawQuery Rel α ι δ) :
    (q.output.map Prod.snd).toFinset ⊆ (variablesList q).toFinset := by
  intro x hx
  exact List.mem_toFinset.mpr ((mem_variablesList q x).mpr
    (Or.inr (List.mem_toFinset.mp hx)))

end RelCalc.RawQuery

-- Heading Alignment
------------------------------------------------------------

namespace RelAlg.RAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Repackage an expression at an equal heading. -/
private def alignHeading (e : RAExpr Γ δ) (H : Heading α ι)
    (h : e.heading = H) : RAExpr Γ δ :=
  ⟨e.raw, H, h ▸ e.wf⟩

omit [Interpretation δ] in
/- Alignment retains the complete raw expression. -/
private theorem raw_alignHeading (e : RAExpr Γ δ) (H : Heading α ι)
    (h : e.heading = H) : (alignHeading e H h).raw = e.raw := by
  unfold alignHeading
  rfl

omit [Interpretation δ] in
/- Alignment stores the specified heading. -/
private theorem alignHeading_heading (e : RAExpr Γ δ) (H : Heading α ι)
    (h : e.heading = H) : (alignHeading e H h).heading = H := by
  unfold alignHeading
  rfl

/- Heading alignment preserves column values. -/
private theorem containsValue_alignHeading (e : RAExpr Γ δ) (H : Heading α ι)
    (h : e.heading = H) (I : Instance Γ δ) (a : α) (v : DataValue δ) :
    ContainsValue (alignHeading e H h) I a v ↔ ContainsValue e I a v := by
  rcases e with ⟨raw, K, hRaw⟩
  change K = H at h
  cases h
  rfl

/- Heading alignment preserves tuple observations. -/
private theorem mem_alignHeading (e : RAExpr Γ δ) (H : Heading α ι)
    (h : e.heading = H) (I : Instance Γ δ)
    (t : SortedTuple (alignHeading e H h).heading δ) :
    t ∈ (alignHeading e H h).eval I ↔
      ∃ u ∈ e.eval I,
        ∀ a, SortedTuple.value? u a = SortedTuple.value? t a := by
  rcases e with ⟨raw, K, hRaw⟩
  change K = H at h
  cases h
  constructor
  · intro ht
    exact ⟨t, ht, fun _ => rfl⟩
  · rintro ⟨u, hu, hValues⟩
    exact SortedTuple.eq_of_value?_eq hValues ▸ hu

/-
Repackaging at an equal heading preserves tuple
observations at the specified heading.
-/
private theorem mem_mk_of_heading_eq (e : RAExpr Γ δ)
    (H : Heading α ι) (h : e.heading = H) (I : Instance Γ δ)
    (t : SortedTuple H δ) :
    t ∈ (⟨e.raw, H, h ▸ e.wf⟩ : RAExpr Γ δ).eval I ↔
      ∃ u ∈ e.eval I,
        ∀ a, SortedTuple.value? u a = SortedTuple.value? t a := by
  exact mem_alignHeading e H h I t

end RelAlg.RAExpr

------------------------------------------------------------
-- Unary Schema Columns
------------------------------------------------------------

namespace RelAlg.RAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Project a relation to a single typed schema column. -/
private def projectColumn (X : Γ.relations) (b : Γ.attrs X) :
    RAExpr Γ δ :=
  alignHeading ((RAExpr.relation X).project {b.val}
    (Finset.singleton_subset_iff.mpr b.property))
      (Heading.singleton b.val (Γ.sort X b))
      (Heading.project_singleton (Γ.headingOf X) b)

/- A projected schema column contains its cell values. -/
private theorem containsValue_projectColumn (X : Γ.relations) (b : Γ.attrs X)
    (I : Instance Γ δ) (v : DataValue δ) :
    ContainsValue (projectColumn X b) I b.val v ↔
      ∃ t ∈ I X, v = ⟨Γ.sort X b, t b⟩ := by
  rw [projectColumn, containsValue_alignHeading, containsValue_project _ _ _ _ _
    (Finset.mem_singleton_self _)]
  simp only [containsValue_iff, RAExpr.eval_relation]
  constructor
  · rintro ⟨t, ht, hValue⟩
    have hRead := SortedTuple.value?_of_mem (δ := δ)
      (H := Γ.headingOf X) t b.val b.property
    exact ⟨t, ht, (Option.some.inj (hRead.symm.trans hValue)).symm⟩
  · rintro ⟨t, ht, hValue⟩
    refine ⟨t, ht, ?_⟩
    exact (SortedTuple.value?_of_mem (δ := δ)
      (H := Γ.headingOf X) t b.val b.property).trans
        (congrArg some hValue.symm)

omit [Interpretation δ] in
/- A projected column records its unary heading. -/
private theorem projectColumn_heading (X : Γ.relations) (b : Γ.attrs X) :
    (projectColumn (δ := δ) X b).heading =
      Heading.singleton b.val (Γ.sort X b) := by
  unfold projectColumn alignHeading
  rfl

omit [Interpretation δ] in
/- The column projection retains its direct raw syntax. -/
private theorem raw_projectColumn (X : Γ.relations) (b : Γ.attrs X) :
    (projectColumn (δ := δ) X b).raw =
      .project {b.val} (.relation X.val) := by
  unfold projectColumn alignHeading
  rfl

/- Move a projected column, skipping identity renaming. -/
private def moveColumn (X : Γ.relations) (b : Γ.attrs X) (a : α) :
    RAExpr Γ δ :=
  if h : a = b.val then
    alignHeading (projectColumn X b) (Heading.singleton a (Γ.sort X b))
      (congrArg (fun c => Heading.singleton c (Γ.sort X b)) h.symm)
  else
    alignHeading ((projectColumn X b).rename b.val a
      (Finset.mem_singleton_self _)
      (fun hMem => h (Finset.mem_singleton.mp hMem)))
      (Heading.singleton a (Γ.sort X b))
      (Heading.rename_singleton b.val a (Γ.sort X b) h)

/- Moving a column retains exactly its tagged values. -/
private theorem containsValue_moveColumn (X : Γ.relations) (b : Γ.attrs X)
    (a : α) (I : Instance Γ δ) (v : DataValue δ) :
    ContainsValue (moveColumn X b a) I a v ↔
      ∃ t ∈ I X, v = ⟨Γ.sort X b, t b⟩ := by
  unfold moveColumn
  split
  · rename_i h
    rw [containsValue_alignHeading, h, containsValue_projectColumn]
  · rw [containsValue_alignHeading, containsValue_rename,
      containsValue_projectColumn]

omit [Interpretation δ] in
/- Moving a column always stores the requested name. -/
private theorem moveColumn_heading (X : Γ.relations)
    (b : Γ.attrs X) (a : α) :
    (moveColumn (δ := δ) X b a).heading =
      Heading.singleton a (Γ.sort X b) := by
  unfold moveColumn
  split <;> rfl

omit [Interpretation δ] in
/- Moving a column changes only its raw output name. -/
private theorem raw_moveColumn (X : Γ.relations) (b : Γ.attrs X) (a : α) :
    (moveColumn (δ := δ) X b a).raw =
      if a = b.val then .project {b.val} (.relation X.val)
      else .rename b.val a (.project {b.val} (.relation X.val)) := by
  unfold moveColumn
  split <;> rfl

end RelAlg.RAExpr

------------------------------------------------------------
-- Finite Unions
------------------------------------------------------------

namespace RelAlg.RAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Form a raw finite union with a correctly typed seed. -/
private def unionRaw (H : Heading α ι) :
    List (RAExpr Γ δ) → RawRAExpr Rel α ι δ
  | [] => .empty H
  | e :: es => .union e.raw (unionRaw H es)

/- Finite union preserves the shared operand heading. -/
omit [Interpretation δ] in
private theorem unionRaw_hasHeading (H : Heading α ι)
    (es : List (RAExpr Γ δ)) (h : ∀ e ∈ es, e.heading = H) :
    (unionRaw H es).HasHeading Γ H := by
  induction es with
  | nil => exact .empty H
  | cons e es ih =>
    exact .union ((h e (List.mem_cons_self ..)) ▸ e.wf)
      (ih (fun e he => h e (List.mem_cons_of_mem _ he)))

/- Package a finite union at its common heading. -/
private def unionMany (H : Heading α ι) (es : List (RAExpr Γ δ))
    (h : ∀ e ∈ es, e.heading = H) : RAExpr Γ δ :=
  ⟨unionRaw H es, H, unionRaw_hasHeading H es h⟩

/- Finite unions collect exactly the component values. -/
private theorem containsValue_unionMany (H : Heading α ι)
    (es : List (RAExpr Γ δ)) (h : ∀ e ∈ es, e.heading = H)
    (I : Instance Γ δ) (a : α) (v : DataValue δ) :
    ContainsValue (unionMany H es h) I a v ↔
      ∃ e ∈ es, ContainsValue e I a v := by
  induction es with
  | nil =>
    change ContainsValue (RAExpr.empty H) I a v ↔ _
    simp only [containsValue_empty, List.not_mem_nil, false_and, exists_false]
  | cons e es ih =>
    let hTail := fun e he => h e (List.mem_cons_of_mem _ he)
    change ContainsValue ((alignHeading e H (h e (List.mem_cons_self ..))).union
      (unionMany H es hTail) rfl) I a v ↔ _
    rw [containsValue_union, containsValue_alignHeading, ih]
    constructor
    · rintro (hHead | ⟨e', he', hRead⟩)
      · exact ⟨e, List.mem_cons_self .., hHead⟩
      · exact ⟨e', List.mem_cons_of_mem _ he', hRead⟩
    · rintro ⟨e', he', hRead⟩
      rcases List.mem_cons.mp he' with rfl | he'
      · exact Or.inl hRead
      · exact Or.inr ⟨e', he', hRead⟩

omit [Interpretation δ] in
/- A finite checked union has the same raw fold. -/
private theorem unionRaw_eq (H : Heading α ι)
    (es : List (RAExpr Γ δ)) :
    unionRaw H es =
      (es.map RAExpr.raw).foldr RawRAExpr.union (.empty H) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [unionRaw, List.map_cons, List.foldr_cons, ih]

omit [Interpretation δ] in
/- A finite union has its specified common heading. -/
private theorem unionMany_heading (H : Heading α ι)
    (es : List (RAExpr Γ δ)) (h : ∀ e ∈ es, e.heading = H) :
    (unionMany H es h).heading = H := by
  unfold unionMany
  rfl

omit [Interpretation δ] in
/- Finite union is the right fold seeded by emptiness. -/
private theorem raw_unionMany (H : Heading α ι)
    (es : List (RAExpr Γ δ)) (h : ∀ e ∈ es, e.heading = H) :
    (unionMany H es h).raw =
      (es.map RAExpr.raw).foldr RawRAExpr.union (.empty H) :=
  unionRaw_eq H es

end RelAlg.RAExpr

------------------------------------------------------------
-- Unary Column Values
------------------------------------------------------------

namespace RelAlg

open RelAlg.RAExpr
open Enumeration

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Keep a concrete heading in local semantic packages. -/
private noncomputable def rehead (e : RAExpr Γ δ) (H : Heading α ι)
    (h : e.heading = H) : RAExpr Γ δ :=
  ⟨e.raw, H, h ▸ e.wf⟩

/- Local alignment preserves every column value. -/
private theorem containsValue_rehead (e : RAExpr Γ δ) (H : Heading α ι)
    (h : e.heading = H) (I : Instance Γ δ) (a : α) (v : DataValue δ) :
    ContainsValue (rehead e H h) I a v ↔ ContainsValue e I a v := by
  have hEq : rehead e H h = RAExpr.alignHeading e H h :=
    RAExpr.ext (raw_alignHeading e H h).symm
  rw [hEq, containsValue_alignHeading]

/- Concrete-heading membership preserves observations. -/
private theorem mem_rehead_iff (e : RAExpr Γ δ) (H : Heading α ι)
    (h : e.heading = H) (I : Instance Γ δ) (t : SortedTuple H δ) :
    t ∈ (rehead e H h).eval I ↔
      ∃ u ∈ e.eval I,
        ∀ a, SortedTuple.value? u a = SortedTuple.value? t a := by
  rcases e with ⟨raw, K, hRaw⟩
  change K = H at h
  cases h
  constructor
  · intro ht
    exact ⟨t, ht, fun _ => rfl⟩
  · rintro ⟨u, hu, hValues⟩
    exact SortedTuple.eq_of_value?_eq hValues ▸ hu

end RelAlg

------------------------------------------------------------
-- Individual Schema Columns
------------------------------------------------------------

namespace RelAlg

open RelAlg.RAExpr
open Enumeration

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Columns of other syntactic sorts contribute nothing. -/
private noncomputable def schemaColumn (X : Γ.relations) (b : Γ.attrs X)
    (a : α) (s : ι) : RAExpr Γ δ :=
  if h : Γ.sort X b = s then
    rehead (moveColumn X b a) (Heading.singleton a s)
      ((moveColumn_heading X b a).trans
        (congrArg (Heading.singleton a) h))
  else RAExpr.empty (Heading.singleton a s)

/- Each contribution has the requested unary heading. -/
omit [Interpretation δ] in
private theorem schemaColumn_heading (X : Γ.relations)
    (b : Γ.attrs X) (a : α) (s : ι) :
    (schemaColumn (δ := δ) X b a s).heading = Heading.singleton a s := by
  unfold schemaColumn
  split <;> rfl

/- A schema contribution retains precisely this sort. -/
private theorem containsValue_schemaColumn (X : Γ.relations) (b : Γ.attrs X)
    (a : α) (s : ι) (I : Instance Γ δ) (d : δ s) :
    ContainsValue (schemaColumn X b a s) I a ⟨s, d⟩ ↔
      ∃ t ∈ I X, (⟨s, d⟩ : DataValue δ) = ⟨Γ.sort X b, t b⟩ := by
  unfold schemaColumn
  split
  · rw [containsValue_rehead, containsValue_moveColumn]
  · rename_i h
    rw [containsValue_empty]
    constructor
    · exact False.elim
    · rintro ⟨t, _, hValue⟩
      exact h (congrArg DataValue.sort hValue).symm

end RelAlg

------------------------------------------------------------
-- Constants and Finite Unions
------------------------------------------------------------

namespace RelAlg

open RelAlg.RAExpr
open Enumeration

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Keep a tagged constant exactly when its sort matches. -/
private noncomputable def constantColumn (a : α) (s : ι) (c : DataValue δ) :
    RAExpr Γ δ :=
  if h : c.sort = s then
    rehead (RAExpr.singleton a ⟨c.sort, c.value⟩)
      (Heading.singleton a s) (congrArg (Heading.singleton a) h)
  else RAExpr.empty (Heading.singleton a s)

/- Every constant contribution has the requested heading. -/
omit [Interpretation δ] in
private theorem constantColumn_heading (a : α) (s : ι)
    (c : DataValue δ) :
    (constantColumn (Γ := Γ) a s c).heading = Heading.singleton a s := by
  unfold constantColumn
  split <;> rfl

/- Matching constants contribute their own tagged value. -/
private theorem containsValue_constantColumn (a : α) (s : ι) (c : DataValue δ)
    (I : Instance Γ δ) (d : δ s) :
    ContainsValue (constantColumn a s c) I a ⟨s, d⟩ ↔
      (⟨s, d⟩ : DataValue δ) = c := by
  unfold constantColumn
  split
  · rw [containsValue_rehead, containsValue_singleton]
  · rename_i h
    rw [containsValue_empty]
    constructor
    · exact False.elim
    · intro hValue
      exact h (congrArg DataValue.sort hValue).symm

variable [LinearOrder Rel] [LinearOrder α]

/- All constant and schema-column contributions together. -/
private noncomputable def contributions (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (a : α) (s : ι) : List (RAExpr Γ δ) :=
  C.map (constantColumn a s) ++
    (Schema.columns Γ).map (fun p => schemaColumn p.1 p.2 a s)

/- Contributions share the requested unary heading. -/
omit [Interpretation δ] in
private theorem contributions_heading (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (a : α) (s : ι)
    (e : RAExpr Γ δ) (he : e ∈ contributions Γ C a s) :
    e.heading = Heading.singleton a s := by
  rcases List.mem_append.mp he with hConstant | hColumn
  · obtain ⟨c, _, rfl⟩ := List.mem_map.mp hConstant
    exact constantColumn_heading a s c
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hColumn
    exact schemaColumn_heading p.1 p.2 a s

/- Unite the instance-independent column contributions. -/
private noncomputable def domainExpr (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (a : α) (s : ι) : RAExpr Γ δ :=
  rehead
    (unionMany (Heading.singleton a s) (contributions Γ C a s)
      (contributions_heading Γ C a s))
    (Heading.singleton a s)
    (unionMany_heading (Heading.singleton a s) (contributions Γ C a s)
      (contributions_heading Γ C a s))

/- The union contains precisely active tagged values. -/
private theorem containsValue_domainExpr (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (a : α) (s : ι)
    (I : Instance Γ δ) (d : δ s) :
    ContainsValue (domainExpr Γ C a s) I a ⟨s, d⟩ ↔
      (⟨s, d⟩ : DataValue δ) ∈ C ∨
        ∃ X : Γ.relations, ∃ t ∈ I X, ∃ b : Γ.attrs X,
          (⟨s, d⟩ : DataValue δ) = ⟨Γ.sort X b, t b⟩ := by
  rw [domainExpr, containsValue_rehead, containsValue_unionMany]
  constructor
  · rintro ⟨e, he, hRead⟩
    rcases List.mem_append.mp he with hConstant | hColumn
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hConstant
      have hValue := (containsValue_constantColumn a s c I d).mp hRead
      exact Or.inl (hValue ▸ hc)
    · obtain ⟨⟨X, b⟩, _, rfl⟩ := List.mem_map.mp hColumn
      obtain ⟨t, ht, hValue⟩ :=
        (containsValue_schemaColumn X b a s I d).mp hRead
      exact Or.inr ⟨X, t, ht, b, hValue⟩
  · rintro (hConstant | ⟨X, t, ht, b, hValue⟩)
    · refine ⟨constantColumn a s ⟨s, d⟩, ?_, ?_⟩
      · exact List.mem_append_left _ (List.mem_map.mpr
          ⟨⟨s, d⟩, hConstant, rfl⟩)
      · exact (containsValue_constantColumn a s ⟨s, d⟩ I d).mpr rfl
    · refine ⟨schemaColumn X b a s, ?_, ?_⟩
      · exact List.mem_append_right _ (List.mem_map.mpr
          ⟨⟨X, b⟩, Schema.mem_columns Γ X b, rfl⟩)
      · exact (containsValue_schemaColumn X b a s I d).mpr ⟨t, ht, hValue⟩

end RelAlg

------------------------------------------------------------
-- Unary Active-Domain Interface
------------------------------------------------------------

namespace RelAlg

open RelAlg.RAExpr
open Enumeration

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

variable [LinearOrder Rel] [LinearOrder α]

/--
Collect values of the requested sort at one column.
Constants retain their original tagged payloads.

API tags: `kernel-reducible`.
Requires reducing syntax, metadata, orders, and equality.
-/
@[expose] public def unaryDomainRaw (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (a : α) (s : ι) :
    RawRAExpr Rel α ι δ :=
  let constants := C.map fun c =>
    if c.sort = s then .singleton a ⟨c.sort, c.value⟩
    else .empty (Heading.singleton a s)
  let columns := (Schema.columns Γ).map fun p =>
    if Γ.sort p.1 p.2 = s then
      if a = p.2.val then .project {p.2.val} (.relation p.1.val)
      else .rename p.2.val a (.project {p.2.val} (.relation p.1.val))
    else .empty (Heading.singleton a s)
  (constants ++ columns).foldr RawRAExpr.union
    (.empty (Heading.singleton a s))

variable {Γ : Schema Rel α ι}

/- Proof-only packages describe the explicit raw syntax. -/
private theorem unaryDomainRaw_eq (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (a : α) (s : ι) :
    unaryDomainRaw Γ C a s = (domainExpr Γ C a s).raw := by
  change _ = (unionMany _ _
    (contributions_heading Γ C a s)).raw
  rw [raw_unionMany]
  simp only [unaryDomainRaw, contributions, List.map_append, List.map_map]
  congr 2
  · apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply]
    by_cases h : c.sort = s
    · rw [if_pos h, constantColumn, dif_pos h]
      rfl
    · rw [if_neg h, constantColumn, dif_neg h]
      rfl
  · apply List.map_congr_left
    intro p _
    simp only [Function.comp_apply]
    by_cases hSort : Γ.sort p.1 p.2 = s
    · rw [if_pos hSort, schemaColumn, dif_pos hSort]
      by_cases hName : a = p.2.val
      · simpa only [rehead, RAExpr.raw, if_pos hName] using
          (raw_moveColumn p.1 p.2 a).symm
      · simpa only [rehead, RAExpr.raw, if_neg hName] using
          (raw_moveColumn p.1 p.2 a).symm
    · rw [if_neg hSort, schemaColumn, dif_neg hSort]
      rfl

/- The raw domain has the exact unary heading. -/
private theorem unaryDomainRaw_hasHeading (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (a : α) (s : ι) :
    (unaryDomainRaw Γ C a s).HasHeading Γ (Heading.singleton a s) := by
  rw [unaryDomainRaw_eq]
  exact (domainExpr Γ C a s).wf

/-
Package the domain at its computed singleton heading.

Requires the same reducing inputs as `unaryDomainRaw`.
-/
private def unaryDomain (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (a : α) (s : ι) : RAExpr Γ δ :=
  ⟨unaryDomainRaw Γ C a s, Heading.singleton a s,
    unaryDomainRaw_hasHeading Γ C a s⟩

variable [Interpretation δ]

/-
A unary tuple belongs exactly when its value occurs in
the constants or in any cell of the whole instance.
-/
private theorem mem_unaryDomain (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (a : α) (s : ι)
    (I : Instance Γ δ) (t : SortedTuple (Heading.singleton a s) δ) :
    t ∈ (unaryDomain Γ C a s).eval I ↔
      (⟨s, t ⟨a, Finset.mem_singleton_self a⟩⟩ : DataValue δ) ∈ C ∨
        ∃ X : Γ.relations, ∃ u ∈ I X, ∃ b : Γ.attrs X,
          (⟨s, t ⟨a, Finset.mem_singleton_self a⟩⟩ : DataValue δ) =
            ⟨Γ.sort X b, u b⟩ := by
  have hEval : (unaryDomain Γ C a s).eval I =
      (domainExpr Γ C a s).eval I := by
    unfold unaryDomain
    congr 1
    exact RAExpr.ext (unaryDomainRaw_eq Γ C a s)
  rw [hEval]
  rw [← containsValue_domainExpr Γ C a s I (t ⟨a, Finset.mem_singleton_self a⟩),
    containsValue_iff]
  constructor
  · intro ht
    exact ⟨t, ht, SortedTuple.value?_of_mem (δ := δ)
      (H := Heading.singleton a s) t a (Finset.mem_singleton_self a)⟩
  · rintro ⟨u, hu, hValue⟩
    have hRead := SortedTuple.value?_of_mem (δ := δ)
      (H := Heading.singleton a s) u a (Finset.mem_singleton_self a)
    have hCell : u ⟨a, Finset.mem_singleton_self a⟩ =
        t ⟨a, Finset.mem_singleton_self a⟩ :=
      eq_of_heq (Sigma.mk.inj
        (Option.some.inj (hRead.symm.trans hValue))).2
    have hTuple : u = t := by
      funext b
      have hb : b = ⟨a, Finset.mem_singleton_self a⟩ :=
        Subtype.ext (Finset.mem_singleton.mp b.property)
      exact hb ▸ hCell
    exact hTuple ▸ hu


/- A unary tuple contains an active-domain value. -/
private theorem mem_unaryDomain_activeDomain (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (a : α) (s : ι)
    (I : Instance Γ δ) (t : SortedTuple (Heading.singleton a s) δ) :
    t ∈ (unaryDomain Γ C a s).eval I ↔
      t ⟨a, Finset.mem_singleton_self a⟩ ∈ activeDomain C I s := by
  rw [mem_unaryDomain]
  exact (mem_activeDomain C I s
    (t ⟨a, Finset.mem_singleton_self a⟩)).symm

end RelAlg

------------------------------------------------------------
-- Finite Products of Column Domains
------------------------------------------------------------

namespace RelAlg

open RelAlg.RAExpr
open Enumeration

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- The ambient attributes named by a list of columns. -/
private noncomputable def columnAttrs (H : Heading α ι) (bs : List H.attrs) :
    Finset α := (bs.map Subtype.val).toFinset

/- Listed columns belong to the original heading. -/
private theorem columnAttrs_subset (H : Heading α ι) (bs : List H.attrs) :
    columnAttrs H bs ⊆ H.attrs := by
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact b.property

/- Extending the list inserts its next named column. -/
private theorem columnAttrs_cons (H : Heading α ι) (b : H.attrs)
    (bs : List H.attrs) :
    columnAttrs H (b :: bs) = insert b.val (columnAttrs H bs) := by
  simp only [columnAttrs, List.map_cons, List.toFinset_cons]

/- Restrict the heading to the enumerated columns. -/
private noncomputable def columnHeading (H : Heading α ι) (bs : List H.attrs) :
    Heading α ι := H.project (columnAttrs H bs) (columnAttrs_subset H bs)

/- The new unary column agrees with the previous context. -/
private noncomputable def columnCompatible (H : Heading α ι) (b : H.attrs)
    (bs : List H.attrs) :
    Heading.Compatible (Heading.singleton b.val (H.sort b))
      (columnHeading H bs) where
  sort_eq := by
    intro a
    have hName : a.val = b.val :=
      Finset.mem_singleton.mp (Finset.mem_inter.mp a.property).1
    change H.sort b = H.sort _
    exact congrArg H.sort (Subtype.ext hName.symm)

/- Adding a column is a join of the two local headings. -/
private theorem columnHeading_cons (H : Heading α ι) (b : H.attrs)
    (bs : List H.attrs) :
    (Heading.singleton b.val (H.sort b)).join (columnHeading H bs) =
      columnHeading H (b :: bs) := by
  apply Heading.eq_of_lookup_eq
  intro a
  by_cases h : a = b.val
  · subst a
    rw [Heading.lookup_join_of_mem_left _ _ (Finset.mem_singleton_self _),
      Heading.lookup_singleton_self]
    exact (Heading.lookup_of_mem (columnHeading H (b :: bs)) b.val (by
      change b.val ∈ columnAttrs H (b :: bs)
      rw [columnAttrs_cons]
      exact Finset.mem_insert_self _ _)).symm
  · rw [Heading.lookup_join_of_not_mem_left _ _
      (fun ha => h (Finset.mem_singleton.mp ha))]
    change (H.project _ _).lookup a = (H.project _ _).lookup a
    rw [Heading.lookup_project, Heading.lookup_project, columnAttrs_cons]
    simp only [Finset.mem_insert, h, false_or]

/- An empty column list needs no sort assignments. -/
private theorem columnHeading_nil (H : Heading α ι) :
    columnHeading H [] = Heading.empty := by
  apply Heading.eq_of_lookup_eq
  intro a
  rw [Heading.lookup_empty, Heading.lookup_of_not_mem]
  exact Finset.notMem_empty _

variable [LinearOrder Rel] [LinearOrder α]

/--
Join each listed unary domain, starting with nullary truth.

API tags: `kernel-reducible`.
Requires reducing metadata, lists, orders, and equality.
-/
@[expose] public def productColumnsRaw (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (H : Heading α ι) :
    List H.attrs → RawRAExpr Rel α ι δ
  | [] => .top
  | b :: bs => .join (unaryDomainRaw Γ C b.val (H.sort b))
      (productColumnsRaw Γ C H bs)

/- Every finite column product has its projected heading. -/
private theorem productColumnsRaw_hasHeading (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (H : Heading α ι) (bs : List H.attrs) :
    (productColumnsRaw Γ C H bs).HasHeading Γ (columnHeading H bs) := by
  induction bs with
  | nil => rw [columnHeading_nil]; exact .top
  | cons b bs ih =>
    rw [← columnHeading_cons]
    exact .join (unaryDomainRaw_hasHeading Γ C b.val (H.sort b)) ih
      (columnCompatible H b bs)

/- Keep each intermediate product at its precise heading. -/
private noncomputable def productColumns (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (H : Heading α ι) (bs : List H.attrs) :
    RAExpr Γ δ :=
  ⟨productColumnsRaw Γ C H bs, columnHeading H bs,
    productColumnsRaw_hasHeading Γ C H bs⟩

end RelAlg

------------------------------------------------------------
-- Product Membership Support
------------------------------------------------------------

namespace RelAlg

open RelAlg.RAExpr
open Enumeration

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Membership in the fixed tagged active-value set. -/
private noncomputable def ActiveValue (C : List (DataValue δ))
    (I : Instance Γ δ)
    (v : DataValue δ) : Prop :=
  v ∈ C ∨ ∃ X : Γ.relations, ∃ t ∈ I X, ∃ b : Γ.attrs X,
    v = ⟨Γ.sort X b, t b⟩

/- Every tuple cell belongs to the fixed active domains. -/
private noncomputable def ActiveTuple (C : List (DataValue δ))
    (I : Instance Γ δ)
    {H : Heading α ι} (t : SortedTuple H δ) : Prop :=
  ∀ b : H.attrs, ActiveValue C I ⟨H.sort b, t b⟩

/- Equal observations share active-value membership. -/
private theorem activeValue_of_observation
    (C : List (DataValue δ)) (I : Instance Γ δ)
    {H K : Heading α ι} (t : SortedTuple H δ) (u : SortedTuple K δ)
    (a : H.attrs) (b : K.attrs)
    (h : SortedTuple.value? t a.val = SortedTuple.value? u b.val)
    (hActive : ActiveValue C I ⟨H.sort a, t a⟩) :
    ActiveValue C I ⟨K.sort b, u b⟩ := by
  have ht := SortedTuple.value?_of_mem (δ := δ) t a.val a.property
  have hu := SortedTuple.value?_of_mem (δ := δ) u b.val b.property
  exact Option.some.inj (ht.symm.trans (h.trans hu)) ▸ hActive

end RelAlg

------------------------------------------------------------
-- Correctness of Column Products
------------------------------------------------------------

namespace RelAlg

open RelAlg.RAExpr
open Enumeration

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

variable [LinearOrder Rel] [LinearOrder α]

/- A column product contains exactly all active tuples. -/
private theorem mem_productColumns (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (H : Heading α ι) (bs : List H.attrs)
    (I : Instance Γ δ) (t : SortedTuple (columnHeading H bs) δ) :
    t ∈ (productColumns Γ C H bs).eval I ↔ ActiveTuple C I t := by
  induction bs with
  | nil =>
    change t ∈ (rehead RAExpr.top (columnHeading H [])
      (columnHeading_nil H).symm).eval I ↔ _
    rw [mem_rehead_iff]
    constructor
    · intro _ b
      exact False.elim (Finset.notMem_empty _ b.property)
    · intro _
      refine ⟨(fun a => nomatch a), ?_, ?_⟩
      · rw [RAExpr.eval_top]
        exact Finset.mem_singleton_self _
      · intro a
        exact (SortedTuple.value?_of_not_mem (δ := δ) _ a
          (Finset.notMem_empty a)).trans
            (SortedTuple.value?_of_not_mem (δ := δ) t a
              (Finset.notMem_empty a)).symm
  | cons b bs ih =>
    change t ∈ (rehead
      ((unaryDomain Γ C b.val (H.sort b)).join (productColumns Γ C H bs)
        (columnCompatible H b bs))
      (columnHeading H (b :: bs)) (columnHeading_cons H b bs)).eval I ↔ _
    rw [mem_rehead_iff]
    constructor
    · rintro ⟨w, hw, hValues⟩ c
      rw [RAExpr.eval_join] at hw
      obtain ⟨u, hu, v, hv, _, hMerge⟩ :=
        (RelAlg.FinRelation.mem_naturalJoin _ _ _ w).mp hw
      subst w
      by_cases hcb : c.val = b.val
      · apply activeValue_of_observation C I u t
          ⟨b.val, Finset.mem_singleton_self _⟩ c
        · rw [hcb]
          exact (RelAlg.Tuple.value?_merge_left (δ := δ) u v
            (Finset.mem_singleton_self _)).symm.trans (hValues b.val)
        · exact (mem_unaryDomain Γ C b.val (H.sort b) I u).mp hu
      · have hc : c.val ∈ (columnHeading H bs).attrs := by
          have h := c.property
          change c.val ∈ columnAttrs H (b :: bs) at h
          rw [columnAttrs_cons] at h
          exact (Finset.mem_insert.mp h).resolve_left hcb
        apply activeValue_of_observation C I v t ⟨c.val, hc⟩ c
        · exact (RelAlg.Tuple.value?_merge_of_not_mem_left (δ := δ) u v
            (fun h => hcb (Finset.mem_singleton.mp h))).symm.trans
              (hValues c.val)
        · exact (ih v).mp hv ⟨c.val, hc⟩
    · intro hActive
      have hNew : b.val ∈ (columnHeading H (b :: bs)).attrs := by
        change b.val ∈ columnAttrs H (b :: bs)
        rw [columnAttrs_cons]
        exact Finset.mem_insert_self _ _
      have hOld : (columnHeading H bs).attrs ⊆
          (columnHeading H (b :: bs)).attrs := by
        intro a ha
        change a ∈ columnAttrs H (b :: bs)
        rw [columnAttrs_cons]
        exact Finset.mem_insert_of_mem ha
      let u : SortedTuple (Heading.singleton b.val (H.sort b)) δ :=
        fun _ => t ⟨b.val, hNew⟩
      let v : SortedTuple (columnHeading H bs) δ :=
        fun a => t ⟨a.val, hOld a.property⟩
      have hu : u ∈ (unaryDomain Γ C b.val (H.sort b)).eval I :=
        (mem_unaryDomain Γ C b.val (H.sort b) I u).mpr
          (hActive ⟨b.val, hNew⟩)
      have hv : v ∈ (productColumns Γ C H bs).eval I :=
        (ih v).mpr (fun a => hActive ⟨a.val, hOld a.property⟩)
      have hAgree : RelAlg.Tuple.Agree (columnCompatible H b bs) u v := by
        apply (RelAlg.Tuple.agree_iff _ _ _).mpr
        intro a ha hb
        have hab : a = b.val := Finset.mem_singleton.mp ha
        subst a
        exact (SortedTuple.value?_of_mem (δ := δ) u b.val ha).trans
          (SortedTuple.value?_of_mem (δ := δ) v b.val hb).symm
      refine ⟨RelAlg.Tuple.merge u v, ?_, ?_⟩
      · rw [RAExpr.eval_join]
        exact (RelAlg.FinRelation.mem_naturalJoin _ _ _ _).mpr
          ⟨u, hu, v, hv, hAgree, rfl⟩
      · intro a
        by_cases hab : a = b.val
        · subst a
          exact (RelAlg.Tuple.value?_merge_left (δ := δ) u v
            (Finset.mem_singleton_self _)).trans
              ((SortedTuple.value?_of_mem (δ := δ) u b.val
                (Finset.mem_singleton_self _)).trans
                (SortedTuple.value?_of_mem (δ := δ) t b.val hNew).symm)
        · have hLeft : a ∉ (Heading.singleton b.val (H.sort b)).attrs :=
            fun ha => hab (Finset.mem_singleton.mp ha)
          apply (RelAlg.Tuple.value?_merge_of_not_mem_left (δ := δ)
            u v hLeft).trans
          by_cases ha : a ∈ (columnHeading H bs).attrs
          · exact (SortedTuple.value?_of_mem (δ := δ) v a ha).trans
              (SortedTuple.value?_of_mem (δ := δ) t a (hOld ha)).symm
          · have hAbsent : a ∉ (columnHeading H (b :: bs)).attrs := by
              change a ∉ columnAttrs H (b :: bs)
              rw [columnAttrs_cons]
              exact fun h => (Finset.mem_insert.mp h).elim hab ha
            exact (SortedTuple.value?_of_not_mem (δ := δ) v a ha).trans
              (SortedTuple.value?_of_not_mem (δ := δ) t a hAbsent).symm

end RelAlg

------------------------------------------------------------
-- Whole-Heading Product Interface
------------------------------------------------------------

namespace RelAlg

open RelAlg.RAExpr
open Enumeration

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

variable [LinearOrder Rel] [LinearOrder α]

/- Enumerate the heading's finite attribute subtype. -/
private noncomputable def allColumns (H : Heading α ι) : List H.attrs :=
  elements H.attrs.attach

/- Full enumeration recovers the attribute set. -/
private theorem columnAttrs_all (H : Heading α ι) :
    columnAttrs H (allColumns H) = H.attrs := by
  apply Finset.Subset.antisymm (columnAttrs_subset H _)
  intro a ha
  exact List.mem_toFinset.mpr (List.mem_map.mpr
    ⟨⟨a, ha⟩, mem_elements.mpr (Finset.mem_attach _ _), rfl⟩)

/- The full enumeration preserves the original heading. -/
private theorem columnHeading_all (H : Heading α ι) :
    columnHeading H (allColumns H) = H := by
  apply Heading.eq_of_lookup_eq
  intro a
  change (H.project _ _).lookup a = H.lookup a
  rw [Heading.lookup_project, columnAttrs_all]
  by_cases ha : a ∈ H.attrs
  · rw [if_pos ha]
  · rw [if_neg ha, Heading.lookup_of_not_mem _ _ ha]

/--
Build all tuples whose cells belong to the fixed domains.
The empty heading yields the singleton empty tuple.

API tags: `kernel-reducible`.
Requires reducing metadata, headings, orders, and equality.
-/
@[expose] public def domainProductRaw (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (H : Heading α ι) :
    RawRAExpr Rel α ι δ :=
  productColumnsRaw Γ C H (elements H.attrs.attach)

/- The raw product has exactly the supplied heading. -/
private theorem domainProductRaw_hasHeading (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (H : Heading α ι) :
    (domainProductRaw Γ C H).HasHeading Γ H := by
  have h := productColumnsRaw_hasHeading Γ C H (allColumns H)
  rw [columnHeading_all] at h
  exact h

/-
Package the product at its supplied computational heading.

Requires the same reducing inputs as `domainProductRaw`.
-/
private def domainProduct (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (H : Heading α ι) : RAExpr Γ δ :=
  ⟨domainProductRaw Γ C H, H, domainProductRaw_hasHeading Γ C H⟩

variable [Interpretation δ]

/-
Product membership holds exactly when every cell belongs
to the constants or occurs somewhere in the instance.
-/
private theorem mem_domainProduct (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (H : Heading α ι)
    (I : Instance Γ δ) (t : SortedTuple H δ) :
    t ∈ (domainProduct Γ C H).eval I ↔
      ∀ b : H.attrs, (⟨H.sort b, t b⟩ : DataValue δ) ∈ C ∨
        ∃ X : Γ.relations, ∃ u ∈ I X, ∃ c : Γ.attrs X,
          (⟨H.sort b, t b⟩ : DataValue δ) = ⟨Γ.sort X c, u c⟩ := by
  change t ∈ (rehead (productColumns Γ C H (allColumns H)) H
    (columnHeading_all H)).eval I ↔ ActiveTuple C I t
  rw [mem_rehead_iff]
  constructor
  · rintro ⟨u, hu, hValues⟩ b
    have hb : b.val ∈ (columnHeading H (allColumns H)).attrs := by
      change b.val ∈ columnAttrs H (allColumns H)
      rw [columnAttrs_all]
      exact b.property
    exact activeValue_of_observation C I u t ⟨b.val, hb⟩ b (hValues b.val)
      ((mem_productColumns Γ C H (allColumns H) I u).mp hu ⟨b.val, hb⟩)
  · intro hActive
    let u := RelAlg.Tuple.reindex (columnHeading_all H) t
    have hValues : ∀ a, SortedTuple.value? u a = SortedTuple.value? t a :=
      RelAlg.Tuple.value?_reindex (δ := δ) (columnHeading_all H) t
    refine ⟨u, ?_, hValues⟩
    apply (mem_productColumns Γ C H (allColumns H) I u).mpr
    intro b
    exact activeValue_of_observation C I t u
      ⟨b.val, columnAttrs_subset H _ b.property⟩ b (hValues b.val).symm
        (hActive ⟨b.val, columnAttrs_subset H _ b.property⟩)


/- Products impose the fixed family on every cell. -/
private theorem mem_domainProduct_activeDomain (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (H : Heading α ι)
    (I : Instance Γ δ) (t : SortedTuple H δ) :
    t ∈ (domainProduct Γ C H).eval I ↔
      ∀ b : H.attrs, t b ∈ activeDomain C I (H.sort b) := by
  rw [mem_domainProduct]
  apply forall_congr'
  intro b
  exact (mem_activeDomain C I (H.sort b) (t b)).symm

end RelAlg

------------------------------------------------------------
-- Padding to a Larger Heading
------------------------------------------------------------

namespace RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}
variable [LinearOrder Rel] [LinearOrder α]

/--
Join raw syntax with the fixed target-domain product.

API tags: `kernel-reducible`.
Requires reducing syntax, headings, orders, and equality.
-/
@[expose] public def padRaw (Γ : Schema Rel α ι) (C : List (DataValue δ))
    (K : Heading α ι) (e : RawRAExpr Rel α ι δ) : RawRAExpr Rel α ι δ :=
  .join e (domainProductRaw Γ C K)

/- Padding has the larger compatible target heading. -/
private theorem padRaw_hasHeading (C : List (DataValue δ))
    {H K : Heading α ι} (hCompatible : Heading.Compatible H K)
    (hSubset : H.attrs ⊆ K.attrs) {e : RawRAExpr Rel α ι δ}
    (h : e.HasHeading Γ H) : (padRaw Γ C K e).HasHeading Γ K := by
  have hJoin := RawRAExpr.HasHeading.join h
    (domainProductRaw_hasHeading Γ C K) hCompatible
  rw [Heading.join_eq_right H K hCompatible hSubset] at hJoin
  exact hJoin

/-
Package padding at the supplied target heading.

Requires the same reducing inputs as `padRaw`.
-/
private def pad (C : List (DataValue δ)) (e : RAExpr Γ δ)
    (K : Heading α ι) (hCompatible : Heading.Compatible e.heading K)
    (hSubset : e.heading.attrs ⊆ K.attrs) : RAExpr Γ δ :=
  ⟨padRaw Γ C K e.raw, K, padRaw_hasHeading C hCompatible hSubset e.wf⟩

variable [Interpretation δ]

/-
Padding retains an agreeing source tuple and requires
all target cells to lie in the fixed active domains.
-/
private theorem mem_pad (C : List (DataValue δ)) (e : RAExpr Γ δ)
    (K : Heading α ι) (hCompatible : Heading.Compatible e.heading K)
    (hSubset : e.heading.attrs ⊆ K.attrs) (I : Instance Γ δ)
    (t : SortedTuple e.heading δ) (u : SortedTuple K δ)
    (hAgree : RelAlg.Tuple.Agree hCompatible t u) :
    u ∈ (pad C e K hCompatible hSubset).eval I ↔
      (∀ b : K.attrs, u b ∈ activeDomain C I (K.sort b)) ∧
        t ∈ e.eval I := by
  rw [← mem_domainProduct_activeDomain Γ C K I u]
  change u ∈ (rehead (e.join (domainProduct Γ C K) hCompatible) K
    (Heading.join_eq_right e.heading K hCompatible hSubset)).eval I ↔ _
  rw [mem_rehead_iff]
  constructor
  · rintro ⟨w, hw, hValues⟩
    rw [RAExpr.eval_join] at hw
    obtain ⟨t₁, ht, v, hv, hJoined, hMerge⟩ :=
      (RelAlg.FinRelation.mem_naturalJoin _ _ _ w).mp hw
    subst w
    have hTarget : v = u := by
      apply SortedTuple.eq_of_value?_eq
      intro a
      by_cases ha : a ∈ K.attrs
      · exact (RelAlg.Tuple.value?_merge_right (δ := δ)
          hCompatible t₁ v hJoined ha).symm.trans (hValues a)
      · exact (SortedTuple.value?_of_not_mem (δ := δ) v a ha).trans
          (SortedTuple.value?_of_not_mem (δ := δ) _ a ha).symm
    have hSource : t₁ = t := by
      apply SortedTuple.eq_of_value?_eq
      intro a
      by_cases ha : a ∈ e.heading.attrs
      · have hShared := (RelAlg.Tuple.agree_iff _ _ _).mp hAgree
          a ha (hSubset ha)
        exact (RelAlg.Tuple.value?_merge_left (δ := δ) t₁ v ha).symm.trans
          ((hValues a).trans hShared.symm)
      · exact (SortedTuple.value?_of_not_mem (δ := δ) t₁ a ha).trans
          (SortedTuple.value?_of_not_mem (δ := δ) _ a ha).symm
    exact ⟨hTarget ▸ hv, hSource ▸ ht⟩
  · rintro ⟨hTarget, hSource⟩
    refine ⟨RelAlg.Tuple.merge t u, ?_, ?_⟩
    · rw [RAExpr.eval_join]
      exact (RelAlg.FinRelation.mem_naturalJoin _ _ _ _).mpr
        ⟨_, hSource, _, hTarget, hAgree, rfl⟩
    · intro a
      by_cases ha : a ∈ e.heading.attrs
      · exact (RelAlg.Tuple.value?_merge_left (δ := δ) t u ha).trans
          ((RelAlg.Tuple.agree_iff _ _ _).mp hAgree a ha (hSubset ha))
      · exact RelAlg.Tuple.value?_merge_of_not_mem_left (δ := δ) t u ha

end RelAlg

noncomputable section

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

/- Every covered attribute has a listed variable. -/
omit [Interpretation δ] in
private theorem listed_variable_exists
    (out : List (α × SortedVar ι)) {H : Heading α ι}
    (hAttrs : (out.map Prod.fst).toFinset = H.attrs)
    (a : α) (ha : a ∈ H.attrs) : ∃ x, (a, x) ∈ out := by
  rw [← hAttrs] at ha
  obtain ⟨⟨b, x⟩, hx, hName⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  exact ⟨x, hName ▸ hx⟩

/-
Tuple agreement is equality of the tagged assignment
values at each shared attribute. Either output list may
alias variables; matching supplies the sort information.
-/
private theorem agree_iff
    {left right : List (α × SortedVar ι)} {H K : Heading α ι}
    (hLeftAttrs : (left.map Prod.fst).toFinset = H.attrs)
    (hRightAttrs : (right.map Prod.fst).toFinset = K.attrs)
    (hCompatible : Heading.Compatible H K)
    {σ : Assignment δ} {t : SortedTuple H δ}
    {u : SortedTuple K δ} (hLeft : OutputMatches left σ t)
    (hRight : OutputMatches right σ u) :
    RelAlg.Tuple.Agree hCompatible t u ↔
      ∀ a x y, (a, x) ∈ left → (a, y) ∈ right →
        (⟨x.sort, σ x⟩ : DataValue δ) = ⟨y.sort, σ y⟩ := by
  have hLeft := (outputMatches_iff _ _ _).mp hLeft
  have hRight := (outputMatches_iff _ _ _).mp hRight
  rw [RelAlg.Tuple.agree_iff]
  constructor
  · intro hAgree a x y hx hy
    exact Option.some.inj ((hLeft a x hx).symm.trans
      ((hAgree a (listed_attr_mem hLeftAttrs hx)
        (listed_attr_mem hRightAttrs hy)).trans (hRight a y hy)))
  · intro hEqual a ha hb
    obtain ⟨x, hx⟩ := listed_variable_exists left hLeftAttrs a ha
    obtain ⟨y, hy⟩ := listed_variable_exists right hRightAttrs a hb
    exact (hLeft a x hx).trans
      ((congrArg some (hEqual a x y hx hy)).trans (hRight a y hy).symm)


end VariableContext.OutputMatches


------------------------------------------------------------
-- Context Typing Support
------------------------------------------------------------

namespace RelAlg

open VariableContext

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

/- Joining a context with itself keeps that context. -/
private theorem join_context_hasHeading {Γ : Schema Rel α ι}
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    {e f : RawRAExpr Rel α ι δ}
    (he : e.HasHeading Γ (heading name xs ys))
    (hf : f.HasHeading Γ (heading name xs ys)) :
    (e.join f).HasHeading Γ (heading name xs ys) := by
  have hJoin := RawRAExpr.HasHeading.join he hf
    (heading_compatible name xs hName ys ys hys hys)
  rw [← heading_union name xs hName ys ys hys hys,
    Finset.union_self] at hJoin
  exact hJoin

/- Projecting a context keeps the selected variables. -/
private theorem project_context_hasHeading {Γ : Schema Rel α ι}
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys zs : Finset (SortedVar ι))
    (hzs : zs ⊆ xs.toFinset) (hys : ys ⊆ zs)
    {e : RawRAExpr Rel α ι δ}
    (h : e.HasHeading Γ (heading name xs zs)) :
    (RawRAExpr.project (heading name xs ys).attrs e).HasHeading Γ
      (heading name xs ys) := by
  have hProject := RawRAExpr.HasHeading.project _ h
    (heading_attrs_mono name xs ys zs hys)
  rw [heading_project name xs hName ys zs hzs hys] at hProject
  exact hProject

end RelAlg

------------------------------------------------------------
-- Tuple Observations Across Contexts
------------------------------------------------------------

namespace RelAlg

open VariableContext

variable {α ι : Type}
variable [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/- Matching contexts agree on their shared variables. -/
private theorem contextMatches_agree
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys zs : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset) (hzs : zs ⊆ xs.toFinset)
    (σ : Assignment δ)
    (t : SortedTuple (heading name xs ys) δ)
    (u : SortedTuple (heading name xs zs) δ)
    (hLeft : VariableContext.OutputMatches (output name xs ys) σ t)
    (hRight : VariableContext.OutputMatches (output name xs zs) σ u) :
    RelAlg.Tuple.Agree
      (heading_compatible name xs hName ys zs hys hzs) t u := by
  apply (VariableContext.OutputMatches.agree_iff rfl rfl _ hLeft hRight).mpr
  intro a x y hx hy
  obtain ⟨hx, _, hax⟩ := (mem_output _ _ _ _ _).mp hx
  obtain ⟨hy, _, hay⟩ := (mem_output _ _ _ _ _).mp hy
  have hxy := hName hx hy
    (hax.symm.trans hay)
  subst y
  rfl

/- Merging nested matching contexts keeps the target. -/
private theorem contextMatches_merge_values
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys zs : Finset (SortedVar ι))
    (hSubset : ys ⊆ zs) (hAllocated : zs ⊆ xs.toFinset)
    (σ : Assignment δ)
    (t : SortedTuple (heading name xs ys) δ)
    (u : SortedTuple (heading name xs zs) δ)
    (hLeft : VariableContext.OutputMatches (output name xs ys) σ t)
    (hRight : VariableContext.OutputMatches (output name xs zs) σ u)
    (a : α) :
    SortedTuple.value? (RelAlg.Tuple.merge t u) a =
      SortedTuple.value? u a := by
  by_cases ha : a ∈ (heading name xs ys).attrs
  · have hAgree := contextMatches_agree name xs hName ys zs
      (hSubset.trans hAllocated) hAllocated σ t u hLeft hRight
    exact (RelAlg.Tuple.value?_merge_left (δ := δ) _ _ ha).trans
      ((RelAlg.Tuple.agree_iff _ _ _).mp hAgree a ha
        (heading_attrs_mono name xs ys zs hSubset ha))
  · exact RelAlg.Tuple.value?_merge_of_not_mem_left (δ := δ) _ _ ha

end RelAlg

------------------------------------------------------------
-- Fixed-Domain Context Guards
------------------------------------------------------------

namespace RelAlg

open VariableContext

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} [Interpretation δ] {Γ : Schema Rel α ι}

/- Matching tuples have exactly the context range guard. -/
private theorem mem_contextProduct (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (I : Instance Γ δ) (σ : Assignment δ)
    (t : SortedTuple (heading name xs ys) δ)
    (hMatches : OutputMatches (output name xs ys) σ t) :
    t ∈ (domainProduct Γ C (heading name xs ys)).eval I ↔
      ∀ x ∈ ys, σ x ∈ activeDomain C I x.sort := by
  rw [mem_domainProduct_activeDomain]
  rw [← OutputMatches.range_iff rfl hMatches (activeDomain C I)]
  rw [output_variables]
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h x hx
    exact h x ⟨List.mem_toFinset.mp (hys hx), hx⟩
  · intro h x hx
    exact h x hx.2

/- Padding imposes every target variable's range guard. -/
private theorem mem_contextPad (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys zs : Finset (SortedVar ι))
    (hSubset : ys ⊆ zs) (hAllocated : zs ⊆ xs.toFinset)
    (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading name xs ys))
    (I : Instance Γ δ) (σ : Assignment δ)
    (t : SortedTuple (heading name xs ys) δ)
    (u : SortedTuple (heading name xs zs) δ)
    (hLeft : OutputMatches (output name xs ys) σ t)
    (hRight : OutputMatches (output name xs zs) σ u) :
    u ∈ (pad C ⟨e, heading name xs ys, h⟩ (heading name xs zs)
      (heading_compatible name xs hName ys zs
        (hSubset.trans hAllocated) hAllocated)
      (heading_attrs_mono name xs ys zs hSubset)).eval I ↔
      (∀ x ∈ zs, σ x ∈ activeDomain C I x.sort) ∧
        t ∈ (⟨e, heading name xs ys, h⟩ : RAExpr Γ δ).eval I := by
  rw [mem_pad _ _ _ _ _ _ _ _
    (contextMatches_agree name xs hName ys zs
      (hSubset.trans hAllocated) hAllocated σ t u hLeft hRight)]
  rw [← mem_domainProduct_activeDomain Γ C (heading name xs zs) I u,
    mem_contextProduct C name xs zs hAllocated I σ u hRight]

/- Domain products give the induced tuple's range guard. -/
private theorem tuple_mem_product (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (I : Instance Γ δ) (σ : Assignment δ) :
    tuple name xs ys σ ∈ (domainProduct Γ C (heading name xs ys)).eval I ↔
      ∀ x ∈ ys, σ x ∈ activeDomain C I x.sort :=
  mem_contextProduct C name xs ys hys I σ _
    (tuple_matches name xs hName ys σ)

/- Padding the induced tuples compares their assignments. -/
private theorem mem_contextPad_tuple (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys zs : Finset (SortedVar ι))
    (hSubset : ys ⊆ zs) (hAllocated : zs ⊆ xs.toFinset)
    (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading name xs ys))
    (I : Instance Γ δ) (σ : Assignment δ) :
    tuple name xs zs σ ∈
      (pad C ⟨e, heading name xs ys, h⟩ (heading name xs zs)
        (heading_compatible name xs hName ys zs
          (hSubset.trans hAllocated) hAllocated)
        (heading_attrs_mono name xs ys zs hSubset)).eval I ↔
      (∀ x ∈ zs, σ x ∈ activeDomain C I x.sort) ∧
        tuple name xs ys σ ∈
          (⟨e, heading name xs ys, h⟩ : RAExpr Γ δ).eval I :=
  mem_contextPad C name xs hName ys zs hSubset hAllocated e h I σ _ _
    (tuple_matches name xs hName ys σ)
    (tuple_matches name xs hName zs σ)

end RelAlg

------------------------------------------------------------
-- Membership at a Known Heading
------------------------------------------------------------

namespace RelAlg

open VariableContext

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ] {Γ : Schema Rel α ι}

/- Repackage an expression at an equal heading. -/
private def contextRehead (e : RAExpr Γ δ) (H : Heading α ι)
    (h : e.heading = H) : RAExpr Γ δ :=
  ⟨e.raw, H, h ▸ e.wf⟩

/- Repackaging preserves complete tuple observations. -/
private theorem mem_rehead (e : RAExpr Γ δ) (H : Heading α ι)
    (h : e.heading = H) (I : Instance Γ δ) (t : SortedTuple H δ) :
    t ∈ (contextRehead e H h).eval I ↔
      ∃ u ∈ e.eval I,
        ∀ a, SortedTuple.value? u a = SortedTuple.value? t a := by
  rcases e with ⟨raw, K, hRaw⟩
  change K = H at h
  cases h
  constructor
  · intro ht
    exact ⟨t, ht, fun _ => rfl⟩
  · rintro ⟨u, hu, hValues⟩
    exact SortedTuple.eq_of_value?_eq hValues ▸ hu

/- Union membership means membership in either operand. -/
private theorem mem_raw_union (H : Heading α ι)
    (e f : RawRAExpr Rel α ι δ)
    (he : e.HasHeading Γ H) (hf : f.HasHeading Γ H)
    (I : Instance Γ δ) (t : SortedTuple H δ) :
    t ∈ (⟨.union e f, H, .union he hf⟩ : RAExpr Γ δ).eval I ↔
      t ∈ (⟨e, H, he⟩ : RAExpr Γ δ).eval I ∨
        t ∈ (⟨f, H, hf⟩ : RAExpr Γ δ).eval I := by
  change t ∈ ((⟨e, H, he⟩ : RAExpr Γ δ).union ⟨f, H, hf⟩ rfl).eval I ↔ _
  rw [RAExpr.eval_union]
  simpa only [RelAlg.FinRelation.reindex_self] using
    (RelAlg.FinRelation.mem_union rfl
      ((⟨e, H, he⟩ : RAExpr Γ δ).eval I)
      ((⟨f, H, hf⟩ : RAExpr Γ δ).eval I) t)

/- Difference at one heading excludes the right operand. -/
private theorem mem_raw_difference (H : Heading α ι)
    (e f : RawRAExpr Rel α ι δ)
    (he : e.HasHeading Γ H) (hf : f.HasHeading Γ H)
    (I : Instance Γ δ) (t : SortedTuple H δ) :
    t ∈ (⟨.difference e f, H, .difference he hf⟩ : RAExpr Γ δ).eval I ↔
      t ∈ (⟨e, H, he⟩ : RAExpr Γ δ).eval I ∧
        t ∉ (⟨f, H, hf⟩ : RAExpr Γ δ).eval I := by
  change t ∈
    ((⟨e, H, he⟩ : RAExpr Γ δ).difference ⟨f, H, hf⟩ rfl).eval I ↔ _
  rw [RAExpr.eval_difference]
  simpa only [RelAlg.FinRelation.reindex_self] using
    (RelAlg.FinRelation.mem_difference rfl
      ((⟨e, H, he⟩ : RAExpr Γ δ).eval I)
      ((⟨f, H, hf⟩ : RAExpr Γ δ).eval I) t)

/- Joining one context means satisfying both operands. -/
private theorem mem_raw_contextJoin
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset)
    (e f : RawRAExpr Rel α ι δ)
    (he : e.HasHeading Γ (heading name xs ys))
    (hf : f.HasHeading Γ (heading name xs ys))
    (I : Instance Γ δ)
    (t : SortedTuple (heading name xs ys) δ) :
    t ∈ (⟨.join e f, heading name xs ys,
        join_context_hasHeading name xs hName ys hys he hf⟩ :
          RAExpr Γ δ).eval I ↔
      t ∈ (⟨e, heading name xs ys, he⟩ : RAExpr Γ δ).eval I ∧
        t ∈ (⟨f, heading name xs ys, hf⟩ : RAExpr Γ δ).eval I := by
  let H := heading name xs ys
  let hCompatible := heading_compatible name xs hName ys ys
    hys hys
  have hHeading : H.join H = H := by
    rw [← heading_union name xs hName ys ys hys hys,
      Finset.union_self]
  change t ∈ (contextRehead
    ((⟨e, H, he⟩ : RAExpr Γ δ).join ⟨f, H, hf⟩ hCompatible)
    H hHeading).eval I ↔ _
  refine (mem_rehead _ H hHeading I t).trans ?_
  constructor
  · rintro ⟨w, hw, hValues⟩
    rw [RAExpr.eval_join] at hw
    obtain ⟨u, hu, v, hv, hAgree, rfl⟩ :=
      (RelAlg.FinRelation.mem_naturalJoin _ _ _ w).mp hw
    have huEqual : u = t := by
      apply SortedTuple.eq_of_value?_eq
      intro a
      by_cases ha : a ∈ H.attrs
      · exact (RelAlg.Tuple.value?_merge_left (δ := δ) u v ha).symm.trans
          (hValues a)
      · exact (SortedTuple.value?_of_not_mem (δ := δ) u a ha).trans
          (SortedTuple.value?_of_not_mem (δ := δ) t a ha).symm
    have hvEqual : v = t := by
      apply SortedTuple.eq_of_value?_eq
      intro a
      by_cases ha : a ∈ H.attrs
      · exact (RelAlg.Tuple.value?_merge_right (δ := δ) hCompatible u v
          hAgree ha).symm.trans (hValues a)
      · exact (SortedTuple.value?_of_not_mem (δ := δ) v a ha).trans
          (SortedTuple.value?_of_not_mem (δ := δ) t a ha).symm
    exact ⟨huEqual ▸ hu, hvEqual ▸ hv⟩
  · rintro ⟨heMem, hfMem⟩
    refine ⟨RelAlg.Tuple.merge t t, ?_, ?_⟩
    · rw [RAExpr.eval_join]
      exact (RelAlg.FinRelation.mem_naturalJoin _ _ _ _).mpr
        ⟨t, heMem, t, hfMem,
          (RelAlg.Tuple.agree_iff _ _ _).mpr (fun _ _ _ => rfl), rfl⟩
    · intro a
      by_cases ha : a ∈ H.attrs
      · exact RelAlg.Tuple.value?_merge_left (δ := δ) t t ha
      · exact RelAlg.Tuple.value?_merge_of_not_mem_left (δ := δ) t t ha

end RelAlg

------------------------------------------------------------
-- Quantified Context Syntax
------------------------------------------------------------

namespace RelAlg

open VariableContext

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- Padding nested contexts has the larger heading. -/
private theorem pad_context_hasHeading (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys zs : Finset (SortedVar ι))
    (hSubset : ys ⊆ zs) (hAllocated : zs ⊆ xs.toFinset)
    {e : RawRAExpr Rel α ι δ}
    (h : e.HasHeading Γ (heading name xs ys)) :
    (padRaw Γ C (heading name xs zs) e).HasHeading Γ
      (heading name xs zs) :=
  padRaw_hasHeading C
    (heading_compatible name xs hName ys zs
      (hSubset.trans hAllocated) hAllocated)
    (heading_attrs_mono name xs ys zs hSubset) h

/- Give a padded expression its concrete target heading. -/
private def padContext (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys zs : Finset (SortedVar ι))
    (hSubset : ys ⊆ zs) (hAllocated : zs ⊆ xs.toFinset)
    (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading name xs ys)) : RAExpr Γ δ :=
  pad C ⟨e, heading name xs ys, h⟩ (heading name xs zs)
    (heading_compatible name xs hName ys zs
      (hSubset.trans hAllocated) hAllocated)
    (heading_attrs_mono name xs ys zs hSubset)

/-
Existentially bind a context variable after domain padding.
The output context erases the bound variable.

Requires reducing syntax, lists, sets, naming, equality,
and the comparisons demanded by domain construction.
-/
private def existsContextRaw (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (name : SortedVar ι → α)
    (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι))
    (x : SortedVar ι) (e : RawRAExpr Rel α ι δ) : RawRAExpr Rel α ι δ :=
  .project (heading name xs (ys.erase x)).attrs
    (padRaw Γ C (heading name xs (insert x ys)) e)

/- Existential binding removes the variable's column. -/
private theorem existsContextRaw_hasHeading (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι)) (x : SortedVar ι)
    (hAllocated : insert x ys ⊆ xs.toFinset) {e : RawRAExpr Rel α ι δ}
    (h : e.HasHeading Γ (heading name xs ys)) :
    (existsContextRaw Γ C name xs ys x e).HasHeading Γ
      (heading name xs (ys.erase x)) :=
  project_context_hasHeading name xs hName (ys.erase x) (insert x ys)
    hAllocated
    (fun _ hy => Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hy))
    (pad_context_hasHeading C name xs hName ys (insert x ys)
      (Finset.subset_insert _ _) hAllocated h)

/-
Universally bind a variable by excluding counterexamples.
The outer product retains the remaining domain guards.

Requires the same reducing inputs as `existsContextRaw`.
-/
private def forallContextRaw (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (name : SortedVar ι → α)
    (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι))
    (x : SortedVar ι) (e : RawRAExpr Rel α ι δ) : RawRAExpr Rel α ι δ :=
  let H := heading name xs (ys.erase x)
  let K := heading name xs (insert x ys)
  .difference (domainProductRaw Γ C H)
    (.project H.attrs (.difference (domainProductRaw Γ C K)
      (padRaw Γ C K e)))

/- Universal binding removes the variable's column. -/
private theorem forallContextRaw_hasHeading (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι)) (x : SortedVar ι)
    (hAllocated : insert x ys ⊆ xs.toFinset) {e : RawRAExpr Rel α ι δ}
    (h : e.HasHeading Γ (heading name xs ys)) :
    (forallContextRaw Γ C name xs ys x e).HasHeading Γ
      (heading name xs (ys.erase x)) :=
  .difference (domainProductRaw_hasHeading Γ C _)
    (project_context_hasHeading name xs hName (ys.erase x) (insert x ys)
      hAllocated
      (fun _ hy => Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hy))
      (.difference (domainProductRaw_hasHeading Γ C _)
        (pad_context_hasHeading C name xs hName ys (insert x ys)
          (Finset.subset_insert _ _) hAllocated h)))

end RelAlg

------------------------------------------------------------
-- Quantified Contexts
------------------------------------------------------------

namespace RelAlg

open VariableContext

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- Restrict an expression to an allocated context. -/
private def projectContext
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys zs : Finset (SortedVar ι))
    (hSubset : ys ⊆ zs) (hAllocated : zs ⊆ xs.toFinset)
    (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading name xs zs)) : RAExpr Γ δ :=
  contextRehead ((⟨e, heading name xs zs, h⟩ : RAExpr Γ δ).project
    (heading name xs ys).attrs
    (heading_attrs_mono name xs ys zs hSubset))
    (heading name xs ys)
    (heading_project name xs hName ys zs hAllocated hSubset)

variable [Interpretation δ]

/- Projection retains selected context observations. -/
omit [LinearOrder α] in
private theorem projected_context_values
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys zs : Finset (SortedVar ι))
    (hSubset : ys ⊆ zs) (hAllocated : zs ⊆ xs.toFinset)
    (σ : Assignment δ) (a : α) :
    SortedTuple.value? (RelAlg.Tuple.project
      (tuple name xs zs σ) (heading name xs ys).attrs
      (heading_attrs_mono name xs ys zs hSubset)) a =
      SortedTuple.value? (tuple name xs ys σ) a := by
  have hProject :
      SortedTuple.value? (RelAlg.Tuple.project (tuple name xs zs σ)
        (heading name xs ys).attrs
        (heading_attrs_mono name xs ys zs hSubset)) a =
      if a ∈ (heading name xs ys).attrs then
        SortedTuple.value? (tuple name xs zs σ) a else none :=
    RelAlg.Tuple.value?_project (tuple name xs zs σ)
      (heading name xs ys).attrs
      (heading_attrs_mono name xs ys zs hSubset) a
  rw [hProject]
  by_cases ha : a ∈ (heading name xs ys).attrs
  · rw [if_pos ha]
    rw [heading_attrs name xs ys
      (hSubset.trans hAllocated)] at ha
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    rw [tuple_value name xs hName zs hAllocated σ (hSubset hx),
      tuple_value name xs hName ys (hSubset.trans hAllocated) σ hx]
  · rw [if_neg ha, SortedTuple.value?_of_not_mem _ _ ha]

omit [LinearOrder Rel] [LinearOrder α] in
/- Projection existentially forgets other variables. -/
private theorem mem_projectContext
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (hxs : xs.Nodup)
    (ys zs : Finset (SortedVar ι))
    (hSubset : ys ⊆ zs) (hAllocated : zs ⊆ xs.toFinset)
    (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading name xs zs))
    (I : Instance Γ δ) (σ : Assignment δ) :
    tuple name xs ys σ ∈
        (⟨.project (heading name xs ys).attrs e, heading name xs ys,
          project_context_hasHeading name xs hName ys zs
            hAllocated hSubset h⟩ : RAExpr Γ δ).eval I ↔
      ∃ σ', (∀ x ∈ ys, σ' x = σ x) ∧
        tuple name xs zs σ' ∈
          (⟨e, heading name xs zs, h⟩ : RAExpr Γ δ).eval I := by
  change tuple name xs ys σ ∈
    (projectContext name xs hName ys zs hSubset hAllocated e h).eval I ↔ _
  unfold projectContext
  rw [mem_rehead, RAExpr.eval_project]
  constructor
  · rintro ⟨u, hu, hValues⟩
    obtain ⟨t, ht, rfl⟩ := (RelAlg.FinRelation.mem_project _ _ _ u).mp hu
    obtain ⟨σ', hTuple, _⟩ := exists_assignment_tuple
      name xs hName hxs zs hAllocated t σ
    subst t
    refine ⟨σ', ?_, ht⟩
    apply (tuple_eq_iff name xs hName ys
      (hSubset.trans hAllocated) σ' σ).mp
    apply SortedTuple.eq_of_value?_eq
    intro a
    exact (projected_context_values name xs hName ys zs
      hSubset hAllocated σ' a).symm.trans (hValues a)
  · rintro ⟨σ', hAgree, ht⟩
    refine ⟨RelAlg.Tuple.project (tuple name xs zs σ')
      (heading name xs ys).attrs
      (heading_attrs_mono name xs ys zs hSubset), ?_, ?_⟩
    · exact (RelAlg.FinRelation.mem_project _ _ _ _).mpr ⟨_, ht, rfl⟩
    · intro a
      exact (projected_context_values name xs hName ys zs
        hSubset hAllocated σ' a).trans (congrArg
          (fun t => SortedTuple.value? (δ := δ) t a)
          (tuple_congr name xs ys hAgree))

/- Existential padding guards even unused binders. -/
private theorem mem_existsContext (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (hxs : xs.Nodup)
    (ys : Finset (SortedVar ι)) (x : SortedVar ι)
    (hAllocated : insert x ys ⊆ xs.toFinset) (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading name xs ys))
    (I : Instance Γ δ) (σ : Assignment δ) :
    tuple name xs (ys.erase x) σ ∈
        (⟨existsContextRaw Γ C name xs ys x e, heading name xs (ys.erase x),
          existsContextRaw_hasHeading C name xs hName ys x hAllocated h⟩ :
            RAExpr Γ δ).eval I ↔
      (∀ y ∈ ys.erase x, σ y ∈ activeDomain C I y.sort) ∧
        ∃ d ∈ activeDomain C I x.sort,
          tuple name xs ys (σ.update x d) ∈
            (⟨e, heading name xs ys, h⟩ : RAExpr Γ δ).eval I := by
  unfold existsContextRaw
  rw [mem_projectContext name xs hName hxs (ys.erase x) (insert x ys)
    (fun _ hy => Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hy))
    hAllocated (padRaw Γ C (heading name xs (insert x ys)) e)
    (pad_context_hasHeading C name xs hName ys (insert x ys)
      (Finset.subset_insert _ _) hAllocated h) I σ]
  constructor
  · rintro ⟨σ', hAgree, hMem⟩
    have hPad := (mem_contextPad_tuple C name xs hName ys (insert x ys)
      (Finset.subset_insert _ _) hAllocated e h I σ').mp hMem
    refine ⟨?_, σ' x, hPad.1 x (Finset.mem_insert_self _ _), ?_⟩
    · intro y hy
      rw [← hAgree y hy]
      exact hPad.1 y (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hy))
    · have hContext : tuple name xs ys σ' =
          tuple name xs ys (σ.update x (σ' x)) := by
        apply tuple_congr
        intro y hy
        by_cases hxy : y = x
        · subst y
          exact (Assignment.update_same σ x (σ' x)).symm
        · exact (hAgree y (Finset.mem_erase.mpr ⟨hxy, hy⟩)).trans
            (Assignment.update_ne σ (σ' x) hxy).symm
      exact hContext ▸ hPad.2
  · rintro ⟨hRange, d, hd, hMem⟩
    refine ⟨σ.update x d, ?_, ?_⟩
    · intro y hy
      exact Assignment.update_ne σ d (Finset.mem_erase.mp hy).1
    · apply (mem_contextPad_tuple C name xs hName ys (insert x ys)
        (Finset.subset_insert _ _) hAllocated e h I (σ.update x d)).mpr
      refine ⟨?_, hMem⟩
      intro y hy
      by_cases hxy : y = x
      · subst y
        rw [Assignment.update_same]
        exact hd
      · rw [Assignment.update_ne σ d hxy]
        exact hRange y (Finset.mem_erase.mpr
          ⟨hxy, (Finset.mem_insert.mp hy).resolve_left hxy⟩)

end RelAlg

------------------------------------------------------------
-- Universal Context Semantics
------------------------------------------------------------

namespace RelAlg

open VariableContext

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

variable [Interpretation δ]

/- Universal padding excludes all counterexamples. -/
private theorem mem_forallContext (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (hxs : xs.Nodup)
    (ys : Finset (SortedVar ι)) (x : SortedVar ι)
    (hAllocated : insert x ys ⊆ xs.toFinset) (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading name xs ys))
    (I : Instance Γ δ) (σ : Assignment δ) :
    tuple name xs (ys.erase x) σ ∈
        (⟨forallContextRaw Γ C name xs ys x e, heading name xs (ys.erase x),
          forallContextRaw_hasHeading C name xs hName ys x hAllocated h⟩ :
            RAExpr Γ δ).eval I ↔
      (∀ y ∈ ys.erase x, σ y ∈ activeDomain C I y.sort) ∧
        ∀ d ∈ activeDomain C I x.sort,
          tuple name xs ys (σ.update x d) ∈
            (⟨e, heading name xs ys, h⟩ : RAExpr Γ δ).eval I := by
  classical
  let K := heading name xs (insert x ys)
  let H := heading name xs (ys.erase x)
  let box := domainProduct Γ C K
  let base := domainProduct Γ C H
  let padded := padContext C name xs hName ys (insert x ys)
    (Finset.subset_insert _ _) hAllocated e h
  let bad := box.difference padded rfl
  have hSubset : ys.erase x ⊆ insert x ys :=
    fun _ hy => Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hy)
  let projected := projectContext name xs hName (ys.erase x)
    (insert x ys) hSubset hAllocated bad.raw bad.wf
  change tuple name xs (ys.erase x) σ ∈
    (⟨.difference base.raw projected.raw, H,
      .difference base.wf projected.wf⟩ : RAExpr Γ δ).eval I ↔ _
  refine (mem_raw_difference H base.raw projected.raw base.wf projected.wf
    I (tuple name xs (ys.erase x) σ)).trans ?_
  refine (and_congr
    (tuple_mem_product C name xs hName (ys.erase x)
      (hSubset.trans hAllocated) I σ)
    (not_congr (mem_projectContext name xs hName hxs (ys.erase x)
      (insert x ys) hSubset hAllocated bad.raw bad.wf I σ))).trans ?_
  have hBad (σ' : Assignment δ) :
      tuple name xs (insert x ys) σ' ∈ bad.eval I ↔
        (∀ y ∈ insert x ys, σ' y ∈ activeDomain C I y.sort) ∧
          tuple name xs ys σ' ∉
            (⟨e, heading name xs ys, h⟩ : RAExpr Γ δ).eval I := by
    refine (mem_raw_difference K box.raw padded.raw box.wf padded.wf I
      (tuple name xs (insert x ys) σ')).trans ?_
    refine (and_congr
      (tuple_mem_product C name xs hName (insert x ys)
        hAllocated I σ')
      (not_congr (mem_contextPad_tuple C name xs hName ys (insert x ys)
        (Finset.subset_insert _ _) hAllocated e h I σ'))).trans ?_
    constructor
    · rintro ⟨hRange, hNo⟩
      exact ⟨hRange, fun hMem => hNo ⟨hRange, hMem⟩⟩
    · rintro ⟨hRange, hNo⟩
      exact ⟨hRange, fun hMem => hNo hMem.2⟩
  constructor
  · rintro ⟨hRange, hNo⟩
    refine ⟨hRange, ?_⟩
    intro d hd
    by_contra hMem
    apply hNo
    refine ⟨σ.update x d, ?_, (hBad _).mpr ⟨?_, hMem⟩⟩
    · intro y hy
      exact Assignment.update_ne σ d (Finset.mem_erase.mp hy).1
    · intro y hy
      by_cases hxy : y = x
      · subst y
        rw [Assignment.update_same]
        exact hd
      · rw [Assignment.update_ne σ d hxy]
        exact hRange y (Finset.mem_erase.mpr
          ⟨hxy, (Finset.mem_insert.mp hy).resolve_left hxy⟩)
  · rintro ⟨hRange, hAll⟩
    refine ⟨hRange, ?_⟩
    rintro ⟨σ', hAgree, hMem⟩
    obtain ⟨hRange', hNo⟩ := (hBad σ').mp hMem
    have hYes := hAll (σ' x) (hRange' x (Finset.mem_insert_self _ _))
    have hContext : tuple name xs ys σ' =
        tuple name xs ys (σ.update x (σ' x)) := by
      apply tuple_congr
      intro y hy
      by_cases hxy : y = x
      · subst y
        exact (Assignment.update_same σ x (σ' x)).symm
      · exact (hAgree y (Finset.mem_erase.mpr ⟨hxy, hy⟩)).trans
          (Assignment.update_ne σ (σ' x) hxy).symm
    exact hNo (hContext.symm ▸ hYes)

end RelAlg

------------------------------------------------------------
-- Named Output Construction
------------------------------------------------------------

namespace RelAlg

open VariableContext

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type}

/--
Match output columns with their named variables.

API tags: `kernel-reducible`.
Requires a reducing output list and naming function.
-/
@[expose] public def outputConditions (name : SortedVar ι → α) :
    List (α × SortedVar ι) → Condition α ι δ
  | [] => .top
  | (a, x) :: out => .conj (.equalAttrs a (name x))
      (outputConditions name out)

/--
Produce named columns, allowing repeated aliases.
Duplicate raw names use the first entry for their sort.

API tags: `kernel-reducible`.
Requires reducing lists, schema metadata, identifier
orders and equality, and the supplied naming function.
-/
@[expose] public def formatOutputRaw (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (name : SortedVar ι → α)
    (out : List (α × SortedVar ι)) (e : RawRAExpr Rel α ι δ) :
    RawRAExpr Rel α ι δ :=
  let H := VariableContext.outputHeading out
  .project H.attrs (.select (outputConditions name out)
    (.join (domainProductRaw Γ C H) e))

end RelAlg

------------------------------------------------------------
-- Named Output Typing
------------------------------------------------------------

namespace RelAlg

open VariableContext

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type}

/- Output names avoid temporary variable names. -/
private def output_contextCompatible
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (H : Heading α ι) (hAvoid : ∀ x ∈ xs, name x ∉ H.attrs) :
    Heading.Compatible H (heading name xs ys) where
  sort_eq := by
    intro a
    have hMem := Finset.mem_inter.mp a.property
    exact False.elim (Finset.disjoint_left.mp
      (heading_disjoint name xs H.attrs hAvoid ys hys)
      hMem.2 hMem.1)

/- Output comparisons join columns of the same sort. -/
omit [RelationNames Rel] [LinearOrder α] in
private theorem outputConditions_wf
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (H : Heading α ι) (hAvoid : ∀ x ∈ xs, name x ∉ H.attrs)
    (out : List (α × SortedVar ι))
    (hSorts : ∀ a x, (a, x) ∈ out →
      ∃ ha : a ∈ H.attrs, x.sort = H.sort ⟨a, ha⟩)
    (hVars : ∀ a x, (a, x) ∈ out → x ∈ ys) :
    (outputConditions (δ := δ) name out).WellFormed
      (H.join (heading name xs ys)) := by
  induction out with
  | nil => exact Condition.wellFormed_top _
  | cons p out ih =>
    rcases p with ⟨a, x⟩
    obtain ⟨ha, hSort⟩ := hSorts a x (List.mem_cons_self ..)
    have hx := hVars a x (List.mem_cons_self ..)
    have hLeft := (Heading.lookup_join_of_mem_left H
      (heading name xs ys) ha).trans (Heading.lookup_of_mem H a ha)
    have hRight := (Heading.lookup_join_of_mem_right H
      (heading name xs ys)
      (output_contextCompatible name xs ys hys H hAvoid)
      (name_mem_heading name xs ys hys hx)).trans
        (heading_lookup name xs hName ys hys hx)
    obtain ⟨haJoin, haSort⟩ := (Heading.lookup_eq_some_iff _ _ _).mp hLeft
    obtain ⟨hxJoin, hxSort⟩ := (Heading.lookup_eq_some_iff _ _ _).mp hRight
    apply (Condition.wellFormed_conj_iff _ _ _).mpr
    refine ⟨(Condition.wellFormed_equalAttrs_iff _ _ _).mpr
      ⟨haJoin, hxJoin, haSort.trans (hSort.symm.trans hxSort.symm)⟩, ?_⟩
    exact ih
      (fun a x h => hSorts a x (List.mem_cons_of_mem _ h))
      (fun a x h => hVars a x (List.mem_cons_of_mem _ h))

/- Formatting preserves the specified output heading. -/
private theorem formatOutputRaw_hasHeading {Γ : Schema Rel α ι}
    (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (H : Heading α ι) (hAvoid : ∀ x ∈ xs, name x ∉ H.attrs)
    (out : List (α × SortedVar ι))
    (hDistinct : (out.map Prod.fst).Nodup)
    (hAttrs : (out.map Prod.fst).toFinset = H.attrs)
    (hSorts : ∀ a x, (a, x) ∈ out →
      ∃ ha : a ∈ H.attrs, x.sort = H.sort ⟨a, ha⟩)
    (hVars : ∀ a x, (a, x) ∈ out → x ∈ ys)
    {e : RawRAExpr Rel α ι δ}
    (h : e.HasHeading Γ (heading name xs ys)) :
    (formatOutputRaw Γ C name out e).HasHeading Γ H := by
  have hOutput := VariableContext.outputHeading_eq out H hDistinct hAttrs hSorts
  have hResult := RawRAExpr.HasHeading.project H.attrs
    (.select (outputConditions name out)
      (.join (domainProductRaw_hasHeading Γ C H) h
        (output_contextCompatible name xs ys hys H hAvoid))
      (outputConditions_wf name xs hName ys hys H hAvoid out
        hSorts hVars)) (Heading.left_subset_join _ _)
  rw [Heading.project_join_left] at hResult
  simpa only [formatOutputRaw, hOutput] using hResult

end RelAlg

------------------------------------------------------------
-- Output Observation Support
------------------------------------------------------------

namespace RelAlg

open VariableContext

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} [Interpretation δ] {Γ : Schema Rel α ι}

/- Output and context tuples have no overlapping columns. -/
omit [LinearOrder α] in
private theorem output_contextAgree
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset)
    (H : Heading α ι) (hAvoid : ∀ x ∈ xs, name x ∉ H.attrs)
    (t : SortedTuple H δ) (u : SortedTuple (heading name xs ys) δ) :
    RelAlg.Tuple.Agree
      (output_contextCompatible name xs ys hys H hAvoid) t u := by
  apply (RelAlg.Tuple.agree_iff _ _ _).mpr
  intro a ha hb
  exact False.elim (Finset.disjoint_left.mp
    (heading_disjoint name xs H.attrs hAvoid ys hys) hb ha)

/- Projecting output columns keeps all left-hand values. -/
omit [LinearOrder α] in
private theorem project_merge_left_values {H K : Heading α ι}
    (t : SortedTuple H δ) (u : SortedTuple K δ) (a : α) :
    SortedTuple.value? (RelAlg.Tuple.project (RelAlg.Tuple.merge t u)
      H.attrs (Heading.left_subset_join H K)) a = SortedTuple.value? t a := by
  have hProject :
      SortedTuple.value? (RelAlg.Tuple.project (RelAlg.Tuple.merge t u)
        H.attrs (Heading.left_subset_join H K)) a =
        if a ∈ H.attrs then SortedTuple.value? (RelAlg.Tuple.merge t u) a
        else none := RelAlg.Tuple.value?_project _ _ _ a
  rw [hProject]
  by_cases ha : a ∈ H.attrs
  · rw [if_pos ha]
    exact RelAlg.Tuple.value?_merge_left (δ := δ) t u ha
  · rw [if_neg ha]
    exact (SortedTuple.value?_of_not_mem (δ := δ) t a ha).symm

end RelAlg

------------------------------------------------------------
-- Output Matching
------------------------------------------------------------

namespace RelAlg

open VariableContext

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/- Output equations express the named matching relation. -/
private theorem outputConditions_sat_merge
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset)
    (H : Heading α ι) (hAvoid : ∀ x ∈ xs, name x ∉ H.attrs)
    (out : List (α × SortedVar ι))
    (hAttrs : ∀ a x, (a, x) ∈ out → a ∈ H.attrs)
    (hVars : ∀ a x, (a, x) ∈ out → x ∈ ys)
    (t : SortedTuple H δ) (σ : Assignment δ) :
    Condition.Sat (H.join (heading name xs ys))
      (outputConditions name out)
      (RelAlg.Tuple.merge t (tuple name xs ys σ)) ↔
        OutputMatches out σ t := by
  rw [outputMatches_iff]
  induction out with
  | nil =>
      constructor
      · intro _ a x h
        exact (List.not_mem_nil h).elim
      · intro _
        exact Condition.sat_top _ _
  | cons p out ih =>
      rcases p with ⟨a, x⟩
      have ha := hAttrs a x List.mem_cons_self
      have hx := hVars a x List.mem_cons_self
      have hFreshColumn : name x ∉ H.attrs :=
        hAvoid x (List.mem_toFinset.mp (hys hx))
      have hLeft := RelAlg.Tuple.value?_merge_left (δ := δ) t
        (tuple name xs ys σ) ha
      have hRight := (RelAlg.Tuple.value?_merge_of_not_mem_left (δ := δ) t
        (tuple name xs ys σ) hFreshColumn).trans
          (tuple_value name xs hName ys hys σ hx)
      rw [outputConditions, Condition.sat_conj_iff,
        Condition.sat_equalAttrs_iff, hLeft, hRight,
        ih (fun b y hy => hAttrs b y (List.mem_cons_of_mem _ hy))
          (fun b y hy => hVars b y (List.mem_cons_of_mem _ hy))]
      constructor
      · rintro ⟨⟨v, hValue, hAssigned⟩, hTail⟩ b y hy
        rcases List.mem_cons.mp hy with hPair | hMem
        · cases hPair
          exact hValue.trans hAssigned.symm
        · exact hTail b y hMem
      · intro hMatches
        exact ⟨⟨⟨x.sort, σ x⟩, hMatches a x List.mem_cons_self, rfl⟩,
          fun b y hy => hMatches b y (List.mem_cons_of_mem _ hy)⟩

end RelAlg

------------------------------------------------------------
-- Output Projection Semantics
------------------------------------------------------------

namespace RelAlg

open VariableContext

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} [Interpretation δ] {Γ : Schema Rel α ι}

/- Named output projection realizes exactly its matches. -/
private theorem mem_formatOutput
    (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (hxs : xs.Nodup)
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (H : Heading α ι) (hAvoid : ∀ x ∈ xs, name x ∉ H.attrs)
    (out : List (α × SortedVar ι))
    (hDistinct : (out.map Prod.fst).Nodup)
    (hAttrs : (out.map Prod.fst).toFinset = H.attrs)
    (hSorts : ∀ a x, (a, x) ∈ out →
      ∃ ha : a ∈ H.attrs, x.sort = H.sort ⟨a, ha⟩)
    (hVars : ∀ a x, (a, x) ∈ out → x ∈ ys)
    (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading name xs ys))
    (I : Instance Γ δ) (t : SortedTuple H δ) :
    t ∈ (⟨formatOutputRaw Γ C name out e, H,
        formatOutputRaw_hasHeading C name xs hName ys hys H hAvoid
          out hDistinct hAttrs hSorts hVars h⟩ : RAExpr Γ δ).eval I ↔
      t ∈ (domainProduct Γ C H).eval I ∧
        ∃ σ, tuple name xs ys σ ∈
          (⟨e, heading name xs ys, h⟩ : RAExpr Γ δ).eval I ∧
            OutputMatches out σ t := by
  let K := heading name xs ys
  let hCompatible := output_contextCompatible name xs ys hys
    H hAvoid
  let joined := (domainProduct Γ C H).join ⟨e, K, h⟩ hCompatible
  let selected := joined.select (outputConditions name out)
    (outputConditions_wf name xs hName ys hys H hAvoid out
      hSorts hVars)
  have hExpr : (⟨formatOutputRaw Γ C name out e, H,
      formatOutputRaw_hasHeading C name xs hName ys hys H hAvoid
        out hDistinct hAttrs hSorts hVars h⟩ : RAExpr Γ δ) =
      contextRehead (selected.project H.attrs (Heading.left_subset_join H K)) H
        (Heading.project_join_left H K) := by
    apply RAExpr.ext
    change formatOutputRaw Γ C name out e = _
    simp only [formatOutputRaw,
      VariableContext.outputHeading_eq out H hDistinct hAttrs hSorts]
    rfl
  have hResults := congrArg (fun e : RAExpr Γ δ =>
    (⟨e.heading, e.eval I⟩ : Σ H, SortedRelation H δ)) hExpr
  have hResult := eq_of_heq (Sigma.mk.inj hResults).2
  rw [hResult]
  refine (mem_rehead (selected.project H.attrs (Heading.left_subset_join H K))
    H (Heading.project_join_left H K) I t).trans ?_
  constructor
  · rintro ⟨v, hv, hValues⟩
    rw [RAExpr.eval_project] at hv
    obtain ⟨w, hw, rfl⟩ := (RelAlg.FinRelation.mem_project _ _ _ v).mp hv
    rw [RAExpr.eval_select] at hw
    obtain ⟨hJoin, hSat⟩ := (RelAlg.FinRelation.mem_select _ _ w).mp hw
    rw [RAExpr.eval_join] at hJoin
    obtain ⟨u, hu, v, hContextMem, _, rfl⟩ :=
      (RelAlg.FinRelation.mem_naturalJoin _ _ _ w).mp hJoin
    have hOutput : u = t := by
      apply SortedTuple.eq_of_value?_eq
      intro a
      exact (project_merge_left_values u v a).symm.trans (hValues a)
    subst u
    obtain ⟨σ, hTuple, _⟩ := exists_assignment_tuple
      name xs hName hxs ys hys v (fun _ => default)
    subst v
    exact ⟨hu, σ, hContextMem,
      (outputConditions_sat_merge name xs hName ys hys
      H hAvoid out (fun a x hx => (hSorts a x hx).choose) hVars t σ).mp
        hSat⟩
  · rintro ⟨hOutput, σ, hBody, hMatches⟩
    let u := tuple name xs ys σ
    have hJoin : RelAlg.Tuple.merge t u ∈ joined.eval I := by
      rw [RAExpr.eval_join]
      exact (RelAlg.FinRelation.mem_naturalJoin _ _ _ _).mpr
        ⟨t, hOutput, u, hBody,
          output_contextAgree name xs ys hys H hAvoid t u,
          rfl⟩
    have hSelected : RelAlg.Tuple.merge t u ∈ selected.eval I := by
      rw [RAExpr.eval_select]
      exact (RelAlg.FinRelation.mem_select _ _ _).mpr
        ⟨hJoin, (outputConditions_sat_merge name xs hName ys hys
          H hAvoid out (fun a x hx => (hSorts a x hx).choose) hVars
          t σ).mpr hMatches⟩
    refine ⟨RelAlg.Tuple.project (RelAlg.Tuple.merge t u) H.attrs
      (Heading.left_subset_join H K), ?_, ?_⟩
    · rw [RAExpr.eval_project]
      exact (RelAlg.FinRelation.mem_project _ _ _ _).mpr ⟨_, hSelected, rfl⟩
    · exact project_merge_left_values t u

end RelAlg


end

------------------------------------------------------------
-- Equality Conditions and Constant Atoms
------------------------------------------------------------

namespace RelCalc.AlgebraicAtoms

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- Context variables of the same sort can be compared. -/
private theorem variableEquality_wf
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (x y : SortedVar ι) (hx : x ∈ ys) (hy : y ∈ ys)
    (hSort : x.sort = y.sort) :
    Condition.WellFormed (VariableContext.heading name xs ys)
      (.equalAttrs (name x)
        (name y) : Condition α ι δ) := by
  apply (Condition.wellFormed_equalAttrs_iff _ _ _).mpr
  refine ⟨VariableContext.name_mem_heading name xs ys hys hx,
    VariableContext.name_mem_heading name xs ys hys hy, ?_⟩
  exact (VariableContext.heading_sort name xs hName ys hys hx _).trans
    (hSort.trans (VariableContext.heading_sort name xs hName ys hys hy _).symm)

/- Compare a context variable with a typed constant. -/
private theorem variableConstant_wf
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (x : SortedVar ι) (hx : x ∈ ys) (c : DataValue δ)
    (hSort : x.sort = c.sort) :
    Condition.WellFormed (VariableContext.heading name xs ys)
      (.equalConst (name x) ⟨c.sort, c.value⟩) := by
  apply (Condition.wellFormed_equalConst_iff _ _ _).mpr
  exact ⟨VariableContext.name_mem_heading name xs ys hys hx,
    (VariableContext.heading_sort name xs hName ys hys hx _).trans hSort⟩

/- Compare constants through relational operations. -/
private def constantEqualityRaw (a : α) (c d : DataValue δ) :
    RawRAExpr Rel α ι δ :=
  .project ∅ (.select (.equalConst a ⟨d.sort, d.value⟩)
    (.singleton a ⟨c.sort, c.value⟩))

/- The singleton has the compared constant's sort. -/
private theorem constantEquality_condition (a : α) (c d : DataValue δ)
    (hSort : c.sort = d.sort) :
    Condition.WellFormed (Heading.singleton a c.sort)
      (.equalConst a ⟨d.sort, d.value⟩) := by
  apply (Condition.wellFormed_equalConst_iff _ _ _).mpr
  exact ⟨Finset.mem_singleton_self a, hSort⟩

/- Closed constant equality has the empty output heading. -/
private theorem constantEqualityRaw_hasHeading (a : α)
    (c d : DataValue δ) (hSort : c.sort = d.sort) :
    (constantEqualityRaw (Rel := Rel) a c d).HasHeading Γ Heading.empty := by
  have h := RawRAExpr.HasHeading.project (Γ := Γ) ∅
    (.select (.equalConst a ⟨d.sort, d.value⟩)
      (.singleton a ⟨c.sort, c.value⟩)
      (constantEquality_condition a c d hSort)) (Finset.empty_subset _)
  rw [Heading.project_empty] at h
  exact h

/- Package a closed comparison for semantic proofs. -/
private def constantEquality (a : α) (c d : DataValue δ)
    (hSort : c.sort = d.sort) : RAExpr Γ δ :=
  ⟨constantEqualityRaw a c d, Heading.empty,
    constantEqualityRaw_hasHeading a c d hSort⟩

end RelCalc.AlgebraicAtoms

------------------------------------------------------------
-- Raw Equality Compilation
------------------------------------------------------------

namespace RelCalc.AlgebraicAtoms

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

variable [LinearOrder Rel] [LinearOrder α]

/--
Compile equality at its exact variable context.
Constant payloads are copied into algebraic comparisons.

API tags: `kernel-reducible`.
Requires reducing syntax, metadata, equality, orders,
and the supplied naming map.
-/
@[expose] public def equalityRaw (Γ : Schema Rel α ι) (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (scratch : α) (t u : RelCalc.Term ι δ) :
    RawRAExpr Rel α ι δ :=
  let box := domainProductRaw Γ C
    (VariableContext.heading name xs (t.freeVars ∪ u.freeVars))
  match t, u with
  | .var x, .var y =>
    .select (.equalAttrs (name x)
      (name y)) box
  | .var x, .const c =>
    .select (.equalConst (name x) ⟨c.sort, c.value⟩) box
  | .const c, .var x =>
    .select (.equalConst (name x) ⟨c.sort, c.value⟩) box
  | .const c, .const d =>
    .project ∅ (.select (.equalConst scratch ⟨d.sort, d.value⟩)
      (.singleton scratch ⟨c.sort, c.value⟩))

/- Equality compilation preserves its variable heading. -/
private theorem equalityRaw_hasHeading (Γ : Schema Rel α ι)
    (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (scratch : α) (t u : RelCalc.Term ι δ) (hSort : t.sort = u.sort)
    (hVars : t.freeVars ∪ u.freeVars ⊆ xs.toFinset) :
    (equalityRaw Γ C name xs scratch t u).HasHeading Γ
      (VariableContext.heading name xs (t.freeVars ∪ u.freeVars)) := by
  cases t with
  | var x =>
    cases u with
    | var y =>
      exact .select _ (domainProductRaw_hasHeading Γ C _)
        (variableEquality_wf name xs hName _ hVars x y
          (Finset.mem_union_left _ (Finset.mem_singleton_self x))
          (Finset.mem_union_right _ (Finset.mem_singleton_self y)) hSort)
    | const c =>
      exact .select _ (domainProductRaw_hasHeading Γ C _)
        (variableConstant_wf name xs hName _ hVars x
          (Finset.mem_union_left _ (Finset.mem_singleton_self x)) c hSort)
  | const c =>
    cases u with
    | var x =>
      exact .select _ (domainProductRaw_hasHeading Γ C _)
        (variableConstant_wf name xs hName _ hVars x
          (Finset.mem_union_right _ (Finset.mem_singleton_self x)) c
          hSort.symm)
    | const d =>
      simpa only [RelCalc.Term.freeVars, Finset.empty_union,
        VariableContext.heading_empty] using
        (constantEqualityRaw_hasHeading (Γ := Γ) scratch c d hSort)

/-
Package equality at its computed variable context.

Requires the same reducing inputs as `equalityRaw`.
-/
private def equality (Γ : Schema Rel α ι)
    (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (scratch : α) (t u : RelCalc.Term ι δ) (hSort : t.sort = u.sort)
    (hVars : t.freeVars ∪ u.freeVars ⊆ xs.toFinset) : RAExpr Γ δ :=
  ⟨equalityRaw Γ C name xs scratch t u,
    VariableContext.heading name xs (t.freeVars ∪ u.freeVars),
    equalityRaw_hasHeading Γ C name xs hName scratch t u hSort hVars⟩

end RelCalc.AlgebraicAtoms

------------------------------------------------------------
-- Relation Argument Conditions
------------------------------------------------------------

namespace RelCalc.AlgebraicAtoms

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

/- Compare a schema column with its term's value. -/
private def argumentCondition (name : SortedVar ι → α)
    (p : α × RelCalc.Term ι δ) :
    Condition α ι δ :=
  match p.2 with
  | .var x => .equalAttrs p.1 (name x)
  | .const c => .equalConst p.1 ⟨c.sort, c.value⟩

/--
Conjoin the comparisons for every named argument.

API tags: `kernel-reducible`.
Requires reducing syntax and the supplied naming map.
-/
@[expose] public def argumentConditions (name : SortedVar ι → α) :
    List (α × RelCalc.Term ι δ) → Condition α ι δ
  | [] => .top
  | p :: ps => .conj
      (match p.2 with
      | .var x => .equalAttrs p.1 (name x)
      | .const c => .equalConst p.1 ⟨c.sort, c.value⟩)
      (argumentConditions name ps)

/- A conjunction is well formed if its components are. -/
omit [RelationNames Rel] in
private theorem argumentConditions_wf
    (name : SortedVar ι → α)
    (H : Heading α ι) (args : List (α × RelCalc.Term ι δ))
    (h : ∀ p ∈ args, (argumentCondition name p).WellFormed H) :
    (argumentConditions name args).WellFormed H := by
  induction args with
  | nil => exact Condition.wellFormed_top H
  | cons p ps ih =>
    exact (Condition.wellFormed_conj_iff _ _ _).mpr
      ⟨h p (List.mem_cons_self ..),
        ih (fun p hp => h p (List.mem_cons_of_mem _ hp))⟩

/- The supplied context avoids this relation's columns. -/
private def relation_contextCompatible (Γ : Schema Rel α ι)
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (X : Γ.relations) (hAvoid : ∀ x ∈ xs, name x ∉ Γ.attrs X) :
    Heading.Compatible (Γ.headingOf X)
      (VariableContext.heading name xs ys) where
  sort_eq := by
    intro a
    have hMem := Finset.mem_inter.mp a.property
    exact False.elim (Finset.disjoint_left.mp
      (VariableContext.heading_disjoint name xs (Γ.attrs X) hAvoid ys hys)
      hMem.2 hMem.1)

/- Typed arguments compare columns of the same sort. -/
private theorem argumentCondition_wf (Γ : Schema Rel α ι)
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (X : Γ.relations) (args : List (α × RelCalc.Term ι δ))
    (hAvoid : ∀ x ∈ xs, name x ∉ Γ.attrs X)
    (hVars : (RelCalc.RawFormula.rel X.val args).freeVars ⊆ xs.toFinset)
    (hSorts : ∀ a t, (a, t) ∈ args →
      ∃ ha : a ∈ Γ.attrs X, t.sort = Γ.sort X ⟨a, ha⟩)
    (p : α × RelCalc.Term ι δ) (hp : p ∈ args) :
    (argumentCondition name p).WellFormed
      ((Γ.headingOf X).join (VariableContext.heading name xs
        (RelCalc.RawFormula.rel X.val args).freeVars)) := by
  obtain ⟨ha, hSort⟩ := hSorts p.1 p.2 hp
  let K := VariableContext.heading name xs
    (RelCalc.RawFormula.rel X.val args).freeVars
  have hLeft : ((Γ.headingOf X).join K).lookup p.1 =
      some (Γ.sort X ⟨p.1, ha⟩) :=
    (Heading.lookup_join_of_mem_left _ _ ha).trans
      (Heading.lookup_of_mem _ _ ha)
  obtain ⟨haJoin, haSort⟩ := (Heading.lookup_eq_some_iff _ _ _).mp hLeft
  rcases p with ⟨a, t⟩
  cases t with
  | var x =>
    have hx : x ∈ (RelCalc.RawFormula.rel X.val args).freeVars :=
      RelCalc.RawFormula.term_freeVars_subset_rel X.val args hp
        (Finset.mem_singleton_self x)
    have hxMem : name x ∈ K.attrs :=
      VariableContext.name_mem_heading name xs _ hVars hx
    have hRight : ((Γ.headingOf X).join K).lookup
        (name x) = some x.sort :=
      (Heading.lookup_join_of_mem_right _ _
        (relation_contextCompatible Γ name xs _ hVars X hAvoid)
        hxMem).trans (VariableContext.heading_lookup name xs hName _ hVars hx)
    obtain ⟨hxJoin, hxSort⟩ := (Heading.lookup_eq_some_iff _ _ _).mp hRight
    apply (Condition.wellFormed_equalAttrs_iff _ _ _).mpr
    exact ⟨haJoin, hxJoin, haSort.trans (hSort.symm.trans hxSort.symm)⟩
  | const c =>
    apply (Condition.wellFormed_equalConst_iff _ _ _).mpr
    exact ⟨haJoin, haSort.trans hSort.symm⟩

end RelCalc.AlgebraicAtoms

------------------------------------------------------------
-- Raw Relation-Atom Compilation
------------------------------------------------------------

namespace RelCalc.AlgebraicAtoms

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

variable [LinearOrder Rel] [LinearOrder α]

/--
Join a named relation with the fixed variable domains,
compare its arguments, and project the variable columns.
Missing relations yield the empty context relation.

API tags: `kernel-reducible`.
Requires reducing syntax, metadata, equality, orders,
and the supplied naming map.
-/
@[expose] public def relationRaw (Γ : Schema Rel α ι) (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (X : Rel) (args : List (α × RelCalc.Term ι δ)) :
    RawRAExpr Rel α ι δ :=
  let H := VariableContext.heading name xs
    (RelCalc.RawFormula.rel X args).freeVars
  if X ∈ Γ.relations then
    .project H.attrs (.select (argumentConditions name args)
      (.join (.relation X) (domainProductRaw Γ C H)))
  else .empty H

/- A typed atom has exactly its variable heading. -/
private theorem relationRaw_hasHeading (Γ : Schema Rel α ι)
    (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (X : Rel) (args : List (α × RelCalc.Term ι δ))
    (hAvoid : ∀ Y : Γ.relations, Y.val = X →
      ∀ x ∈ xs, name x ∉ Γ.attrs Y)
    (hVars : (RelCalc.RawFormula.rel X args).freeVars ⊆ xs.toFinset)
    (h : (RelCalc.RawFormula.rel X args).WellFormed Γ) :
    (relationRaw Γ C name xs X args).HasHeading Γ
      (VariableContext.heading name xs
        (RelCalc.RawFormula.rel X args).freeVars) := by
  cases h with
  | rel X args _ _ hSorts =>
    have hAvoidX := hAvoid X rfl
    let K := VariableContext.heading name xs
      (RelCalc.RawFormula.rel X.val args).freeVars
    let hCompatible := relation_contextCompatible Γ name xs _
      hVars X hAvoidX
    have hCondition : (argumentConditions name args).WellFormed
        ((Γ.headingOf X).join K) :=
      argumentConditions_wf name _ args
        (argumentCondition_wf Γ name xs hName X args hAvoidX
          hVars hSorts)
    have hResult := RawRAExpr.HasHeading.project K.attrs
      (.select (argumentConditions name args)
        (.join (.relation X.property)
          (domainProductRaw_hasHeading Γ C K) hCompatible) hCondition)
      (Heading.right_subset_join _ _)
    rw [Heading.project_join_right _ _ hCompatible] at hResult
    simpa only [relationRaw, if_pos X.property] using hResult

/-
Package a relation atom at its computed variable context.

Requires the same reducing inputs as `relationRaw`.
-/
private def relation (Γ : Schema Rel α ι)
    (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (X : Rel) (args : List (α × RelCalc.Term ι δ))
    (hAvoid : ∀ Y : Γ.relations, Y.val = X →
      ∀ x ∈ xs, name x ∉ Γ.attrs Y)
    (hVars : (RelCalc.RawFormula.rel X args).freeVars ⊆ xs.toFinset)
    (h : (RelCalc.RawFormula.rel X args).WellFormed Γ) : RAExpr Γ δ :=
  ⟨relationRaw Γ C name xs X args,
    VariableContext.heading name xs (RelCalc.RawFormula.rel X args).freeVars,
    relationRaw_hasHeading Γ C name xs hName X args hAvoid hVars h⟩

end RelCalc.AlgebraicAtoms

------------------------------------------------------------
-- Semantic Observation Support
------------------------------------------------------------

namespace RelCalc.AlgebraicAtoms

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Repackage an expression at an equal heading. -/
private def alignHeading (e : RAExpr Γ δ) (H : Heading α ι)
    (h : e.heading = H) : RAExpr Γ δ :=
  ⟨e.raw, H, h ▸ e.wf⟩

/- Repackaging preserves complete tuple observations. -/
private theorem mem_alignHeading (e : RAExpr Γ δ) (H : Heading α ι)
    (h : e.heading = H) (I : Instance Γ δ) (t : SortedTuple H δ) :
    t ∈ (alignHeading e H h).eval I ↔
      ∃ u ∈ e.eval I,
        ∀ a, SortedTuple.value? u a = SortedTuple.value? t a :=
  RAExpr.mem_mk_of_heading_eq e H h I t

/- A matched context reads each allocated variable. -/
omit [RelationNames Rel] in
private theorem contextValue
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (σ : Assignment δ)
    (v : SortedTuple (VariableContext.heading name xs ys) δ)
    (hMatches : VariableContext.OutputMatches
      (VariableContext.output name xs ys) σ v)
    {x : SortedVar ι} (hx : x ∈ ys) :
    SortedTuple.value? v (name x) =
      some ⟨x.sort, σ x⟩ :=
  (VariableContext.outputMatches_iff _ _ _).mp hMatches _ _
    ((VariableContext.mem_output _ _ _ _ _).mpr
    ⟨List.mem_toFinset.mp (hys hx), hx, rfl⟩)

end RelCalc.AlgebraicAtoms

------------------------------------------------------------
-- Equality Semantics
------------------------------------------------------------

namespace RelCalc.AlgebraicAtoms

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Variable comparisons read their assigned values. -/
omit [RelationNames Rel] in
private theorem variableEquality_sat
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (x y : SortedVar ι) (hx : x ∈ ys) (hy : y ∈ ys)
    (σ : Assignment δ)
    (v : SortedTuple (VariableContext.heading name xs ys) δ)
    (hMatches : VariableContext.OutputMatches
      (VariableContext.output name xs ys) σ v) :
    Condition.Sat (VariableContext.heading name xs ys)
      (.equalAttrs (name x) (name y))
      v ↔
        (⟨x.sort, σ x⟩ : DataValue δ) = ⟨y.sort, σ y⟩ := by
  have hxRead : SortedTuple.value? v (name x) =
      some ⟨x.sort, σ x⟩ := contextValue name xs ys hys σ v hMatches hx
  have hyRead : SortedTuple.value? v (name y) =
      some ⟨y.sort, σ y⟩ := contextValue name xs ys hys σ v hMatches hy
  rw [Condition.sat_equalAttrs_iff, hxRead, hyRead]
  simp only [Option.some.injEq]
  constructor
  · rintro ⟨v, hx, hy⟩
    exact hx.trans hy.symm
  · intro hEqual
    exact ⟨_, hEqual, rfl⟩

/- Variable/constant comparisons retain syntactic sorts. -/
omit [RelationNames Rel] in
private theorem variableConstant_sat
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (x : SortedVar ι) (hx : x ∈ ys) (c : DataValue δ)
    (σ : Assignment δ)
    (v : SortedTuple (VariableContext.heading name xs ys) δ)
    (hMatches : VariableContext.OutputMatches
      (VariableContext.output name xs ys) σ v) :
    Condition.Sat (VariableContext.heading name xs ys)
      (.equalConst (name x) ⟨c.sort, c.value⟩)
      v ↔
        (⟨x.sort, σ x⟩ : DataValue δ) = c := by
  have hRead : SortedTuple.value? v (name x) =
      some ⟨x.sort, σ x⟩ := contextValue name xs ys hys σ v hMatches hx
  rw [Condition.sat_equalConst_iff, hRead]
  constructor
  · exact Option.some.inj
  · exact congrArg some

variable [LinearOrder Rel] [LinearOrder α]

/- Selection adds its condition to the range guard. -/
private theorem mem_selectedContext (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (condition : Condition α ι δ)
    (hCondition : condition.WellFormed (VariableContext.heading name xs ys))
    (I : Instance Γ δ) (σ : Assignment δ)
    (v : SortedTuple (VariableContext.heading name xs ys) δ)
    (hMatches : VariableContext.OutputMatches
      (VariableContext.output name xs ys) σ v) :
    v ∈
        ((domainProduct Γ C
          (VariableContext.heading name xs ys)).select condition
            hCondition).eval I ↔
      (∀ x ∈ ys, σ x ∈ RelAlg.activeDomain C I x.sort) ∧
        condition.Sat (VariableContext.heading name xs ys)
          (v) := by
  rw [RAExpr.eval_select]
  exact (RelAlg.FinRelation.mem_select _ _ _).trans
    (and_congr (RelAlg.mem_contextProduct C name xs ys hys I σ v hMatches)
      Iff.rfl)

omit [LinearOrder Rel] [LinearOrder α] in
/- Closed equality produces a tuple exactly if true. -/
private theorem mem_constantEquality (a : α) (c d : DataValue δ)
    (hSort : c.sort = d.sort) (I : Instance Γ δ)
    (t : SortedTuple (Heading.empty : Heading α ι) δ) :
    t ∈ (constantEquality a c d hSort).eval I ↔ c = d := by
  let e := (RAExpr.singleton (Γ := Γ) a ⟨c.sort, c.value⟩).select
    (.equalConst a ⟨d.sort, d.value⟩) (constantEquality_condition a c d hSort)
  change t ∈ (alignHeading (e.project ∅ (Finset.empty_subset _))
    Heading.empty (Heading.project_empty e.heading)).eval I ↔ _
  rw [mem_alignHeading]
  constructor
  · rintro ⟨v, hv, _⟩
    rw [RAExpr.eval_project] at hv
    obtain ⟨u, hu, _⟩ := (RelAlg.FinRelation.mem_project _ _ _ v).mp hv
    rw [RAExpr.eval_select] at hu
    obtain ⟨hMem, hSat⟩ := (RelAlg.FinRelation.mem_select _ _ u).mp hu
    rw [RAExpr.eval_singleton] at hMem
    obtain rfl := Finset.mem_singleton.mp hMem
    have hValue := (Condition.sat_equalConst_iff _ _ _ _).mp hSat
    have hRead := SortedTuple.value?_of_mem (δ := δ)
      (H := Heading.singleton a c.sort) (fun _ => c.value) a
      (Finset.mem_singleton_self a)
    exact Option.some.inj (hRead.symm.trans hValue)
  · intro hEqual
    let u : SortedTuple (Heading.singleton a c.sort) δ := fun _ => c.value
    have hu : u ∈ e.eval I := by
      rw [RAExpr.eval_select]
      apply (RelAlg.FinRelation.mem_select _ _ _).mpr
      constructor
      · rw [RAExpr.eval_singleton]
        exact Finset.mem_singleton_self _
      · apply (Condition.sat_equalConst_iff _ _ _ _).mpr
        exact (SortedTuple.value?_of_mem (δ := δ) u a
          (Finset.mem_singleton_self a)).trans (congrArg some hEqual)
    refine ⟨RelAlg.Tuple.project u ∅ (Finset.empty_subset _), ?_, ?_⟩
    · rw [RAExpr.eval_project]
      exact (RelAlg.FinRelation.mem_project _ _ _ _).mpr ⟨u, hu, rfl⟩
    · intro b
      exact (SortedTuple.value?_of_not_mem (δ := δ) _ b
        (Finset.notMem_empty b)).trans
          (SortedTuple.value?_of_not_mem (δ := δ) t b
            (Finset.notMem_empty b)).symm

omit [LinearOrder Rel] [LinearOrder α] in
/- Context packaging preserves a closed equality result. -/
private theorem mem_constantEquality_context (a : α) (c d : DataValue δ)
    (hSort : c.sort = d.sort) (I : Instance Γ δ)
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (v : SortedTuple (VariableContext.heading name xs ∅) δ) :
    v ∈
        (alignHeading (constantEquality a c d hSort)
          (VariableContext.heading name xs ∅)
          (VariableContext.heading_empty name xs).symm).eval I ↔ c = d := by
  rw [mem_alignHeading]
  constructor
  · rintro ⟨t, ht, _⟩
    exact (mem_constantEquality a c d hSort I t).mp ht
  · intro hEqual
    refine ⟨(fun a => nomatch a),
      (mem_constantEquality a c d hSort I _).mpr hEqual, ?_⟩
    intro b
    have hb : b ∉ (VariableContext.heading name xs ∅).attrs := by
      rw [VariableContext.heading_attrs name xs ∅ (Finset.empty_subset _),
        Finset.image_empty]
      exact Finset.notMem_empty b
    exact (SortedTuple.value?_of_not_mem (δ := δ) _ b
      (Finset.notMem_empty b)).trans
        (SortedTuple.value?_of_not_mem (δ := δ) _ b hb).symm

end RelCalc.AlgebraicAtoms

------------------------------------------------------------
-- Equality Correctness Interface
------------------------------------------------------------

namespace RelCalc.AlgebraicAtoms

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

variable [LinearOrder Rel] [LinearOrder α]

/-
Algebraic equality agrees with guarded satisfaction in
the fixed active domains, including empty domains.
-/
private theorem mem_equality (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (scratch : α) (t u : RelCalc.Term ι δ) (hSort : t.sort = u.sort)
    (hVars : t.freeVars ∪ u.freeVars ⊆ xs.toFinset)
    (I : Instance Γ δ) (σ : Assignment δ)
    (v : SortedTuple
      (VariableContext.heading name xs (t.freeVars ∪ u.freeVars)) δ)
    (hMatches : VariableContext.OutputMatches
      (VariableContext.output name xs (t.freeVars ∪ u.freeVars)) σ v) :
    v ∈
        (equality Γ C name xs hName scratch
          t u hSort hVars).eval I ↔
      (RelCalc.RawFormula.eq t u).SatIn (RelAlg.activeDomain C I) I σ := by
  rw [RelCalc.RawFormula.satIn_iff, RelCalc.RawFormula.sat_eq]
  cases t with
  | var x =>
    cases u with
    | var y =>
      change v ∈
        ((domainProduct Γ C
          (VariableContext.heading name xs _)).select _
          (variableEquality_wf name xs hName _ hVars x y
            (Finset.mem_union_left _ (Finset.mem_singleton_self x))
            (Finset.mem_union_right _ (Finset.mem_singleton_self y))
            hSort)).eval I ↔ _
      rw [mem_selectedContext C name xs _ hVars _ _ I σ v hMatches]
      apply and_congr Iff.rfl
      simpa only [RelCalc.Term.value_var] using
        (variableEquality_sat name xs _ hVars x y
          (Finset.mem_union_left _ (Finset.mem_singleton_self x))
          (Finset.mem_union_right _ (Finset.mem_singleton_self y)) σ v hMatches)
    | const c =>
      change v ∈
        ((domainProduct Γ C
          (VariableContext.heading name xs _)).select _
          (variableConstant_wf name xs hName _ hVars x
            (Finset.mem_union_left _ (Finset.mem_singleton_self x))
            c hSort)).eval I ↔ _
      rw [mem_selectedContext C name xs _ hVars _ _ I σ v hMatches]
      apply and_congr Iff.rfl
      simpa only [RelCalc.Term.value_var, RelCalc.Term.value_const] using
        (variableConstant_sat name xs _ hVars x
          (Finset.mem_union_left _ (Finset.mem_singleton_self x))
          c σ v hMatches)
  | const c =>
    cases u with
    | var x =>
      change v ∈
        ((domainProduct Γ C
          (VariableContext.heading name xs _)).select _
          (variableConstant_wf name xs hName _ hVars x
            (Finset.mem_union_right _ (Finset.mem_singleton_self x))
            c hSort.symm)).eval I ↔ _
      rw [mem_selectedContext C name xs _ hVars _ _ I σ v hMatches]
      apply and_congr Iff.rfl
      simpa only [RelCalc.Term.value_var, RelCalc.Term.value_const,
        eq_comm] using
        (variableConstant_sat name xs _ hVars x
          (Finset.mem_union_right _ (Finset.mem_singleton_self x))
          c σ v hMatches)
    | const d =>
      simp only [equality, equalityRaw, RelCalc.RawFormula.freeVars,
        RelCalc.Term.freeVars, Finset.empty_union, RelCalc.Term.value_const]
      change v ∈
        (alignHeading (constantEquality scratch c d hSort)
          (VariableContext.heading name xs ∅)
          (VariableContext.heading_empty name xs).symm).eval I ↔
        (∀ x ∈ (∅ : Finset (SortedVar ι)),
          σ x ∈ RelAlg.activeDomain C I x.sort) ∧ c = d
      simp only [Finset.notMem_empty, false_implies, implies_true, true_and]
      exact mem_constantEquality_context scratch c d hSort I name xs v

end RelCalc.AlgebraicAtoms

------------------------------------------------------------
-- Relation Argument Semantics
------------------------------------------------------------

namespace RelCalc.AlgebraicAtoms

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Conjoining argument tests requires each listed test. -/
omit [RelationNames Rel] in
private theorem argumentConditions_sat
    (name : SortedVar ι → α)
    (args : List (α × RelCalc.Term ι δ)) (H : Heading α ι)
    (t : SortedTuple H δ) :
    (argumentConditions name args).Sat H t ↔
      ∀ p ∈ args, (argumentCondition name p).Sat H t := by
  induction args with
  | nil =>
    constructor
    · intro _ p hp
      cases hp
    · intro _
      exact Condition.sat_top H t
  | cons p ps ih =>
    rw [argumentConditions, Condition.sat_conj_iff, ih]
    constructor
    · rintro ⟨hHead, hTail⟩ r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hHead
      · exact hTail r hr
    · intro h
      exact ⟨h p (List.mem_cons_self ..),
        fun r hr => h r (List.mem_cons_of_mem _ hr)⟩

/- Disjoint context columns agree with any schema tuple. -/
private theorem relation_contextAgree
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (X : Γ.relations) (hAvoid : ∀ x ∈ xs, name x ∉ Γ.attrs X)
    (t : SortedTuple (Γ.headingOf X) δ)
    (u : SortedTuple (VariableContext.heading name xs ys) δ) :
    RelAlg.Tuple.Agree
      (relation_contextCompatible Γ name xs ys hys X hAvoid) t u := by
  apply (RelAlg.Tuple.agree_iff _ _ _).mpr
  intro a ha hb
  exact False.elim (Finset.disjoint_left.mp
    (VariableContext.heading_disjoint name xs (Γ.attrs X) hAvoid ys hys)
    hb ha)

/- An argument comparison reads its term's tagged value. -/
private theorem argumentCondition_merge_sat
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (X : Γ.relations) (hAvoid : ∀ x ∈ xs, name x ∉ Γ.attrs X)
    (t : SortedTuple (Γ.headingOf X) δ) (σ : Assignment δ)
    (v : SortedTuple (VariableContext.heading name xs ys) δ)
    (hMatches : VariableContext.OutputMatches
      (VariableContext.output name xs ys) σ v)
    (a : α) (u : RelCalc.Term ι δ) (ha : a ∈ Γ.attrs X)
    (hu : u.freeVars ⊆ ys) :
    (argumentCondition name (a, u)).Sat
        ((Γ.headingOf X).join (VariableContext.heading name xs ys))
        (RelAlg.Tuple.merge t v) ↔
      u.value σ = (⟨Γ.sort X ⟨a, ha⟩, t ⟨a, ha⟩⟩ : DataValue δ) := by
  have hLeft := (RelAlg.Tuple.value?_merge_left (δ := δ) t
    v ha).trans
      (SortedTuple.value?_of_mem (δ := δ) t a ha)
  cases u with
  | var x =>
    have hx := hu (Finset.mem_singleton_self x)
    have hNot : name x ∉ Γ.attrs X :=
      hAvoid x (List.mem_toFinset.mp (hys hx))
    have hRight := (RelAlg.Tuple.value?_merge_of_not_mem_left (δ := δ) t
      v hNot).trans
        (contextValue name xs ys hys σ v hMatches hx)
    rw [argumentCondition, Condition.sat_equalAttrs_iff, hLeft, hRight,
      RelCalc.Term.value_var]
    simp only [Option.some.injEq]
    constructor
    · rintro ⟨v, hCell, hValue⟩
      exact hValue.trans hCell.symm
    · intro h
      exact ⟨_, rfl, h⟩
  | const c =>
    rw [argumentCondition, Condition.sat_equalConst_iff, hLeft,
      RelCalc.Term.value_const]
    constructor
    · intro h
      exact (Option.some.inj h).symm
    · intro h
      exact congrArg some h.symm

/- Named comparisons express all relation arguments. -/
private theorem argumentConditions_merge_sat
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (X : Γ.relations)
    (args : List (α × RelCalc.Term ι δ))
    (hAvoid : ∀ x ∈ xs, name x ∉ Γ.attrs X)
    (hVars : (RelCalc.RawFormula.rel X.val args).freeVars ⊆ xs.toFinset)
    (hSorts : ∀ a u, (a, u) ∈ args →
      ∃ ha : a ∈ Γ.attrs X, u.sort = Γ.sort X ⟨a, ha⟩)
    (t : SortedTuple (Γ.headingOf X) δ) (σ : Assignment δ)
    (v : SortedTuple (VariableContext.heading name xs
      (RelCalc.RawFormula.rel X.val args).freeVars) δ)
    (hMatches : VariableContext.OutputMatches (VariableContext.output name xs
      (RelCalc.RawFormula.rel X.val args).freeVars) σ v) :
    (argumentConditions name args).Sat
        ((Γ.headingOf X).join (VariableContext.heading name xs
          (RelCalc.RawFormula.rel X.val args).freeVars))
        (RelAlg.Tuple.merge t v) ↔
      ∀ a u, (a, u) ∈ args → ∃ ha : a ∈ Γ.attrs X,
        u.value σ = (⟨Γ.sort X ⟨a, ha⟩, t ⟨a, ha⟩⟩ : DataValue δ) := by
  rw [argumentConditions_sat]
  constructor
  · intro h a u hu
    obtain ⟨ha, _⟩ := hSorts a u hu
    exact ⟨ha, (argumentCondition_merge_sat name xs _ hVars X hAvoid
      t σ v hMatches a u ha
      (RelCalc.RawFormula.term_freeVars_subset_rel X.val args hu)).mp
        (h (a, u) hu)⟩
  · intro h p hp
    obtain ⟨ha, hValue⟩ := h p.1 p.2 hp
    exact (argumentCondition_merge_sat name xs _ hVars X hAvoid
      t σ v hMatches p.1 p.2 ha
      (RelCalc.RawFormula.term_freeVars_subset_rel X.val args hp)).mpr hValue

end RelCalc.AlgebraicAtoms

------------------------------------------------------------
-- Relation-Atom Correctness
------------------------------------------------------------

namespace RelCalc.AlgebraicAtoms

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Projecting a merge recovers the right observations. -/
omit [RelationNames Rel] in
private theorem project_merge_values {H K : Heading α ι}
    (hCompatible : Heading.Compatible H K)
    (t : SortedTuple H δ) (u : SortedTuple K δ)
    (hAgree : RelAlg.Tuple.Agree hCompatible t u) (a : α) :
    SortedTuple.value? (RelAlg.Tuple.project (RelAlg.Tuple.merge t u)
      K.attrs (Heading.right_subset_join H K)) a = SortedTuple.value? u a := by
  have hProject : SortedTuple.value?
      (RelAlg.Tuple.project (RelAlg.Tuple.merge t u) K.attrs
        (Heading.right_subset_join H K)) a =
      if a ∈ K.attrs then SortedTuple.value? (RelAlg.Tuple.merge t u) a
      else none := RelAlg.Tuple.value?_project _ _ _ _
  rw [hProject]
  by_cases ha : a ∈ K.attrs
  · rw [if_pos ha]
    exact RelAlg.Tuple.value?_merge_right (δ := δ) hCompatible t u hAgree ha
  · rw [if_neg ha]
    exact (SortedTuple.value?_of_not_mem (δ := δ) u a ha).symm

variable [LinearOrder Rel] [LinearOrder α]

/-
Algebraic relation atoms agree with guarded satisfaction
in the fixed active domains. Repeated variable
arguments share a column; constants retain their sorts.
-/
private theorem mem_relation (C : List (DataValue δ))
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (X : Rel) (args : List (α × RelCalc.Term ι δ))
    (hAvoid : ∀ Y : Γ.relations, Y.val = X →
      ∀ x ∈ xs, name x ∉ Γ.attrs Y)
    (hVars : (RelCalc.RawFormula.rel X args).freeVars ⊆ xs.toFinset)
    (h : (RelCalc.RawFormula.rel X args).WellFormed Γ)
    (I : Instance Γ δ) (σ : Assignment δ)
    (v : SortedTuple (VariableContext.heading name xs
      (RelCalc.RawFormula.rel X args).freeVars) δ)
    (hMatches : VariableContext.OutputMatches (VariableContext.output name xs
      (RelCalc.RawFormula.rel X args).freeVars) σ v) :
    v ∈
        (relation Γ C name xs hName
          X args hAvoid hVars h).eval I ↔
      (RelCalc.RawFormula.rel X args).SatIn (RelAlg.activeDomain C I) I σ := by
  cases h with
  | rel X args hDistinct hAttrs hSorts =>
    have hAvoidX := hAvoid X rfl
    let ys := (RelCalc.RawFormula.rel X.val args).freeVars
    let K := VariableContext.heading name xs ys
    let hCompatible := relation_contextCompatible Γ name xs ys
      hVars X hAvoidX
    let box := domainProduct Γ C K
    let joined := (RAExpr.relation X).join box hCompatible
    have hCondition : (argumentConditions name args).WellFormed
        ((Γ.headingOf X).join K) :=
      argumentConditions_wf name _ args
        (argumentCondition_wf Γ name xs hName X args hAvoidX
          hVars hSorts)
    let selected := joined.select (argumentConditions name args)
      hCondition
    have hExpr : relation Γ C name xs hName
        X.val args hAvoid hVars
        (.rel X args hDistinct hAttrs hSorts) =
      alignHeading (selected.project K.attrs (Heading.right_subset_join _ _)) K
        (Heading.project_join_right _ _ hCompatible) := by
      apply RAExpr.ext
      change relationRaw Γ C name xs
        X.val args = _
      simp only [relationRaw, if_pos X.property]
      rfl
    have hResults := congrArg (fun e : RAExpr Γ δ =>
      (⟨e.heading, e.eval I⟩ : Σ H, SortedRelation H δ)) hExpr
    have hResult := eq_of_heq (Sigma.mk.inj hResults).2
    rw [hResult]
    refine (mem_alignHeading
      (selected.project K.attrs (Heading.right_subset_join _ _))
      K (Heading.project_join_right _ _ hCompatible) I
      (v)).trans ?_
    rw [RelCalc.RawFormula.satIn_iff, RelCalc.RawFormula.sat_rel]
    constructor
    · rintro ⟨projected, hv, hValues⟩
      rw [RAExpr.eval_project] at hv
      obtain ⟨w, hw, rfl⟩ :=
        (RelAlg.FinRelation.mem_project (selected.eval I) K.attrs
          (Heading.right_subset_join _ _) projected).mp hv
      rw [RAExpr.eval_select] at hw
      obtain ⟨hJoin, hSat⟩ := (RelAlg.FinRelation.mem_select _ _ w).mp hw
      rw [RAExpr.eval_join] at hJoin
      obtain ⟨t, ht, u, hu, hAgree, rfl⟩ :=
        (RelAlg.FinRelation.mem_naturalJoin _ _ _ w).mp hJoin
      have hContext : u = v := by
        apply SortedTuple.eq_of_value?_eq
        intro a
        exact (project_merge_values hCompatible t u hAgree a).symm.trans
          (hValues a)
      subst u
      have hRange := (RelAlg.mem_contextProduct C name xs ys
        hVars I σ v hMatches).mp hu
      have hArgs := (argumentConditions_merge_sat name xs X args hAvoidX
        hVars hSorts t σ v hMatches).mp hSat
      rw [RAExpr.eval_relation] at ht
      exact ⟨hRange, X, rfl, t, ht, hArgs⟩
    · rintro ⟨hRange, Y, hName, t, ht, hArgs⟩
      have hYX : Y = X := Subtype.ext hName
      subst Y
      let u := v
      have hu : u ∈ box.eval I :=
        (RelAlg.mem_contextProduct C name xs ys hVars I σ v hMatches).mpr
          hRange
      have hAgree := relation_contextAgree name xs ys hVars X hAvoidX t u
      have hJoin : RelAlg.Tuple.merge t u ∈ joined.eval I := by
        rw [RAExpr.eval_join]
        apply (RelAlg.FinRelation.mem_naturalJoin _ _ _ _).mpr
        exact ⟨t, (RAExpr.eval_relation X I).symm ▸ ht, u, hu, hAgree, rfl⟩
      have hSelected : RelAlg.Tuple.merge t u ∈ selected.eval I := by
        rw [RAExpr.eval_select]
        apply (RelAlg.FinRelation.mem_select _ _ _).mpr
        exact ⟨hJoin, (argumentConditions_merge_sat name xs X args hAvoidX
          hVars hSorts t σ v hMatches).mpr hArgs⟩
      refine ⟨RelAlg.Tuple.project (RelAlg.Tuple.merge t u) K.attrs
        (Heading.right_subset_join _ _), ?_, ?_⟩
      · rw [RAExpr.eval_project]
        exact (RelAlg.FinRelation.mem_project _ _ _ _).mpr
          ⟨_, hSelected, rfl⟩
      · exact project_merge_values hCompatible t u hAgree

end RelCalc.AlgebraicAtoms

------------------------------------------------------------
-- Whole-Query Domains
------------------------------------------------------------

namespace RelCalc.Query

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ] {Γ : Schema Rel α ι}

/-- Algebra and query domains agree at every sort. -/
public theorem activeDomain_eq_adom (q : Query Γ δ) (I : Instance Γ δ) :
    RelAlg.activeDomain q.raw.body.constants I = q.adom I := by
  funext s
  apply Set.ext
  intro d
  exact (RelAlg.mem_activeDomain q.raw.body.constants I s d).trans
    (q.mem_adom I s d).symm

variable [LinearOrder Rel] [LinearOrder α]

/- A unary query domain retains precisely its values. -/
private theorem mem_unaryDomain (q : Query Γ δ) (a : α) (s : ι)
    (I : Instance Γ δ) (t : SortedTuple (Heading.singleton a s) δ) :
    t ∈ (RelAlg.unaryDomain Γ q.raw.body.constants a s).eval I ↔
      t ⟨a, Finset.mem_singleton_self a⟩ ∈ q.adom I s := by
  rw [RelAlg.mem_unaryDomain_activeDomain, q.activeDomain_eq_adom I]

/- Query-domain products guard every heading column. -/
private theorem mem_domainProduct (q : Query Γ δ) (H : Heading α ι)
    (I : Instance Γ δ) (t : SortedTuple H δ) :
    t ∈ (RelAlg.domainProduct Γ q.raw.body.constants H).eval I ↔
      ∀ b : H.attrs, t b ∈ q.adom I (H.sort b) := by
  rw [RelAlg.mem_domainProduct_activeDomain, q.activeDomain_eq_adom I]

end RelCalc.Query

------------------------------------------------------------
-- Query Context Guards
------------------------------------------------------------

namespace RelCalc.Query

open VariableContext

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} [Interpretation δ] {Γ : Schema Rel α ι}

/- Matching context tuples have exactly the range guard. -/
private theorem mem_contextProduct (q : Query Γ δ)
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (I : Instance Γ δ) (σ : Assignment δ)
    (t : SortedTuple (VariableContext.heading name xs ys) δ)
    (hMatches : OutputMatches (VariableContext.output name xs ys) σ t) :
    t ∈ (RelAlg.domainProduct Γ q.raw.body.constants
      (VariableContext.heading name xs ys)).eval I ↔
      ∀ x ∈ ys, σ x ∈ q.adom I x.sort := by
  rw [RelAlg.mem_contextProduct _ name xs ys hys I σ t hMatches,
    q.activeDomain_eq_adom I]

/- Query padding requires every target variable's guard. -/
private theorem mem_contextPad (q : Query Γ δ)
    (name : SortedVar ι → α) (xs : List (SortedVar ι))
    (hName : ∀ {x y}, x ∈ xs → y ∈ xs → name x = name y → x = y)
    (ys zs : Finset (SortedVar ι))
    (hSubset : ys ⊆ zs) (hAllocated : zs ⊆ xs.toFinset)
    (e : RelAlg.RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (VariableContext.heading name xs ys))
    (I : Instance Γ δ) (σ : Assignment δ)
    (t : SortedTuple (VariableContext.heading name xs ys) δ)
    (u : SortedTuple (VariableContext.heading name xs zs) δ)
    (hLeft : OutputMatches (VariableContext.output name xs ys) σ t)
    (hRight : OutputMatches (VariableContext.output name xs zs) σ u) :
    u ∈ (RelAlg.pad q.raw.body.constants
      ⟨e, VariableContext.heading name xs ys, h⟩
      (VariableContext.heading name xs zs)
      (heading_compatible name xs hName ys zs
        (hSubset.trans hAllocated) hAllocated)
      (heading_attrs_mono name xs ys zs hSubset)).eval I ↔
      (∀ x ∈ zs, σ x ∈ q.adom I x.sort) ∧
        t ∈ (⟨e, VariableContext.heading name xs ys, h⟩ :
          RelAlg.RAExpr Γ δ).eval I := by
  rw [RelAlg.mem_contextPad _ name xs hName ys zs hSubset hAllocated
    e h I σ t u hLeft hRight, q.activeDomain_eq_adom I]

end RelCalc.Query

------------------------------------------------------------
-- Compiler Allocation Policy
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

variable {Rel α ι : Type} {δ : ι → Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]

/--
Reserve every schema and raw-output attribute.

API tags: `kernel-reducible`.
Requires reducing metadata, syntax, orders, and equality.
-/
@[expose] public def reservedAttributes (Γ : Schema Rel α ι)
    (q : RawQuery Rel α ι δ) : Finset α :=
  ((Schema.columns Γ).map fun p => p.2.val).toFinset ∪
    (q.output.map Prod.fst).toFinset

/- Fresh allocation avoids every stored column name. -/
private theorem schema_subset_reservedAttributes (Γ : Schema Rel α ι)
    (q : RawQuery Rel α ι δ) (X : Γ.relations) :
    Γ.attrs X ⊆ reservedAttributes Γ q := by
  intro a ha
  apply Finset.mem_union_left
  apply List.mem_toFinset.mpr
  exact List.mem_map.mpr ⟨⟨X, ⟨a, ha⟩⟩,
    Schema.mem_columns Γ X ⟨a, ha⟩, rfl⟩

/- Malformed raw outputs still reserve their columns. -/
private theorem output_subset_reservedAttributes (Γ : Schema Rel α ι)
    (q : RawQuery Rel α ι δ) :
    (q.output.map Prod.fst).toFinset ⊆ reservedAttributes Γ q :=
  Finset.subset_union_right

end RelCalc.ToRelAlg


------------------------------------------------------------
-- Context Inclusion And Combination
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

variable {α ι : Type} [Attributes α] [Sorts ι]

/- Enlarging the requested context retains every column. -/
private theorem contextHeading_attrs_mono (fresh : Finset α → α)
    (A : Finset α) (xs : List (SortedVar ι))
    (ys zs : Finset (SortedVar ι)) (h : ys ⊆ zs) :
    (heading (assign fresh A xs) xs ys).attrs ⊆
      (heading (assign fresh A xs) xs zs).attrs :=
  VariableContext.heading_attrs_mono (assign fresh A xs) xs ys zs h

/- Allocated contexts agree on every shared sort. -/
private abbrev contextHeading_compatible
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι))
    (ys zs : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset) (hzs : zs ⊆ xs.toFinset) :
    Heading.Compatible (heading (assign fresh A xs) xs ys)
      (heading (assign fresh A xs) xs zs) :=
  VariableContext.heading_compatible (assign fresh A xs) xs
    (assign_injective fresh hFresh A xs) ys zs hys hzs

end RelCalc.ToRelAlg


namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

variable [LinearOrder Rel] [LinearOrder α]


/- Padding has exactly the larger variable context. -/
private theorem padRaw_hasHeading {Γ : Schema Rel α ι}
    (C : List (DataValue δ))
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι)) (ys zs : Finset (SortedVar ι))
    (hSubset : ys ⊆ zs) (hAllocated : zs ⊆ xs.toFinset)
    {e : RawRAExpr Rel α ι δ}
    (h : e.HasHeading Γ (heading (assign fresh A xs) xs ys)) :
    (padRaw Γ C (heading (assign fresh A xs) xs zs) e).HasHeading Γ
      (heading (assign fresh A xs) xs zs) := by
  exact RelAlg.padRaw_hasHeading C
    (contextHeading_compatible fresh hFresh A xs ys zs
      (hSubset.trans hAllocated) hAllocated)
    (contextHeading_attrs_mono fresh A xs ys zs hSubset) h

/-
Package padding at its computed target context heading.
-/
private def pad {Γ : Schema Rel α ι}
    (C : List (DataValue δ))
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι)) (ys zs : Finset (SortedVar ι))
    (hSubset : ys ⊆ zs) (hAllocated : zs ⊆ xs.toFinset)
    (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading (assign fresh A xs) xs ys)) : RAExpr Γ δ :=
  RelAlg.pad C ⟨e, heading (assign fresh A xs) xs ys, h⟩
    (heading (assign fresh A xs) xs zs)
    (contextHeading_compatible fresh hFresh A xs ys zs
      (hSubset.trans hAllocated) hAllocated)
    (contextHeading_attrs_mono fresh A xs ys zs hSubset)

end RelCalc.ToRelAlg


------------------------------------------------------------
-- Padding Membership
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

variable [LinearOrder Rel] [LinearOrder α]

/- Matching context tuples have exactly the range guard. -/
private theorem mem_contextProduct_adom (q : RelCalc.Query Γ δ)
    (fresh : Finset α → α) (A : Finset α)
    (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset) (I : Instance Γ δ)
    (σ : Assignment δ)
    (t : SortedTuple (heading (assign fresh A xs) xs ys) δ)
    (hMatches : OutputMatches (output (assign fresh A xs) xs ys) σ t) :
    t ∈ (domainProduct Γ q.raw.body.constants
      (heading (assign fresh A xs) xs ys)).eval I ↔
      ∀ x ∈ ys, σ x ∈ q.adom I x.sort :=
  q.mem_contextProduct (assign fresh A xs) xs ys hys I σ t
    hMatches

/-
Whole-query padding adds exactly the target range guard.
Every target variable remains required, even if unused.
-/
private theorem mem_pad_adom (q : RelCalc.Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι))
    (ys zs : Finset (SortedVar ι))
    (hSubset : ys ⊆ zs) (hAllocated : zs ⊆ xs.toFinset)
    (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading (assign fresh A xs) xs ys))
    (I : Instance Γ δ) (σ : Assignment δ)
    (t : SortedTuple (heading (assign fresh A xs) xs ys) δ)
    (u : SortedTuple (heading (assign fresh A xs) xs zs) δ)
    (hLeft : OutputMatches (output (assign fresh A xs) xs ys) σ t)
    (hRight : OutputMatches (output (assign fresh A xs) xs zs) σ u) :
    u ∈ (pad q.raw.body.constants fresh hFresh A xs ys zs
      hSubset hAllocated e h).eval I ↔
      (∀ x ∈ zs, σ x ∈ q.adom I x.sort) ∧
        t ∈ (⟨e, heading (assign fresh A xs) xs ys, h⟩ : RAExpr Γ δ).eval I :=
  q.mem_contextPad (assign fresh A xs) xs
    (fun hx hy hEq => assign_injective fresh hFresh A xs hx hy hEq)
    ys zs hSubset hAllocated e h I σ t u
    hLeft
    hRight

end RelCalc.ToRelAlg


namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}
variable [LinearOrder Rel] [LinearOrder α]

/- Equality compilation preserves its variable heading. -/
private theorem equalityRaw_hasHeading (Γ : Schema Rel α ι)
    (C : List (DataValue δ))
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι))
    (t u : RelCalc.Term ι δ) (hSort : t.sort = u.sort)
    (hVars : t.freeVars ∪ u.freeVars ⊆ xs.toFinset) :
    (AlgebraicAtoms.equalityRaw Γ C
      (assign fresh A xs) xs (fresh ∅) t u).HasHeading Γ
      (heading (assign fresh A xs) xs (t.freeVars ∪ u.freeVars)) :=
  AlgebraicAtoms.equalityRaw_hasHeading Γ C (assign fresh A xs) xs
    (assign_injective fresh hFresh A xs) (fresh ∅) t u hSort hVars

/-
Package equality at its computed variable context.
-/
private def equality (Γ : Schema Rel α ι)
    (C : List (DataValue δ))
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι))
    (t u : RelCalc.Term ι δ) (hSort : t.sort = u.sort)
    (hVars : t.freeVars ∪ u.freeVars ⊆ xs.toFinset) : RAExpr Γ δ :=
  AlgebraicAtoms.equality Γ C (assign fresh A xs) xs
    (assign_injective fresh hFresh A xs) (fresh ∅) t u hSort hVars

/- A typed atom has exactly its variable heading. -/
private theorem relationRaw_hasHeading (Γ : Schema Rel α ι)
    (C : List (DataValue δ))
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι))
    (hReserved : ∀ X : Γ.relations, Γ.attrs X ⊆ A)
    (name : Rel) (args : List (α × RelCalc.Term ι δ))
    (hVars : (RelCalc.RawFormula.rel name args).freeVars ⊆ xs.toFinset)
    (h : (RelCalc.RawFormula.rel name args).WellFormed Γ) :
    (AlgebraicAtoms.relationRaw Γ C
      (assign fresh A xs) xs name args).HasHeading Γ
      (heading (assign fresh A xs) xs
        (RelCalc.RawFormula.rel name args).freeVars) :=
  AlgebraicAtoms.relationRaw_hasHeading Γ C (assign fresh A xs) xs
    (assign_injective fresh hFresh A xs) name args
    (fun Y _ _ hx hMem =>
      assign_not_mem fresh hFresh A xs hx (hReserved Y hMem)) hVars h

/-
Package a relation atom at its computed variable context.
-/
private def relation (Γ : Schema Rel α ι)
    (C : List (DataValue δ))
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι))
    (hReserved : ∀ X : Γ.relations, Γ.attrs X ⊆ A)
    (name : Rel) (args : List (α × RelCalc.Term ι δ))
    (hVars : (RelCalc.RawFormula.rel name args).freeVars ⊆ xs.toFinset)
    (h : (RelCalc.RawFormula.rel name args).WellFormed Γ) : RAExpr Γ δ :=
  AlgebraicAtoms.relation Γ C (assign fresh A xs) xs
    (assign_injective fresh hFresh A xs) name args
    (fun Y _ _ hx hMem =>
      assign_not_mem fresh hFresh A xs hx (hReserved Y hMem)) hVars h

variable {Γ : Schema Rel α ι} [Interpretation δ]

/-
Compiled equality agrees with guarded satisfaction in the
fixed whole-query active domains, including empty domains.
-/
private theorem mem_equality_adom (q : RelCalc.Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι))
    (t u : RelCalc.Term ι δ) (hSort : t.sort = u.sort)
    (hVars : t.freeVars ∪ u.freeVars ⊆ xs.toFinset)
    (I : Instance Γ δ) (σ : Assignment δ)
    (v : SortedTuple
      (heading (assign fresh A xs) xs (t.freeVars ∪ u.freeVars)) δ)
    (hMatches : VariableContext.OutputMatches
      (output (assign fresh A xs) xs (t.freeVars ∪ u.freeVars)) σ v) :
    v ∈
        (equality Γ q.raw.body.constants fresh hFresh A xs
          t u hSort hVars).eval I ↔
      (RelCalc.RawFormula.eq t u).SatIn (q.adom I) I σ := by
  simpa only [q.activeDomain_eq_adom I] using
    (AlgebraicAtoms.mem_equality q.raw.body.constants
      (assign fresh A xs) xs
      (assign_injective fresh hFresh A xs) (fresh ∅) t u hSort hVars I σ v
      hMatches)

/-
Compiled relation atoms agree with guarded satisfaction
in the fixed whole-query active domains. Repeated variable
arguments share a column; constants retain their sorts.
-/
private theorem mem_relation_adom (q : RelCalc.Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι))
    (hReserved : ∀ X : Γ.relations, Γ.attrs X ⊆ A)
    (name : Rel) (args : List (α × RelCalc.Term ι δ))
    (hVars : (RelCalc.RawFormula.rel name args).freeVars ⊆ xs.toFinset)
    (h : (RelCalc.RawFormula.rel name args).WellFormed Γ)
    (I : Instance Γ δ) (σ : Assignment δ)
    (v : SortedTuple (heading (assign fresh A xs) xs
      (RelCalc.RawFormula.rel name args).freeVars) δ)
    (hMatches : VariableContext.OutputMatches (output (assign fresh A xs) xs
      (RelCalc.RawFormula.rel name args).freeVars) σ v) :
    v ∈
        (relation Γ q.raw.body.constants fresh hFresh A xs
          hReserved name args hVars h).eval I ↔
      (RelCalc.RawFormula.rel name args).SatIn (q.adom I) I σ := by
  simpa only [q.activeDomain_eq_adom I] using
    (AlgebraicAtoms.mem_relation q.raw.body.constants
      (assign fresh A xs) xs
      (assign_injective fresh hFresh A xs) name args
      (fun Y _ _ hx hMem =>
        assign_not_mem fresh hFresh A xs hx (hReserved Y hMem))
      hVars h I σ v
      hMatches)

end RelCalc.ToRelAlg


------------------------------------------------------------
-- Raw Formula Compilation
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type}

/--
Compile a formula at its free-variable context.
All recursive calls retain the supplied constant list.

API tags: `kernel-reducible`.
Requires reducing syntax, schema metadata, identifier
orders and equality, and the supplied fresh operation.
-/
@[expose] public def compileFormula (Γ : Schema Rel α ι)
    (C : List (DataValue δ)) (fresh : Finset α → α)
    (A : Finset α) (xs : List (SortedVar ι)) :
    RelCalc.RawFormula Rel α ι δ → RawRAExpr Rel α ι δ
  | .top => domainProductRaw Γ C (heading (assign fresh A xs) xs ∅)
  | .bot => .empty (heading (assign fresh A xs) xs ∅)
  | .eq t u => AlgebraicAtoms.equalityRaw Γ C
      (assign fresh A xs) xs (fresh ∅) t u
  | .rel name args => AlgebraicAtoms.relationRaw Γ C
      (assign fresh A xs) xs name args
  | .neg φ => .difference
      (domainProductRaw Γ C (heading (assign fresh A xs) xs φ.freeVars))
      (compileFormula Γ C fresh A xs φ)
  | .conj φ ψ =>
      let K := heading (assign fresh A xs) xs (φ.freeVars ∪ ψ.freeVars)
      .join (padRaw Γ C K (compileFormula Γ C fresh A xs φ))
        (padRaw Γ C K (compileFormula Γ C fresh A xs ψ))
  | .disj φ ψ =>
      let K := heading (assign fresh A xs) xs (φ.freeVars ∪ ψ.freeVars)
      .union (padRaw Γ C K (compileFormula Γ C fresh A xs φ))
        (padRaw Γ C K (compileFormula Γ C fresh A xs ψ))
  | .implies φ ψ =>
      let K := heading (assign fresh A xs) xs (φ.freeVars ∪ ψ.freeVars)
      .union (.difference (domainProductRaw Γ C K)
        (padRaw Γ C K (compileFormula Γ C fresh A xs φ)))
        (padRaw Γ C K (compileFormula Γ C fresh A xs ψ))
  | .exists x φ =>
      let K := heading (assign fresh A xs) xs (insert x φ.freeVars)
      .project (heading (assign fresh A xs) xs (φ.freeVars.erase x)).attrs
        (padRaw Γ C K (compileFormula Γ C fresh A xs φ))
  | .forall x φ =>
      let H := heading (assign fresh A xs) xs (φ.freeVars.erase x)
      let K := heading (assign fresh A xs) xs (insert x φ.freeVars)
      .difference (domainProductRaw Γ C H)
        (.project H.attrs (.difference (domainProductRaw Γ C K)
          (padRaw Γ C K (compileFormula Γ C fresh A xs φ))))

end RelCalc.ToRelAlg

------------------------------------------------------------
-- Context Typing Support
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

/- Joining a context with itself keeps that context. -/
private theorem join_context_hasHeading {Γ : Schema Rel α ι}
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    {e f : RawRAExpr Rel α ι δ}
    (he : e.HasHeading Γ (heading (assign fresh A xs) xs ys))
    (hf : f.HasHeading Γ (heading (assign fresh A xs) xs ys)) :
    (e.join f).HasHeading Γ (heading (assign fresh A xs) xs ys) :=
  RelAlg.join_context_hasHeading (assign fresh A xs) xs
    (assign_injective fresh hFresh A xs) ys hys he hf

/- Projecting a context keeps the selected variables. -/
private theorem project_context_hasHeading {Γ : Schema Rel α ι}
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι)) (ys zs : Finset (SortedVar ι))
    (hzs : zs ⊆ xs.toFinset) (hys : ys ⊆ zs)
    {e : RawRAExpr Rel α ι δ}
    (h : e.HasHeading Γ (heading (assign fresh A xs) xs zs)) :
    (RawRAExpr.project (heading (assign fresh A xs) xs ys).attrs e).HasHeading Γ
      (heading (assign fresh A xs) xs ys) :=
  RelAlg.project_context_hasHeading (assign fresh A xs) xs
    (assign_injective fresh hFresh A xs) ys zs hzs hys h

end RelCalc.ToRelAlg

------------------------------------------------------------
-- Formula Typing
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type}

/- Compilation preserves the exact free-variable heading. -/
private theorem compileFormula_hasHeading (Γ : Schema Rel α ι)
    (C : List (DataValue δ))
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι))
    (hReserved : ∀ X : Γ.relations, Γ.attrs X ⊆ A)
    {φ : RelCalc.RawFormula Rel α ι δ} (h : φ.WellFormed Γ) :
    φ.allVars ⊆ xs.toFinset →
      (compileFormula Γ C fresh A xs φ).HasHeading Γ
        (heading (assign fresh A xs) xs φ.freeVars) := by
  induction h with
  | @top Γ =>
    intro _
    exact domainProductRaw_hasHeading Γ C _
  | bot =>
    intro _
    exact .empty _
  | @eq Γ t u hSort =>
    intro hVars
    exact equalityRaw_hasHeading Γ C fresh hFresh A xs t u hSort hVars
  | @rel Γ X args hDistinct hAttrs hSorts =>
    intro hVars
    exact relationRaw_hasHeading Γ C fresh hFresh A xs hReserved X.val args
      hVars (.rel X args hDistinct hAttrs hSorts)
  | @neg Γ φ hφ ih =>
    intro hVars
    exact .difference (domainProductRaw_hasHeading Γ C _) (ih hReserved hVars)
  | @conj Γ φ ψ hφ hψ ihφ ihψ =>
    intro hVars
    have hφVars : φ.allVars ⊆ xs.toFinset :=
      Finset.subset_union_left.trans hVars
    have hψVars : ψ.allVars ⊆ xs.toFinset :=
      Finset.subset_union_right.trans hVars
    have hContext : φ.freeVars ∪ ψ.freeVars ⊆ xs.toFinset := Finset.union_subset
      (φ.freeVars_subset_allVars.trans hφVars)
      (ψ.freeVars_subset_allVars.trans hψVars)
    exact join_context_hasHeading fresh hFresh A xs _ hContext
      (padRaw_hasHeading C fresh hFresh A xs _ _ Finset.subset_union_left
        hContext (ihφ hReserved hφVars))
      (padRaw_hasHeading C fresh hFresh A xs _ _ Finset.subset_union_right
        hContext (ihψ hReserved hψVars))
  | @disj Γ φ ψ hφ hψ ihφ ihψ =>
    intro hVars
    have hφVars : φ.allVars ⊆ xs.toFinset :=
      Finset.subset_union_left.trans hVars
    have hψVars : ψ.allVars ⊆ xs.toFinset :=
      Finset.subset_union_right.trans hVars
    have hContext : φ.freeVars ∪ ψ.freeVars ⊆ xs.toFinset := Finset.union_subset
      (φ.freeVars_subset_allVars.trans hφVars)
      (ψ.freeVars_subset_allVars.trans hψVars)
    exact .union
      (padRaw_hasHeading C fresh hFresh A xs _ _ Finset.subset_union_left
        hContext (ihφ hReserved hφVars))
      (padRaw_hasHeading C fresh hFresh A xs _ _ Finset.subset_union_right
        hContext (ihψ hReserved hψVars))
  | @implies Γ φ ψ hφ hψ ihφ ihψ =>
    intro hVars
    have hφVars : φ.allVars ⊆ xs.toFinset :=
      Finset.subset_union_left.trans hVars
    have hψVars : ψ.allVars ⊆ xs.toFinset :=
      Finset.subset_union_right.trans hVars
    have hContext : φ.freeVars ∪ ψ.freeVars ⊆ xs.toFinset := Finset.union_subset
      (φ.freeVars_subset_allVars.trans hφVars)
      (ψ.freeVars_subset_allVars.trans hψVars)
    exact .union
      (.difference (domainProductRaw_hasHeading Γ C _)
        (padRaw_hasHeading C fresh hFresh A xs _ _ Finset.subset_union_left
          hContext (ihφ hReserved hφVars)))
      (padRaw_hasHeading C fresh hFresh A xs _ _ Finset.subset_union_right
        hContext (ihψ hReserved hψVars))
  | @«exists» Γ x φ hφ ih =>
    intro hVars
    have hφVars : φ.allVars ⊆ xs.toFinset :=
      (Finset.subset_insert _ _).trans hVars
    have hContext : insert x φ.freeVars ⊆ xs.toFinset :=
      (Finset.insert_subset_insert x φ.freeVars_subset_allVars).trans hVars
    exact project_context_hasHeading fresh hFresh A xs _ _ hContext
      ((Finset.erase_subset x φ.freeVars).trans (Finset.subset_insert x _))
      (padRaw_hasHeading C fresh hFresh A xs _ _ (Finset.subset_insert x _)
        hContext (ih hReserved hφVars))
  | @«forall» Γ x φ hφ ih =>
    intro hVars
    have hφVars : φ.allVars ⊆ xs.toFinset :=
      (Finset.subset_insert _ _).trans hVars
    have hContext : insert x φ.freeVars ⊆ xs.toFinset :=
      (Finset.insert_subset_insert x φ.freeVars_subset_allVars).trans hVars
    exact .difference (domainProductRaw_hasHeading Γ C _)
      (project_context_hasHeading fresh hFresh A xs _ _ hContext
        ((Finset.erase_subset x φ.freeVars).trans (Finset.subset_insert x _))
        (.difference (domainProductRaw_hasHeading Γ C _)
          (padRaw_hasHeading C fresh hFresh A xs _ _
            (Finset.subset_insert x _) hContext (ih hReserved hφVars))))

end RelCalc.ToRelAlg

------------------------------------------------------------
-- Assignment Observations
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg RelCalc

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/- Realize the compiler-allocated context as a tuple. -/
private abbrev contextTuple (fresh : Finset α → α) (A : Finset α)
    (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι))
    (σ : Assignment δ) : SortedTuple (heading (assign fresh A xs) xs ys) δ :=
  VariableContext.tuple (assign fresh A xs) xs ys σ

/- Every allocated column observes its assigned value. -/
private theorem contextTuple_matches
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι))
    (σ : Assignment δ) :
    VariableContext.OutputMatches (output (assign fresh A xs) xs ys) σ
      (contextTuple fresh A xs ys σ) :=
  by
  apply (VariableContext.outputMatches_iff _ _ _).mpr
  exact (VariableContext.outputMatches_iff _ _ _).mp
    (VariableContext.tuple_matches (assign fresh A xs) xs
      (assign_injective fresh hFresh A xs) ys σ)

/- A matching tuple equals the local proof witness. -/
private theorem contextTuple_eq_of_matches
    (fresh : Finset α → α) (A : Finset α)
    (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι))
    (σ : Assignment δ) (t : SortedTuple (heading (assign fresh A xs) xs ys) δ)
    (hMatches : VariableContext.OutputMatches
      (output (assign fresh A xs) xs ys) σ t) :
    contextTuple fresh A xs ys σ = t :=
  VariableContext.tuple_eq_of_matches (assign fresh A xs) xs ys σ t
    hMatches

end RelCalc.ToRelAlg

------------------------------------------------------------
-- Semantic Observation Support
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Domain products give exactly the variable range guard. -/
private theorem contextTuple_mem_product_adom (q : RelCalc.Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset) (I : Instance Γ δ)
    (σ : Assignment δ) :
    contextTuple fresh A xs ys σ ∈
        (domainProduct Γ q.raw.body.constants
          (heading (assign fresh A xs) xs ys)).eval I ↔
      ∀ x ∈ ys, σ x ∈ q.adom I x.sort :=
  mem_contextProduct_adom q fresh A xs ys hys I σ _
    (contextTuple_matches fresh hFresh A xs ys σ)

/- Shared padding semantics supplies context guards. -/
private theorem mem_contextPad_adom (q : RelCalc.Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι))
    (ys zs : Finset (SortedVar ι))
    (hSubset : ys ⊆ zs) (hAllocated : zs ⊆ xs.toFinset)
    (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading (assign fresh A xs) xs ys))
    (I : Instance Γ δ) (σ : Assignment δ) :
    contextTuple fresh A xs zs σ ∈
        (pad q.raw.body.constants fresh hFresh A xs ys zs
          hSubset hAllocated e h).eval I ↔
      (∀ x ∈ zs, σ x ∈ q.adom I x.sort) ∧
        contextTuple fresh A xs ys σ ∈
          (⟨e, heading (assign fresh A xs) xs ys, h⟩ : RAExpr Γ δ).eval I :=
  mem_pad_adom q fresh hFresh A xs ys zs hSubset hAllocated e h I σ _ _
    (contextTuple_matches fresh hFresh A xs ys σ)
    (contextTuple_matches fresh hFresh A xs zs σ)

/- Union membership means membership in either operand. -/
omit [LinearOrder Rel] [LinearOrder α] in
private theorem mem_raw_union (H : Heading α ι)
    (e f : RawRAExpr Rel α ι δ)
    (he : e.HasHeading Γ H) (hf : f.HasHeading Γ H)
    (I : Instance Γ δ) (t : SortedTuple H δ) :
    t ∈ (⟨.union e f, H, .union he hf⟩ : RAExpr Γ δ).eval I ↔
      t ∈ (⟨e, H, he⟩ : RAExpr Γ δ).eval I ∨
        t ∈ (⟨f, H, hf⟩ : RAExpr Γ δ).eval I :=
  RelAlg.mem_raw_union H e f he hf I t

/- Difference at one heading excludes the right operand. -/
omit [LinearOrder Rel] [LinearOrder α] in
private theorem mem_raw_difference (H : Heading α ι)
    (e f : RawRAExpr Rel α ι δ)
    (he : e.HasHeading Γ H) (hf : f.HasHeading Γ H)
    (I : Instance Γ δ) (t : SortedTuple H δ) :
    t ∈ (⟨.difference e f, H, .difference he hf⟩ : RAExpr Γ δ).eval I ↔
      t ∈ (⟨e, H, he⟩ : RAExpr Γ δ).eval I ∧
        t ∉ (⟨f, H, hf⟩ : RAExpr Γ δ).eval I :=
  RelAlg.mem_raw_difference H e f he hf I t

/- Joining one context means satisfying both operands. -/
omit [LinearOrder Rel] [LinearOrder α] in
private theorem mem_raw_contextJoin
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι)) (ys : Finset (SortedVar ι))
    (hys : ys ⊆ xs.toFinset)
    (e f : RawRAExpr Rel α ι δ)
    (he : e.HasHeading Γ (heading (assign fresh A xs) xs ys))
    (hf : f.HasHeading Γ (heading (assign fresh A xs) xs ys))
    (I : Instance Γ δ)
    (t : SortedTuple (heading (assign fresh A xs) xs ys) δ) :
    t ∈ (⟨.join e f, heading (assign fresh A xs) xs ys,
        join_context_hasHeading fresh hFresh A xs ys hys he hf⟩ :
          RAExpr Γ δ).eval I ↔
      t ∈ (⟨e, heading (assign fresh A xs) xs ys, he⟩ : RAExpr Γ δ).eval I ∧
        t ∈ (⟨f, heading (assign fresh A xs) xs ys, hf⟩ : RAExpr Γ δ).eval I :=
  RelAlg.mem_raw_contextJoin (assign fresh A xs) xs
    (assign_injective fresh hFresh A xs) ys hys e f he hf I t

end RelCalc.ToRelAlg

------------------------------------------------------------
-- Quantified Contexts
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- Bind a variable after padding its domain. -/
private def existsContext (C : List (DataValue δ))
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) (x : SortedVar ι)
    (hAllocated : insert x ys ⊆ xs.toFinset) (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading (assign fresh A xs) xs ys)) : RAExpr Γ δ :=
  ⟨RelAlg.existsContextRaw Γ C (assign fresh A xs) xs ys x e,
    heading (assign fresh A xs) xs (ys.erase x),
    RelAlg.existsContextRaw_hasHeading C (assign fresh A xs) xs
      (assign_injective fresh hFresh A xs) ys x hAllocated h⟩

variable [Interpretation δ]

/- Existential padding retains guards for unused binders. -/
private theorem mem_existsContext_adom (q : Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι)) (hxs : xs.Nodup)
    (ys : Finset (SortedVar ι)) (x : SortedVar ι)
    (hAllocated : insert x ys ⊆ xs.toFinset) (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading (assign fresh A xs) xs ys))
    (I : Instance Γ δ) (σ : Assignment δ) :
    contextTuple fresh A xs (ys.erase x) σ ∈
        (existsContext q.raw.body.constants fresh hFresh A xs ys x
          hAllocated e h).eval I ↔
      (∀ y ∈ ys.erase x, σ y ∈ q.adom I y.sort) ∧
        ∃ d ∈ q.adom I x.sort,
          contextTuple fresh A xs ys (σ.update x d) ∈
            (⟨e, heading (assign fresh A xs) xs ys, h⟩ : RAExpr Γ δ).eval I :=
  by
  simpa only [RelAlg.mem_activeDomain, RelCalc.Query.mem_adom] using
    RelAlg.mem_existsContext q.raw.body.constants (assign fresh A xs) xs
      (assign_injective fresh hFresh A xs) hxs ys x hAllocated e h I σ

end RelCalc.ToRelAlg

------------------------------------------------------------
-- Universal Context Semantics
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- Exclude the projections of all padded counterexamples. -/
private def forallContext (C : List (DataValue δ))
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) (x : SortedVar ι)
    (hAllocated : insert x ys ⊆ xs.toFinset) (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading (assign fresh A xs) xs ys)) : RAExpr Γ δ :=
  ⟨RelAlg.forallContextRaw Γ C (assign fresh A xs) xs ys x e,
    heading (assign fresh A xs) xs (ys.erase x),
    RelAlg.forallContextRaw_hasHeading C (assign fresh A xs) xs
      (assign_injective fresh hFresh A xs) ys x hAllocated h⟩

variable [Interpretation δ]

/- Universal padding excludes all counterexamples. -/
private theorem mem_forallContext_adom (q : Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι)) (hxs : xs.Nodup)
    (ys : Finset (SortedVar ι)) (x : SortedVar ι)
    (hAllocated : insert x ys ⊆ xs.toFinset) (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading (assign fresh A xs) xs ys))
    (I : Instance Γ δ) (σ : Assignment δ) :
    contextTuple fresh A xs (ys.erase x) σ ∈
        (forallContext q.raw.body.constants fresh hFresh A xs ys x
          hAllocated e h).eval I ↔
      (∀ y ∈ ys.erase x, σ y ∈ q.adom I y.sort) ∧
        ∀ d ∈ q.adom I x.sort,
          contextTuple fresh A xs ys (σ.update x d) ∈
            (⟨e, heading (assign fresh A xs) xs ys, h⟩ : RAExpr Γ δ).eval I :=
  by
  simpa only [RelAlg.mem_activeDomain, RelCalc.Query.mem_adom] using
    RelAlg.mem_forallContext q.raw.body.constants (assign fresh A xs) xs
      (assign_injective fresh hFresh A xs) hxs ys x hAllocated e h I σ

end RelCalc.ToRelAlg

------------------------------------------------------------
-- Guarded Satisfaction Support
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} [Interpretation δ] {Γ : Schema Rel α ι}

/- A larger context guard implies the formula's guard. -/
omit [LinearOrder Rel] [LinearOrder α] in
private theorem guarded_satIn_iff (φ : RawFormula Rel α ι δ)
    (ys : Finset (SortedVar ι)) (hSubset : φ.freeVars ⊆ ys)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ) (σ : Assignment δ) :
    ((∀ x ∈ ys, σ x ∈ Q x.sort) ∧ φ.SatIn Q I σ) ↔
      (∀ x ∈ ys, σ x ∈ Q x.sort) ∧ φ.Sat Q I σ :=
  φ.guarded_satIn_iff ys hSubset Q I σ

/- Updating the bound variable restores the body's guard. -/
omit [RelationNames Rel] [Attributes α] [Interpretation δ] in
private theorem range_update_of_erase
    (Q : (s : ι) → Set (δ s)) (ys : Finset (SortedVar ι))
    (x : SortedVar ι) (σ : Assignment δ) (d : δ x.sort)
    (hRange : ∀ y ∈ ys.erase x, σ y ∈ Q y.sort) (hd : d ∈ Q x.sort) :
    ∀ y ∈ ys, σ.update x d y ∈ Q y.sort :=
  _root_.Assignment.range_update_of_erase Q ys x σ d hRange hd

end RelCalc.ToRelAlg

------------------------------------------------------------
-- Formula Correctness
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} [Interpretation δ] {Γ : Schema Rel α ι}

/- Compilation realizes guarded truth in fixed domains. -/
private theorem compileFormula_correct (q : Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι)) (hxs : xs.Nodup)
    (hReserved : ∀ X : Γ.relations, Γ.attrs X ⊆ A) (I : Instance Γ δ) :
    ∀ (φ : RawFormula Rel α ι δ) (h : φ.WellFormed Γ)
      (hVars : φ.allVars ⊆ xs.toFinset) (σ : Assignment δ),
      contextTuple fresh A xs φ.freeVars σ ∈
          (⟨compileFormula Γ q.raw.body.constants fresh A xs φ,
            heading (assign fresh A xs) xs φ.freeVars,
            compileFormula_hasHeading Γ q.raw.body.constants
              fresh hFresh A xs hReserved h hVars⟩ : RAExpr Γ δ).eval I ↔
        φ.SatIn (q.adom I) I σ := by
  intro φ
  induction φ with
  | top =>
    intro h hVars σ
    refine (contextTuple_mem_product_adom q fresh hFresh A xs ∅
      (Finset.empty_subset _) I σ).trans ?_
    rw [RawFormula.satIn_iff, RawFormula.sat_top]
    exact ⟨fun hRange => ⟨hRange, True.intro⟩, fun hSat => hSat.1⟩
  | bot =>
    intro h hVars σ
    change contextTuple fresh A xs ∅ σ ∈ (RAExpr.empty _).eval I ↔ _
    rw [RAExpr.eval_empty, RawFormula.satIn_iff, RawFormula.sat_bot]
    rw [and_false]
    exact ⟨fun hMem => Finset.notMem_empty _ hMem, False.elim⟩
  | eq t u =>
    intro h hVars σ
    cases h with
    | eq _ _ hSort =>
      exact mem_equality_adom q fresh hFresh A xs t u hSort hVars I σ _
        (contextTuple_matches fresh hFresh A xs _ σ)
  | rel name args =>
    intro h hVars σ
    exact mem_relation_adom q fresh hFresh A xs hReserved name args hVars h
      I σ _ (contextTuple_matches fresh hFresh A xs _ σ)
  | neg φ ih =>
    intro h hVars σ
    cases h with
    | neg hφ =>
      have hFree := φ.freeVars_subset_allVars.trans hVars
      have hBody := compileFormula_hasHeading Γ q.raw.body.constants
        fresh hFresh A xs hReserved hφ hVars
      refine (mem_raw_difference _ _ _
        (domainProductRaw_hasHeading Γ q.raw.body.constants _)
        hBody I (contextTuple fresh A xs φ.freeVars σ)).trans ?_
      refine (and_congr
        (contextTuple_mem_product_adom q fresh hFresh A xs _ hFree I σ)
        (not_congr (ih hφ hVars σ))).trans ?_
      rw [RawFormula.satIn_iff, RawFormula.satIn_iff, RawFormula.sat_neg]
      constructor
      · rintro ⟨hRange, hNo⟩
        exact ⟨hRange, fun hSat => hNo ⟨hRange, hSat⟩⟩
      · rintro ⟨hRange, hNo⟩
        exact ⟨hRange, fun hSat => hNo hSat.2⟩
  | conj φ ψ ihφ ihψ =>
    intro h hVars σ
    cases h with
    | conj hφ hψ =>
      have hφVars : φ.allVars ⊆ xs.toFinset :=
        Finset.subset_union_left.trans hVars
      have hψVars : ψ.allVars ⊆ xs.toFinset :=
        Finset.subset_union_right.trans hVars
      have hContext : φ.freeVars ∪ ψ.freeVars ⊆ xs.toFinset :=
        Finset.union_subset (φ.freeVars_subset_allVars.trans hφVars)
          (ψ.freeVars_subset_allVars.trans hψVars)
      have hLeft := compileFormula_hasHeading Γ q.raw.body.constants
        fresh hFresh A xs hReserved hφ hφVars
      have hRight := compileFormula_hasHeading Γ q.raw.body.constants
        fresh hFresh A xs hReserved hψ hψVars
      refine (mem_raw_contextJoin fresh hFresh A xs _ hContext _ _
        (padRaw_hasHeading _ fresh hFresh A xs _ _ Finset.subset_union_left
          hContext hLeft)
        (padRaw_hasHeading _ fresh hFresh A xs _ _ Finset.subset_union_right
          hContext hRight) I _).trans ?_
      refine (and_congr
        ((mem_contextPad_adom q fresh hFresh A xs _ _ Finset.subset_union_left
          hContext _ hLeft I σ).trans
            ((and_congr Iff.rfl (ihφ hφ hφVars σ)).trans
              (guarded_satIn_iff φ _ Finset.subset_union_left _ I σ)))
        ((mem_contextPad_adom q fresh hFresh A xs _ _ Finset.subset_union_right
          hContext _ hRight I σ).trans
            ((and_congr Iff.rfl (ihψ hψ hψVars σ)).trans
              (guarded_satIn_iff ψ _
                Finset.subset_union_right _ I σ)))).trans ?_
      rw [RawFormula.satIn_iff, RawFormula.sat_conj]
      constructor
      · rintro ⟨⟨hRange, hφSat⟩, ⟨_, hψSat⟩⟩
        exact ⟨hRange, hφSat, hψSat⟩
      · rintro ⟨hRange, hφSat, hψSat⟩
        exact ⟨⟨hRange, hφSat⟩, hRange, hψSat⟩
  | disj φ ψ ihφ ihψ =>
    intro h hVars σ
    cases h with
    | disj hφ hψ =>
      have hφVars : φ.allVars ⊆ xs.toFinset :=
        Finset.subset_union_left.trans hVars
      have hψVars : ψ.allVars ⊆ xs.toFinset :=
        Finset.subset_union_right.trans hVars
      have hContext : φ.freeVars ∪ ψ.freeVars ⊆ xs.toFinset :=
        Finset.union_subset (φ.freeVars_subset_allVars.trans hφVars)
          (ψ.freeVars_subset_allVars.trans hψVars)
      have hLeft := compileFormula_hasHeading Γ q.raw.body.constants
        fresh hFresh A xs hReserved hφ hφVars
      have hRight := compileFormula_hasHeading Γ q.raw.body.constants
        fresh hFresh A xs hReserved hψ hψVars
      refine (mem_raw_union _ _ _
        (padRaw_hasHeading _ fresh hFresh A xs _ _ Finset.subset_union_left
          hContext hLeft)
        (padRaw_hasHeading _ fresh hFresh A xs _ _ Finset.subset_union_right
          hContext hRight) I _).trans ?_
      refine (or_congr
        ((mem_contextPad_adom q fresh hFresh A xs _ _ Finset.subset_union_left
          hContext _ hLeft I σ).trans
            ((and_congr Iff.rfl (ihφ hφ hφVars σ)).trans
              (guarded_satIn_iff φ _ Finset.subset_union_left _ I σ)))
        ((mem_contextPad_adom q fresh hFresh A xs _ _ Finset.subset_union_right
          hContext _ hRight I σ).trans
            ((and_congr Iff.rfl (ihψ hψ hψVars σ)).trans
              (guarded_satIn_iff ψ _
                Finset.subset_union_right _ I σ)))).trans ?_
      rw [RawFormula.satIn_iff, RawFormula.sat_disj]
      constructor
      · rintro (⟨hRange, hSat⟩ | ⟨hRange, hSat⟩)
        · exact ⟨hRange, Or.inl hSat⟩
        · exact ⟨hRange, Or.inr hSat⟩
      · rintro ⟨hRange, hSat | hSat⟩
        · exact Or.inl ⟨hRange, hSat⟩
        · exact Or.inr ⟨hRange, hSat⟩
  | implies φ ψ ihφ ihψ =>
    intro h hVars σ
    cases h with
    | implies hφ hψ =>
      classical
      have hφVars : φ.allVars ⊆ xs.toFinset :=
        Finset.subset_union_left.trans hVars
      have hψVars : ψ.allVars ⊆ xs.toFinset :=
        Finset.subset_union_right.trans hVars
      have hContext : φ.freeVars ∪ ψ.freeVars ⊆ xs.toFinset :=
        Finset.union_subset (φ.freeVars_subset_allVars.trans hφVars)
          (ψ.freeVars_subset_allVars.trans hψVars)
      have hLeft := compileFormula_hasHeading Γ q.raw.body.constants
        fresh hFresh A xs hReserved hφ hφVars
      have hRight := compileFormula_hasHeading Γ q.raw.body.constants
        fresh hFresh A xs hReserved hψ hψVars
      have hLeftPad := padRaw_hasHeading q.raw.body.constants
        fresh hFresh A xs _ _ Finset.subset_union_left hContext hLeft
      have hRightPad := padRaw_hasHeading q.raw.body.constants
        fresh hFresh A xs _ _ Finset.subset_union_right hContext hRight
      have hBox := domainProductRaw_hasHeading Γ q.raw.body.constants
        (heading (assign fresh A xs) xs (φ.freeVars ∪ ψ.freeVars))
      refine (mem_raw_union _ _ _
        (.difference hBox hLeftPad) hRightPad I _).trans ?_
      refine (or_congr
        ((mem_raw_difference _ _ _ hBox hLeftPad I _).trans
          (and_congr
            (contextTuple_mem_product_adom q fresh hFresh A xs _
              hContext I σ)
            (not_congr
              ((mem_contextPad_adom q fresh hFresh A xs _ _
                Finset.subset_union_left hContext _ hLeft I σ).trans
                ((and_congr Iff.rfl (ihφ hφ hφVars σ)).trans
                  (guarded_satIn_iff φ _
                    Finset.subset_union_left _ I σ))))))
        ((mem_contextPad_adom q fresh hFresh A xs _ _
          Finset.subset_union_right hContext _ hRight I σ).trans
          ((and_congr Iff.rfl (ihψ hψ hψVars σ)).trans
            (guarded_satIn_iff ψ _
              Finset.subset_union_right _ I σ)))).trans ?_
      rw [RawFormula.satIn_iff, RawFormula.sat_implies]
      constructor
      · rintro (⟨hRange, hNo⟩ | ⟨hRange, hSat⟩)
        · exact ⟨hRange, fun hSat => False.elim (hNo ⟨hRange, hSat⟩)⟩
        · exact ⟨hRange, fun _ => hSat⟩
      · rintro ⟨hRange, hSat⟩
        by_cases hAntecedent : φ.Sat (q.adom I) I σ
        · exact Or.inr ⟨hRange, hSat hAntecedent⟩
        · exact Or.inl ⟨hRange, fun hBoth => hAntecedent hBoth.2⟩
  | «exists» x φ ih =>
    intro h hVars σ
    cases h with
    | «exists» _ hφ =>
      have hφVars : φ.allVars ⊆ xs.toFinset :=
        (Finset.subset_insert _ _).trans hVars
      have hContext : insert x φ.freeVars ⊆ xs.toFinset :=
        (Finset.insert_subset_insert x φ.freeVars_subset_allVars).trans hVars
      have hBody := compileFormula_hasHeading Γ q.raw.body.constants
        fresh hFresh A xs hReserved hφ hφVars
      refine (mem_existsContext_adom q fresh hFresh A xs hxs φ.freeVars x
        hContext _ hBody I σ).trans ?_
      refine (and_congr Iff.rfl (exists_congr fun d =>
        and_congr Iff.rfl (ih hφ hφVars (σ.update x d)))).trans ?_
      rw [RawFormula.satIn_iff, RawFormula.sat_exists]
      constructor
      · rintro ⟨hRange, d, hd, hSat⟩
        exact ⟨hRange, d, hd, (RawFormula.satIn_iff _ _ _ _).mp hSat |>.2⟩
      · rintro ⟨hRange, d, hd, hSat⟩
        exact ⟨hRange, d, hd, (RawFormula.satIn_iff _ _ _ _).mpr
          ⟨range_update_of_erase _ _ _ σ d hRange hd, hSat⟩⟩
  | «forall» x φ ih =>
    intro h hVars σ
    cases h with
    | «forall» _ hφ =>
      have hφVars : φ.allVars ⊆ xs.toFinset :=
        (Finset.subset_insert _ _).trans hVars
      have hContext : insert x φ.freeVars ⊆ xs.toFinset :=
        (Finset.insert_subset_insert x φ.freeVars_subset_allVars).trans hVars
      have hBody := compileFormula_hasHeading Γ q.raw.body.constants
        fresh hFresh A xs hReserved hφ hφVars
      refine (mem_forallContext_adom q fresh hFresh A xs hxs φ.freeVars x
        hContext _ hBody I σ).trans ?_
      refine (and_congr Iff.rfl (forall_congr' fun d =>
        forall_congr' fun _ => ih hφ hφVars (σ.update x d))).trans ?_
      rw [RawFormula.satIn_iff, RawFormula.sat_forall]
      constructor
      · rintro ⟨hRange, hAll⟩
        exact ⟨hRange, fun d hd =>
          (RawFormula.satIn_iff _ _ _ _).mp (hAll d hd) |>.2⟩
      · rintro ⟨hRange, hAll⟩
        exact ⟨hRange, fun d hd => (RawFormula.satIn_iff _ _ _ _).mpr
          ⟨range_update_of_erase _ _ _ σ d hRange hd, hAll d hd⟩⟩

/-
The compiled formula denotes guarded satisfaction in the
fixed whole-query domains. Any matching target tuple and
any proof of its heading may be used.
-/
private theorem mem_compileFormula_adom (q : Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι)) (hxs : xs.Nodup)
    (hReserved : ∀ X : Γ.relations, Γ.attrs X ⊆ A)
    (φ : RawFormula Rel α ι δ) (h : φ.WellFormed Γ)
    (hVars : φ.allVars ⊆ xs.toFinset)
    (hTarget : (compileFormula Γ q.raw.body.constants fresh A xs φ).HasHeading
      Γ (heading (assign fresh A xs) xs φ.freeVars))
    (I : Instance Γ δ) (σ : Assignment δ)
    (t : SortedTuple (heading (assign fresh A xs) xs φ.freeVars) δ)
    (hMatches : VariableContext.OutputMatches
      (output (assign fresh A xs) xs φ.freeVars) σ t) :
    t ∈ (⟨compileFormula Γ q.raw.body.constants fresh A xs φ,
      heading (assign fresh A xs) xs φ.freeVars, hTarget⟩ : RAExpr Γ δ).eval I ↔
        φ.SatIn (q.adom I) I σ := by
  rw [← contextTuple_eq_of_matches fresh A xs φ.freeVars σ t hMatches]
  exact compileFormula_correct q fresh hFresh A xs hxs hReserved I
    φ h hVars σ

end RelCalc.ToRelAlg

------------------------------------------------------------
-- Named Output Construction
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type}

/- Compile the body and give it the requested outputs. -/
private abbrev compileQuery (Γ : Schema Rel α ι) (fresh : Finset α → α)
    (q : RawQuery Rel α ι δ) : RawRAExpr Rel α ι δ :=
  let A := reservedAttributes Γ q
  let xs := RawQuery.variablesList q
  RelAlg.formatOutputRaw Γ q.body.constants (assign fresh A xs) q.output
    (compileFormula Γ q.body.constants fresh A xs q.body)

end RelCalc.ToRelAlg

------------------------------------------------------------
-- Named Output Typing
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type}

/- Formatting preserves a justified named output heading. -/
private theorem formatOutputRaw_hasHeading {Γ : Schema Rel α ι}
    (C : List (DataValue δ))
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι))
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (H : Heading α ι) (hReserved : H.attrs ⊆ A)
    (out : List (α × SortedVar ι))
    (hDistinct : (out.map Prod.fst).Nodup)
    (hAttrs : (out.map Prod.fst).toFinset = H.attrs)
    (hSorts : ∀ a x, (a, x) ∈ out →
      ∃ ha : a ∈ H.attrs, x.sort = H.sort ⟨a, ha⟩)
    (hVars : ∀ a x, (a, x) ∈ out → x ∈ ys)
    {e : RawRAExpr Rel α ι δ}
    (h : e.HasHeading Γ (heading (assign fresh A xs) xs ys)) :
    (RelAlg.formatOutputRaw Γ C (assign fresh A xs) out e).HasHeading Γ H :=
  RelAlg.formatOutputRaw_hasHeading C (assign fresh A xs) xs
    (assign_injective fresh hFresh A xs) ys hys H
    (fun _ hx hMem => assign_not_mem fresh hFresh A xs hx
      (hReserved hMem)) out hDistinct hAttrs hSorts hVars h

/- Raw query typing supplies allocation and output laws. -/
private theorem compileQuery_hasHeading {Γ : Schema Rel α ι}
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    {q : RawQuery Rel α ι δ} {H : Heading α ι} (h : q.HasHeading Γ H) :
    (compileQuery Γ fresh q).HasHeading Γ H := by
  have hAll := RawQuery.allVars_subset_variablesList q
  have hFree := q.body.freeVars_subset_allVars.trans hAll
  have hReserved : H.attrs ⊆ reservedAttributes Γ q :=
    h.attrs ▸ output_subset_reservedAttributes Γ q
  apply formatOutputRaw_hasHeading q.body.constants fresh hFresh
    (reservedAttributes Γ q) (RawQuery.variablesList q) q.body.freeVars hFree
    H hReserved q.output h.distinct h.attrs h.sorts
  · intro a x hx
    rw [← h.freeVars]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, x), hx, rfl⟩)
  · exact compileFormula_hasHeading Γ q.body.constants fresh hFresh
      (reservedAttributes Γ q) (RawQuery.variablesList q)
      (schema_subset_reservedAttributes Γ q) h.wellFormed hAll

end RelCalc.ToRelAlg

------------------------------------------------------------
-- Raw Query Translation
------------------------------------------------------------

namespace RelCalc.RawQuery

open ToRelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type}

/--
Translate raw calculus with fixed whole-query domains.
Construction is total, including malformed raw queries.
The target uses no input instance or typing certificate.

API tags: `kernel-reducible`.
Requires reducing syntax, schema metadata, identifier
orders and equality, and the supplied fresh operation.
-/
@[expose] public def toRelAlg (q : RawQuery Rel α ι δ)
    (Γ : Schema Rel α ι) (fresh : Finset α → α) :
    RelAlg.RawRAExpr Rel α ι δ :=
  let A := reservedAttributes Γ q
  let xs := RawQuery.variablesList q
  RelAlg.formatOutputRaw Γ q.body.constants
    (FreshNames.assign fresh A xs) q.output
    (compileFormula Γ q.body.constants fresh A xs q.body)

/-- Raw translation preserves every justified heading. -/
public theorem toRelAlg_hasHeading (q : RawQuery Rel α ι δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    {Γ : Schema Rel α ι} {H : Heading α ι} (h : q.HasHeading Γ H) :
    (q.toRelAlg Γ fresh).HasHeading Γ H :=
  compileQuery_hasHeading fresh hFresh h

end RelCalc.RawQuery

------------------------------------------------------------
-- Output Projection Semantics
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg RelCalc VariableContext

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} [Interpretation δ] {Γ : Schema Rel α ι}

/- Named output projection realizes exactly its matches. -/
private theorem mem_formatOutput
    (C : List (DataValue δ))
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (A : Finset α) (xs : List (SortedVar ι)) (hxs : xs.Nodup)
    (ys : Finset (SortedVar ι)) (hys : ys ⊆ xs.toFinset)
    (H : Heading α ι) (hReserved : H.attrs ⊆ A)
    (out : List (α × SortedVar ι))
    (hDistinct : (out.map Prod.fst).Nodup)
    (hAttrs : (out.map Prod.fst).toFinset = H.attrs)
    (hSorts : ∀ a x, (a, x) ∈ out →
      ∃ ha : a ∈ H.attrs, x.sort = H.sort ⟨a, ha⟩)
    (hVars : ∀ a x, (a, x) ∈ out → x ∈ ys)
    (e : RawRAExpr Rel α ι δ)
    (h : e.HasHeading Γ (heading (assign fresh A xs) xs ys))
    (I : Instance Γ δ) (t : SortedTuple H δ) :
    t ∈ (⟨RelAlg.formatOutputRaw Γ C (assign fresh A xs) out e, H,
        formatOutputRaw_hasHeading C fresh hFresh A xs ys hys H hReserved
          out hDistinct hAttrs hSorts hVars h⟩ : RAExpr Γ δ).eval I ↔
      t ∈ (domainProduct Γ C H).eval I ∧
        ∃ σ, contextTuple fresh A xs ys σ ∈
          (⟨e, heading (assign fresh A xs) xs ys, h⟩ : RAExpr Γ δ).eval I ∧
            OutputMatches out σ t :=
  by
  simpa only using
      RelAlg.mem_formatOutput C (assign fresh A xs) xs
        (assign_injective fresh hFresh A xs) hxs ys hys H
        (fun _ hx hMem => assign_not_mem fresh hFresh A xs hx
          (hReserved hMem)) out hDistinct hAttrs hSorts hVars e h I t

end RelCalc.ToRelAlg

------------------------------------------------------------
-- Active-Domain Correctness
------------------------------------------------------------

namespace RelCalc.ToRelAlg

open FreshNames VariableContext

open RelAlg RelCalc VariableContext

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} [Interpretation δ] {Γ : Schema Rel α ι}

/-
Translation preserves the finite active-domain answer for
every instance. Domains use all whole-query constants and
schema cells; output aliases and empty domains are allowed.
-/
private theorem eval_eq (q : Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (I : Instance Γ δ) :
    (⟨q.raw.toRelAlg Γ fresh, q.heading,
      q.raw.toRelAlg_hasHeading fresh hFresh q.hasHeading⟩ :
        RAExpr Γ δ).eval I = q.answer I := by
  let C := q.raw.body.constants
  let A := reservedAttributes Γ q.raw
  let xs := RawQuery.variablesList q.raw
  have hAll := RawQuery.allVars_subset_variablesList q.raw
  have hFree := q.raw.body.freeVars_subset_allVars.trans hAll
  have hReserved : q.heading.attrs ⊆ A :=
    q.hasHeading.attrs ▸ output_subset_reservedAttributes Γ q.raw
  have hVars : ∀ a x, (a, x) ∈ q.raw.output → x ∈ q.raw.body.freeVars := by
    intro a x hx
    rw [← q.hasHeading.freeVars]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, x), hx, rfl⟩)
  let e := compileFormula Γ C fresh A xs q.raw.body
  have hBody : e.HasHeading Γ
      (heading (assign fresh A xs) xs q.raw.body.freeVars) :=
    compileFormula_hasHeading Γ C fresh hFresh A xs
      (schema_subset_reservedAttributes Γ q.raw) q.hasHeading.wellFormed hAll
  let formatted : RAExpr Γ δ :=
    ⟨RelAlg.formatOutputRaw Γ C (assign fresh A xs) q.raw.output e, q.heading,
      formatOutputRaw_hasHeading C fresh hFresh A xs q.raw.body.freeVars
        hFree q.heading hReserved q.raw.output q.hasHeading.distinct
        q.hasHeading.attrs q.hasHeading.sorts hVars hBody⟩
  have hExpr : (⟨q.raw.toRelAlg Γ fresh, q.heading,
      q.raw.toRelAlg_hasHeading fresh hFresh q.hasHeading⟩ : RAExpr Γ δ) =
        formatted := by
    apply RAExpr.ext
    change compileQuery Γ fresh q.raw = _
    rfl
  have hResults := congrArg (fun e : RAExpr Γ δ =>
    (⟨e.heading, e.eval I⟩ : Σ H, SortedRelation H δ)) hExpr
  have hResult := eq_of_heq (Sigma.mk.inj hResults).2
  rw [hResult]
  apply Finset.ext
  intro t
  refine (mem_formatOutput C fresh hFresh A xs
    (RawQuery.variablesList_nodup q.raw)
    q.raw.body.freeVars hFree
    q.heading hReserved q.raw.output q.hasHeading.distinct q.hasHeading.attrs
    q.hasHeading.sorts hVars e hBody I t).trans ?_
  rw [Query.mem_answer, Query.adomSat_iff_outputMatches]
  constructor
  · rintro ⟨_, σ, hMem, hMatches⟩
    exact ⟨σ, (compileFormula_correct q fresh hFresh A xs
      (RawQuery.variablesList_nodup q.raw)
      (schema_subset_reservedAttributes Γ q.raw) I q.raw.body
      q.hasHeading.wellFormed hAll σ).mp hMem, hMatches⟩
  · rintro ⟨σ, hSat, hMatches⟩
    constructor
    · apply (Query.mem_domainProduct q q.heading I t).mpr
      apply (OutputMatches.range_iff q.hasHeading.attrs hMatches _).mp
      intro x hx
      have hMem : x ∈ q.raw.body.freeVars := by
        rw [← q.hasHeading.freeVars]
        exact List.mem_toFinset.mpr hx
      exact ((RawFormula.satIn_iff _ _ _ _).mp hSat).1 x hMem
    · exact ⟨σ, (compileFormula_correct q fresh hFresh A xs
      (RawQuery.variablesList_nodup q.raw)
        (schema_subset_reservedAttributes Γ q.raw) I q.raw.body
        q.hasHeading.wellFormed hAll σ).mpr hSat, hMatches⟩

end RelCalc.ToRelAlg

------------------------------------------------------------
-- Checked Query Translation
------------------------------------------------------------

namespace RelCalc.Query

open RelAlg ToRelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable [LinearOrder Rel] [LinearOrder α]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/--
Translate a checked query at its computed output heading.
Construction depends on raw syntax and schema metadata;
the stored source heading appears only in typing proofs.

API tags: `kernel-reducible`.
Requires the raw translation's reducing inputs, supplied
identifier dictionaries, and fresh-name operation.
The stored source heading may be opaque.
-/
@[expose] public def toRelAlg (q : Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A) : RAExpr Γ δ :=
  ⟨q.raw.toRelAlg Γ fresh, VariableContext.outputHeading q.raw.output, by
    rw [VariableContext.outputHeading_eq q.raw.output q.heading
      q.hasHeading.distinct q.hasHeading.attrs q.hasHeading.sorts]
    exact q.raw.toRelAlg_hasHeading fresh hFresh q.hasHeading⟩

/--
The computed algebra expression has the source heading
and denotation for every instance. Domains include all
query constants and schema cells. Named aliases and
empty quantifier domains retain their source meaning.
-/
public theorem toRelAlg_correct [Interpretation δ] (q : Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A) :
    (⟨(q.toRelAlg fresh hFresh).heading,
      (q.toRelAlg fresh hFresh).eval⟩ : QueryDenotation Γ δ) =
      ⟨q.heading, q.answer⟩ := by
  let e : RAExpr Γ δ := ⟨q.raw.toRelAlg Γ fresh, q.heading,
    q.raw.toRelAlg_hasHeading fresh hFresh q.hasHeading⟩
  have hChecked : q.toRelAlg fresh hFresh = e := by
    unfold toRelAlg
    rw [RAExpr.mk.injEq]
    exact ⟨rfl, VariableContext.outputHeading_eq q.raw.output q.heading
      q.hasHeading.distinct q.hasHeading.attrs q.hasHeading.sorts⟩
  rw [hChecked]
  exact QueryDenotation.of_eval_eq fun I =>
    ToRelAlg.eval_eq q fresh hFresh I

end RelCalc.Query

------------------------------------------------------------
-- Expressive Completeness
------------------------------------------------------------

namespace RelCalc.Query

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/--
An algebra expression matches this query on every instance.
The supplied freshness law provides temporary attributes.
The witness preserves the heading, output aliases, and
possibly empty whole-query active domains. Classical
choices of the two identifier orders instantiate the
verified reference translator.
-/
public theorem exists_relAlg (q : Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A) :
    ∃ e : RelAlg.RAExpr Γ δ,
      (⟨e.heading, e.eval⟩ : QueryDenotation Γ δ) =
        ⟨q.heading, q.answer⟩ := by
  obtain ⟨_, _⟩ := exists_wellOrder Rel
  obtain ⟨_, _⟩ := exists_wellOrder α
  exact ⟨q.toRelAlg fresh hFresh, q.toRelAlg_correct fresh hFresh⟩

end RelCalc.Query
