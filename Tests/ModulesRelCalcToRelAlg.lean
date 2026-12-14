/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.RelCalc.ToRelAlg
import Lean

/-!
Ordinary-import clients of calculus-to-algebra translation.
Existence and correspondence preserve named outputs,
sorted variable scopes, and fixed whole-query domains.
The reference translator is ordinary API here: one small
fixture observes its complete raw target and computed
checked heading by kernel reduction, while the remaining
tests use only the existence theorem and need no reduction.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Public Reference API and Hidden Proof Helpers
------------------------------------------------------------

/- The reference translation endpoints are ordinary API. -/
run_meta do
  let env ← Lean.getEnv
  for name in [`RelCalc.RawQuery.toRelAlg,
      `RelCalc.RawQuery.toRelAlg_hasHeading,
      `RelCalc.Query.toRelAlg, `RelCalc.Query.toRelAlg_correct,
      `RelCalc.Query.exists_relAlg] do
    unless env.contains name do
      throwError "reference translation API missing: {name}"

/- Public statements mention no private proof helpers. -/
run_meta do
  for name in [`RelCalc.RawQuery.toRelAlg,
      `RelCalc.RawQuery.toRelAlg_hasHeading,
      `RelCalc.Query.toRelAlg, `RelCalc.Query.toRelAlg_correct,
      `RelCalc.Query.exists_relAlg] do
    let info ← Lean.getConstInfo name
    for dependency in info.type.getUsedConstants do
      if Lean.isPrivateName dependency then
        throwError "private name in public type: {dependency}"

/-
Incidental compiler helpers stay private. Plain-name probes
are vacuous under renames; the positive checks above and
the kernel fixture below carry the evidence.
-/
run_meta do
  let env ← Lean.getEnv
  for name in [`RelCalc.ToRelAlg.contextTuple,
      `RelCalc.ToRelAlg.compileFormula_hasHeading,
      `RelCalc.ToRelAlg.compileFormula_correct,
      `RelCalc.ToRelAlg.compileQuery,
      `RelCalc.ToRelAlg.eval_eq] do
    if (env.find? name).isSome then
      throwError "proof helper exposed as an ordinary API: {name}"

namespace RelCalc.Query

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- One witness works uniformly on all input instances. -/
example (q : Query Γ δ) (fresh : Finset α → α)
    (hFresh : ∀ A, fresh A ∉ A) :
    ∃ e : RelAlg.RAExpr Γ δ,
      (⟨e.heading, e.eval⟩ : QueryDenotation Γ δ) =
        ⟨q.heading, q.answer⟩ :=
  q.exists_relAlg fresh hFresh

/- Repackage the public witness at the source heading. -/
private theorem exists_typed_raw (q : Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A) :
    ∃ (e : RelAlg.RawRAExpr Rel α ι δ)
      (h : e.HasHeading Γ q.heading),
      ∀ I, (⟨e, q.heading, h⟩ : RelAlg.RAExpr Γ δ).eval I =
        q.answer I := by
  obtain ⟨⟨raw, H, h⟩, hEquivalent⟩ := q.exists_relAlg fresh hFresh
  have hHeading := QueryDenotation.heading_eq hEquivalent
  change H = q.heading at hHeading
  subst H
  refine ⟨raw, h, fun I => ?_⟩
  exact eq_of_heq (Sigma.mk.inj (QueryDenotation.eval_eq hEquivalent I)).2

/- Select a test witness solely from public existence. -/
private noncomputable def testWitness (q : Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A) :
    RelAlg.RAExpr Γ δ :=
  let h := exists_typed_raw q fresh hFresh
  ⟨Classical.choose h, q.heading,
    Classical.choose (Classical.choose_spec h)⟩

/- The selected test witness preserves every answer. -/
private theorem testWitness_correct (q : Query Γ δ)
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (I : Instance Γ δ) :
    (q.testWitness fresh hFresh).eval I = q.answer I :=
  Classical.choose_spec
    (Classical.choose_spec (exists_typed_raw q fresh hFresh)) I

end RelCalc.Query

------------------------------------------------------------
-- Answer Observations
------------------------------------------------------------

section

open RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}
variable (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)

/- Output aliases retain equal values across labels. -/
example (q : Query Γ δ) (I : Instance Γ δ)
    (t : SortedTuple q.heading δ)
    (ht : t ∈ (q.testWitness fresh hFresh).eval I)
    (a b : q.heading.attrs) (hAlias : q.output a = q.output b) :
    (⟨q.heading.sort a, t a⟩ : DataValue δ) =
      ⟨q.heading.sort b, t b⟩ := by
  rw [Query.testWitness_correct] at ht
  obtain ⟨σ, _, hOutput⟩ := (q.adomSat_iff I t).mp
    ((q.mem_answer I t).mp ht)
  rw [hOutput a, hOutput b, hAlias]


/- Repeated atom variables force equal stored cells. -/
example (q : Query Γ δ) (I : Instance Γ δ)
    (t : SortedTuple q.heading δ)
    (ht : t ∈ (q.testWitness fresh hFresh).eval I)
    (X : Γ.relations) (a b : Γ.attrs X) (x : SortedVar ι)
    (hBody : q.raw.body = .rel X.val
      [(a.val, .var x), (b.val, .var x)]) :
    ∃ u ∈ I X, (⟨Γ.sort X a, u a⟩ : DataValue δ) =
      ⟨Γ.sort X b, u b⟩ := by
  rw [Query.testWitness_correct] at ht
  obtain ⟨σ, hSat, _⟩ := (q.adomSat_iff I t).mp
    ((q.mem_answer I t).mp ht)
  have hRel := ((RawFormula.satIn_iff _ _ _ _).mp hSat).2
  rw [hBody] at hRel
  obtain ⟨Y, hY, u, hu, hArgs⟩ := (RawFormula.sat_rel _ _ _ _ _).mp hRel
  have hYX : Y = X := Subtype.ext hY
  subst Y
  obtain ⟨_, hA⟩ := hArgs a.val (.var x) List.mem_cons_self
  obtain ⟨_, hB⟩ := hArgs b.val (.var x)
    (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  exact ⟨u, hu, hA.symm.trans hB⟩

end

------------------------------------------------------------
-- Nullary Query Support
------------------------------------------------------------

section

open RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- A closed formula has a nullary output heading. -/
private def closedQuery (φ : RawFormula Rel α ι δ)
    (hWellFormed : φ.WellFormed Γ) (hClosed : φ.freeVars = ∅) :
    Query Γ δ where
  raw := ⟨φ, []⟩
  heading := Heading.empty
  hasHeading := {
    wellFormed := hWellFormed
    distinct := List.nodup_nil
    attrs := rfl
    sorts := fun _ _ h => False.elim (List.not_mem_nil h)
    freeVars := hClosed.symm }

variable [Interpretation δ]

/- Nullary answers require a satisfying assignment. -/
private theorem mem_closedQuery (φ : RawFormula Rel α ι δ)
    (hWellFormed : φ.WellFormed Γ) (hClosed : φ.freeVars = ∅)
    (I : Instance Γ δ)
    (t : SortedTuple (Heading.empty : Heading α ι) δ) :
    t ∈ (closedQuery φ hWellFormed hClosed).answer I ↔
      ∃ σ, φ.Sat ((closedQuery φ hWellFormed hClosed).adom I) I σ := by
  refine ((closedQuery φ hWellFormed hClosed).mem_answer I t).trans ?_
  refine ((closedQuery φ hWellFormed hClosed).adomSat_iff I t).trans ?_
  constructor
  · rintro ⟨σ, hSat, _⟩
    exact ⟨σ, ((RawFormula.satIn_iff _ _ _ _).mp hSat).2⟩
  · rintro ⟨σ, hSat⟩
    refine ⟨σ, ?_, ?_⟩
    · rw [RawFormula.satIn_iff]
      refine ⟨?_, hSat⟩
      intro x hx
      change x ∈ φ.freeVars at hx
      rw [hClosed] at hx
      exact False.elim (Finset.notMem_empty x hx)
    · intro a
      exact False.elim (Finset.notMem_empty a.val a.property)

/- Empty inputs and no constants leave no values. -/
private theorem not_mem_empty_adom (q : Query Γ δ)
    (hConstants : q.raw.body.constants = []) (I : Instance Γ δ)
    (hEmpty : ∀ X, I X = ∅) (s : ι) (d : δ s) : d ∉ q.adom I s := by
  rw [q.mem_adom]
  rintro (hConstant | ⟨X, t, ht, _⟩)
  · rw [hConstants] at hConstant
    exact List.not_mem_nil hConstant
  · rw [hEmpty X] at ht
    exact Finset.notMem_empty t ht

variable (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)

/- Unused existential binders still need an active value. -/
example (x : SortedVar ι) (I : Instance Γ δ)
    (hEmpty : ∀ X, I X = ∅) :
    ((closedQuery (.exists x .top) (.exists x .top)
      (Finset.erase_empty x)).testWitness fresh hFresh).eval I = ∅ := by
  rw [Query.testWitness_correct]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨σ, hSat⟩ := (mem_closedQuery _ _ _ I t).mp ht
  obtain ⟨d, hd, _⟩ := (RawFormula.sat_exists _ _ _ _ _).mp hSat
  exact not_mem_empty_adom _ rfl I hEmpty _ d hd

/- Unused universals are true when their domain is empty. -/
example (x : SortedVar ι) (I : Instance Γ δ)
    (hEmpty : ∀ X, I X = ∅) :
    (fun a => nomatch a) ∈
      ((closedQuery (.forall x .bot) (.forall x .bot)
        (Finset.erase_empty x)).testWitness fresh hFresh).eval I := by
  rw [Query.testWitness_correct]
  apply (mem_closedQuery _ _ _ I _).mpr
  refine ⟨fun _ => default, ?_⟩
  rw [RawFormula.sat_forall]
  intro d hd
  exact False.elim (not_mem_empty_adom _ rfl I hEmpty _ d hd)

/- An open negated falsehood still has a free variable. -/
omit [Interpretation δ] in
private def negativeQuery (a : α) (x : SortedVar ι) : Query Γ δ where
  raw := ⟨.neg (.conj (.eq (.var x) (.var x)) .bot), [(a, x)]⟩
  heading := Heading.singleton a x.sort
  hasHeading := {
    wellFormed := .neg (.conj (.eq _ _ rfl) .bot)
    distinct := List.nodup_singleton _
    attrs := rfl
    sorts := by
      intro b y h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
      exact ⟨Finset.mem_singleton_self _, rfl⟩
    freeVars := by
      simp only [List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, RawFormula.freeVars, Term.freeVars,
        Finset.union_self, Finset.union_empty]
      rfl }

/- Negation cannot populate an empty active sort. -/
example (a : α) (x : SortedVar ι) (I : Instance Γ δ)
    (hEmpty : ∀ X, I X = ∅) :
    ((negativeQuery a x).testWitness fresh hFresh).eval I = ∅ := by
  rw [Query.testWitness_correct]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  have hAdom := ((negativeQuery a x).mem_answer I t).mp ht |>.mem_adom
  have hd := hAdom ⟨a, Finset.mem_singleton_self _⟩
  exact not_mem_empty_adom _ rfl I hEmpty _ _ hd

/- An unreferenced stored cell supplies a bound witness. -/
example (I : Instance Γ δ) (X : Γ.relations)
    (u : SortedTuple (Γ.headingOf X) δ) (hu : u ∈ I X)
    (a : Γ.attrs X) :
    (fun b => nomatch b) ∈
      ((closedQuery (.exists ⟨0, Γ.sort X a⟩ .top)
        (.exists _ .top) (Finset.erase_empty _)).testWitness fresh hFresh).eval
        I := by
  rw [Query.testWitness_correct]
  apply (mem_closedQuery _ _ _ I _).mpr
  refine ⟨fun _ => default, ?_⟩
  rw [RawFormula.sat_exists]
  refine ⟨u a, ?_, (RawFormula.sat_top _ _ _).mpr trivial⟩
  exact (Query.mem_adom _ I _ _).mpr (Or.inr ⟨X, u, hu, a, rfl⟩)

end

------------------------------------------------------------
-- Shadowing, Sorted Names and Whole-Query Constants
------------------------------------------------------------

section

open RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- A sibling constant supplies an unused binder. -/
private def shadowBody (s t : ι) (d : δ s) (e : δ t) :
    RawFormula Rel α ι δ :=
  .conj (.eq (.const ⟨s, d⟩) (.const ⟨s, d⟩))
    (.exists ⟨0, t⟩ (.exists ⟨0, s⟩ (.exists ⟨0, s⟩
      (.eq (.var ⟨0, t⟩) (.const ⟨t, e⟩)))))

/- Every equality compares matching syntactic sorts. -/
private theorem shadowBody_wf (s t : ι) (d : δ s) (e : δ t) :
    (shadowBody s t d e).WellFormed Γ :=
  .conj (.eq _ _ rfl) (.exists _ (.exists _ (.exists _ (.eq _ _ rfl))))

/- Shadowed sorted names leave no free output variables. -/
omit [RelationNames Rel] [Attributes α] in
private theorem shadowBody_closed (s t : ι) (d : δ s) (e : δ t) :
    (shadowBody (Rel := Rel) (α := α) s t d e).freeVars = ∅ := by
  simp only [shadowBody, RawFormula.freeVars, Term.freeVars,
    Finset.union_empty, Finset.empty_union, Finset.erase_idem]
  by_cases h : s = t
  · subst t
    simp only [Finset.erase_singleton, Finset.erase_empty]
  · have hAbsent : (⟨0, s⟩ : SortedVar ι) ∉
        ({⟨0, t⟩} : Finset (SortedVar ι)) := by
      intro hMem
      exact h (congrArg SortedVar.sort (Finset.mem_singleton.mp hMem))
    rw [Finset.erase_eq_of_notMem hAbsent]
    exact Finset.erase_singleton _

variable [Interpretation δ]

variable (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)

/- Binders do not capture namesakes at another sort. -/
example (I : Instance Γ δ) (s t : ι) (hSort : s ≠ t)
    (d : δ s) (e : δ t) :
    (fun a => nomatch a) ∈
      ((closedQuery (shadowBody s t d e) (shadowBody_wf s t d e)
        (shadowBody_closed s t d e)).testWitness fresh hFresh).eval I := by
  rw [Query.testWitness_correct]
  let q := closedQuery (shadowBody (Rel := Rel) (α := α) s t d e)
    (shadowBody_wf (Γ := Γ) s t d e) (shadowBody_closed s t d e)
  have hd : d ∈ q.adom I s := by
    apply (q.mem_adom I s d).mpr
    left
    exact List.mem_cons_self
  have he : e ∈ q.adom I t := by
    apply (q.mem_adom I t e).mpr
    left
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_singleton_self _))
  apply (mem_closedQuery _ _ _ I _).mpr
  refine ⟨fun _ => default, ?_⟩
  change (shadowBody s t d e).Sat (q.adom I) I _
  rw [shadowBody, RawFormula.sat_conj]
  constructor
  · rw [RawFormula.sat_eq, Term.value_const]
  · rw [RawFormula.sat_exists]
    refine ⟨e, he, ?_⟩
    rw [RawFormula.sat_exists]
    refine ⟨d, hd, ?_⟩
    rw [RawFormula.sat_exists]
    refine ⟨d, hd, ?_⟩
    rw [RawFormula.sat_eq, Term.value_var, Term.value_const]
    have hNe : (⟨0, t⟩ : SortedVar ι) ≠ ⟨0, s⟩ := by
      intro h
      exact hSort (congrArg SortedVar.sort h).symm
    rw [Assignment.update_ne _ _ hNe, Assignment.update_ne _ _ hNe,
      Assignment.update_same]

end

------------------------------------------------------------
-- Empty Sorts and Explicit Natural-Number Freshness
------------------------------------------------------------

section

open RelCalc

/- Natural-number attributes admit explicit fresh choice. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- The schema need not contain any relation names. -/
local instance : RelationNames Empty where
  decEq := inferInstance

/- The syntax need not contain any sorts. -/
local instance : Sorts Empty where
  decEq := inferInstance

/- There are no interpreted carriers to provide. -/
local instance : Interpretation (fun _ : Empty => Nat) where
  domain := fun s => nomatch s

/- An empty relation vocabulary gives an empty schema. -/
private def emptySchema : Schema Empty Nat Empty where
  relations := ∅
  headingOf X := nomatch X.val

/- No relation values are required for the empty schema. -/
private def emptyInstance : Instance emptySchema (fun _ : Empty => Nat) :=
  fun X => nomatch X.val

/- Translation of truth works without any syntactic sort. -/
example :
    (fun a => nomatch a) ∈
      ((closedQuery (Γ := emptySchema) (δ := fun _ : Empty => Nat)
        .top .top rfl).testWitness Var.fresh Var.fresh_not_mem).eval
        emptyInstance := by
  rw [Query.testWitness_correct]
  apply (mem_closedQuery _ _ _ emptyInstance _).mpr
  exact ⟨(fun x => nomatch x.sort), (RawFormula.sat_top _ _ _).mpr trivial⟩

end

------------------------------------------------------------
-- Kernel Reduction Through the Theory Import
------------------------------------------------------------

namespace ReverseKernelTests

open RelAlg RelCalc

/- Natural relation names have ordinary equality. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- Natural attributes support ordered fresh allocation. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Boolean tags distinguish same-named variables. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- Choose an attribute above every reserved name. -/
private def fresh (A : Finset Nat) : Nat := A.sup id + 1

/- The computed attribute is outside the reserved set. -/
private theorem fresh_not_mem (A : Finset Nat) : fresh A ∉ A := by
  intro hMem
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) hMem)

/- One relation stores a single first-sort column. -/
private def schema : Schema Nat Nat Bool :=
  ⟨{0}, fun _ => Heading.singleton 0 false⟩

/- The queried variable has that column's sort. -/
private def x : SortedVar Bool := ⟨0, false⟩

/- Read the stored column under a new output name. -/
private def rawQuery : RawQuery Nat Nat Bool (fun _ => Nat) :=
  ⟨.rel 0 [(0, .var x)], [(5, x)]⟩

/- The checked source carries its renamed output heading. -/
private def checked : Query schema (fun _ => Nat) where
  raw := rawQuery
  heading := Heading.singleton 5 false
  hasHeading := {
    wellFormed := by
      apply RawFormula.WellFormed.rel ⟨0, by decide⟩
      · decide
      · decide
      · intro a t ht
        cases List.mem_singleton.mp ht
        exact ⟨by decide, rfl⟩
    distinct := by decide
    attrs := by decide
    sorts := by
      intro a v hv
      cases List.mem_singleton.mp hv
      exact ⟨by decide, rfl⟩
    freeVars := by decide }

/- Finite syntax views inspect every condition field. -/
private inductive ConditionView where
  | top
  | bot
  | attrs (left right : Nat)
  | value (attr : Nat) (sort : Bool) (payload : Nat)
  | neg (body : ConditionView)
  | conj (left right : ConditionView)
  | disj (left right : ConditionView)
  deriving DecidableEq

/- Algebra views preserve all constructor arguments. -/
private inductive SyntaxView where
  | relation (name : Nat)
  | empty (columns : List (Nat × Bool))
  | top
  | singleton (attr : Nat) (sort : Bool) (value : Nat)
  | select (condition : ConditionView) (body : SyntaxView)
  | project (attrs : List Nat) (body : SyntaxView)
  | join (left right : SyntaxView)
  | rename (source target : Nat) (body : SyntaxView)
  | union (left right : SyntaxView)
  | difference (left right : SyntaxView)
  deriving DecidableEq

/- Observe all columns and their local sort assignments. -/
private def headingView (H : Heading Nat Bool) : List (Nat × Bool) :=
  (Enumeration.elements H.attrs.attach).map fun a => (a.val, H.sort a)

/- Observe every constant payload inside a condition. -/
private def conditionView : Condition Nat Bool (fun _ => Nat) → ConditionView
  | .top => .top
  | .bot => .bot
  | .equalAttrs a b => .attrs a b
  | .equalConst a c => .value a c.sort c.value
  | .neg φ => .neg (conditionView φ)
  | .conj φ ψ => .conj (conditionView φ) (conditionView ψ)
  | .disj φ ψ => .disj (conditionView φ) (conditionView ψ)

/- Traverse every field of the generated raw expression. -/
private def syntaxView : RawRAExpr Nat Nat Bool (fun _ => Nat) → SyntaxView
  | .relation X => .relation X
  | .empty H => .empty (headingView H)
  | .top => .top
  | .singleton a c => .singleton a c.sort c.value
  | .select φ e => .select (conditionView φ) (syntaxView e)
  | .project A e => .project (Enumeration.elements A) (syntaxView e)
  | .join e f => .join (syntaxView e) (syntaxView f)
  | .rename a b e => .rename a b (syntaxView e)
  | .union e f => .union (syntaxView e) (syntaxView f)
  | .difference e f => .difference (syntaxView e) (syntaxView f)

/-
The expected target packages the output over its domain
product and selects the compiled relation atom, whose
argument reads the stored column at the allocated context
attribute.
-/
private def expected : SyntaxView :=
  .project [5] (.select (.conj (.attrs 5 6) .top)
    (.join
      (.join
        (.union (.rename 0 5 (.project [0] (.relation 0)))
          (.empty [(5, false)]))
        .top)
      (.project [6] (.select (.conj (.attrs 0 6) .top)
        (.join (.relation 0)
          (.join
            (.union (.rename 0 6 (.project [0] (.relation 0)))
              (.empty [(6, false)]))
            .top))))))

/- The complete raw target computes through Theory alone. -/
example : syntaxView (rawQuery.toRelAlg schema fresh) = expected := by
  decide

/- The checked wrapper reuses the raw translation. -/
example : syntaxView (checked.toRelAlg fresh fresh_not_mem).raw =
    expected := by decide

/- The computed checked heading has the renamed column. -/
example : (checked.toRelAlg fresh fresh_not_mem).heading.attrs = {5} := by
  decide

/- The computed heading observes the column's sort. -/
example : (checked.toRelAlg fresh fresh_not_mem).heading.sort
    ⟨5, by decide⟩ = false := by decide

/- Both heading fields appear in the enumerated view. -/
example : headingView (checked.toRelAlg fresh fresh_not_mem).heading =
    [(5, false)] := by decide

end ReverseKernelTests
