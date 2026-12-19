/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import DBLib.RelAlg.ToRelCalc
import DBLib.RelAlg.Properties

/-!
Ordinary-import clients of algebra-to-calculus existence.
Test-local choice supplies a witness at the source heading;
its answer law supports composed and boundary examples.
The reference translator is available through the DBLib
import; its proof helpers stay private. A kernel
fixture observes its complete output and computed heading.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Local Mathematical Witnesses
------------------------------------------------------------

namespace RelAlg.RAExpr

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Repackage a semantic witness at the source heading. -/
private theorem witness_exists (e : RAExpr Γ δ) :
    ∃ q : {q : RelCalc.RawQuery Rel α ι δ //
      q.HasHeading Γ e.heading},
      ∀ I, (⟨q.val, e.heading, q.property⟩ : RelCalc.Query Γ δ).answer I =
        e.eval I := by
  obtain ⟨⟨q, H, hQ⟩, h⟩ := e.exists_relCalc
  have hHeading : e.heading = H := QueryDenotation.heading_eq h
  cases hHeading
  exact ⟨⟨q, hQ⟩, fun I =>
    (eq_of_heq (Sigma.mk.inj (QueryDenotation.eval_eq h I)).2).symm⟩

/- Choose a witness only within this regression module. -/
private noncomputable def witness (e : RAExpr Γ δ) : RelCalc.Query Γ δ :=
  let q := Classical.choose (witness_exists e)
  ⟨q.val, e.heading, q.property⟩

/- The chosen witness preserves answers on every input. -/
private theorem witness_correct (e : RAExpr Γ δ) (I : Instance Γ δ) :
    e.witness.answer I = e.eval I :=
  Classical.choose_spec (witness_exists e) I

/- A theorem provides the one witness before all inputs. -/
example (e : RAExpr Γ δ) :
    ∃ q : RelCalc.Query Γ δ,
      (⟨e.heading, fun I => e.eval I⟩ : QueryDenotation Γ δ) =
        ⟨q.heading, fun I => q.answer I⟩ :=
  e.exists_relCalc

/- The translator and its computational support are public.
-/
example : True := by
  have := @RelAlg.RawRAExpr.toRelCalc
  have := @RelAlg.RawRAExpr.toRelCalc_hasHeading
  have := @RelAlg.RAExpr.toRelCalc
  have := @RelAlg.RAExpr.toRelCalc_correct
  have := @RelAlg.ToRelCalc.allocate
  have := @RelAlg.ToRelCalc.condition
  have := @RelAlg.ToRelCalc.equalColumns
  have := @RelAlg.ToRelCalc.compileFrom
  exact True.intro

/- Compiler proof helpers remain private. -/
example : True := by
  fail_if_success have := @RelAlg.ToRelCalc.columns
  fail_if_success have := @RelAlg.ToRelCalc.lookup
  fail_if_success have := @RelAlg.ToRelCalc.compileFrom_hasHeading
  fail_if_success have := @RelAlg.ToRelCalc.compileFrom_sat
  fail_if_success have :=
    @RelAlg.ToRelCalc.outputHeading_of_hasHeading
  fail_if_success have := @RelAlg.ToRelCalc.answer_eq
  exact True.intro

end RelAlg.RAExpr

------------------------------------------------------------
-- Syntax Without Carrier Dictionaries
------------------------------------------------------------

section

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- Syntactic constants need no carrier equality. -/
example (a : α) (c : Constant ι δ) :
    (RawRAExpr.difference (Rel := Rel) (.singleton a c)
      (.select (.neg (.equalConst a c)) (.singleton a c))).constants =
      [⟨c.sort, c.value⟩, ⟨c.sort, c.value⟩, ⟨c.sort, c.value⟩] := rfl

end

------------------------------------------------------------
-- Projection and Negative Contexts
------------------------------------------------------------

section

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- A projected constant witnesses nullary truth. -/
example (I : Instance Γ δ) (a : α) (c : Constant ι δ) :
    (fun b => nomatch b) ∈
      ((RAExpr.singleton a c).project ∅
        (Finset.empty_subset _)).witness.answer I := by
  rw [RAExpr.witness_correct, RAExpr.eval_project]
  apply (FinRelation.mem_project _ _ _ _).mpr
  refine ⟨fun _ => c.value, ?_, ?_⟩
  · rw [RAExpr.eval_singleton]
    exact Finset.mem_singleton_self _
  · funext b
    exact False.elim (Finset.notMem_empty b.val b.property)

/- A projection to no columns has the nullary heading. -/
omit [Interpretation δ] in
private theorem nullary_projection_heading (a : α) (c : Constant ι δ) :
    (RAExpr.top (Γ := Γ) (δ := δ)).heading =
      ((RAExpr.singleton (Γ := Γ) a c).project ∅
        (Finset.empty_subset _)).heading := by
  apply Heading.eq_of_lookup_eq
  intro b
  change Heading.empty.lookup b =
    ((Heading.singleton a c.sort).project ∅
      (Finset.empty_subset _)).lookup b
  rw [Heading.lookup_empty, Heading.lookup_project]
  exact (ite_eq_right (Finset.notMem_empty b)).symm

/- A right-only constant supplies its bound witness. -/
example (I : Instance Γ δ) (a : α) (c : Constant ι δ) :
    (RAExpr.top.difference
      ((RAExpr.singleton a c).project ∅ (Finset.empty_subset _))
      (nullary_projection_heading a c)).witness.answer I = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  rw [RAExpr.witness_correct, RAExpr.eval_difference] at ht
  have hNot := (FinRelation.mem_difference _ _ _ t).mp ht |>.2
  apply hNot
  apply (FinRelation.mem_reindex _ _ _).mpr
  refine ⟨Tuple.project (fun _ => c.value) ∅
    (Finset.empty_subset _), ?_, ?_⟩
  · rw [RAExpr.eval_project]
    apply (FinRelation.mem_project _ _ _ _).mpr
    refine ⟨fun _ => c.value, ?_, rfl⟩
    rw [RAExpr.eval_singleton]
    exact Finset.mem_singleton_self _
  · funext b
    exact False.elim (Finset.notMem_empty b.val b.property)

/- A constant comparison and its negation are well typed. -/
omit [Interpretation δ] in
private theorem negated_comparison_wf (a : α) (s : ι) (d : δ s) :
    Condition.WellFormed (Heading.singleton a s)
      (.neg (.equalConst a ⟨s, d⟩)) := by
  apply (Condition.wellFormed_neg_iff _ _).mpr
  apply (Condition.wellFormed_equalConst_iff _ _ _).mpr
  exact ⟨Finset.mem_singleton_self _, rfl⟩

/- Negated comparisons retain exactly the unequal value. -/
example (I : Instance Γ δ) (a : α) (s : ι) (c d : δ s)
    (hNe : c ≠ d) :
    (fun _ => c) ∈
      ((RAExpr.singleton a ⟨s, c⟩).select (.neg (.equalConst a ⟨s, d⟩))
        (negated_comparison_wf a s d)).witness.answer I := by
  erw [RAExpr.witness_correct, RAExpr.eval_select]
  apply (FinRelation.mem_select _ _ _).mpr
  constructor
  · rw [RAExpr.eval_singleton]
    exact Finset.mem_singleton_self _
  · erw [Condition.sat_neg_iff, Condition.sat_equalConst_iff]
    intro hValue
    erw [SortedTuple.value?_of_mem (H := Heading.singleton a s) _ a
      (Finset.mem_singleton_self _)] at hValue
    exact hNe (eq_of_heq (Sigma.mk.inj (Option.some.inj hValue)).2)

end

------------------------------------------------------------
-- Composed Operators
------------------------------------------------------------

section

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- A self-join preserves each consistently shared row. -/
example (e : RAExpr Γ δ) (I : Instance Γ δ)
    (t : SortedTuple e.heading δ) (ht : t ∈ e.eval I) :
    Tuple.merge t t ∈
      (e.join e (Heading.Compatible.refl _)).witness.answer I := by
  rw [RAExpr.witness_correct, RAExpr.eval_join]
  apply (FinRelation.mem_naturalJoin _ _ _ _).mpr
  refine ⟨t, ht, t, ht, ?_, rfl⟩
  exact (Tuple.agree_iff _ _ _).mpr (fun _ _ _ => rfl)

/- Renaming and set operations compose through the API. -/
example (e : RAExpr Γ δ) (I : Instance Γ δ)
    (source target : α) (hSource : source ∈ e.heading.attrs)
    (hTarget : target ∉ e.heading.attrs)
    (t : SortedTuple e.heading δ) (ht : t ∈ e.eval I) :
    let r := e.rename source target hSource hTarget
    Tuple.rename t hSource hTarget ∈
      ((r.union (RAExpr.empty r.heading) rfl).difference
        (RAExpr.empty r.heading) rfl).witness.answer I := by
  dsimp only
  erw [RAExpr.witness_correct, RAExpr.eval_difference]
  apply (FinRelation.mem_difference _ _ _ _).mpr
  constructor
  · erw [RAExpr.eval_union]
    apply (FinRelation.mem_union _ _ _ _).mpr
    left
    rw [RAExpr.eval_rename]
    exact (FinRelation.mem_rename _ _ _ _).mpr ⟨t, ht, rfl⟩
  · rw [RAExpr.eval_empty]
    intro hMem
    obtain ⟨u, hu, _⟩ := (FinRelation.mem_reindex _ _ _).mp hMem
    exact Finset.notMem_empty u hu

end

------------------------------------------------------------
-- Empty Sort and Identifier Universes
------------------------------------------------------------

section

open RelAlg

/- No relation symbol needs to exist. -/
local instance : RelationNames Empty where
  decEq := inferInstance

/- No attribute name needs to exist. -/
local instance : Attributes Empty where
  decEq := inferInstance

/- No syntactic sort needs to exist. -/
local instance : Sorts Empty where
  decEq := inferInstance

/- An empty sort family requires no carrier dictionary. -/
local instance : Interpretation (fun _ : Empty => Nat) where
  domain := fun s => nomatch s

/- The empty schema has no heading assignments to supply. -/
private def emptySchema : Schema Empty Empty Empty where
  relations := ∅
  headingOf X := nomatch X.val

/- The instance has no stored relations or data values. -/
private def emptyInstance : Instance emptySchema (fun _ : Empty => Nat) :=
  fun X => nomatch X.val

/- Nullary truth and falsehood survive translation. -/
example :
    (RAExpr.top (Γ := emptySchema) (δ := fun _ : Empty => Nat)).witness.answer
        emptyInstance = {fun a => nomatch a} ∧
      (RAExpr.empty (Γ := emptySchema) (δ := fun _ : Empty => Nat)
        Heading.empty).witness.answer emptyInstance = ∅ := by
  rw [RAExpr.witness_correct, RAExpr.witness_correct,
    RAExpr.eval_top, RAExpr.eval_empty]
  constructor
  · apply congrArg (fun t : SortedTuple (Heading.empty : Heading Empty Empty)
      (fun _ : Empty => Nat) => ({t} : SortedRelation Heading.empty _))
    funext a
    nomatch a
  · rfl

end

------------------------------------------------------------
-- Kernel Observation of the Reference Translation
------------------------------------------------------------

namespace ForwardTheoryKernelTests

/- Tests use natural-number relation identifiers. -/
local instance : RelationNames Nat where
  decEq := inferInstance

/- Ordered natural-number attributes expose enumeration. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Two syntactic sorts share a concrete payload type. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- A closed term view retains every computational field. -/
private inductive TermView where
  | var (name : Nat) (sort : Bool)
  | value (sort : Bool) (value : Nat)
  deriving DecidableEq

/- A closed formula view supports structural comparison. -/
private inductive FormulaView where
  | top
  | bot
  | eq (left right : TermView)
  | rel (name : Nat) (args : List (Nat × TermView))
  | neg (body : FormulaView)
  | conj (left right : FormulaView)
  | disj (left right : FormulaView)
  | implies (left right : FormulaView)
  | ex (name : Nat) (sort : Bool) (body : FormulaView)
  | all (name : Nat) (sort : Bool) (body : FormulaView)
  deriving DecidableEq

/- Inspect both the sort tag and the entire payload. -/
private def termView : RelCalc.Term Bool (fun _ => Nat) → TermView
  | .var x => .var x.name x.sort
  | .const value => .value value.sort value.value

/- Traverse every branch of the generated syntax. -/
private def formulaView :
    RelCalc.RawFormula Nat Nat Bool (fun _ => Nat) → FormulaView
  | .top => .top
  | .bot => .bot
  | .eq t u => .eq (termView t) (termView u)
  | .rel X args => .rel X (args.map fun p => (p.1, termView p.2))
  | .neg φ => .neg (formulaView φ)
  | .conj φ ψ => .conj (formulaView φ) (formulaView ψ)
  | .disj φ ψ => .disj (formulaView φ) (formulaView ψ)
  | .implies φ ψ => .implies (formulaView φ) (formulaView ψ)
  | .exists x φ => .ex x.name x.sort (formulaView φ)
  | .forall x φ => .all x.name x.sort (formulaView φ)

/- Observe the complete body and named output list. -/
private def queryView (q : RelCalc.RawQuery Nat Nat Bool (fun _ => Nat)) :
    FormulaView × List (Nat × Nat × Bool) :=
  (formulaView q.body, q.output.map fun p => (p.1, p.2.name, p.2.sort))

/- Stored attributes deliberately begin out of order. -/
private def stored : Heading Nat Bool :=
  ⟨{4, 1}, fun a => if a.val = 1 then false else true⟩

/- The sole stored relation uses those two local sorts. -/
private def schema : Schema Nat Nat Bool :=
  ⟨{0}, fun _ => stored⟩

/- The relation atom lists its columns in sorted order. -/
private def atom : FormulaView :=
  .rel 0 [(1, .var 0 false), (4, .var 1 true)]

/- A checked rename relabels one stored column. -/
private def renamed : RelAlg.RAExpr schema (fun _ => Nat) :=
  (RelAlg.RAExpr.relation ⟨0, by decide⟩).rename 1 9 (by decide) (by decide)

/- A checked projection keeps the other column. -/
private def projected : RelAlg.RAExpr schema (fun _ => Nat) :=
  (RelAlg.RAExpr.relation ⟨0, by decide⟩).project {4} (by decide)

/- The DBLib import reduces the complete renamed query. -/
example : queryView renamed.toRelCalc.raw =
    (atom, [(9, 0, false), (4, 1, true)]) := by decide

/- The computed heading lists the renamed attributes. -/
example : renamed.toRelCalc.heading.attrs = {9, 4} := by decide

/- Each computed sort follows its output variable. -/
example : renamed.toRelCalc.heading.sort ⟨9, by decide⟩ = false ∧
    renamed.toRelCalc.heading.sort ⟨4, by decide⟩ = true := by decide

/- Projection binds exactly the omitted variable. -/
example : queryView projected.toRelCalc.raw =
    (.ex 0 false atom, [(4, 1, true)]) := by decide

/- The projected heading computes one attribute and sort. -/
example : projected.toRelCalc.heading.attrs = {4} ∧
    projected.toRelCalc.heading.sort ⟨4, by decide⟩ = true := by decide

end ForwardTheoryKernelTests
