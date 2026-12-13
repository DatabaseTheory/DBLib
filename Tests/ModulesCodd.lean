/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.Equiv.Codd
import Lean

/-!
Ordinary-import clients of active-domain Codd equivalence.
Every witness preserves the source heading and is chosen
once for all input instances. The reference translators
that prove both existence theorems are ordinary API here;
their required computational support remains public.
Proof helpers stay private, and the endpoints rely on
standard axioms only. These clients use theorem interfaces
without reducing either translation.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Reference API, Hidden Helpers, and Axioms
------------------------------------------------------------

/- Both reference translators are ordinary API here. -/
run_meta do
  let env ← Lean.getEnv
  for name in [`RelAlg.RawRAExpr.toRelCalc,
      `RelAlg.RawRAExpr.toRelCalc_hasHeading,
      `RelAlg.RAExpr.toRelCalc, `RelAlg.RAExpr.toRelCalc_correct,
      `RelAlg.RAExpr.exists_relCalc,
      `RelAlg.ToRelCalc.allocate, `RelAlg.ToRelCalc.condition,
      `RelAlg.ToRelCalc.equalColumns, `RelAlg.ToRelCalc.compileFrom,
      `RelCalc.RawQuery.toRelAlg,
      `RelCalc.RawQuery.toRelAlg_hasHeading,
      `RelCalc.Query.toRelAlg, `RelCalc.Query.toRelAlg_correct,
      `RelCalc.Query.exists_relAlg,
      `VariableContext.output, `VariableContext.heading,
      `RelCalc.RawFormula.variablesList, `RelCalc.RawQuery.variablesList,
      `RelAlg.unaryDomainRaw, `RelAlg.productColumnsRaw,
      `RelAlg.domainProductRaw, `RelAlg.padRaw,
      `RelAlg.outputConditions, `RelAlg.formatOutputRaw,
      `RelCalc.AlgebraicAtoms.equalityRaw,
      `RelCalc.AlgebraicAtoms.argumentConditions,
      `RelCalc.AlgebraicAtoms.relationRaw,
      `RelCalc.ToRelAlg.reservedAttributes,
      `RelCalc.ToRelAlg.compileFormula] do
    unless env.contains name do
      throwError "reference translation API missing: {name}"

/- Public statements mention no private proof helpers. -/
run_meta do
  for name in [`RelAlg.RawRAExpr.toRelCalc,
      `RelAlg.RawRAExpr.toRelCalc_hasHeading,
      `RelAlg.RAExpr.toRelCalc, `RelAlg.RAExpr.toRelCalc_correct,
      `RelAlg.RAExpr.exists_relCalc,
      `RelAlg.ToRelCalc.allocate, `RelAlg.ToRelCalc.condition,
      `RelAlg.ToRelCalc.equalColumns, `RelAlg.ToRelCalc.compileFrom,
      `RelCalc.RawQuery.toRelAlg,
      `RelCalc.RawQuery.toRelAlg_hasHeading,
      `RelCalc.Query.toRelAlg, `RelCalc.Query.toRelAlg_correct,
      `RelCalc.Query.exists_relAlg,
      `VariableContext.output, `VariableContext.heading,
      `RelCalc.RawFormula.variablesList, `RelCalc.RawQuery.variablesList,
      `RelAlg.unaryDomainRaw, `RelAlg.productColumnsRaw,
      `RelAlg.domainProductRaw, `RelAlg.padRaw,
      `RelAlg.outputConditions, `RelAlg.formatOutputRaw,
      `RelCalc.AlgebraicAtoms.equalityRaw,
      `RelCalc.AlgebraicAtoms.argumentConditions,
      `RelCalc.AlgebraicAtoms.relationRaw,
      `RelCalc.ToRelAlg.reservedAttributes,
      `RelCalc.ToRelAlg.compileFormula] do
    let info ← Lean.getConstInfo name
    for dependency in info.type.getUsedConstants do
      if Lean.isPrivateName dependency then
        throwError "private name in public type: {dependency}"

/-
Compiler proof helpers stay private. Plain-name probes
are vacuous under renames; the positive checks above carry
the evidence.
-/
run_meta do
  let env ← Lean.getEnv
  for name in [`RelAlgRelCalc.Equivalent,
      `RelAlgRelCalc.Equivalent.of_eval_eq,
      `RelAlgRelCalc.Equivalent.heading_eq,
      `RelAlgRelCalc.Equivalent.eval_eq,
      `RelAlg.ToRelCalc.columns,
      `RelAlg.ToRelCalc.lookup,
      `RelAlg.ToRelCalc.compileFrom_hasHeading,
      `RelAlg.ToRelCalc.compileFrom_sat,
      `RelAlg.ToRelCalc.outputHeading_of_hasHeading,
      `RelAlg.ToRelCalc.answer_eq,
      `RelCalc.ToRelAlg.schema_subset_reservedAttributes,
      `RelCalc.ToRelAlg.output_subset_reservedAttributes,
      `RelCalc.ToRelAlg.mem_compileFormula_adom,
      `RelCalc.ToRelAlg.contextTuple,
      `RelCalc.ToRelAlg.compileFormula_hasHeading,
      `RelCalc.ToRelAlg.compileFormula_correct,
      `RelCalc.ToRelAlg.compileQuery,
      `RelCalc.ToRelAlg.eval_eq] do
    if (env.find? name).isSome then
      throwError "proof helper exposed as an ordinary API: {name}"

/- Endpoints and Codd rely on standard axioms only. -/
run_meta do
  let env ← Lean.getEnv
  for n in [`RelAlgRelCalc.codd, `RelAlg.RAExpr.exists_relCalc,
      `RelCalc.Query.exists_relAlg, `RelAlg.RAExpr.toRelCalc_correct,
      `RelCalc.Query.toRelAlg_correct] do
    unless env.contains n do
      throwError "missing: {n}"
    for a in (← Lean.collectAxioms n) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "unexpected axiom in {n}: {a}"

------------------------------------------------------------
-- Expressive Equivalence Clients
------------------------------------------------------------

section

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}
variable (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)

/- One calculus query represents an algebra expression. -/
example (e : RelAlg.RAExpr Γ δ) :
    ∃ (q : RelCalc.RawQuery Rel α ι δ)
      (h : q.HasHeading Γ e.heading),
      ∀ I, (⟨q, e.heading, h⟩ : RelCalc.Query Γ δ).answer I = e.eval I := by
  apply (RelAlgRelCalc.codd fresh hFresh e.heading (fun I => e.eval I)).mp
  exact ⟨e.raw, e.wf, fun _ => rfl⟩

/- One algebra expression represents a calculus query. -/
example (q : RelCalc.Query Γ δ) :
    ∃ (e : RelAlg.RawRAExpr Rel α ι δ)
      (h : e.HasHeading Γ q.heading),
      ∀ I, (⟨e, q.heading, h⟩ : RelAlg.RAExpr Γ δ).eval I = q.answer I := by
  apply (RelAlgRelCalc.codd fresh hFresh q.heading (fun I => q.answer I)).mpr
  exact ⟨q.raw, q.hasHeading, fun _ => rfl⟩

/- Empty answers are representable at every heading. -/
example (H : Heading α ι) :
    ∃ (q : RelCalc.RawQuery Rel α ι δ) (h : q.HasHeading Γ H),
      ∀ I, (⟨q, H, h⟩ : RelCalc.Query Γ δ).answer I = ∅ := by
  apply (RelAlgRelCalc.codd fresh hFresh H (fun _ => ∅)).mp
  refine ⟨.empty H, .empty H, ?_⟩
  intro I
  exact RelAlg.RAExpr.eval_empty H I

/- Nullary truth is one fixed query for every instance. -/
example (t : SortedTuple (Heading.empty : Heading α ι) δ) :
    ∃ (q : RelCalc.RawQuery Rel α ι δ)
      (h : q.HasHeading Γ Heading.empty),
      ∀ I, (⟨q, Heading.empty, h⟩ : RelCalc.Query Γ δ).answer I = {t} := by
  apply (RelAlgRelCalc.codd fresh hFresh Heading.empty (fun _ => {t})).mp
  refine ⟨.top, .top, ?_⟩
  intro I
  change RelAlg.RAExpr.top.eval I = {t}
  rw [RelAlg.RAExpr.eval_top]
  apply congrArg (fun u : SortedTuple (Heading.empty : Heading α ι) δ =>
    ({u} : SortedRelation Heading.empty δ))
  funext a
  exact False.elim (Finset.notMem_empty a.val a.property)

end
