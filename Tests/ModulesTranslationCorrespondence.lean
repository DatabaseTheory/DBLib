/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.Core.Query
import Lean

/-!
Ordinary-import checks for language-neutral denotations.
Functions at one heading are compared pointwise; packages
at possibly different headings expose both heading and
result equality. No algebra or calculus import is needed.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Language-Neutral Public Clients
------------------------------------------------------------

/- The generic interface imports neither query language. -/
run_meta do
  let env ← Lean.getEnv
  for name in [`RelAlg.RAExpr, `RelCalc.Query,
      `RelAlgRelCalc.Equivalent] do
    if env.contains name then
      throwError "language-specific declaration imported: {name}"
  for name in [`QueryDenotation, `QueryDenotation.of_eval_eq,
      `QueryDenotation.heading_eq, `QueryDenotation.eval_eq] do
    let info ← Lean.getConstInfo name
    for dependency in info.type.getUsedConstants do
      if Lean.isPrivateName dependency then
        throwError "private name in generic public type: {dependency}"

section

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Any relation-valued function supplies a denotation. -/
example (H : Heading α ι) (F : Instance Γ δ → SortedRelation H δ) :
    QueryDenotation Γ δ :=
  ⟨H, F⟩

/- Equality at a common heading compares whole functions. -/
example {H : Heading α ι}
    {F G : Instance Γ δ → SortedRelation H δ}
    (hEval : ∀ I, F I = G I) :
    (⟨H, F⟩ : QueryDenotation Γ δ) = ⟨H, G⟩ :=
  QueryDenotation.of_eval_eq hEval

/- Equal packages expose the heading and typed answers. -/
example {p q : QueryDenotation Γ δ} (h : p = q)
    (I : Instance Γ δ) :
    p.1 = q.1 ∧
      (⟨p.1, p.2 I⟩ : Σ H, SortedRelation H δ) = ⟨q.1, q.2 I⟩ :=
  ⟨QueryDenotation.heading_eq h, QueryDenotation.eval_eq h I⟩

/- The abbreviation supports ordinary equality laws. -/
example (p q r : QueryDenotation Γ δ) (hPQ : p = q) (hQR : q = r) :
    p = p ∧ q = p ∧ p = r :=
  ⟨rfl, hPQ.symm, hPQ.trans hQR⟩

/- Packaged results recover equality at a shared heading. -/
example {H : Heading α ι}
    {F G : Instance Γ δ → SortedRelation H δ}
    (h : (⟨H, F⟩ : QueryDenotation Γ δ) = ⟨H, G⟩)
    (I : Instance Γ δ) : F I = G I :=
  eq_of_heq (Sigma.mk.inj (QueryDenotation.eval_eq h I)).2

/- A packaged witness can be viewed at its fixed heading. -/
example (H : Heading α ι) (F : Instance Γ δ → SortedRelation H δ)
    (h : ∃ p : QueryDenotation Γ δ, p = ⟨H, F⟩) :
    ∃ G : Instance Γ δ → SortedRelation H δ, ∀ I, G I = F I := by
  obtain ⟨⟨K, G⟩, h⟩ := h
  have hHeading : K = H := QueryDenotation.heading_eq h
  subst K
  exact ⟨G, fun I =>
    eq_of_heq (Sigma.mk.inj (QueryDenotation.eval_eq h I)).2⟩

end
