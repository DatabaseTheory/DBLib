/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.Core.Instance

/-!
A query denotation packages a heading with a finite-relation
function on database instances. Ordinary equality compares
both the heading and all results, independently of any
query language or translation.

Key declarations:

* `QueryDenotation`
-/

------------------------------------------------------------
-- Query Denotations
------------------------------------------------------------

/-- A heading and its relation function on instances. -/
public abbrev QueryDenotation
    {Rel α ι : Type}
    [RelationNames Rel] [Attributes α] [Sorts ι]
    (Γ : Schema Rel α ι) (δ : ι → Type) [Interpretation δ] :=
  Σ H : Heading α ι, Instance Γ δ → SortedRelation H δ

namespace QueryDenotation

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/-- Pointwise equality at one heading equates packages. -/
public theorem of_eval_eq
    {H : Heading α ι} {F G : Instance Γ δ → SortedRelation H δ}
    (hEval : ∀ I, F I = G I) :
    (⟨H, F⟩ : QueryDenotation Γ δ) = ⟨H, G⟩ :=
  congrArg (Sigma.mk H) (funext hEval)

/-- Equal denotations have the same syntactic heading. -/
public theorem heading_eq {p q : QueryDenotation Γ δ}
    (h : p = q) : p.1 = q.1 :=
  congrArg Sigma.fst h

/-- Equal denotations give equal heading/result packages. -/
public theorem eval_eq {p q : QueryDenotation Γ δ}
    (h : p = q) (I : Instance Γ δ) :
    (⟨p.1, p.2 I⟩ : Σ H, SortedRelation H δ) = ⟨q.1, q.2 I⟩ :=
  congrArg (fun p : QueryDenotation Γ δ =>
    (⟨p.1, p.2 I⟩ : Σ H, SortedRelation H δ)) h

end QueryDenotation
