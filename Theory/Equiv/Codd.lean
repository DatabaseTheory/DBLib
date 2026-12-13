/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.Core.Query
public import Theory.RelAlg.ToRelCalc
public import Theory.RelCalc.ToRelAlg

/-!
Codd's theorem for named, sorted finite relations.

Algebra uses relation symbols, direct-value singletons,
selection, projection, rename, natural join, union, and
difference, together with `empty H` and nullary `top`.
Calculus uses relation and equality atoms, Boolean
connectives, and existential and universal quantifiers.
Its named outputs cover exactly the free variables;
several output attributes may name the same variable.

Calculus answers use each sort's values from the whole
instance and all constants of the whole query. Quantifiers
and free-output range guards use these fixed active
domains, which may be empty. Schema sorts remain local
to each relation heading. `Interpretation` supplies
inhabited carriers with decidable equality; an explicit
fresh-attribute operation supplies arbitrarily many names.

The directional existence proofs use the verified
reference translators, choosing identifier orders
classically. Their witnesses preserve headings and all
instance answers. The translators have qualified kernel
reduction contracts; existence and `codd` do not.

Key declarations:

* `RelAlgRelCalc.codd`
-/

namespace RelAlgRelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ] {Γ : Schema Rel α ι}

/--
Algebra and active-domain calculus define the same finite
relation functions at a fixed heading. The algebra includes
`empty H` and nullary `top`; calculus permits repeated
output variables and uses whole-instance values and all
whole-query constants for its active domains.

The freshness law supplies temporary attribute names.
Each well-formed expression or query is chosen once,
before quantifying over input instances. Witnesses come
from the public directional existence theorems and
semantic correspondence laws.
-/
public theorem codd
    (fresh : Finset α → α) (hFresh : ∀ A, fresh A ∉ A)
    (H : Heading α ι) (F : Instance Γ δ → SortedRelation H δ) :
    (∃ (e : RelAlg.RawRAExpr Rel α ι δ) (h : e.HasHeading Γ H),
      ∀ I, (⟨e, H, h⟩ : RelAlg.RAExpr Γ δ).eval I = F I) ↔
    (∃ (q : RelCalc.RawQuery Rel α ι δ) (h : q.HasHeading Γ H),
      ∀ I, (⟨q, H, h⟩ : RelCalc.Query Γ δ).answer I = F I) := by
  constructor
  · rintro ⟨e, h, hF⟩
    obtain ⟨⟨q, K, hQ⟩, hEquivalent⟩ :=
      (⟨e, H, h⟩ : RelAlg.RAExpr Γ δ).exists_relCalc
    have hHeading := QueryDenotation.heading_eq hEquivalent
    change H = K at hHeading
    subst K
    refine ⟨q, hQ, fun I => ?_⟩
    have hEval := eq_of_heq
      (Sigma.mk.inj (QueryDenotation.eval_eq hEquivalent I)).2
    exact hEval.symm.trans (hF I)
  · rintro ⟨q, h, hF⟩
    obtain ⟨⟨e, K, hE⟩, hEquivalent⟩ :=
      (⟨q, H, h⟩ : RelCalc.Query Γ δ).exists_relAlg fresh hFresh
    have hHeading := QueryDenotation.heading_eq hEquivalent
    change K = H at hHeading
    subst K
    refine ⟨e, hE, fun I => ?_⟩
    have hEval := eq_of_heq
      (Sigma.mk.inj (QueryDenotation.eval_eq hEquivalent I)).2
    exact hEval.trans (hF I)

end RelAlgRelCalc
