/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import DBLib.Core.Instance

/-!
Fixed active domains contain explicitly supplied constants
and every cell of the whole database instance. The family
is independent of an algebra construction or recursion.

Key declarations:

* `RelAlg.activeDomain`
* `RelAlg.mem_activeDomain`
-/


------------------------------------------------------------
-- Fixed Active Domains
------------------------------------------------------------

namespace RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/--
Values of one sort from constants and the whole instance.
The family stays fixed while an algebra expression runs.
-/
public def activeDomain (C : List (DataValue δ)) (I : Instance Γ δ)
    (s : ι) : Set (δ s) :=
  {d | (⟨s, d⟩ : DataValue δ) ∈ C ∨
    ∃ X : Γ.relations, ∃ t ∈ I X, ∃ b : Γ.attrs X,
      (⟨s, d⟩ : DataValue δ) = ⟨Γ.sort X b, t b⟩}

/-- Domain values come from constants or instance cells. -/
public theorem mem_activeDomain (C : List (DataValue δ))
    (I : Instance Γ δ) (s : ι) (d : δ s) :
    d ∈ activeDomain C I s ↔
      (⟨s, d⟩ : DataValue δ) ∈ C ∨
        ∃ X : Γ.relations, ∃ t ∈ I X, ∃ b : Γ.attrs X,
          (⟨s, d⟩ : DataValue δ) = ⟨Γ.sort X b, t b⟩ :=
  Iff.rfl

end RelAlg
