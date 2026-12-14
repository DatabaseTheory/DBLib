/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Executable.RelCalc.AdomSemantics

/-!
Checked query outputs have a computational heading built
from the raw output list. Evaluation returns a finite
relation at that heading, together with the heading.

The correctness theorem identifies this dependent pair
with the mathematical query answer. Heading alignment
is confined to proofs; runtime data is never cast back
to the stored mathematical heading.
-/

namespace RelCalc.Eval

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/--
Evaluate to a computational heading and finite relation.

API tags: `kernel-reducible`.
Requires reducing raw syntax, schema and instance data,
equality dictionaries, and demanded carrier-type casts.
The stored output heading need not reduce. Input schema
headings must support the computations in `answer`.
-/
@[expose] public def evaluate [Interpretation δ]
    (q : Query Γ δ) (I : Instance Γ δ) :
    (H : Heading α ι) × SortedRelation H δ :=
  let checked : Query Γ δ := {
    raw := q.raw
    heading := VariableContext.outputHeading q.raw.output
    hasHeading := by
      rw [VariableContext.outputHeading_eq q.raw.output q.heading
        q.hasHeading.distinct q.hasHeading.attrs q.hasHeading.sorts]
      exact q.hasHeading }
  ⟨checked.heading, answer checked I⟩

/-- Evaluation agrees with the mathematical answer pair. -/
public theorem evaluate_eq [Interpretation δ]
    (q : Query Γ δ) (I : Instance Γ δ) :
    evaluate q I = ⟨q.heading, q.answer I⟩ := by
  unfold evaluate
  extract_lets checked
  have hChecked : checked = q := by
    cases q with
    | mk raw heading h =>
      dsimp only [checked]
      rw [Query.mk.injEq]
      exact ⟨rfl, VariableContext.outputHeading_eq raw.output heading
        h.distinct h.attrs h.sorts⟩
  rw [answer_eq, hChecked]

end RelCalc.Eval
