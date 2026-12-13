/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.RelAlg.Syntax
public import Executable.RelAlg.Decoding

/-!
Typed evaluation recomputes the heading from raw syntax
and decodes finite graphs at that computational heading.
The result contains an actual finite relation, paired
with its heading. Its equality to the theoretical result
is propositional; execution does not cast the relation
to the checked expression's stored heading.
-/

------------------------------------------------------------
-- Typed Evaluation
------------------------------------------------------------

namespace RelAlg.Eval

attribute [local instance] DataValue.decEq

variable {Rel α ι : Type} [RelationNames Rel]
variable [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- A checked expression cannot fail heading computation. -/
omit [Interpretation δ] in
private theorem heading_ne_none (e : RAExpr Γ δ)
    (hNone : e.raw.heading? Γ = none) : False := by
  have hSome :=
    (RawRAExpr.heading?_eq_some_iff e.raw Γ e.heading).mpr e.wf
  rw [hNone] at hSome
  cases hSome

/--
Evaluate to a finite relation at a computed heading.

API tags: `kernel-reducible`.
Input syntax, schema headings, tuples, and supplied
dictionaries must reduce. Carrier casts used by
`DataValue.decEq` and `decodeTuple` must reduce.
The checked expression's stored heading need not reduce.
-/
@[expose] public def evaluate (e : RAExpr Γ δ) (I : Instance Γ δ) :
    Σ H : Heading α ι, SortedRelation H δ :=
  match hHeading : e.raw.heading? Γ with
  | none => False.elim (by exact heading_ne_none e hHeading)
  | some H =>
      let checked : RAExpr Γ δ :=
        ⟨e.raw, H,
          (RawRAExpr.heading?_eq_some_iff e.raw Γ H).mp hHeading⟩
      ⟨H, decodeRelation H (eval checked I) (by
        intro r hMem
        rw [eval_eq_encode checked I] at hMem
        exact rowWF_of_mem_encodeRelation (checked.eval I) hMem)⟩

/--
Typed execution equals the theoretical result as a pair
of a heading and its finite relation.
-/
public theorem evaluate_eq (e : RAExpr Γ δ) (I : Instance Γ δ) :
    evaluate e I = ⟨e.heading, e.eval I⟩ := by
  unfold evaluate
  split
  · next hNone => exact False.elim (heading_ne_none e hNone)
  · next H hHeading =>
      let checked : RAExpr Γ δ :=
        ⟨e.raw, H,
          (RawRAExpr.heading?_eq_some_iff e.raw Γ H).mp hHeading⟩
      have hChecked : checked = e := RAExpr.ext rfl
      have hWF : ∀ r ∈ eval checked I, RowWF H r := by
        intro r hMem
        rw [eval_eq_encode checked I] at hMem
        exact rowWF_of_mem_encodeRelation (checked.eval I) hMem
      change (⟨H, decodeRelation H (eval checked I) hWF⟩ :
        Σ K, SortedRelation K δ) = _
      have hDecode : decodeRelation H (eval checked I) hWF =
          checked.eval I := by
        simpa only [eval_eq_encode] using
          decodeRelation_encodeRelation (checked.eval I)
      rw [hDecode]
      exact congrArg
        (fun q : RAExpr Γ δ =>
          (⟨q.heading, q.eval I⟩ : Σ K, SortedRelation K δ)) hChecked

end RelAlg.Eval
