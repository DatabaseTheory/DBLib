/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import DBLib.RelAlg.Syntax

/-!
Ordinary-import clients build checked expressions and
prove their structural properties through the DBLib API.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Checked Syntax Clients
------------------------------------------------------------

section

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- Empty syntax explicitly specifies its output heading. -/
example (H : Heading α ι) :
    (RawRAExpr.empty H : RawRAExpr Rel α ι δ).HasHeading Γ H :=
  .empty H

/- Nullary truth requires no attribute or sort witness. -/
example : (RAExpr.top : RAExpr Γ δ).heading = Heading.empty := rfl

/- Compose typing rules without any reference checker. -/
example {left right : RawRAExpr Rel α ι δ} {H : Heading α ι}
    (hLeft : left.HasHeading Γ H) (hRight : right.HasHeading Γ H)
    (A : Finset α) (hAH : A ⊆ H.attrs) :
    (RawRAExpr.project A (.union left right)).HasHeading Γ (H.project A hAH) :=
  .project A (.union hLeft hRight) hAH

/- Attribute equality uses the public condition API. -/
example (H : Heading α ι) (a b : H.attrs) (hSort : H.sort a = H.sort b) :
    Condition.WellFormed H (.equalAttrs a.val b.val : Condition α ι δ) :=
  (Condition.wellFormed_equalAttrs_iff H a.val b.val).mpr
    ⟨a.property, b.property, hSort⟩

/- The condition specification stays hidden to clients. -/
example (H : Heading α ι) :
    Condition.WellFormed H (.top : Condition α ι δ) := by
  fail_if_success unfold Condition.WellFormed
  exact Condition.wellFormed_top H

/- Checked selection composes with checked union. -/
example (expr : RAExpr Γ δ) :
    ((expr.select .top (Condition.wellFormed_top _)).union expr rfl).raw =
      .union (.select .top expr.raw) expr.raw := rfl

/- Checked equality does not expose heading transports. -/
example (left right : RAExpr Γ δ) (hRaw : left.raw = right.raw) :
    left = right :=
  RAExpr.ext hRaw

/- Collect the relation names mentioned by raw syntax. -/
private def mentionedRelations : RawRAExpr Rel α ι δ → Finset Rel
  | .relation name => {name}
  | .empty _ => ∅
  | .top => ∅
  | .singleton _ _ => ∅
  | .select _ expr => mentionedRelations expr
  | .project _ expr => mentionedRelations expr
  | .join left right => mentionedRelations left ∪ mentionedRelations right
  | .rename _ _ expr => mentionedRelations expr
  | .union left right => mentionedRelations left ∪ mentionedRelations right
  | .difference left right => mentionedRelations left ∪ mentionedRelations right

/- Checked induction bounds the used relation names. -/
example (expr : RAExpr Γ δ) : mentionedRelations expr.raw ⊆ Γ.relations := by
  induction expr using RAExpr.induction with
  | hRelation X =>
      exact Finset.singleton_subset_iff.mpr X.property
  | hEmpty H => exact Finset.empty_subset _
  | hTop => exact Finset.empty_subset _
  | hSingleton attr constant => exact Finset.empty_subset _
  | hSelect expr condition hCondition ih => exact ih
  | hProject expr A hA ih => exact ih
  | hJoin left right hCompatible ihLeft ihRight =>
      exact Finset.union_subset ihLeft ihRight
  | hRename expr source target hSource hTarget ih => exact ih
  | hUnion left right hHeading ihLeft ihRight =>
      exact Finset.union_subset ihLeft ihRight
  | hDifference left right hHeading ihLeft ihRight =>
      exact Finset.union_subset ihLeft ihRight

end
