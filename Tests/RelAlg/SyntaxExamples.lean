/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import DBLib.RelAlg.Syntax

/-!
Reference heading checks and conversion reduce through
ordinary imports. Cases cover successful and rejected
conditions and expressions, including nullary headings.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Public Typing-Judgment API
------------------------------------------------------------

section

open RelAlg

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- Compose typing rules without unfolding any checker. -/
example {left right : RawRAExpr Rel α ι δ} {H : Heading α ι}
    (hLeft : left.HasHeading Γ H) (hRight : right.HasHeading Γ H)
    (A : Finset α) (hAH : A ⊆ H.attrs) :
    (RawRAExpr.project A (.union left right)).HasHeading Γ (H.project A hAH) :=
  .project A (.union hLeft hRight) hAH

/- Computed headings give mathematical typing evidence. -/
example (expr : RawRAExpr Rel α ι δ) (H : Heading α ι)
    (hComputed : expr.heading? Γ = some H) : expr.HasHeading Γ H :=
  (RawRAExpr.heading?_eq_some_iff expr Γ H).mp hComputed

/- Derivations characterize conversion success publicly. -/
example (expr : RawRAExpr Rel α ι δ) (H : Heading α ι)
    (hHeading : expr.HasHeading Γ H) : (expr.toRAExpr? Γ).isSome = true :=
  (RawRAExpr.toRAExpr?_isSome_iff expr Γ).mpr ⟨H, hHeading⟩

/- The public conversion theorem preserves syntax. -/
example (expr : RawRAExpr Rel α ι δ) (checked : RAExpr Γ δ)
    (hConversion : expr.toRAExpr? Γ = some checked) : checked.raw = expr :=
  RawRAExpr.raw_eq_of_toRAExpr?_eq_some hConversion

end

------------------------------------------------------------
-- Test Vocabulary And Domains
------------------------------------------------------------

section

open RelAlg

/-
  Relation names used by the relational-algebra kernel
  regressions.
-/
private inductive KernelTestRel
  | left
  | right
  | incompatible
  | truth
  | falsity
  | missing
  deriving DecidableEq

/-
  The reducible relation-name dictionary used only in
  these tests.
-/
@[reducible] private def kernelTestRelationNames :
    RelationNames KernelTestRel where
  decEq := inferInstance

attribute [local instance] kernelTestRelationNames

/-
  Attribute names used by the relational-algebra kernel
  regressions.
-/
private inductive KernelTestAttr
  | key
  | flag
  | payload
  | renamed
  deriving DecidableEq

/-
  The reducible attribute dictionary used only in these
  tests.
-/
@[reducible] private def kernelTestAttributes : Attributes KernelTestAttr where
  decEq := inferInstance

attribute [local instance] kernelTestAttributes

/-
  Syntactic domain sorts used by the relational-algebra
  kernel regressions.
-/
private inductive KernelTestSort
  | identifier
  | alternateIdentifier
  | boolean
  deriving DecidableEq

/-
  The reducible domain-sort dictionary used only in these
  tests.
-/
@[reducible] private def kernelTestSorts : Sorts KernelTestSort where
  decEq := inferInstance

attribute [local instance] kernelTestSorts

/-
  Semantic constants and tuple coordinates use small
  reducible carriers in these tests.
-/
private abbrev kernelTestCarrier : KernelTestSort → Type
  | .identifier => Fin 3
  | .alternateIdentifier => Fin 3
  | .boolean => Bool

/-
  The relation-local test sort assignment deliberately
  includes one incompatible shared key.
-/
private abbrev kernelTestSort
    (X : KernelTestRel)
    (a : KernelTestAttr) :
    KernelTestSort :=
  match X, a with
  | .left, .flag => .boolean
  | .incompatible, _ => .boolean
  | _, _ => .identifier

/-
  The test schema includes compatible, incompatible,
  nullary, and absent relation names.
-/
private abbrev kernelTestSchema :
    Schema KernelTestRel KernelTestAttr KernelTestSort where
  relations := {.left, .right, .incompatible, .truth, .falsity}
  headingOf X :=
    { attrs := match X.val with
        | .left => {.key, .flag}
        | .right => {.key, .payload}
        | .incompatible => {.key}
        | .truth => ∅
        | .falsity => ∅
        | .missing => ∅
      sort := fun a => kernelTestSort X.val a.val }

/- The member-indexed name of the left input relation. -/
private abbrev kernelTestLeft : kernelTestSchema.relations :=
  ⟨.left, by decide⟩

/- The member-indexed name of the right input relation. -/
private abbrev kernelTestRight : kernelTestSchema.relations :=
  ⟨.right, by decide⟩

/-
  The identifier one constant used in selection
  regressions.
-/
private def kernelTestIdOne : Constant KernelTestSort kernelTestCarrier :=
  ⟨.identifier, 1⟩

/-
  A differently sorted identifier constant shares the
  identifier carrier without its sort.
-/
private def kernelTestAlternateIdOne :
    Constant KernelTestSort kernelTestCarrier :=
  ⟨.alternateIdentifier, 1⟩

/-
  The true Boolean constant used in selection regressions.
-/
private def kernelTestTrue : Constant KernelTestSort kernelTestCarrier :=
  ⟨.boolean, true⟩

/-
  The common raw expression type used throughout the
  tests.
-/
private abbrev KernelTestExpr :=
  RawRAExpr KernelTestRel KernelTestAttr KernelTestSort kernelTestCarrier

/-
  Decide the public expression well-formedness judgment.
-/
private def kernelTestWellFormed (e : KernelTestExpr) : Bool :=
  decide (RawRAExpr.WellFormed kernelTestSchema e)

/-
  Observe whether raw syntax converts to a checked
  expression.
-/
private def kernelTestConversionSucceeds (e : KernelTestExpr) : Bool :=
  (e.toRAExpr? kernelTestSchema).isSome

/-
  Extract the attributes of an expression's computed
  heading.
-/
private def kernelTestComputedAttrs (e : KernelTestExpr) :
    Option (Finset KernelTestAttr) :=
  (e.heading? kernelTestSchema).map Heading.attrs

/-
  Look up an attribute's sort when heading computation
  succeeds.
-/
private def kernelTestComputedSort
    (e : KernelTestExpr)
    (a : KernelTestAttr) :
    Option KernelTestSort :=
  (e.heading? kernelTestSchema).bind fun H => Heading.lookup H a

------------------------------------------------------------
-- Condition Well-Formedness Regressions
------------------------------------------------------------

/- `top` is well formed for every heading. -/
example :
    Condition.WellFormed
      (δ := kernelTestCarrier)
      (kernelTestSchema.headingOf kernelTestLeft)
      .top := by
  decide

/- `bot` is well formed for every heading. -/
example :
    Condition.WellFormed
      (δ := kernelTestCarrier)
      (kernelTestSchema.headingOf kernelTestLeft)
      .bot := by
  decide

/- Equal live attributes with one sort are well formed. -/
example :
    Condition.WellFormed
      (δ := kernelTestCarrier)
      (kernelTestSchema.headingOf kernelTestRight)
      (.equalAttrs .key .payload) := by
  decide

/- Differently sorted live attributes are rejected. -/
example :
    ¬Condition.WellFormed
      (δ := kernelTestCarrier)
      (kernelTestSchema.headingOf kernelTestLeft)
      (.equalAttrs .key .flag) := by
  decide

/- An absent attribute invalidates attribute equality. -/
example :
    ¬Condition.WellFormed
      (δ := kernelTestCarrier)
      (kernelTestSchema.headingOf kernelTestLeft)
      (.equalAttrs .key .renamed) := by
  decide

/- A missing left attribute is likewise rejected. -/
example :
    ¬Condition.WellFormed
      (δ := kernelTestCarrier)
      (kernelTestSchema.headingOf kernelTestLeft)
      (.equalAttrs .renamed .key) := by
  decide

/- A live attribute may be compared at its own sort. -/
example :
    Condition.WellFormed
      (kernelTestSchema.headingOf kernelTestLeft)
      (.equalConst .key kernelTestIdOne) := by
  decide

/- Attribute-to-constant sort mismatches are rejected. -/
example :
    ¬Condition.WellFormed
      (kernelTestSchema.headingOf kernelTestLeft)
      (.equalConst .flag kernelTestIdOne) := by
  decide

/- An absent attribute invalidates constant equality. -/
example :
    ¬Condition.WellFormed
      (kernelTestSchema.headingOf kernelTestLeft)
      (.equalConst .renamed kernelTestIdOne) := by
  decide

/- Negation preserves well-formedness. -/
example :
    Condition.WellFormed
      (kernelTestSchema.headingOf kernelTestLeft)
      (.neg (.equalConst .key kernelTestIdOne)) := by
  decide

/- Negation preserves ill-formedness. -/
example :
    ¬Condition.WellFormed
      (kernelTestSchema.headingOf kernelTestLeft)
      (.neg (.equalConst .renamed kernelTestIdOne)) := by
  decide

/- Conjunction accepts two well-formed conditions. -/
example :
    Condition.WellFormed
      (kernelTestSchema.headingOf kernelTestLeft)
      (.conj
        (.equalConst .key kernelTestIdOne)
        (.equalConst .flag kernelTestTrue)) := by
  decide

/- Conjunction rejects an ill-formed operand. -/
example :
    ¬Condition.WellFormed
      (kernelTestSchema.headingOf kernelTestLeft)
      (.conj
        (.equalConst .key kernelTestIdOne)
        (.equalConst .renamed kernelTestIdOne)) := by
  decide

/- Conjunction also checks its left operand first. -/
example :
    ¬Condition.WellFormed
      (kernelTestSchema.headingOf kernelTestLeft)
      (.conj
        (.equalConst .renamed kernelTestIdOne)
        (.equalConst .key kernelTestIdOne)) := by
  decide

/- Disjunction accepts two well-formed conditions. -/
example :
    Condition.WellFormed
      (kernelTestSchema.headingOf kernelTestLeft)
      (.disj
        (.equalConst .key kernelTestIdOne)
        (.equalConst .flag kernelTestTrue)) := by
  decide

/- Disjunction rejects an ill-formed operand. -/
example :
    ¬Condition.WellFormed
      (kernelTestSchema.headingOf kernelTestLeft)
      (.disj
        (.equalConst .key kernelTestIdOne)
        (.equalConst .renamed kernelTestIdOne)) := by
  decide

/- Disjunction also checks its left operand first. -/
example :
    ¬Condition.WellFormed
      (kernelTestSchema.headingOf kernelTestLeft)
      (.disj
        (.equalConst .renamed kernelTestIdOne)
        (.equalConst .key kernelTestIdOne)) := by
  decide

------------------------------------------------------------
-- Expression Heading Regressions
------------------------------------------------------------

/-
  A live base relation computes its schema heading's
  attributes.
-/
example :
    kernelTestComputedAttrs (.relation .left) = some {.key, .flag} := by
  decide

/-
  Public relation well-formedness reduces directly.
-/
example :
    RawRAExpr.WellFormed kernelTestSchema
      (.relation .left : KernelTestExpr) := by
  decide

/-
  An absent relation name is rejected by ordinary kernel
  reduction.
-/
example : kernelTestWellFormed (.relation .missing) = false := by
  decide

/-
  Heading failure also reduces through the public
  proof-oriented decision instance.
-/
example :
    ¬RawRAExpr.WellFormed kernelTestSchema
      (.relation .missing : KernelTestExpr) := by
  decide

/-
  A singleton expression computes a one-attribute heading
  with the constant's sort.
-/
example :
    kernelTestComputedSort (.singleton .renamed kernelTestIdOne) .renamed =
      some .identifier := by
  decide

/- Every sorted singleton expression is well formed. -/
example :
    kernelTestWellFormed
      (.singleton .renamed kernelTestIdOne) = true := by
  decide

/-
  A direct value in a second sort retains that sort even
  when its carrier is shared.
-/
example :
    kernelTestComputedSort
      (.singleton .renamed kernelTestAlternateIdOne) .renamed =
      some .alternateIdentifier := by
  decide

/-
  A well-sorted attribute-to-constant selection is
  accepted.
-/
example :
    kernelTestWellFormed
      (.select (.equalConst .key kernelTestIdOne)
        (.relation .left)) = true := by
  decide

/-
  Comparing an attribute with a constant of a different
  sort is rejected.
-/
example :
    kernelTestWellFormed
      (.select (.equalConst .flag kernelTestIdOne)
        (.relation .left)) = false := by
  decide

/-
  Distinct syntactic sorts remain incompatible even when
  they use the same Lean value type.
-/
example :
    kernelTestWellFormed
      (.select (.equalConst .key kernelTestAlternateIdOne)
        (.relation .left)) = false := by
  decide

/-
  Equality between differently sorted attributes is
  rejected.
-/
example :
    kernelTestWellFormed
      (.select (.equalAttrs .key .flag) (.relation .left)) = false := by
  decide

/-
  Selecting on a constant comparison with an attribute
  absent from the operand heading is rejected.
-/
example :
    kernelTestWellFormed
      (.select (.equalConst .renamed kernelTestIdOne)
        (.relation .left)) = false := by
  decide

/-
  Selecting on an attribute equality that names an absent
  attribute is rejected.
-/
example :
    kernelTestWellFormed
      (.select (.equalAttrs .key .renamed) (.relation .left)) = false := by
  decide

/-
  Projection computes a heading with exactly the selected
  attributes.
-/
example :
    kernelTestComputedAttrs (.project {.key} (.relation .left)) =
      some {.key} := by
  decide

/- A valid projection is publicly well formed. -/
example :
    kernelTestWellFormed
      (.project {.key} (.relation .left)) = true := by
  decide

/-
  Projection mentioning an absent attribute is rejected.
-/
example :
    kernelTestWellFormed (.project {.renamed} (.relation .left)) = false := by
  decide

/-
  Natural join unions compatible operand headings.
-/
example :
    kernelTestComputedAttrs (.join (.relation .left) (.relation .right)) =
      some {.key, .flag, .payload} := by
  decide

/- A compatible natural join is publicly well formed. -/
example :
    kernelTestWellFormed
      (.join (.relation .left) (.relation .right)) = true := by
  decide

/-
  Natural join rejects conflicting sorts on a shared
  attribute name.
-/
example :
    kernelTestWellFormed
      (.join (.relation .left) (.relation .incompatible)) = false := by
  decide

/-
  Renaming transfers the source sort to a fresh target
  attribute.
-/
example :
    kernelTestComputedSort
      (.rename .key .renamed (.relation .left)) .renamed =
      some .identifier := by
  decide

/- A valid fresh rename is publicly well formed. -/
example :
    kernelTestWellFormed
      (.rename .key .renamed (.relation .left)) = true := by
  decide

/-
  Renaming to an attribute already present in the input is
  rejected.
-/
example :
    kernelTestWellFormed (.rename .key .flag (.relation .left)) = false := by
  decide

/- Renaming an absent source attribute is rejected. -/
example :
    kernelTestWellFormed (.rename .renamed .key (.relation .left)) = false := by
  decide

/-
  Union accepts independently computed headings with the
  same attributes and assigned sorts.
-/
example :
    kernelTestWellFormed
      (.union
        (.project {.key} (.relation .left))
        (.project {.key} (.relation .right))) = true := by
  decide

/-
  Union rejects equal attribute sets whose local syntactic
  sorts conflict.
-/
example :
    kernelTestWellFormed
      (.union
        (.project {.key} (.relation .left))
        (.relation .incompatible)) = false := by
  decide

/-
  Difference rejects operand headings with different
  attributes.
-/
example :
    kernelTestWellFormed
      (.difference (.relation .left) (.relation .right)) = false := by
  decide

/- Difference accepts operands with matching headings. -/
example :
    kernelTestWellFormed
      (.difference (.relation .left) (.relation .left)) = true := by
  decide

/-
  Equal heading attribute sets remain compatible across
  different insertion orders.
-/
example :
    kernelTestWellFormed
      (.union (.relation .left)
        (.project {.flag, .key} (.relation .left))) = true := by
  decide

------------------------------------------------------------
-- Checked-Expression Conversion Regressions
------------------------------------------------------------

/-
  Well-formed raw syntax converts to a checked
  expression by ordinary kernel reduction.
-/
example :
    kernelTestConversionSucceeds
      (.singleton .renamed kernelTestIdOne) = true := by
  decide

/-
  Ill-formed raw syntax fails conversion by ordinary
  kernel reduction.
-/
example :
    kernelTestConversionSucceeds (.relation .missing) = false := by
  decide


/- Build checked syntax with nested heading operations. -/
private def kernelTestCheckedNested :
    RAExpr kernelTestSchema kernelTestCarrier :=
  let expr : RAExpr kernelTestSchema kernelTestCarrier :=
    RAExpr.singleton .key kernelTestIdOne
  let renamed := expr.rename .key .renamed (by decide) (by decide)
  renamed.join renamed (Heading.Compatible.refl _)

/- Rechecking raw syntax computes through nesting. -/
example : kernelTestWellFormed kernelTestCheckedNested.raw = true := by decide

/- Computed headings reveal the renamed sort. -/
example :
    kernelTestComputedSort kernelTestCheckedNested.raw .renamed =
      some .identifier := by
  decide

/- Nested syntax converts without reducing its wf. -/
example :
    kernelTestConversionSucceeds kernelTestCheckedNested.raw = true := by decide

/- Explicit truth checks without a schema relation. -/
example : kernelTestComputedAttrs .top = some ∅ := by decide

/- An empty constant retains its supplied heading. -/
example : kernelTestComputedAttrs
    (.empty (Heading.singleton .key .identifier)) = some {.key} := by
  decide

/- Explicit falsity and truth have compatible headings. -/
example : kernelTestConversionSucceeds
    (.union (.empty Heading.empty) .top) = true := by decide

/- A nullary relation has an empty computed heading. -/
example : kernelTestComputedAttrs (.relation .truth) = some ∅ := by decide

/- Projection may discard every attribute. -/
example :
    kernelTestComputedAttrs (.project ∅ (.relation .left)) = some ∅ := by decide

/- Nullary inputs have equal headings for union. -/
example :
    kernelTestWellFormed
      (.union (.relation .truth) (.relation .falsity)) = true := by
  decide

/- Nullary difference converts to checked syntax. -/
example :
    kernelTestConversionSucceeds
      (.difference (.relation .truth) (.relation .falsity)) = true := by
  decide

/- Projection cannot add an attribute to a nullary input. -/
example :
    kernelTestWellFormed (.project {.key} (.relation .truth)) = false := by
  decide

end

------------------------------------------------------------
-- Empty Vocabularies
------------------------------------------------------------

namespace RelAlgEmptyVocabularyTests

open RelAlg

/- No relation symbols or attribute names are needed. -/
private instance : RelationNames Empty where
  decEq := inferInstance

/- Empty attribute vocabularies still support truth. -/
private instance : Attributes Empty where
  decEq := inferInstance

/- Truth does not require a syntactic sort. -/
private instance : Sorts Empty where
  decEq := inferInstance

/- There are no domain types to interpret. -/
private abbrev carrier : Empty → Type := Empty.elim

/- No relation headings need to be assigned. -/
private abbrev schema : Schema Empty Empty Empty where
  relations := ∅
  headingOf X := Empty.elim X.val

/- Nullary truth checks and converts in an empty schema. -/
example : Option.isSome
    ((RawRAExpr.top : RawRAExpr Empty Empty Empty carrier).toRAExpr? schema) =
      true := by decide

end RelAlgEmptyVocabularyTests
