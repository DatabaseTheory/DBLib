/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Tests.Support.Heading
import Executable.RelCalc.Evaluation
import Theory.Core.Heading

/-!
Ordinary-import clients execute queries whose stored
output headings use an imported hidden wrapper.
The returned heading and relation both compute, while
the semantic certificate aligns headings only in proofs.
-/

/- This test module exports no declarations. -/
set_option linter.privateModule false

open RelCalc

/- The fixture must stay hidden across ordinary imports. -/
example {α ι : Type} [Attributes α] [Sorts ι]
    (H : Heading α ι) : Tests.hiddenHeading H = H := by
  fail_if_success unfold Tests.hiddenHeading
  exact Tests.hiddenHeading_eq H

/- Relation names use ordinary string equality. -/
local instance : RelationNames String where
  decEq := inferInstance

/- Attribute names use ordinary string equality. -/
local instance : Attributes String where
  decEq := inferInstance

/- Two distinct sorts select different carrier types. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- Numeric values have computational domain dictionaries. -/
local instance : Domain Nat where
  inhabited := inferInstance
  decEq := inferInstance

/- Text values have computational domain dictionaries. -/
local instance : Domain String where
  inhabited := inferInstance
  decEq := inferInstance

/- The interpretation distinguishes numbers and text. -/
private abbrev carrier : Bool → Type
  | false => Nat
  | true => String

/- Each sort reuses its concrete carrier dictionary. -/
local instance : Interpretation carrier where
  domain := fun s => match s with
    | false => inferInstanceAs (Domain Nat)
    | true => inferInstanceAs (Domain String)

/- Input headings are concrete schema data. -/
private def schema : Schema String String Bool :=
  ⟨{"seed"}, fun _ => Heading.singleton "input" false⟩

/- An unrelated input value enters the active domains. -/
private def db : Instance schema carrier :=
  fun _ => {fun _ => (99 : Nat)}

/- One free variable denotes the numeric result field. -/
private def x : SortedVar Bool := ⟨0, false⟩

/- A same-named variable denotes the text result field. -/
private def y : SortedVar Bool := ⟨0, true⟩

/- Each result sort has its expected concrete value. -/
private def cell (s : Bool) : carrier s := match s with
  | false => 42
  | true => "Ada"

/- The left heading declares the numeric output field. -/
private def left : Heading String Bool := Heading.singleton "id" false

/- The right heading declares the text output field. -/
private def right : Heading String Bool := Heading.singleton "name" true

/- A direct checked query supplies the typing evidence. -/
private def checked : Query schema carrier where
  raw := ⟨.conj (.eq (.var x) (.const ⟨false, 42⟩))
    (.eq (.var y) (.const ⟨true, "Ada"⟩)), [("id", x), ("name", y)]⟩
  heading := Heading.join left right
  hasHeading := {
    wellFormed := .conj (.eq _ _ rfl) (.eq _ _ rfl)
    distinct := by decide
    attrs := by decide
    sorts := by
      intro a v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals exact ⟨by decide, rfl⟩
    freeVars := by decide }

/- The stored join is hidden behind the test wrapper. -/
private def joined : Query schema carrier :=
  { checked with
    heading := Tests.hiddenHeading (left.join right)
    hasHeading := by
      rw [Tests.hiddenHeading_eq]
      exact checked.hasHeading }

/- The result retains a computational dependent pair. -/
private def result := Eval.evaluate joined db

/- The actual output attribute set can be inspected. -/
example : result.1.attrs = {"id", "name"} := by
  decide

/- Complete relation equality observes both field values. -/
example : result.2 = {fun a => cell (result.1.sort a)} := by
  decide

/- The numeric field is available to ordinary clients. -/
example : result.2.image (fun t => t ⟨"id", by decide⟩) =
    {(42 : Nat)} := by
  decide

/- The text field computes independently of the number. -/
example : result.2.image (fun t => t ⟨"name", by decide⟩) =
    {("Ada" : String)} := by
  decide

/- The dependent-pair certificate proves a theory fact. -/
example : (joined.answer db).card = 1 := by
  have h := congrArg
    (fun r : (H : Heading String Bool) × SortedRelation H carrier =>
      r.2.card) (Eval.evaluate_eq joined db)
  exact h.symm.trans (by decide)

/- A concrete renamed heading supplies typing evidence. -/
private def checkedRename : Query schema carrier where
  raw := ⟨.eq (.var y) (.const ⟨true, "Ada"⟩), [("label", y)]⟩
  heading := Heading.rename right
    (source := "name") (target := "label") (by decide) (by decide)
  hasHeading := {
    wellFormed := .eq _ _ rfl
    distinct := by decide
    attrs := by decide
    sorts := by
      intro a v hv
      cases List.mem_singleton.mp hv
      exact ⟨by decide, rfl⟩
    freeVars := by decide }

/- The second query hides its renamed heading. -/
private def renamed : Query schema carrier :=
  { checkedRename with
    heading := Tests.hiddenHeading (right.rename
      (source := "name") (target := "label") (by decide) (by decide))
    hasHeading := by
      rw [Tests.hiddenHeading_eq]
      exact checkedRename.hasHeading }

/- Renaming also returns an inspectable finite relation. -/
example : (Eval.evaluate renamed db).2 =
    {fun a => cell ((Eval.evaluate renamed db).1.sort a)} := by
  decide

/- A renamed result has the raw output's actual name. -/
example : (Eval.evaluate renamed db).1.attrs = {"label"} := by
  decide
