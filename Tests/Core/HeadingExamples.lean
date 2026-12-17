/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import DBLib.Core.Heading

/-!
Ordinary-import kernel checks of heading transformations
and evidence-producing comparisons.
Public API: none; all fixtures are private.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Concrete Headings
------------------------------------------------------------

/- Attributes need equality, not an ambient enumeration. -/
local instance : Attributes Nat where
  decEq := inferInstance

/- Boolean labels provide two syntactic sorts. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- The left heading gives attribute one the true sort. -/
private abbrev leftHeading : Heading Nat Bool where
  attrs := {0, 1}
  sort a := a.val == 1

/- The same heading uses reversed attribute insertion. -/
private abbrev reorderedHeading : Heading Nat Bool where
  attrs := {1, 0}
  sort a := a.val == 1

/- The right heading agrees on the shared attribute. -/
private abbrev rightHeading : Heading Nat Bool where
  attrs := {1, 2}
  sort a := a.val == 1

/- An incompatible heading changes only the shared sort. -/
private abbrev incompatibleHeading : Heading Nat Bool where
  attrs := {0, 1}
  sort _ := false

/- A smaller heading exercises subset failures. -/
private abbrev smallHeading : Heading Nat Bool :=
  Heading.singleton 0 false

/- Rename attribute one to the fresh name three. -/
private abbrev renamedHeading : Heading Nat Bool :=
  Heading.rename leftHeading (source := 1) (target := 3)
    (by decide) (by decide)

------------------------------------------------------------
-- Kernel Computation
------------------------------------------------------------

/- A present attribute exposes its syntactic sort. -/
example : Heading.lookup leftHeading 1 = some true := by decide

/- An absent attribute yields no sort. -/
example : Heading.lookup leftHeading 2 = none := by decide

/- Empty headings contain no live attributes. -/
example :
    Heading.lookup (Heading.empty : Heading Nat Bool) 0 = none := by
  decide

/- Singleton construction preserves the supplied sort. -/
example : Heading.lookup smallHeading 0 = some false := by decide

/- Projection retains the selected attribute's sort. -/
example :
    Heading.lookup (leftHeading.project {1} (by decide)) 1 =
      some true := by
  decide

/- Projection removes unselected attributes. -/
example :
    Heading.lookup (leftHeading.project {1} (by decide)) 0 =
      none := by
  decide

/- Projection onto no attributes gives an empty heading. -/
example : (leftHeading.project ∅ (by decide)).attrs = ∅ := by decide

/- Renaming computes the new finite attribute set. -/
example : renamedHeading.attrs = {0, 3} := by decide

/- The renamed attribute retains the source sort. -/
example : Heading.lookup renamedHeading 3 = some true := by decide

/- Renaming removes the old source name. -/
example : Heading.lookup renamedHeading 1 = none := by decide

/- Renaming preserves the other attribute's sort. -/
example : Heading.lookup renamedHeading 0 = some false := by decide

/- Joining collects the finite attribute union. -/
example :
    (Heading.join leftHeading rightHeading).attrs = {0, 1, 2} := by
  decide

/- Shared attributes use the left sort assignment. -/
example :
    Heading.lookup
      (Heading.join leftHeading incompatibleHeading) 1 =
      some true := by decide

/- Right-only attributes use the right sort assignment. -/
example :
    Heading.lookup
      (Heading.join leftHeading rightHeading) 2 =
      some false := by decide

/- Insertion order does not affect sameness checking. -/
example :
    (Heading.same? leftHeading reorderedHeading).isSome = true := by
  decide

/- A failed left inclusion rejects sameness. -/
example :
    (Heading.same? leftHeading smallHeading).isSome = false := by
  decide

/- A failed right inclusion rejects sameness. -/
example :
    (Heading.same? smallHeading leftHeading).isSome = false := by
  decide

/- Equal carriers do not make unequal sorts the same. -/
example :
    (Heading.same? leftHeading incompatibleHeading).isSome =
      false := by
  decide

/- Empty headings satisfy the empty sort comparison. -/
example :
    (Heading.same? (Heading.empty : Heading Nat Bool)
      Heading.empty).isSome =
      true := by decide

/- Agreement on shared sorts accepts compatibility. -/
example :
    (Heading.compatible? leftHeading rightHeading).isSome = true := by
  decide

/- A shared sort mismatch rejects compatibility. -/
example :
    (Heading.compatible? leftHeading incompatibleHeading).isSome =
      false := by
  decide

/- Disjoint headings are compatible vacuously. -/
example :
    (Heading.compatible? smallHeading rightHeading).isSome =
      true := by
  decide

/- An empty heading is compatible with any heading. -/
example :
    (Heading.compatible? (Heading.empty : Heading Nat Bool)
      leftHeading).isSome =
      true := by decide

------------------------------------------------------------
-- Checking Laws
------------------------------------------------------------

/- Sameness checking retains its public specification. -/
example {α ι : Type} [Attributes α] [Sorts ι] (H K : Heading α ι) :
    (Heading.same? H K).isSome = true ↔ Nonempty (Heading.Same H K) :=
  Heading.same?_isSome_iff H K

/- Compatibility exposes its evidence specification. -/
example {α ι : Type} [Attributes α] [Sorts ι] (H K : Heading α ι) :
    (Heading.compatible? H K).isSome = true ↔
      Nonempty (Heading.Compatible H K) :=
  Heading.compatible?_isSome_iff H K
