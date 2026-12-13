/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.Core.Enumeration

/-!
Ordinary-import ordered enumeration regressions.
The observed lists must reduce in the kernel, including
sets built in different orders and subtype enumeration.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

open Enumeration

/- Insertion uses the supplied ordinary comparison. -/
example : orderedInsert 3 [1, 3, 5] = [1, 3, 3, 5] := by decide

/- Insertion order does not affect sorted enumeration. -/
example : elements ({4, 1} : Finset Nat) = [1, 4] ∧
    elements ({1, 4} : Finset Nat) = [1, 4] := by decide

/- Empty and singleton sets retain their exact shape. -/
example : elements (∅ : Finset Nat) = [] ∧
    elements ({7} : Finset Nat) = [7] := by decide

/- Attached membership proofs do not block reduction. -/
example : (elements ({4, 1} : Finset Nat).attach).map Subtype.val =
    [1, 4] := by decide

/- The enumeration exposes its exact membership law. -/
example {α : Type*} [LinearOrder α] (A : Finset α) (a : α) :
    a ∈ elements A ↔ a ∈ A := mem_elements

/- Structural clients recover the original finite set. -/
example {α : Type*} [LinearOrder α] (A : Finset α) :
    (elements A).Nodup ∧ (elements A).toFinset = A :=
  ⟨elements_nodup A, toFinset_elements A⟩
