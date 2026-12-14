/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.Core.Interpretation
import Mathlib.Data.Finset.Basic

/-!
Ordinary-import regressions exercise tagged equality
with equal but differently represented payloads and
sort tags. Equality proofs do not transport decisions.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Equality Dictionary
------------------------------------------------------------

/- Clients opt into the tagged equality locally. -/
@[reducible] private def referenceEquality
    {ι : Type} [Sorts ι] {δ : ι → Type} [Interpretation δ] :
    DecidableEq (DataValue δ) := DataValue.decEq

attribute [local instance] referenceEquality

/- The dictionary is available without concrete fixtures. -/
example {ι : Type} [Sorts ι] {δ : ι → Type} [Interpretation δ] :
    DecidableEq (DataValue δ) := inferInstance

/- Explicit arguments retain the original binder order. -/
example (ι : Type) (sorts : Sorts ι) (δ : ι → Type)
    (interpretation : Interpretation δ) :
    DecidableEq (DataValue δ) :=
  @DataValue.decEq ι sorts δ interpretation

------------------------------------------------------------
-- Unordered Payloads
------------------------------------------------------------

namespace Payloads

/- Boolean sort tags use their ordinary equality. -/
@[reducible] private def sorts : Sorts Bool where
  decEq := inferInstance

/- The payload carrier has unordered finite values. -/
private abbrev carrier : Bool → Type := fun _ => Finset Nat

/- The carrier supplies ordinary executable dictionaries. -/
@[reducible] private def interpretation : Interpretation carrier where
  domain _ := { inhabited := inferInstance, decEq := inferInstance }

attribute [local instance] sorts interpretation

/- Equal finite sets can have different representations. -/
example : ({0, 1} : Finset Nat) = {1, 0} := by decide

/- Equal payloads need not be definitionally equal. -/
example : (⟨false, {0, 1}⟩ : DataValue carrier) =
    ⟨false, {1, 0}⟩ := by decide

/- Unequal payloads preserve the negative decision. -/
example : (⟨false, {0, 1}⟩ : DataValue carrier) ≠
    ⟨false, {0}⟩ := by decide

/- Distinct tags remain unequal with identical payloads. -/
example : (⟨false, {0, 1}⟩ : DataValue carrier) ≠
    ⟨true, {0, 1}⟩ := by decide

end Payloads

------------------------------------------------------------
-- Unordered Sorts
------------------------------------------------------------

namespace SortTags

/- Sort tags themselves may be finite sets. -/
@[reducible] private def sorts : Sorts (Finset Bool) where
  decEq := inferInstance

/- Equal tags share a definitionally constant carrier. -/
private abbrev carrier : Finset Bool → Type := fun _ => Nat

/- Natural values provide reducing default and equality. -/
@[reducible] private def interpretation : Interpretation carrier where
  domain _ := { inhabited := inferInstance, decEq := inferInstance }

attribute [local instance] sorts interpretation

/- The sort equality control computes independently. -/
example : ({false, true} : Finset Bool) = {true, false} := by decide

/- Carrier-type transport avoids sort-index transport. -/
example : (⟨{false, true}, 7⟩ : DataValue carrier) =
    ⟨{true, false}, 7⟩ := by decide

/- Equal tags still allow unequal payloads. -/
example : (⟨{false, true}, 7⟩ : DataValue carrier) ≠
    ⟨{true, false}, 8⟩ := by decide

/- Genuinely different tags reject equal payloads. -/
example : (⟨{false}, 7⟩ : DataValue carrier) ≠
    ⟨{true}, 7⟩ := by decide

end SortTags

------------------------------------------------------------
-- Different Carrier Types
------------------------------------------------------------

namespace DifferentCarriers

/- Two concrete tags select different carrier types. -/
@[reducible] private def sorts : Sorts Bool where
  decEq := inferInstance

/- False stores numbers; true stores Boolean values. -/
private abbrev carrier : Bool → Type
  | false => Nat
  | true => Bool

/- Each carrier supplies its own equality and default. -/
@[reducible] private def interpretation : Interpretation carrier where
  domain s := by
    cases s <;> exact { inhabited := inferInstance, decEq := inferInstance }

attribute [local instance] sorts interpretation

/- Equality computes within the numeric carrier. -/
example : (⟨false, 7⟩ : DataValue carrier) = ⟨false, 7⟩ := by decide

/- Equality computes within the Boolean carrier. -/
example : (⟨true, true⟩ : DataValue carrier) ≠ ⟨true, false⟩ := by decide

/- Distinct carriers require no cross-carrier comparison. -/
example : (⟨false, 7⟩ : DataValue carrier) ≠ ⟨true, true⟩ := by decide

end DifferentCarriers
