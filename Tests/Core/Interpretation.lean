/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import DBLib.Core.Interpretation

/-!
Ordinary-import checks of Interpretation's public API.
Public API: none; all fixtures are private.

Generic clients obtain carrier instances before being
specialized. Tagged values retain their Sigma form and
distinguish sorts with the same interpreted carrier.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Generic Clients
------------------------------------------------------------

/- Obtain a default through the interpretation class. -/
private def interpretedDefault {ι : Type} (δ : ι → Type)
    [Interpretation δ] (s : ι) : δ s := default

/- Decide carrier equality through the interpretation. -/
private def interpretedEqual {ι : Type} (δ : ι → Type)
    [Interpretation δ] (s : ι) (x y : δ s) : Bool := decide (x = y)

/- Decide tagged equality using the carrier instances. -/
private def taggedEqual {ι : Type} [DecidableEq ι] (δ : ι → Type)
    [Interpretation δ] (x y : DataValue δ) : Bool := decide (x = y)

/- The public abbreviation retains the dependent pair. -/
example {ι : Type} (δ : ι → Type) : DataValue δ = Sigma δ := rfl

/- A constructed value exposes its syntactic sort. -/
example {ι : Type} {δ : ι → Type} (s : ι) (x : δ s) :
    (⟨s, x⟩ : DataValue δ).1 = s := rfl

/- A constructed value exposes its dependent payload. -/
example {ι : Type} {δ : ι → Type} (s : ι) (x : δ s) :
    (⟨s, x⟩ : DataValue δ).2 = x := rfl

/- The named sort accessor reduces on a pair. -/
example {ι : Type} {δ : ι → Type} (s : ι) (x : δ s) :
    DataValue.sort (⟨s, x⟩ : DataValue δ) = s := rfl

/- The named payload accessor reduces on a pair. -/
example {ι : Type} {δ : ι → Type} (s : ι) (x : δ s) :
    DataValue.value (⟨s, x⟩ : DataValue δ) = x := rfl

/- Payloads have the carrier of the named sort. -/
example {ι : Type} {δ : ι → Type} (u : DataValue δ) :
    δ u.sort := u.value

/- Clients use equality without unpacking the pairs. -/
example {ι : Type} {δ : ι → Type} (u v : DataValue δ) :
    u = v ↔ u.sort = v.sort ∧ HEq u.value v.value :=
  DataValue.eq_iff u v

/- Equal sorts yield ordinary payload equality. -/
example {ι : Type} {δ : ι → Type} (s : ι) (x y : δ s) :
    ((⟨s, x⟩ : DataValue δ) = ⟨s, y⟩) ↔ x = y := by
  simpa only [DataValue.sort, DataValue.value, heq_eq_eq, true_and] using
    DataValue.eq_iff (⟨s, x⟩ : DataValue δ) ⟨s, y⟩

/- The public lemma also recovers the cast formulation. -/
example {ι : Type} {δ : ι → Type} {left right : ι}
    (hSort : left = right) (x : δ left) (y : δ right) :
    ((⟨left, x⟩ : DataValue δ) = ⟨right, y⟩) ↔
      x = cast (congrArg δ hSort.symm) y := by
  subst right
  simpa only
    [DataValue.sort, DataValue.value, heq_eq_eq, true_and, cast_eq] using
    DataValue.eq_iff (⟨left, x⟩ : DataValue δ) ⟨left, y⟩

------------------------------------------------------------
-- Concrete Interpretation
------------------------------------------------------------

/- Both syntactic sorts have the same value carrier. -/
private abbrev testCarrier (_ : Bool) : Type := Nat

/- Distinct defaults detect bypassed field projection. -/
local instance : Interpretation testCarrier where
  domain s :=
    { inhabited := ⟨if s then 37 else 11⟩
      decEq := inferInstanceAs (DecidableEq Nat) }

/- Heterogeneous equality alone does not compare tags. -/
example : HEq (DataValue.value (⟨false, 3⟩ : DataValue testCarrier))
    (DataValue.value (⟨true, 3⟩ : DataValue testCarrier)) := HEq.rfl

/- The public lemma retains the separate sort check. -/
example : (⟨false, 3⟩ : DataValue testCarrier) ≠ ⟨true, 3⟩ :=
  fun hEq => Bool.noConfusion ((DataValue.eq_iff _ _).mp hEq).1

------------------------------------------------------------
-- Kernel Computation
------------------------------------------------------------

/- The named sort accessor supports kernel reduction. -/
example : (let u : DataValue testCarrier := ⟨false, 3⟩; u.sort) = false := by
  decide

/- The named payload supports kernel reduction. -/
example : (let u : DataValue testCarrier := ⟨false, 3⟩; u.value) = 3 := by
  decide

/- The first sort uses its supplied domain default. -/
example : interpretedDefault testCarrier false = 11 := by decide

/- Equal carriers do not erase the chosen dictionary. -/
example : interpretedDefault testCarrier true = 37 := by decide

/- Carrier equality reduces to a positive decision. -/
example : interpretedEqual testCarrier false 3 3 = true := by decide

/- Carrier equality reduces to a negative decision. -/
example : interpretedEqual testCarrier true 3 4 = false := by decide

/- Equal tags and values produce equal data values. -/
example : taggedEqual testCarrier ⟨false, 3⟩ ⟨false, 3⟩ = true := by decide

/- Different payloads remain distinguishable. -/
example : taggedEqual testCarrier ⟨false, 3⟩ ⟨false, 4⟩ = false := by decide

/- Distinct tags remain distinct on the same carrier. -/
example : taggedEqual testCarrier ⟨false, 3⟩ ⟨true, 3⟩ = false := by decide
