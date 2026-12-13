/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.Core.Variables

/-!
Ordinary-import checks of shared variable freshness.
Generic laws need no equality decision on sorts.
Renaming cases exercise ordinary kernel reduction.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Generic Clients
------------------------------------------------------------

/- Freshness is available as a public mathematical law. -/
example (xs : Finset Var) : Var.fresh xs ∉ xs := by
  fail_if_success unfold Var.fresh
  exact Var.fresh_not_mem xs

/- Sorted freshness does not assume equality on sorts. -/
example {ι : Type} (s : ι) (xs : Finset (SortedVar ι)) :
    SortedVar.fresh s xs ∉ xs :=
  SortedVar.fresh_not_mem s xs

/- The public sort law hides the choice of fresh name. -/
example {ι : Type} (s : ι) (xs : Finset (SortedVar ι)) :
    (SortedVar.fresh s xs).sort = s := by
  fail_if_success rfl
  exact SortedVar.fresh_sort s xs

/- Renaming does not transport the variable's sort. -/
example {ι : Type} (ρ : ι → Var → Var) (x : SortedVar ι) :
    (x.rename ρ).sort = x.sort := rfl

/- Separate injectivity within each sort is sufficient. -/
example {ι : Type} {ρ : ι → Var → Var}
    (hInjective : ∀ s, Function.Injective (ρ s)) :
    Function.Injective (SortedVar.rename ρ) :=
  SortedVar.rename_injective hInjective

------------------------------------------------------------
-- Kernel Computation
------------------------------------------------------------

/- Sort-dependent name maps compute through the API. -/
example : (⟨3, false⟩ : SortedVar Bool).rename
      (fun s n => if s then n + 10 else n + 20) =
    ⟨23, false⟩ := by decide

/- Equal renamed names do not identify distinct sorts. -/
example : (⟨3, false⟩ : SortedVar Bool).rename (fun _ _ => 0) ≠
    (⟨7, true⟩ : SortedVar Bool).rename (fun _ _ => 0) := by decide
