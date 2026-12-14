/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Mathlib.Data.Finset.Lattice.Fold

/-!
Translation regressions use natural-number attributes.
This test-only allocator supplies their fresh names.
-/

namespace Tests.Freshness

/-- Compute an attribute above every forbidden name. -/
@[expose] public def fresh (A : Finset Nat) : Nat :=
  A.sup id + 1

/-- The test allocator avoids every forbidden name. -/
public theorem fresh_not_mem (A : Finset Nat) : fresh A ∉ A := by
  intro hMem
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) hMem)

end Tests.Freshness
