/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.Core.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
Shared variable names support named query languages.
A sorted variable pairs a name with its syntactic sort;
the same name at different sorts gives distinct variables.

Key declarations:

* `Var`
* `SortedVar`
-/

------------------------------------------------------------
-- Variables
------------------------------------------------------------

/-- Shared variable identifiers, represented by `Nat`. -/
public abbrev Var := Nat

/-- A variable's identity includes its syntactic sort. -/
public structure SortedVar (ι : Type) where
  /-- The variable's name within its sort. -/
  name : Var
  /-- The variable's syntactic domain sort. -/
  sort : ι

/--
Decide variable equality by comparing names and sorts.

API tags: `kernel-reducible`.
Requires a reducing supplied sort-equality dictionary.
-/
@[expose] public instance instDecidableEqSortedVar
    {ι : Type} [DecidableEq ι] : DecidableEq (SortedVar ι) :=
  fun x y =>
    if hName : x.name = y.name then
      if hSort : x.sort = y.sort then
        isTrue (by
          cases x
          cases y
          cases hName
          cases hSort
          rfl)
      else isFalse fun h => hSort (congrArg SortedVar.sort h)
    else isFalse fun h => hName (congrArg SortedVar.name h)

------------------------------------------------------------
-- Fresh Names
------------------------------------------------------------

namespace Var

/-- Choose a name outside the finite forbidden set. -/
public def fresh (xs : Finset Var) : Var :=
  xs.sup id + 1

/-- The selected name is outside the forbidden set. -/
public theorem fresh_not_mem (xs : Finset Var) : fresh xs ∉ xs := by
  intro hMem
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) hMem)

end Var

------------------------------------------------------------
-- Sort-Preserving Renaming
------------------------------------------------------------

namespace SortedVar

/--
Rename variables independently within each sort.

API tags: `kernel-reducible`.
Requires the supplied name maps to reduce.
-/
@[expose] public def rename {ι : Type} (ρ : ι → Var → Var)
    (x : SortedVar ι) : SortedVar ι :=
  ⟨ρ x.sort x.name, x.sort⟩

/-- Injective name maps preserve distinct variables. -/
public theorem rename_injective {ι : Type} {ρ : ι → Var → Var}
    (hInjective : ∀ s, Function.Injective (ρ s)) :
    Function.Injective (rename ρ) := by
  intro ⟨n, s⟩ ⟨m, t⟩ hEqual
  have hSort : s = t := congrArg SortedVar.sort hEqual
  cases hSort
  have hName : n = m := hInjective s (congrArg SortedVar.name hEqual)
  cases hName
  rfl

end SortedVar

------------------------------------------------------------
-- Fresh Sorted Variables
------------------------------------------------------------

namespace SortedVar

/-- Choose a variable of this sort outside the set. -/
public def fresh {ι : Type} (s : ι)
    (xs : Finset (SortedVar ι)) : SortedVar ι :=
  ⟨xs.sup SortedVar.name + 1, s⟩

/-- The selected variable has the requested sort. -/
public theorem fresh_sort {ι : Type} (s : ι)
    (xs : Finset (SortedVar ι)) : (fresh s xs).sort = s := by
  unfold fresh
  rfl

/-- The selected variable is outside the forbidden set. -/
public theorem fresh_not_mem {ι : Type} (s : ι)
    (xs : Finset (SortedVar ι)) : fresh s xs ∉ xs := by
  intro hMem
  exact Nat.not_succ_le_self _
    (Finset.le_sup (f := SortedVar.name) hMem)

end SortedVar
