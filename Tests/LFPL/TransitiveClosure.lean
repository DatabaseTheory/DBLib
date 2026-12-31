/-
Copyright (c) 2026 Andrew Carter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Carter
-/
module

import DBLib.LFPL.Basic
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Order

/-!
Transitive closure as a least fixed point, mirroring the Datalog program

```
path(x, y) :- edge(x, y).
path(x, y) :- edge(x, z), path(z, y).
```

On a concrete graph, the least fixed point is checked to be the expected set of pairs.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

open LFPL

abbrev V := Fin 4
abbrev E := V × V

/-- The path `0 → 1 → 2 → 3`. -/
def graph : Finset E := {(0, 1), (1, 2), (2, 3)}

/-- The transitive closure of `graph`. -/
def paths : Finset E := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}

/-- The two rules for `path` are alternatives. -/
def unionOp : BinaryOperator E Bool :=
  fun R p ↦ R 0 p || R 1 p

/-- Join on the shared variable `z`, projecting it away. -/
def joinOp : BinaryOperator E Bool :=
  fun R p ↦ decide (∃ z, (R 0 (p.1, z) && R 1 (z, p.2)) = true)

instance : unionOp.Monotone where
  monotone _ _ h p := sup_le_sup (h 0 p) (h 1 p)

instance : joinOp.Monotone where
  monotone _ _ h _ := Bool.le_iff_imp.2 fun joined ↦ by
    obtain ⟨z, hz⟩ := of_decide_eq_true joined
    exact decide_eq_true ⟨z, Bool.le_iff_imp.1 (inf_le_inf (h 0 _) (h 1 _)) hz⟩

/-!
### Datalog-like syntax

A rule is written `head :- a, b`, with a formula for each body atom. Variables are left implicit:
commas compose binary relations with `joinOp`, and separate rules are combined with `unionOp`.
The head only labels the rule. Atoms bind at `max` precedence, so no terminating period is needed.
-/

declare_syntax_cat datalogRule
syntax ident " :- " term:max,+ : datalogRule
syntax "datalog% " datalogRule+ : term

macro_rules
  | `(datalog% $_:ident :- $a) => pure a
  | `(datalog% $head:ident :- $a, $rest,*) =>
    `(Formula.binary joinOp $a (datalog% $head:ident :- $rest,*))
  | `(datalog% $first $second $rest*) =>
    `(Formula.binary unionOp (datalog% $first) (datalog% $second $rest*))

/-- The body of the rules for `path`. The only variable, `()`, stands for `path` itself. -/
abbrev pathBody : Formula Unit E Bool :=
  let edges : Formula Unit E Bool := .const fun p ↦ decide (p ∈ graph)
  let path : Formula Unit E Bool := .var ()
  datalog%
    path :- edges
    path :- edges, path

/-- The program, with `path` as its only rule head. Its monotonicity is inferred. -/
abbrev program : System Unit E Bool :=
  fun _ ↦ pathBody

/-- The least fixed point of the program is `paths`. -/
example : program.lfp = fun _ p ↦ decide (p ∈ paths) :=
  -- `paths` is a fixed point, and three steps from `⊥` already reach it.
  have fixed : program.ico (fun _ p ↦ decide (p ∈ paths)) = fun _ p ↦ decide (p ∈ paths) := by
    decide
  have reached : program.ico^[3] ⊥ = fun _ p ↦ decide (p ∈ paths) := by decide
  le_antisymm (OrderHom.lfp_le_fixed ⟨_, program.monotone⟩ fixed)
    (reached ▸ program.iterate_ico_le_lfp 3)
