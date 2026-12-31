/-
Copyright (c) 2026 Andrew Carter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Carter
-/
module

import DBLib.LFPL.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Algebra.Order.Monoid.WithTop
import Mathlib.Data.Fintype.Order

/-!
Shortest distances as a least fixed point, mirroring the Datalog° program

```
dist(x, y) :- edge(x, y) ⊕ ⊕_z edge(x, z) ⊗ dist(z, y).
```

where `⊕` is the minimum and `⊗` adds lengths. The values are the natural numbers with `∞`, for no
path, in reverse order, so that `∞` is least and a shorter distance is higher.

There are infinitely many values, but a distance can only get shorter finitely many times. So naive
evaluation terminates, even on a graph with a cycle. On such a graph, the computed distances are
checked to be the expected ones.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

open LFPL OrderDual

abbrev V := Fin 4
abbrev E := V × V

/-- Lengths, where a shorter length is higher. -/
abbrev Dist := (WithTop ℕ)ᵒᵈ

/-- The length held by each pair of vertices, `⊤` where there is none. -/
def table (facts : List (E × ℕ)) : Relation E Dist :=
  fun p ↦ toDual <| (facts.lookup p).elim ⊤ (↑)

/-- A cycle `0 → 1 → 2 → 0`, and two ways to reach `3`: a long edge from `0`, and an edge from
`2`. -/
def edges : Relation E Dist :=
  table [((0, 1), 1), ((1, 2), 1), ((2, 0), 1), ((2, 3), 1), ((0, 3), 5)]

/-- The lengths of the shortest nonempty paths. -/
def distances : Relation E Dist :=
  table [((0, 0), 3), ((0, 1), 1), ((0, 2), 2), ((0, 3), 3),
    ((1, 0), 2), ((1, 1), 3), ((1, 2), 1), ((1, 3), 2),
    ((2, 0), 1), ((2, 1), 2), ((2, 2), 3), ((2, 3), 1)]

/-- The two rules are alternatives, so the shorter length is kept. -/
def unionOp : BinaryOperator E Dist :=
  fun Rs p ↦ toDual <| min (ofDual (Rs 0 p)) (ofDual (Rs 1 p))

/-- Join on the shared vertex `z`, adding the lengths and keeping the shortest. -/
def joinOp : BinaryOperator E Dist :=
  fun Rs p ↦
    toDual <| (List.finRange 4).foldr
      (fun z shortest ↦ min (ofDual (Rs 0 (p.1, z)) + ofDual (Rs 1 (z, p.2))) shortest) ⊤

instance : unionOp.Monotone where
  monotone _ _ h p := toDual_le_toDual.2 <| min_le_min (h 0 p) (h 1 p)

instance : joinOp.Monotone where
  monotone _ _ h p := toDual_le_toDual.2 <| by
    induction List.finRange 4 with
    | nil => exact le_rfl
    | cons z _ ih => exact min_le_min (add_le_add (h 0 _) (h 1 _)) ih

/-- The body of the rules for `dist`. The only variable, `()`, stands for `dist` itself. -/
abbrev distBody : Formula Unit E Dist :=
  .binary unionOp (.const edges) (.binary joinOp (.const edges) (.var ()))

/-- The program, with `dist` as its only rule head. Its monotonicity is inferred. -/
abbrev program : System Unit E Dist :=
  fun _ ↦ distBody

/-- Three steps from `⊥` reach the fixed point, after which the distances stop changing. -/
theorem iterate_three : program.ico^[3] ⊥ = fun _ ↦ distances := by decide

/-- The least fixed point of the program is `distances`. -/
theorem lfp_program : program.lfp = fun _ ↦ distances :=
  have fixed : program.ico (fun _ ↦ distances) = fun _ ↦ distances := by decide
  le_antisymm (OrderHom.lfp_le_fixed ⟨_, program.monotone⟩ fixed)
    (iterate_three ▸ program.iterate_ico_le_lfp 3)

/-- So naive evaluation terminates on this program with `distances`. This goes through
`iterateLfp_eq_lfp`, since `decide` cannot unfold the well-founded recursion of `iterateLfp`. -/
example : program.iterateLfp = fun _ ↦ distances :=
  program.iterateLfp_eq_lfp.trans lfp_program

/-- Two steps are not enough: the path `0 → 1 → 2 → 3` is shorter than the edge from `0` to `3`,
and takes three. -/
example : program.ico^[2] ⊥ ≠ fun _ ↦ distances := by decide
