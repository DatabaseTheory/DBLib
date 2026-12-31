/-
Copyright (c) 2026 Andrew Carter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Carter
-/
module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.DFinsupp.WellFounded
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.FixedPoints
public import Mathlib.Order.Iterate
public import Mathlib.Order.OrderIsoNat
public import Mathlib.Order.Preorder.Finite

/-!
Simultaneous least fixed points over relations valued in an ordered type. A relation is a map
from a type of points `κ` to a type of values `α`. A formula combines the relations bound to its
variables using arbitrary operators, and a system assigns one formula to each variable in `Rel`.
The immediate consequence operator `ico` of a system evaluates all of its formulas at once.

For example, Datalog programs are systems of formulas where
* `κ` is a named tuple over finite types
* `α` is Bool
* operators are restricted to an exists on top of a disjunction on top of a conjunction
* with EDBs being represented as a constant operator

Monotonicity is a property of operators, formulas and systems, expressed by type classes.
Over a complete lattice of values, a monotone system has a complete lattice of fixed points.
If there are also finitely many variables and points, and no infinite ascending chain of values,
  iterating `ico` from `⊥` reaches the least fixed point.

Key declarations:

* `LFPL.Formula` and `LFPL.Formula.eval`
* `LFPL.System` and `LFPL.System.ico`
* `LFPL.System.lfp`
* `LFPL.System.exists_iterate_ico_eq_lfp`
* `LFPL.System.iterateLfp` and `LFPL.System.iterateLfp_eq_lfp`
-/

@[expose] public section

namespace LFPL

/-- A relation assigning a value in `α` to each point of `κ`. -/
abbrev Relation (κ : Type _) (α : Type _) : Type _ := κ → α

/-- An operation combining `N` relations into one. It may read its arguments at any point. -/
abbrev Operator (N : Nat) (κ : Type _) (α : Type _) : Type _ :=
  (Fin N → Relation κ α) → Relation κ α

/-- An operation on one relation. -/
abbrev UnaryOperator (κ : Type _) (α : Type _) : Type _ := Operator 1 κ α

/-- An operation combining two relations. -/
abbrev BinaryOperator (κ : Type _) (α : Type _) : Type _ := Operator 2 κ α

/-- The binary operator applying `f` to its two arguments. -/
def BinaryOperator.ofFun {κ : Type _} {α : Type _}
    (f : Relation κ α → Relation κ α → Relation κ α) : BinaryOperator κ α :=
  fun Xs ↦ f (Xs 0) (Xs 1)

namespace Operator

/-- The operator is monotone for the pointwise order on relations. -/
class Monotone {N : Nat} {κ : Type _} {α : Type _} [Preorder α]
    (op : Operator N κ α) : Prop where
  /-- Enlarging the arguments never shrinks the result. -/
  monotone : _root_.Monotone op

/-- A monotone operator preserves the order on its arguments. -/
theorem monotone [Preorder α] (op : Operator N κ α) [op.Monotone] :
    _root_.Monotone op :=
  Operator.Monotone.monotone

/-- The operator with no arguments that always returns `X`. -/
def const (X : Relation κ α) : Operator 0 κ α := fun _ ↦ X

/-- A constant operator returns its relation. -/
@[simp]
theorem const_apply (X : Relation κ α) (Xs : Fin 0 → Relation κ α) : const X Xs = X := rfl

/-- A constant operator is monotone. -/
instance [Preorder α] {X : Relation κ α} : Monotone (const X) where
  monotone _ _ _ := le_of_eq rfl

end Operator

/-- An assignment of a relation to each variable in `Rel`. -/
abbrev Environment (Rel : Type _) (κ : Type _) (α : Type _) : Type _ := Rel → Relation κ α

/-- The syntax of formulas with relation variables in `Rel`. -/
inductive Formula (Rel : Type _) (κ : Type _) (α : Type _) : Type _
/-- A relation variable. -/
| var (X : Rel)
/-- An operator applied to subformulas. -/
| op {N} (func : Operator N κ α) (args : Fin N → Formula Rel κ α)

variable {Rel : Type _}

/-- With finitely many variables and points, environments have no infinite ascending chain if the
values have none. Mathlib states this for descending chains, so it is read off the order dual. -/
instance Environment.wellFoundedGT [Finite Rel] [Finite κ] [Preorder α] [WellFoundedGT α] :
    WellFoundedGT (Environment Rel κ α) :=
  inferInstanceAs (WellFoundedLT (Rel → κ → αᵒᵈ))

namespace Formula

/-- The zero formula denotes the relation that is zero at every point. -/
instance (κ : Type _) (α : Type _) [Zero α] : Zero (Formula Rel κ α) where
  zero := Formula.op (fun _ _ ↦ 0) Fin.elim0

/-- The relation denoted by a formula when its variables are interpreted by `env`. -/
def eval : Formula Rel κ α → Environment Rel κ α → Relation κ α
| .var X, env => env X
| .op func args, env => func fun n ↦ eval (args n) env

/-- The value of the formula is monotone in the environment. -/
class Monotone [Preorder α] (φ : Formula Rel κ α) : Prop where
  /-- Enlarging the environment never shrinks the value of the formula. -/
  monotone : _root_.Monotone φ.eval

/-- A monotone formula preserves the order on environments. -/
theorem monotone [Preorder α] (φ : Formula Rel κ α) [φ.Monotone] :
    _root_.Monotone φ.eval :=
  Formula.Monotone.monotone

/-- A relation variable is a monotone formula. -/
instance [Preorder α] : Formula.Monotone (.var X : Formula Rel κ α) where
  monotone _ _ h := h _

/-- A monotone operator applied to monotone formulas gives a monotone formula. -/
instance [Preorder α]
    {func : Operator N κ α} [Operator.Monotone func]
    {args : Fin N → Formula Rel κ α} [∀ n, Formula.Monotone (args n)] :
    Formula.Monotone (.op func args : Formula Rel κ α) where
  monotone _ _ h := func.monotone fun n ↦ (args n).monotone h

/-- The formula denoting the fixed relation `X`, such as an input relation. -/
def const (X : Relation κ α) : Formula Rel κ α := .op (Operator.const X) Fin.elim0

/-- A constant formula is monotone. -/
instance [Preorder α] {X : Relation κ α} : Formula.Monotone (const X : Formula Rel κ α) where
  monotone _ _ _ := le_of_eq rfl

/-- Apply a one-argument operator to a formula. -/
def unary (func : UnaryOperator κ α) (φ : Formula Rel κ α) : Formula Rel κ α :=
  .op func fun _ ↦ φ

/-- A monotone operator applied to a monotone formula gives a monotone formula. -/
instance [Preorder α] {func : UnaryOperator κ α} [func.Monotone]
    {φ : Formula Rel κ α} [φ.Monotone] : Formula.Monotone (unary func φ) where
  monotone _ _ h := func.monotone fun _ ↦ φ.monotone h

/-- Apply a two-argument operator to a pair of formulas. -/
def binary (func : BinaryOperator κ α) (φ ψ : Formula Rel κ α) : Formula Rel κ α :=
  .op func ![φ, ψ]

/-- A monotone operator applied to two monotone formulas gives a monotone formula. -/
instance [Preorder α] {func : BinaryOperator κ α} [func.Monotone]
    {φ ψ : Formula Rel κ α} [φ.Monotone] [ψ.Monotone] :
    Formula.Monotone (binary func φ ψ) where
  monotone _ _ h :=
    func.monotone <| Fin.forall_fin_two.2 ⟨φ.monotone h, ψ.monotone h⟩

/-- Replace every variable `X` of a formula by the formula `σ X`. -/
def subst {Rel' : Type _} (σ : Rel → Formula Rel' κ α) : Formula Rel κ α → Formula Rel' κ α
| .var X => σ X
| .op func args => .op func fun n ↦ subst σ (args n)

/-- Evaluating after substitution binds each variable to the value of its replacement. -/
theorem eval_subst {Rel' : Type _} (σ : Rel → Formula Rel' κ α) (env : Environment Rel' κ α) :
    (φ : Formula Rel κ α) → (φ.subst σ).eval env = φ.eval fun X ↦ (σ X).eval env
| .var _ => rfl
| .op func _ => congrArg func (funext fun _ ↦ eval_subst σ env _)

end Formula

/-- A system of simultaneous recursive definitions, with one formula for each variable. -/
abbrev System (Rel : Type _) (κ : Type _) (α : Type _) : Type _ := Rel → Formula Rel κ α

namespace System

/-- The immediate consequence operator: evaluate every formula of the system in the given
environment. Its fixed points are the solutions of the system. -/
def ico (Φ : System Rel κ α) :
    Environment Rel κ α → Environment Rel κ α
| env, X => (Φ X).eval env

/-- The immediate consequence operator of the system is monotone. -/
class Monotone [Preorder α] (Φ : System Rel κ α) : Prop where
  /-- Enlarging the environment never shrinks the result of `ico`. -/
  monotone : _root_.Monotone Φ.ico

/-- A monotone system preserves the order on environments. -/
theorem monotone [Preorder α] (Φ : System Rel κ α) [Φ.Monotone] :
    _root_.Monotone Φ.ico :=
  System.Monotone.monotone

/-- A system of monotone formulas is monotone. -/
instance [Preorder α] {Φ : System Rel κ α} [∀ X, Formula.Monotone (Φ X)] :
    System.Monotone Φ where
  monotone _ _ h X := (Φ X).monotone h

/-- The environments left unchanged by the immediate consequence operator. -/
def fixedPoints (Φ : System Rel κ α) : Set (Environment Rel κ α) :=
  Function.fixedPoints Φ.ico

/-- **Knaster–Tarski**: over a complete lattice of values, the fixed points of a monotone system
form a complete lattice under the order on environments. In particular, the system has a least
and a greatest fixed point. -/
instance fixedPointCompleteLattice [CompleteLattice α] (Φ : System Rel κ α)
    [Φ.Monotone] : CompleteLattice Φ.fixedPoints :=
  fixedPoints.completeLattice ⟨Φ.ico, Φ.monotone⟩

/-- The least fixed point of a monotone system. -/
def lfp [CompleteLattice α] (Φ : System Rel κ α) [Φ.Monotone] :
    Environment Rel κ α := OrderHom.lfp ⟨Φ.ico, Φ.monotone⟩

/-- The least fixed point solves the system. -/
theorem isFixedPt_lfp [CompleteLattice α] (Φ : System Rel κ α) [Φ.Monotone] :
    Function.IsFixedPt Φ.ico Φ.lfp :=
  OrderHom.isFixedPt_lfp ⟨Φ.ico, Φ.monotone⟩

/-- Every finite iterate starting from `⊥` lies below the least fixed point. -/
theorem iterate_ico_le_lfp [CompleteLattice α] (Φ : System Rel κ α)
    [Φ.Monotone] : (n : ℕ) → Φ.ico^[n] ⊥ ≤ Φ.lfp
| 0 => bot_le
| _ + 1 =>
  Φ.isFixedPt_lfp ▸
  Function.iterate_succ_apply' _ _ _ ▸
  Φ.monotone (iterate_ico_le_lfp _ _)

/-- With finitely many variables and points, and no infinite ascending chain of values, iterating a
monotone system from `⊥` reaches its least fixed point after finitely many steps, and stays
there. -/
theorem exists_iterate_ico_eq_lfp [CompleteLattice α] [Finite Rel] [Finite κ] [WellFoundedGT α]
    (Φ : System Rel κ α) [Φ.Monotone] :
    ∃ n, ∀ m, n ≤ m → Φ.ico^[m] ⊥ = Φ.lfp :=
  -- The iterates form an increasing chain, and there is no infinite one, so the chain stabilizes.
  have chain : _root_.Monotone fun n ↦ Φ.ico^[n] ⊥ :=
    _root_.Monotone.monotone_iterate_of_le_map Φ.monotone bot_le
  (WellFoundedGT.monotone_chain_condition ⟨_, chain⟩).imp fun n stable ↦
  -- The value it stabilizes at is a fixed point, so it lies above the least one.
  have fixed : Φ.ico^[n] ⊥ ∈ Φ.fixedPoints :=
    (Function.iterate_succ_apply' Φ.ico n ⊥).symm.trans (stable _ n.le_succ).symm
  have lfp_le : Φ.lfp ≤ Φ.ico^[n] ⊥ :=
    OrderHom.lfp_le_fixed ⟨Φ.ico, Φ.monotone⟩ fixed
  fun m hm ↦ le_antisymm (Φ.iterate_ico_le_lfp m) (lfp_le.trans (chain hm))

/-- Apply `ico` to `env` until it stops changing. Requiring `env ≤ Φ.ico env` makes the iterates
increase, so the loop terminates when there is no infinite ascending chain. -/
private def iterateFrom [PartialOrder α] [Fintype Rel] [Fintype κ] [DecidableEq α] [WellFoundedGT α]
    (Φ : System Rel κ α) [Φ.Monotone] (env : Environment Rel κ α) (h : env ≤ Φ.ico env) :
    Environment Rel κ α :=
  if _stable : Φ.ico env = env then env
  else iterateFrom Φ (Φ.ico env) (Φ.monotone h)
termination_by wellFounded_gt.wrap env
decreasing_by exact lt_of_le_of_ne h (Ne.symm _stable)

/-- Compute the least fixed point by iterating from `⊥`. It agrees with `lfp` by
`iterateLfp_eq_lfp`. -/
@[no_expose] def iterateLfp [PartialOrder α] [OrderBot α] [Fintype Rel] [Fintype κ]
    [DecidableEq α] [WellFoundedGT α] (Φ : System Rel κ α) [Φ.Monotone] : Environment Rel κ α :=
  iterateFrom Φ ⊥ bot_le

/-- Starting below the least fixed point, the iteration ends at the least fixed point. -/
private theorem iterateFrom_eq_lfp [CompleteLattice α] [Fintype Rel] [Fintype κ] [DecidableEq α]
    [WellFoundedGT α] (Φ : System Rel κ α) [Φ.Monotone] (env : Environment Rel κ α)
    (h : env ≤ Φ.ico env) (below : env ≤ Φ.lfp) : iterateFrom Φ env h = Φ.lfp := by
  fun_induction iterateFrom Φ env h with
  | case1 env h stable =>
    exact le_antisymm below (OrderHom.lfp_le_fixed ⟨Φ.ico, Φ.monotone⟩ stable)
  | case2 env h _ ih => exact ih ((Φ.monotone below).trans_eq Φ.isFixedPt_lfp.eq)

/-- The computed environment is the least fixed point. -/
theorem iterateLfp_eq_lfp [CompleteLattice α] [Fintype Rel] [Fintype κ] [DecidableEq α]
    [WellFoundedGT α] (Φ : System Rel κ α) [Φ.Monotone] : Φ.iterateLfp = Φ.lfp :=
  iterateFrom_eq_lfp Φ ⊥ bot_le bot_le

end System

end LFPL
