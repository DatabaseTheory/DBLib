/-
Copyright (c) 2026 Paris Koutris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paris Koutris
-/
module

public import DBLib.Core.Interpretation

/-!
A sort is the type of a database value, such as integer or
string. We say "sort" to avoid confusion with Lean's `Type`.

A term of sort `s` is a variable of sort `s` or a constant
from the domain of `s`. Variables come from an arbitrary
family `V : ι → Type`, so terms are correctly sorted by
construction and need no separate typing judgment.

Terms themselves form a family `Term δ V : ι → Type`.
Tuples and instances over this family mix variables with
constants, using the same definitions as ordinary data.

Interpreting the constants and the variables of a term in
a common family determines its value. Evaluation under a
valuation and substitution of terms are the two main cases.

Key declarations:

* `Term`
* `Term.Valuation`
* `Term.lift`
* `Term.eval`
* `Term.subst`
-/

------------------------------------------------------------
-- Sorted Terms
------------------------------------------------------------

/--
A term of sort `s` is a variable or a constant of that
sort. `V` supplies the variables and `δ` the constants.
-/
public inductive Term {ι : Type} (δ V : ι → Type) (s : ι) : Type where
  /-- A variable of sort `s`. -/
  | var (x : V s)
  /-- A constant from the domain of sort `s`. -/
  | const (c : δ s)

namespace Term

variable {ι : Type} {δ V : ι → Type}

/--
Decide term equality by comparing variables with variables
and constants with constants.
-/
public instance instDecidableEq {s : ι}
    [DecidableEq (V s)] [DecidableEq (δ s)] :
    DecidableEq (Term δ V s)
  | .var x, .var y =>
      if h : x = y then isTrue (congrArg Term.var h)
      else isFalse fun hEq => h (Term.var.inj hEq)
  | .const c, .const d =>
      if h : c = d then isTrue (congrArg Term.const h)
      else isFalse fun hEq => h (Term.const.inj hEq)
  | .var _, .const _ => isFalse fun hEq => nomatch hEq
  | .const _, .var _ => isFalse fun hEq => nomatch hEq

/--
Terms form a family of database domains. The default term
of each sort is its default constant.
-/
@[reducible] public instance interpretation
    [Interpretation δ] [∀ s, DecidableEq (V s)] :
    Interpretation (Term δ V) where
  domain := fun _ =>
    { inhabited := ⟨.const default⟩
      decEq := inferInstance }

end Term

------------------------------------------------------------
-- Interpreting Terms
------------------------------------------------------------

namespace Term

/--
A valuation assigns each variable a value of the same sort.
When the values are themselves terms, it is a substitution.

Relational calculus uses `Assignment` instead, whose
variables are sorted names. It corresponds to a valuation of
the family `fun _ => Var`.
-/
public abbrev Valuation {ι : Type} (V ε : ι → Type) : Type :=
  (s : ι) → V s → ε s

variable {ι : Type} {δ ε V W : ι → Type}

/--
Interpret constants by `γ` and variables by `σ` in a common
family `ε`.
-/
@[expose] public def lift (γ : (s : ι) → δ s → ε s)
    (σ : Valuation V ε) (s : ι) : Term δ V s → ε s
  | .var x => σ s x
  | .const c => γ s c

/-- A variable takes the value supplied by `σ`. -/
public theorem lift_var (γ : (s : ι) → δ s → ε s)
    (σ : Valuation V ε) {s : ι} (x : V s) :
    lift γ σ s (.var x) = σ s x := rfl

/-- A constant takes the value supplied by `γ`. -/
public theorem lift_const (γ : (s : ι) → δ s → ε s)
    (σ : Valuation V ε) {s : ι} (c : δ s) :
    lift γ σ s (.const c) = γ s c := rfl

/--
Evaluate a term under a valuation of its variables. Every
constant denotes itself.
-/
public abbrev eval (σ : Valuation V δ) (s : ι) :
    Term δ V s → δ s :=
  lift (fun _ c => c) σ s

/--
Substitute a term for each variable. Every constant is
left unchanged.
-/
public abbrev subst (θ : Valuation V (Term δ W)) (s : ι) :
    Term δ V s → Term δ W s :=
  lift (fun _ c => .const c) θ s

/-- Substituting each variable for itself does nothing. -/
public theorem subst_var {s : ι} (u : Term δ V s) :
    subst (fun _ x => .var x) s u = u := by
  cases u <;> rfl

/--
Interpreting a substituted term interprets the terms that
replace its variables.
-/
public theorem lift_subst (γ : (s : ι) → δ s → ε s)
    (σ : Valuation W ε) (θ : Valuation V (Term δ W))
    {s : ι} (u : Term δ V s) :
    lift γ σ s (subst θ s u) =
      lift γ (fun s x => lift γ σ s (θ s x)) s u := by
  cases u <;> rfl

end Term
