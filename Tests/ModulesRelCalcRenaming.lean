/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.RelCalc.Renaming

/-!
Renaming clients exercise injective uniform maps and fresh
binder conversion through ordinary module imports.
Checks include shadowing, sort-sensitive names, constants,
and empty quantifier domains.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Structural Computation
------------------------------------------------------------

namespace RelCalcRenamingTests

open RelCalc

/- Two syntactic sorts share the same carrier. -/
private instance : Sorts Bool where
  decEq := inferInstance

/- Concrete relation names for raw formula examples. -/
private instance : RelationNames Nat where
  decEq := inferInstance

/- Concrete attribute names for raw formula examples. -/
private instance : Attributes Nat where
  decEq := inferInstance

/- The two sorts use natural numbers as data. -/
private abbrev δ : Bool → Type := fun _ => Nat

/- Natural values have the intentional Domain structure. -/
private instance : Domain Nat where
  inhabited := inferInstance
  decEq := inferInstance

/- The interpretation gives each sort its carrier domain. -/
private instance : Interpretation δ where
  domain := fun _ => inferInstance

/- One variable at the first sort. -/
private def x : SortedVar Bool := ⟨0, false⟩

/- The same variable name at the other sort. -/
private def y : SortedVar Bool := ⟨0, true⟩

/- A second variable at the first sort. -/
private def z : SortedVar Bool := ⟨1, false⟩

/- A relation atom followed by repeated shadowing. -/
private def φ : RawFormula Nat Nat Bool δ :=
  .conj (.rel 0 [(0, .var x), (1, .const ⟨true, 7⟩)])
    (.exists y (.conj (.eq (.var x) (.var x))
      (.forall x (.eq (.var x) (.var x)))))

/- Uniform renaming moves both free names and binders. -/
example : (φ.rename (fun _ n => n + 2)).allVars =
    {⟨2, false⟩, ⟨2, true⟩} := by decide

/- Injective maps preserve the free/bound distinction. -/
example : (φ.rename (fun _ n => n + 2)).freeVars =
    {⟨2, false⟩} := by decide

/- Another sort does not stop same-name replacement. -/
example : (φ.renameFree x 3).freeVars = {⟨3, false⟩} := by decide

/- Replacement leaves the inner rebinding of x unchanged. -/
example : (φ.renameFree x 3).allVars =
    {⟨3, false⟩, ⟨0, true⟩, ⟨0, false⟩} := by decide

/- Constants survive replacement in every branch. -/
example : (φ.renameFree x 3).constants = [⟨true, 7⟩] := by decide

/- Negation and both Boolean binary connectives recurse. -/
example :
    ((RawFormula.disj (.neg φ) (.conj .top .bot)).renameFree x 3).freeVars =
      {⟨3, false⟩} := by decide

/- Rebinding the source stops replacement in its body. -/
example :
    (RawFormula.exists x φ).renameFree x 3 = .exists x φ := rfl

/- Noninjective maps can capture free variables. -/
example :
    ((RawFormula.exists x (.eq (.var x) (.var z)) :
      RawFormula Nat Nat Bool δ).rename (fun _ _ => 0)).freeVars = ∅ := by
  decide

/- Replacement by an existing target can cause capture. -/
example :
    ((RawFormula.exists z (.eq (.var x) (.var z)) :
      RawFormula Nat Nat Bool δ).renameFree x 1).freeVars = ∅ := by
  decide

/- Binder support includes variables unused in the body. -/
example : (RawFormula.exists x .top :
    RawFormula Nat Nat Bool δ).allVars = {x} := by decide

/- Implication has free names on both sides and a binder. -/
private def implication : RawFormula Nat Nat Bool δ :=
  .implies (.eq (.var x) (.const ⟨false, 5⟩))
    (.exists x (.conj (.eq (.var x) (.const ⟨false, 7⟩))
      (.eq (.var z) (.var z))))

/- Uniform renaming traverses both implication operands. -/
example : (implication.rename (fun _ n => n + 2)).freeVars =
    {⟨2, false⟩, ⟨3, false⟩} := by decide

/- Scoped replacement retains binders and both constants. -/
example : (implication.renameFree x 3).freeVars =
      {⟨3, false⟩, z} ∧
    (implication.renameFree x 3).allVars = {⟨3, false⟩, x, z} ∧
    (implication.renameFree x 3).constants =
      [⟨false, 5⟩, ⟨false, 7⟩] := by decide

end RelCalcRenamingTests

------------------------------------------------------------
-- Mathematical Interface
------------------------------------------------------------

section

open RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Uniform maps need injectivity for semantic pullback. -/
example (φ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    (φ.rename (fun _ n => n + 1)).SatIn Q I σ ↔
      φ.SatIn Q I (fun x => σ ⟨x.name + 1, x.sort⟩) :=
  φ.satIn_rename _ (fun _ => fun _ _ h => Nat.add_right_cancel h) Q I σ

/- Alpha-conversion keeps the set of output variables. -/
example (φ : RawFormula Rel α ι δ) (x : SortedVar ι)
    (n : Var) (hFresh : (⟨n, x.sort⟩ : SortedVar ι) ∉ φ.allVars) :
    (RawFormula.exists ⟨n, x.sort⟩ (φ.renameFree x n)).freeVars =
      (RawFormula.exists x φ).freeVars :=
  φ.freeVars_exists_rename x n hFresh

/- Binder conversion preserves typing independently of Q. -/
example (φ : RawFormula Rel α ι δ) (h : φ.WellFormed Γ)
    (x : SortedVar ι) (n : Var) :
    (RawFormula.exists ⟨n, x.sort⟩ (φ.renameFree x n)).WellFormed Γ :=
  .exists _ (h.renameFree x n)

/- Guarded alpha-equivalence needs no nonempty domains. -/
example (φ : RawFormula Rel α ι δ) (x : SortedVar ι)
    (n : Var) (hFresh : (⟨n, x.sort⟩ : SortedVar ι) ∉ φ.allVars)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    (RawFormula.forall ⟨n, x.sort⟩ (φ.renameFree x n)).SatIn Q I σ ↔
      (RawFormula.forall x φ).SatIn Q I σ :=
  φ.satIn_forall_rename x n hFresh Q I σ

/- Empty domains keep renamed existential formulas false. -/
example (φ : RawFormula Rel α ι δ) (x : SortedVar ι)
    (n : Var) (hFresh : (⟨n, x.sort⟩ : SortedVar ι) ∉ φ.allVars)
    (I : Instance Γ δ) (σ : Assignment δ) :
    ¬(RawFormula.exists ⟨n, x.sort⟩ (φ.renameFree x n)).Sat
      (fun _ => ∅) I σ := by
  rw [φ.sat_exists_rename x n hFresh, RawFormula.sat_exists]
  rintro ⟨_, h, _⟩
  exact h

/- Empty domains keep renamed universal formulas vacuous. -/
example (φ : RawFormula Rel α ι δ) (x : SortedVar ι)
    (n : Var) (hFresh : (⟨n, x.sort⟩ : SortedVar ι) ∉ φ.allVars)
    (I : Instance Γ δ) (σ : Assignment δ) :
    (RawFormula.forall ⟨n, x.sort⟩ (φ.renameFree x n)).Sat
      (fun _ => ∅) I σ := by
  rw [φ.sat_forall_rename x n hFresh, RawFormula.sat_forall]
  intro _ h
  exact h.elim

end
