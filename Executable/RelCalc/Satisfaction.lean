/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.RelCalc.Satisfaction
public import Theory.Core.Interpretation

/-!
Reference formula evaluation uses supplied finite domains.
The domains stay fixed beneath every connective and
quantifier. The outer free-variable guard is separate.

The algorithms reduce through ordinary imports when the
input data, assignments, equality dictionaries, and
demanded carrier-type casts do.
Their bridges use only the public mathematical API.
-/

namespace RelCalc.Eval

attribute [local instance] DataValue.decEq

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/--
Replace one complete sorted variable's value.

API tags: `kernel-reducible`.
Requires reducing sort equality, assignment inputs,
and the resulting casts between carrier types.
-/
@[expose] public def update (σ : Assignment δ) (x : SortedVar ι)
    (d : δ x.sort) : Assignment δ :=
  fun y => if h : y = x then
    cast (congrArg (fun z => δ z.sort) h.symm) d
  else σ y

omit [Interpretation δ] in
/-- Reference updates implement mathematical updates. -/
public theorem update_eq (σ : Assignment δ) (x : SortedVar ι)
    (d : δ x.sort) : update σ x d = σ.update x d := by
  funext y
  by_cases h : y = x
  · subst y
    rw [Assignment.update_same]
    simp only [update, dite_true, cast_eq]
  · rw [Assignment.update_ne _ _ h]
    exact dif_neg h

/--
Read a term's assigned or stored tagged value.

API tags: `kernel-reducible`.
Requires reducing assignment inputs.
-/
@[expose] public def termValue (t : Term ι δ)
    (σ : Assignment δ) : DataValue δ :=
  match t with
  | .var x => ⟨x.sort, σ x⟩
  | .const c => c

omit [Sorts ι] [Interpretation δ] in
/-- Reference term reading agrees with denotation. -/
public theorem termValue_eq (t : Term ι δ) (σ : Assignment δ) :
    termValue t σ = t.value σ := by
  cases t with
  | var x => exact (Term.value_var x σ).symm
  | const c => exact (Term.value_const c σ).symm

/--
Check every named argument against a stored tuple.

API tags: `kernel-reducible`.
Requires reducing schema, tuple, equality inputs,
and the resulting casts between carrier types.
-/
@[expose] public def matchArgs (args : List (α × Term ι δ))
    (X : Γ.relations) (t : SortedTuple (Γ.headingOf X) δ)
    (σ : Assignment δ) : Bool :=
  args.all fun (a, u) =>
    if h : a ∈ Γ.attrs X then
      decide (termValue u σ = ⟨Γ.sort X ⟨a, h⟩, t ⟨a, h⟩⟩)
    else false

/-- Named-argument matching has the atom's specification. -/
public theorem matchArgs_eq_true (args : List (α × Term ι δ))
    (X : Γ.relations) (t : SortedTuple (Γ.headingOf X) δ)
    (σ : Assignment δ) :
    matchArgs args X t σ = true ↔
      ∀ a u, (a, u) ∈ args → ∃ h : a ∈ Γ.attrs X,
        u.value σ = ⟨Γ.sort X ⟨a, h⟩, t ⟨a, h⟩⟩ := by
  simp only [matchArgs, List.all_eq_true, Prod.forall]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro u
  apply forall_congr'
  intro _
  by_cases h : a ∈ Γ.attrs X
  · rw [dif_pos h, decide_eq_true_eq, termValue_eq]
    exact ⟨fun hv => ⟨h, hv⟩, fun ⟨_, hv⟩ => hv⟩
  · rw [dif_neg h]
    exact ⟨False.elim ∘ Bool.noConfusion, fun ⟨ha, _⟩ => (h ha).elim⟩

/--
Evaluate a raw formula over finite quantifier domains.

API tags: `kernel-reducible`.
Requires reducing finite domains, schema, instance,
assignment, equality dictionaries, and carrier-type
casts. Raw ill-typed formulas still follow the
mathematical satisfaction API.
-/
@[expose] public def eval (φ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Finset (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) : Bool :=
  match φ with
  | .top => true
  | .bot => false
  | .eq t u => decide (termValue t σ = termValue u σ)
  | .rel X args =>
    decide (∃ Y : Γ.relations, Y.val = X ∧
      ∃ t ∈ I Y, matchArgs args Y t σ = true)
  | .neg φ => !(eval φ Q I σ)
  | .conj φ ψ => eval φ Q I σ && eval ψ Q I σ
  | .disj φ ψ => eval φ Q I σ || eval ψ Q I σ
  | .implies φ ψ => !(eval φ Q I σ) || eval ψ Q I σ
  | .exists x φ =>
    decide (∃ d ∈ Q x.sort, eval φ Q I (update σ x d) = true)
  | .forall x φ =>
    decide (∀ d ∈ Q x.sort, eval φ Q I (update σ x d) = true)

/-- Finite evaluation implements arbitrary-domain truth. -/
public theorem eval_eq_true (φ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Finset (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    eval φ Q I σ = true ↔ φ.Sat (fun s => ↑(Q s)) I σ := by
  induction φ generalizing σ with
  | top => simp only [eval, RawFormula.sat_top]
  | bot => simp only [eval, Bool.false_eq_true, RawFormula.sat_bot]
  | eq t u =>
    simp only [eval, decide_eq_true_eq, termValue_eq, RawFormula.sat_eq]
  | rel X args =>
    simp only [eval, decide_eq_true_eq,
      matchArgs_eq_true, RawFormula.sat_rel]
  | neg φ ih =>
    rw [eval, Bool.not_eq_true', Bool.eq_false_iff,
      RawFormula.sat_neg]
    exact not_congr (ih σ)
  | conj φ ψ ihφ ihψ =>
    simp only [eval, Bool.and_eq_true, ihφ, ihψ, RawFormula.sat_conj]
  | disj φ ψ ihφ ihψ =>
    simp only [eval, Bool.or_eq_true, ihφ, ihψ, RawFormula.sat_disj]
  | implies φ ψ ihφ ihψ =>
    classical
    rw [eval, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      ihφ, ihψ, RawFormula.sat_implies]
    exact imp_iff_not_or.symm
  | «exists» x φ ih =>
    simp only [eval, decide_eq_true_eq, ih, update_eq,
      RawFormula.sat_exists, Finset.mem_coe]
  | «forall» x φ ih =>
    simp only [eval, decide_eq_true_eq, ih, update_eq,
      RawFormula.sat_forall, Finset.mem_coe]

/--
Check the outer free-variable guard and formula truth.

API tags: `kernel-reducible`.
Requires the same reducing inputs as `eval`.
-/
@[expose] public def evalIn (φ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Finset (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) : Bool :=
  decide (∀ x ∈ φ.freeVars, σ x ∈ Q x.sort) && eval φ Q I σ

/-- Guarded evaluation implements guarded satisfaction. -/
public theorem evalIn_eq_true (φ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Finset (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    evalIn φ Q I σ = true ↔ φ.SatIn (fun s => ↑(Q s)) I σ := by
  simp only [evalIn, Bool.and_eq_true, decide_eq_true_eq,
    eval_eq_true, RawFormula.satIn_iff,
    Finset.mem_coe]

end RelCalc.Eval
