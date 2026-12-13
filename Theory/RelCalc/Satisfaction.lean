/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.Core.Assignment
public import Theory.Core.Instance
public import Theory.RelCalc.Syntax

/-!
Satisfaction interprets formulas over an instance and
arbitrary domains for each sort. These domains stay fixed
throughout a formula, including beneath quantifiers.

`Sat` restricts quantifiers. `SatIn` also requires the
values of free variables to belong to their domains.

Key declarations:

* `RelCalc.RawFormula.Sat`
* `RelCalc.RawFormula.SatIn`
-/

noncomputable section

------------------------------------------------------------
-- Term Values
------------------------------------------------------------

namespace RelCalc.Term

variable {ι : Type} {δ : ι → Type}

/-- Interpret a term as a sort-tagged value. -/
public def value (t : Term ι δ) (σ : Assignment δ) : DataValue δ :=
  match t with
  | .var x => ⟨x.sort, σ x⟩
  | .const c => c

/-- A variable denotes its assigned value. -/
public theorem value_var (x : SortedVar ι) (σ : Assignment δ) :
    (Term.var x).value σ = ⟨x.sort, σ x⟩ := by
  rfl

/-- A constant denotes its stored value. -/
public theorem value_const (c : DataValue δ) (σ : Assignment δ) :
    (Term.const c).value σ = c := by
  rfl

/-- Only a term's free variables affect its value. -/
public theorem value_congr [Sorts ι] (t : Term ι δ) {σ σ' : Assignment δ}
    (h : ∀ x ∈ t.freeVars, σ x = σ' x) :
    t.value σ = t.value σ' := by
  cases t with
  | var x =>
    exact congrArg (Sigma.mk x.sort) (h x (Finset.mem_singleton_self x))
  | const c => rfl

end RelCalc.Term

------------------------------------------------------------
-- Formula Satisfaction
------------------------------------------------------------

namespace RelCalc.RawFormula

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/--
Truth with quantifiers restricted to `Q`. Free values
need not lie in `Q`; use `SatIn` for that condition.
-/
public def Sat (φ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) : Prop :=
  match φ with
  | .top => True
  | .bot => False
  | .eq t u => t.value σ = u.value σ
  | .rel X args =>
    ∃ Y : Γ.relations, Y.val = X ∧
      ∃ t ∈ I Y, ∀ a u, (a, u) ∈ args →
        ∃ h : a ∈ Γ.attrs Y,
          u.value σ = ⟨Γ.sort Y ⟨a, h⟩, t ⟨a, h⟩⟩
  | .neg φ => ¬ φ.Sat Q I σ
  | .conj φ ψ => φ.Sat Q I σ ∧ ψ.Sat Q I σ
  | .disj φ ψ => φ.Sat Q I σ ∨ ψ.Sat Q I σ
  | .implies φ ψ => φ.Sat Q I σ → ψ.Sat Q I σ
  | .exists x φ => ∃ d ∈ Q x.sort, φ.Sat Q I (σ.update x d)
  | .forall x φ => ∀ d ∈ Q x.sort, φ.Sat Q I (σ.update x d)

/-- Truth holds for every assignment and domain. -/
public theorem sat_top (Q : (s : ι) → Set (δ s))
    (I : Instance Γ δ) (σ : Assignment δ) :
    (RawFormula.top : RawFormula Rel α ι δ).Sat Q I σ ↔ True :=
  Iff.rfl

/-- Falsity holds for no assignment. -/
public theorem sat_bot (Q : (s : ι) → Set (δ s))
    (I : Instance Γ δ) (σ : Assignment δ) :
    (RawFormula.bot : RawFormula Rel α ι δ).Sat Q I σ ↔ False :=
  Iff.rfl

/-- Equality compares values together with their sorts. -/
public theorem sat_eq (t u : Term ι δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    (RawFormula.eq t u).Sat Q I σ ↔ t.value σ = u.value σ :=
  Iff.rfl

/-- A relation atom matches a tuple by attribute name. -/
public theorem sat_rel (X : Rel) (args : List (α × Term ι δ))
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    (RawFormula.rel X args).Sat Q I σ ↔
      ∃ Y : Γ.relations, Y.val = X ∧
        ∃ t ∈ I Y, ∀ a u, (a, u) ∈ args →
          ∃ h : a ∈ Γ.attrs Y,
            u.value σ = ⟨Γ.sort Y ⟨a, h⟩, t ⟨a, h⟩⟩ :=
  Iff.rfl

/-- Negation reverses truth in the same domains. -/
public theorem sat_neg (φ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    φ.neg.Sat Q I σ ↔ ¬ φ.Sat Q I σ :=
  Iff.rfl

/-- Conjunction requires both operands. -/
public theorem sat_conj (φ ψ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    (φ.conj ψ).Sat Q I σ ↔ φ.Sat Q I σ ∧ ψ.Sat Q I σ :=
  Iff.rfl

/-- Disjunction requires either operand. -/
public theorem sat_disj (φ ψ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    (φ.disj ψ).Sat Q I σ ↔ φ.Sat Q I σ ∨ ψ.Sat Q I σ :=
  Iff.rfl

/-- A true antecedent requires a true consequent. -/
public theorem sat_implies (φ ψ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    (φ.implies ψ).Sat Q I σ ↔ (φ.Sat Q I σ → ψ.Sat Q I σ) :=
  Iff.rfl

/-- Existential witnesses belong to their sort's domain. -/
public theorem sat_exists (x : SortedVar ι)
    (φ : RawFormula Rel α ι δ) (Q : (s : ι) → Set (δ s))
    (I : Instance Γ δ) (σ : Assignment δ) :
    (RawFormula.exists x φ).Sat Q I σ ↔
      ∃ d ∈ Q x.sort, φ.Sat Q I (σ.update x d) :=
  Iff.rfl

/-- Universal quantification ranges over one domain. -/
public theorem sat_forall (x : SortedVar ι)
    (φ : RawFormula Rel α ι δ) (Q : (s : ι) → Set (δ s))
    (I : Instance Γ δ) (σ : Assignment δ) :
    (RawFormula.forall x φ).Sat Q I σ ↔
      ∀ d ∈ Q x.sort, φ.Sat Q I (σ.update x d) :=
  Iff.rfl

/- Atom free variables include those of each argument. -/
omit [RelationNames Rel] [Attributes α] [Interpretation δ] in
private theorem argument_freeVars (X : Rel)
    {args : List (α × Term ι δ)} {a : α} {u : Term ι δ}
    (hMem : (a, u) ∈ args) {x : SortedVar ι}
    (hx : x ∈ u.freeVars) :
    x ∈ (RawFormula.rel X args).freeVars := by
  induction args with
  | nil => exact False.elim (List.not_mem_nil hMem)
  | cons p args ih =>
    change x ∈ p.2.freeVars ∪ (RawFormula.rel X args).freeVars
    rcases List.mem_cons.mp hMem with h | h
    · subst p
      exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (ih h)

/-- Only free-variable values affect formula truth. -/
public theorem sat_congr (φ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    {σ σ' : Assignment δ}
    (h : ∀ x ∈ φ.freeVars, σ x = σ' x) :
    φ.Sat Q I σ ↔ φ.Sat Q I σ' := by
  induction φ generalizing σ σ' with
  | top => exact Iff.rfl
  | bot => exact Iff.rfl
  | eq t u =>
    change t.value σ = u.value σ ↔ t.value σ' = u.value σ'
    rw [t.value_congr (fun x hx => h x (Finset.mem_union_left _ hx)),
      u.value_congr (fun x hx => h x (Finset.mem_union_right _ hx))]
  | rel X args =>
    have hTerms : ∀ a u, (a, u) ∈ args → u.value σ = u.value σ' := by
      intro a u hu
      exact u.value_congr (fun x hx => h x (argument_freeVars X hu hx))
    constructor
    · rintro ⟨Y, hY, t, ht, hArgs⟩
      refine ⟨Y, hY, t, ht, ?_⟩
      intro a u hu
      obtain ⟨ha, hv⟩ := hArgs a u hu
      exact ⟨ha, (hTerms a u hu).symm.trans hv⟩
    · rintro ⟨Y, hY, t, ht, hArgs⟩
      refine ⟨Y, hY, t, ht, ?_⟩
      intro a u hu
      obtain ⟨ha, hv⟩ := hArgs a u hu
      exact ⟨ha, (hTerms a u hu).trans hv⟩
  | neg φ ih => exact not_congr (ih h)
  | conj φ ψ ihφ ihψ =>
    exact and_congr
      (ihφ (fun x hx => h x (Finset.mem_union_left _ hx)))
      (ihψ (fun x hx => h x (Finset.mem_union_right _ hx)))
  | disj φ ψ ihφ ihψ =>
    exact or_congr
      (ihφ (fun x hx => h x (Finset.mem_union_left _ hx)))
      (ihψ (fun x hx => h x (Finset.mem_union_right _ hx)))
  | implies φ ψ ihφ ihψ =>
    exact imp_congr
      (ihφ (fun x hx => h x (Finset.mem_union_left _ hx)))
      (ihψ (fun x hx => h x (Finset.mem_union_right _ hx)))
  | «exists» x φ ih =>
    apply exists_congr
    intro d
    apply and_congr_right
    intro _
    apply ih
    intro y hy
    by_cases hxy : y = x
    · subst y
      rw [Assignment.update_same, Assignment.update_same]
    · rw [Assignment.update_ne _ _ hxy, Assignment.update_ne _ _ hxy]
      exact h y (Finset.mem_erase.mpr ⟨hxy, hy⟩)
  | «forall» x φ ih =>
    apply forall_congr'
    intro d
    apply forall_congr'
    intro _
    apply ih
    intro y hy
    by_cases hxy : y = x
    · subst y
      rw [Assignment.update_same, Assignment.update_same]
    · rw [Assignment.update_ne _ _ hxy, Assignment.update_ne _ _ hxy]
      exact h y (Finset.mem_erase.mpr ⟨hxy, hy⟩)

/--
Satisfaction with all free values in their domains.
The free-value condition is imposed on the whole formula.
-/
public def SatIn (φ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) : Prop :=
  (∀ x ∈ φ.freeVars, σ x ∈ Q x.sort) ∧ φ.Sat Q I σ

/-- Separate the free-value condition from truth. -/
public theorem satIn_iff (φ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    φ.SatIn Q I σ ↔
      (∀ x ∈ φ.freeVars, σ x ∈ Q x.sort) ∧ φ.Sat Q I σ :=
  Iff.rfl

/-- Free values determine domain-respecting truth. -/
public theorem satIn_congr (φ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    {σ σ' : Assignment δ}
    (h : ∀ x ∈ φ.freeVars, σ x = σ' x) :
    φ.SatIn Q I σ ↔ φ.SatIn Q I σ' := by
  apply and_congr _ (φ.sat_congr Q I h)
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [h x hx]

/-- A larger domain guard subsumes the free-value guard. -/
public theorem guarded_satIn_iff (φ : RawFormula Rel α ι δ)
    (ys : Finset (SortedVar ι)) (hSubset : φ.freeVars ⊆ ys)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ) (σ : Assignment δ) :
    ((∀ x ∈ ys, σ x ∈ Q x.sort) ∧ φ.SatIn Q I σ) ↔
      (∀ x ∈ ys, σ x ∈ Q x.sort) ∧ φ.Sat Q I σ := by
  rw [satIn_iff]
  constructor
  · exact fun h => ⟨h.1, h.2.2⟩
  · exact fun h => ⟨h.1, (fun x hx => h.1 x (hSubset hx)), h.2⟩


end RelCalc.RawFormula

------------------------------------------------------------
-- Checked Formula Satisfaction
------------------------------------------------------------

namespace RelCalc.Formula

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/-- Interpret the raw syntax of a checked formula. -/
public abbrev Sat (φ : Formula Γ δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) : Prop :=
  φ.raw.Sat Q I σ

/-- Checked satisfaction with free values in `Q`. -/
public abbrev SatIn (φ : Formula Γ δ)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) : Prop :=
  φ.raw.SatIn Q I σ

end RelCalc.Formula
