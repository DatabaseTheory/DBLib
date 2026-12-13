/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.RelCalc.Satisfaction

/-!
Sort-preserving variable renaming and binder conversion.
Uniform renaming changes free and bound names together.
Injectivity prevents distinct variables from collapsing.
Scoped replacement respects rebinding; a fresh target
makes it a capture-avoiding change of binder name.
-/

------------------------------------------------------------
-- Term Renaming
------------------------------------------------------------

namespace RelCalc.Term

variable {ι : Type} {δ : ι → Type}

/--
Rename variables without changing their sorts or constants.

API tags: `kernel-reducible`.
Requires a reducing supplied name map.
-/
@[expose] public def rename (ρ : ι → Var → Var) :
    Term ι δ → Term ι δ
  | .var x => .var (x.rename ρ)
  | .const c => .const c

/-- Renaming preserves the sort of a term. -/
public theorem sort_rename (ρ : ι → Var → Var) (t : Term ι δ) :
    (t.rename ρ).sort = t.sort := by
  cases t <;> rfl

/-- Renaming does not change the constants of a term. -/
public theorem constants_rename (ρ : ι → Var → Var)
    (t : Term ι δ) : (t.rename ρ).constants = t.constants := by
  cases t <;> rfl

/-- Renaming maps the term's free-variable set. -/
public theorem freeVars_rename [Sorts ι] (ρ : ι → Var → Var)
    (t : Term ι δ) :
    (t.rename ρ).freeVars = t.freeVars.image (SortedVar.rename ρ) := by
  cases t <;> simp only [rename, freeVars, Finset.image_singleton,
    Finset.image_empty]

/-- Read renamed terms by pulling back the assignment. -/
public theorem value_rename (ρ : ι → Var → Var)
    (t : Term ι δ) (σ : Assignment δ) :
    (t.rename ρ).value σ = t.value (fun x => σ (x.rename ρ)) := by
  cases t <;> simp only [rename, value_var, value_const,
    SortedVar.rename]

end RelCalc.Term

------------------------------------------------------------
-- Uniform Formula Renaming
------------------------------------------------------------

namespace RelCalc.RawFormula

variable {Rel α ι : Type} {δ : ι → Type}

/--
Rename every free and bound occurrence, preserving sorts.

API tags: `kernel-reducible`.
Requires a reducing supplied name map.
-/
@[expose] public def rename (ρ : ι → Var → Var) :
    RawFormula Rel α ι δ → RawFormula Rel α ι δ
  | .top => .top
  | .bot => .bot
  | .eq t u => .eq (t.rename ρ) (u.rename ρ)
  | .rel X args => .rel X (args.map fun p => (p.1, p.2.rename ρ))
  | .neg φ => .neg (φ.rename ρ)
  | .conj φ ψ => .conj (φ.rename ρ) (ψ.rename ρ)
  | .disj φ ψ => .disj (φ.rename ρ) (ψ.rename ρ)
  | .implies φ ψ => .implies (φ.rename ρ) (ψ.rename ρ)
  | .exists x φ => .exists (x.rename ρ) (φ.rename ρ)
  | .forall x φ => .forall (x.rename ρ) (φ.rename ρ)

/-- Renaming preserves all direct constants in order. -/
public theorem constants_rename (ρ : ι → Var → Var)
    (φ : RawFormula Rel α ι δ) :
    (φ.rename ρ).constants = φ.constants := by
  induction φ with
  | rel X args =>
    simp only [rename, constants, List.flatMap_map,
      Term.constants_rename]
  | _ => simp only [rename, constants, Term.constants_rename, *]

/-- Injective renaming maps exactly the free variables. -/
public theorem freeVars_rename [Sorts ι]
    (ρ : ι → Var → Var) (hρ : ∀ s, Function.Injective (ρ s))
    (φ : RawFormula Rel α ι δ) :
    (φ.rename ρ).freeVars =
      φ.freeVars.image (SortedVar.rename ρ) := by
  induction φ with
  | rel X args =>
    induction args with
    | nil => rfl
    | cons p args ih =>
      change (p.2.rename ρ).freeVars ∪
        ((RawFormula.rel X args).rename ρ).freeVars =
        (p.2.freeVars ∪ (RawFormula.rel X args).freeVars).image
          (SortedVar.rename ρ)
      rw [Term.freeVars_rename, ih, Finset.image_union]
  | «exists» x φ ih =>
    simp only [rename, freeVars, ih,
      Finset.image_erase (SortedVar.rename_injective hρ)]
  | «forall» x φ ih =>
    simp only [rename, freeVars, ih,
      Finset.image_erase (SortedVar.rename_injective hρ)]
  | _ => simp only [rename, freeVars, Term.freeVars_rename,
      Finset.image_empty, Finset.image_union, *]

variable [RelationNames Rel] [Attributes α] [Sorts ι]

/-- Renaming preserves typing without injectivity. -/
public theorem WellFormed.rename {φ : RawFormula Rel α ι δ}
    {Γ : Schema Rel α ι} (h : φ.WellFormed Γ)
    (ρ : ι → Var → Var) : (φ.rename ρ).WellFormed Γ := by
  induction h with
  | top => exact .top
  | bot => exact .bot
  | eq t u hSort =>
    exact .eq _ _ ((t.sort_rename ρ).trans
      (hSort.trans (u.sort_rename ρ).symm))
  | rel X args hDistinct hAttrs hSorts =>
    refine .rel X _ ?_ ?_ ?_
    · simpa only [List.map_map, Function.comp_def] using hDistinct
    · simpa only [List.map_map, Function.comp_def] using hAttrs
    · intro a t ht
      obtain ⟨⟨b, u⟩, hu, heq⟩ := List.mem_map.mp ht
      cases heq
      obtain ⟨ha, hSort⟩ := hSorts b u hu
      exact ⟨ha, (u.sort_rename ρ).trans hSort⟩
  | neg h ih => exact .neg ih
  | conj h₁ h₂ ih₁ ih₂ => exact .conj ih₁ ih₂
  | disj h₁ h₂ ih₁ ih₂ => exact .disj ih₁ ih₂
  | implies h₁ h₂ ih₁ ih₂ => exact .implies ih₁ ih₂
  | «exists» x h ih => exact .exists _ ih
  | «forall» x h ih => exact .forall _ ih

end RelCalc.RawFormula

------------------------------------------------------------
-- Semantic Renaming
------------------------------------------------------------

namespace Assignment

variable {ι : Type} [Sorts ι] {δ : ι → Type}

/- Updates commute with assignment pullback. -/
private theorem rename_update (ρ : ι → Var → Var)
    (hρ : ∀ s, Function.Injective (ρ s)) (σ : Assignment δ)
    (x : SortedVar ι) (d : δ x.sort) :
    (fun y : SortedVar ι =>
      (σ.update (x.rename ρ) d) (y.rename ρ)) =
      Assignment.update (fun y : SortedVar ι => σ (y.rename ρ)) x d := by
  funext y
  by_cases hxy : y = x
  · subst y
    rw [update_same, update_same]
  · rw [update_ne _ _ hxy, update_ne]
    exact fun h => hxy (SortedVar.rename_injective hρ h)

end Assignment

namespace RelCalc.RawFormula

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/--
Injective renaming agrees with assignment pullback.
The arbitrary quantifier domains remain fixed.
-/
public theorem sat_rename (ρ : ι → Var → Var)
    (hρ : ∀ s, Function.Injective (ρ s))
    (φ : RawFormula Rel α ι δ) (Q : (s : ι) → Set (δ s))
    (I : Instance Γ δ) (σ : Assignment δ) :
    (φ.rename ρ).Sat Q I σ ↔
      φ.Sat Q I (fun x => σ (x.rename ρ)) := by
  induction φ generalizing σ with
  | top => rw [rename, sat_top, sat_top]
  | bot => rw [rename, sat_bot, sat_bot]
  | eq t u =>
    rw [rename, sat_eq, sat_eq, Term.value_rename, Term.value_rename]
  | rel X args =>
    rw [rename, sat_rel, sat_rel]
    apply exists_congr
    intro Y
    apply and_congr_right
    intro _
    apply exists_congr
    intro t
    apply and_congr_right
    intro _
    constructor
    · intro h a u hu
      have hv := h a (u.rename ρ) (List.mem_map.mpr ⟨(a, u), hu, rfl⟩)
      simpa only [Term.value_rename] using hv
    · intro h a u hu
      obtain ⟨⟨b, v⟩, hv, heq⟩ := List.mem_map.mp hu
      cases heq
      simpa only [Term.value_rename] using h b v hv
  | neg φ ih => rw [rename, sat_neg, sat_neg, ih]
  | conj φ ψ ihφ ihψ => rw [rename, sat_conj, sat_conj, ihφ, ihψ]
  | disj φ ψ ihφ ihψ => rw [rename, sat_disj, sat_disj, ihφ, ihψ]
  | implies φ ψ ihφ ihψ =>
    rw [rename, sat_implies, sat_implies, ihφ, ihψ]
  | «exists» x φ ih =>
    rw [rename, sat_exists, sat_exists]
    apply exists_congr
    intro d
    apply and_congr_right
    intro _
    rw [ih, Assignment.rename_update ρ hρ]
  | «forall» x φ ih =>
    rw [rename, sat_forall, sat_forall]
    apply forall_congr'
    intro d
    apply forall_congr'
    intro _
    rw [ih, Assignment.rename_update ρ hρ]

/-- Renaming also preserves the free-value domain guard. -/
public theorem satIn_rename (ρ : ι → Var → Var)
    (hρ : ∀ s, Function.Injective (ρ s))
    (φ : RawFormula Rel α ι δ) (Q : (s : ι) → Set (δ s))
    (I : Instance Γ δ) (σ : Assignment δ) :
    (φ.rename ρ).SatIn Q I σ ↔
      φ.SatIn Q I (fun x => σ (x.rename ρ)) := by
  rw [satIn_iff, satIn_iff, sat_rename ρ hρ,
    freeVars_rename ρ hρ]
  apply and_congr _ Iff.rfl
  constructor
  · intro h x hx
    exact h _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  · intro h y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact h x hx

end RelCalc.RawFormula

------------------------------------------------------------
-- Scoped Variable Replacement
------------------------------------------------------------

namespace RelCalc.Term

variable {ι : Type} [Sorts ι] {δ : ι → Type}

/--
Replace one variable by a new name at the same sort.

API tags: `kernel-reducible`.
Requires a reducing supplied sort-equality dictionary.
-/
@[expose] public def renameFree (x : SortedVar ι) (n : Var) :
    Term ι δ → Term ι δ
  | .var y => .var (if y = x then ⟨n, x.sort⟩ else y)
  | .const c => .const c

/-- Replacement keeps a term's syntactic sort. -/
public theorem sort_renameFree (x : SortedVar ι) (n : Var)
    (t : Term ι δ) : (t.renameFree x n).sort = t.sort := by
  cases t with
  | var y =>
    by_cases h : y = x
    · subst y
      simp only [renameFree, ite_true, sort]
    · simp only [renameFree, if_neg h, sort]
  | const c => rfl

/-- Variable replacement leaves direct constants alone. -/
public theorem constants_renameFree (x : SortedVar ι) (n : Var)
    (t : Term ι δ) : (t.renameFree x n).constants = t.constants := by
  cases t with
  | var y => rfl
  | const c => rfl

/-- Replacement maps free variables pointwise. -/
public theorem freeVars_renameFree (x : SortedVar ι) (n : Var)
    (t : Term ι δ) :
    (t.renameFree x n).freeVars =
      t.freeVars.image (fun y => if y = x then ⟨n, x.sort⟩ else y) := by
  cases t <;> simp only [renameFree, freeVars,
    Finset.image_singleton, Finset.image_empty]

/-- Replacement reads the new name's assigned value. -/
public theorem value_renameFree (x : SortedVar ι) (n : Var)
    (t : Term ι δ) (σ : Assignment δ) :
    (t.renameFree x n).value σ =
      t.value (σ.update x (σ ⟨n, x.sort⟩)) := by
  cases t with
  | var y =>
    by_cases h : y = x
    · subst y
      simp only [renameFree, ite_true, value_var,
        Assignment.update_same]
    · simp only [renameFree, if_neg h, value_var,
        Assignment.update_ne _ _ h]
  | const c => rw [renameFree, value_const, value_const]

end RelCalc.Term

namespace RelCalc.RawFormula

variable {Rel α ι : Type} {δ : ι → Type} [Sorts ι]

/--
Replace free occurrences of `x`, stopping at its binders.
The target must be fresh to avoid variable capture.

API tags: `kernel-reducible`.
Requires a reducing supplied sort-equality dictionary.
-/
@[expose] public def renameFree (x : SortedVar ι) (n : Var) :
    RawFormula Rel α ι δ → RawFormula Rel α ι δ
  | .top => .top
  | .bot => .bot
  | .eq t u => .eq (t.renameFree x n) (u.renameFree x n)
  | .rel X args => .rel X (args.map fun p => (p.1, p.2.renameFree x n))
  | .neg φ => .neg (φ.renameFree x n)
  | .conj φ ψ => .conj (φ.renameFree x n) (ψ.renameFree x n)
  | .disj φ ψ => .disj (φ.renameFree x n) (ψ.renameFree x n)
  | .implies φ ψ => .implies (φ.renameFree x n) (ψ.renameFree x n)
  | .exists y φ =>
    .exists y (if y = x then φ else φ.renameFree x n)
  | .forall y φ =>
    .forall y (if y = x then φ else φ.renameFree x n)

/-- Scoped replacement preserves all constants in order. -/
public theorem constants_renameFree (x : SortedVar ι) (n : Var)
    (φ : RawFormula Rel α ι δ) :
    (φ.renameFree x n).constants = φ.constants := by
  induction φ with
  | rel X args =>
    simp only [renameFree, constants, List.flatMap_map,
      Term.constants_renameFree]
  | «exists» y φ ih | «forall» y φ ih =>
    simp only [renameFree, constants]
    split
    · rfl
    · exact ih
  | _ => simp only [renameFree, constants, Term.constants_renameFree, *]

variable [RelationNames Rel] [Attributes α]

/-- Scoped replacement preserves sorts and schema typing. -/
public theorem WellFormed.renameFree {φ : RawFormula Rel α ι δ}
    {Γ : Schema Rel α ι} (h : φ.WellFormed Γ)
    (x : SortedVar ι) (n : Var) : (φ.renameFree x n).WellFormed Γ := by
  induction h with
  | top => exact .top
  | bot => exact .bot
  | eq t u hSort =>
    exact .eq _ _ ((t.sort_renameFree x n).trans
      (hSort.trans (u.sort_renameFree x n).symm))
  | rel X args hDistinct hAttrs hSorts =>
    refine .rel X _ ?_ ?_ ?_
    · simpa only [List.map_map, Function.comp_def] using hDistinct
    · simpa only [List.map_map, Function.comp_def] using hAttrs
    · intro a t ht
      obtain ⟨⟨b, u⟩, hu, heq⟩ := List.mem_map.mp ht
      cases heq
      obtain ⟨ha, hSort⟩ := hSorts b u hu
      exact ⟨ha, (u.sort_renameFree x n).trans hSort⟩
  | neg h ih => exact .neg ih
  | conj h₁ h₂ ih₁ ih₂ => exact .conj ih₁ ih₂
  | disj h₁ h₂ ih₁ ih₂ => exact .disj ih₁ ih₂
  | implies h₁ h₂ ih₁ ih₂ => exact .implies ih₁ ih₂
  | «exists» y h ih =>
    apply WellFormed.exists
    split
    · exact h
    · exact ih
  | «forall» y h ih =>
    apply WellFormed.forall
    split
    · exact h
    · exact ih

end RelCalc.RawFormula

------------------------------------------------------------
-- Scoped Replacement Semantics
------------------------------------------------------------

namespace RelCalc.RawFormula

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/--
A fresh replacement reads the new variable's value.
The freshness condition includes nested binder names.
-/
public theorem sat_renameFree (x : SortedVar ι) (n : Var)
    (φ : RawFormula Rel α ι δ)
    (hFresh : (⟨n, x.sort⟩ : SortedVar ι) ∉ φ.allVars)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    (φ.renameFree x n).Sat Q I σ ↔
      φ.Sat Q I (σ.update x (σ ⟨n, x.sort⟩)) := by
  induction φ generalizing σ with
  | top => rw [renameFree, sat_top, sat_top]
  | bot => rw [renameFree, sat_bot, sat_bot]
  | eq t u =>
    rw [renameFree, sat_eq, sat_eq,
      Term.value_renameFree, Term.value_renameFree]
  | rel X args =>
    rw [renameFree, sat_rel, sat_rel]
    apply exists_congr
    intro Y
    apply and_congr_right
    intro _
    apply exists_congr
    intro t
    apply and_congr_right
    intro _
    constructor
    · intro h a u hu
      have hv := h a (u.renameFree x n)
        (List.mem_map.mpr ⟨(a, u), hu, rfl⟩)
      simpa only [Term.value_renameFree] using hv
    · intro h a u hu
      obtain ⟨⟨b, v⟩, hv, heq⟩ := List.mem_map.mp hu
      cases heq
      simpa only [Term.value_renameFree] using h b v hv
  | neg φ ih => rw [renameFree, sat_neg, sat_neg, ih hFresh]
  | conj φ ψ ihφ ihψ =>
    simp only [allVars, Finset.mem_union, not_or] at hFresh
    rw [renameFree, sat_conj, sat_conj, ihφ hFresh.1, ihψ hFresh.2]
  | disj φ ψ ihφ ihψ =>
    simp only [allVars, Finset.mem_union, not_or] at hFresh
    rw [renameFree, sat_disj, sat_disj, ihφ hFresh.1, ihψ hFresh.2]
  | implies φ ψ ihφ ihψ =>
    simp only [allVars, Finset.mem_union, not_or] at hFresh
    rw [renameFree, sat_implies, sat_implies, ihφ hFresh.1, ihψ hFresh.2]
  | «exists» y φ ih =>
    simp only [allVars, Finset.mem_insert, not_or] at hFresh
    by_cases hy : y = x
    · subst y
      rw [renameFree, if_pos rfl, sat_exists, sat_exists]
      apply exists_congr
      intro d
      apply and_congr_right
      intro _
      rw [Assignment.update_update]
    · rw [renameFree, if_neg hy, sat_exists, sat_exists]
      apply exists_congr
      intro d
      apply and_congr_right
      intro _
      rw [ih hFresh.2, Assignment.update_ne _ _ hFresh.1,
        Assignment.update_comm _ _ _ hy]
  | «forall» y φ ih =>
    simp only [allVars, Finset.mem_insert, not_or] at hFresh
    by_cases hy : y = x
    · subst y
      rw [renameFree, if_pos rfl, sat_forall, sat_forall]
      apply forall_congr'
      intro d
      apply forall_congr'
      intro _
      rw [Assignment.update_update]
    · rw [renameFree, if_neg hy, sat_forall, sat_forall]
      apply forall_congr'
      intro d
      apply forall_congr'
      intro _
      rw [ih hFresh.2, Assignment.update_ne _ _ hFresh.1,
        Assignment.update_comm _ _ _ hy]

/- A fresh variable's replacement cannot affect the body. -/
private theorem sat_update_fresh (x : SortedVar ι) (n : Var)
    (φ : RawFormula Rel α ι δ)
    (hFresh : (⟨n, x.sort⟩ : SortedVar ι) ∉ φ.allVars)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) (d : δ x.sort) :
    φ.Sat Q I ((σ.update ⟨n, x.sort⟩ d).update x d) ↔
      φ.Sat Q I (σ.update x d) := by
  apply sat_congr
  intro z hz
  by_cases hx : z = x
  · subst z
    rw [Assignment.update_same, Assignment.update_same]
  · rw [Assignment.update_ne _ _ hx, Assignment.update_ne _ _ hx]
    apply Assignment.update_ne
    intro heq
    exact hFresh (heq ▸ φ.freeVars_subset_allVars hz)

/-- A fresh name gives an equivalent existential binder. -/
public theorem sat_exists_rename (x : SortedVar ι) (n : Var)
    (φ : RawFormula Rel α ι δ)
    (hFresh : (⟨n, x.sort⟩ : SortedVar ι) ∉ φ.allVars)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    (RawFormula.exists ⟨n, x.sort⟩ (φ.renameFree x n)).Sat Q I σ ↔
      (RawFormula.exists x φ).Sat Q I σ := by
  rw [sat_exists, sat_exists]
  apply exists_congr
  intro d
  apply and_congr_right
  intro _
  rw [sat_renameFree x n φ hFresh, Assignment.update_same]
  exact sat_update_fresh x n φ hFresh Q I σ d

/-- A fresh name gives an equivalent universal binder. -/
public theorem sat_forall_rename (x : SortedVar ι) (n : Var)
    (φ : RawFormula Rel α ι δ)
    (hFresh : (⟨n, x.sort⟩ : SortedVar ι) ∉ φ.allVars)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    (RawFormula.forall ⟨n, x.sort⟩ (φ.renameFree x n)).Sat Q I σ ↔
      (RawFormula.forall x φ).Sat Q I σ := by
  rw [sat_forall, sat_forall]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro _
  rw [sat_renameFree x n φ hFresh, Assignment.update_same]
  exact sat_update_fresh x n φ hFresh Q I σ d

end RelCalc.RawFormula

------------------------------------------------------------
-- Free Variables of Scoped Replacement
------------------------------------------------------------

namespace RelCalc.RawFormula

variable {Rel α ι : Type} {δ : ι → Type} [Sorts ι]

/- Erasing the replaced variable leaves an identity map. -/
private theorem image_replace_erase_self (A : Finset (SortedVar ι))
    (x y : SortedVar ι) :
    (A.erase x).image (fun z => if z = x then y else z) = A.erase x := by
  calc
    _ = (A.erase x).image (fun z => z) := by
      apply Finset.image_congr
      intro z hz
      exact if_neg (Finset.mem_erase.mp hz).1
    _ = _ := Finset.image_id'

/- Replacement commutes with an unrelated binder. -/
private theorem image_replace_erase (A : Finset (SortedVar ι))
    (x y z : SortedVar ι) (hzx : z ≠ x) (hzy : z ≠ y) :
    (A.erase z).image (fun w => if w = x then y else w) =
      (A.image (fun w => if w = x then y else w)).erase z := by
  ext v
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨w, ⟨hwz, hw⟩, rfl⟩
    refine ⟨?_, w, hw, rfl⟩
    split
    · exact Ne.symm hzy
    · exact hwz
  · rintro ⟨hvz, w, hw, rfl⟩
    refine ⟨w, ⟨?_, hw⟩, rfl⟩
    intro heq
    subst w
    exact hvz (if_neg hzx)

/-- Fresh scoped replacement maps the free variables. -/
public theorem freeVars_renameFree (x : SortedVar ι) (n : Var)
    (φ : RawFormula Rel α ι δ)
    (hFresh : (⟨n, x.sort⟩ : SortedVar ι) ∉ φ.allVars) :
    (φ.renameFree x n).freeVars =
      φ.freeVars.image (fun y => if y = x then ⟨n, x.sort⟩ else y) := by
  induction φ with
  | top | bot => rfl
  | eq t u =>
    rw [renameFree, freeVars, freeVars, Term.freeVars_renameFree,
      Term.freeVars_renameFree, Finset.image_union]
  | rel X args =>
    induction args with
    | nil => rfl
    | cons p args ih =>
      change (p.2.renameFree x n).freeVars ∪
        ((RawFormula.rel X args).renameFree x n).freeVars =
        (p.2.freeVars ∪ (RawFormula.rel X args).freeVars).image _
      rw [Term.freeVars_renameFree, ih, Finset.image_union]
      intro h
      exact hFresh (Finset.mem_union_right _ h)
  | neg φ ih => exact ih hFresh
  | conj φ ψ ihφ ihψ | disj φ ψ ihφ ihψ | implies φ ψ ihφ ihψ =>
    simp only [allVars, Finset.mem_union, not_or] at hFresh
    simp only [renameFree, freeVars, ihφ hFresh.1, ihψ hFresh.2,
      Finset.image_union]
  | «exists» y φ ih | «forall» y φ ih =>
    simp only [allVars, Finset.mem_insert, not_or] at hFresh
    by_cases hy : y = x
    · subst y
      simp only [renameFree, ite_true, freeVars,
        image_replace_erase_self]
    · simp only [renameFree, if_neg hy, freeVars, ih hFresh.2,
        image_replace_erase _ _ _ _ hy (Ne.symm hFresh.1)]

/- Binding the fresh target removes the old free name. -/
private theorem erase_image_replace (A : Finset (SortedVar ι))
    (x y : SortedVar ι) (hy : y ∉ A) :
    (A.image (fun z => if z = x then y else z)).erase y = A.erase x := by
  ext z
  simp only [Finset.mem_erase, Finset.mem_image]
  constructor
  · rintro ⟨hzy, w, hw, heq⟩
    by_cases hwx : w = x
    · rw [if_pos hwx] at heq
      exact False.elim (hzy heq.symm)
    · rw [if_neg hwx] at heq
      subst z
      exact ⟨hwx, hw⟩
  · rintro ⟨hzx, hz⟩
    refine ⟨?_, z, hz, if_neg hzx⟩
    intro heq
    exact hy (heq ▸ hz)

/-- An existential binder keeps its free variables. -/
public theorem freeVars_exists_rename (x : SortedVar ι) (n : Var)
    (φ : RawFormula Rel α ι δ)
    (hFresh : (⟨n, x.sort⟩ : SortedVar ι) ∉ φ.allVars) :
    (RawFormula.exists ⟨n, x.sort⟩ (φ.renameFree x n)).freeVars =
      (RawFormula.exists x φ).freeVars := by
  rw [freeVars, freeVars, freeVars_renameFree x n φ hFresh]
  exact erase_image_replace _ _ _
    (fun h => hFresh (φ.freeVars_subset_allVars h))

/-- Alpha-conversion preserves universal free variables. -/
public theorem freeVars_forall_rename (x : SortedVar ι) (n : Var)
    (φ : RawFormula Rel α ι δ)
    (hFresh : (⟨n, x.sort⟩ : SortedVar ι) ∉ φ.allVars) :
    (RawFormula.forall ⟨n, x.sort⟩ (φ.renameFree x n)).freeVars =
      (RawFormula.forall x φ).freeVars :=
  freeVars_exists_rename x n φ hFresh

variable [RelationNames Rel] [Attributes α] [Interpretation δ]
variable {Γ : Schema Rel α ι}

/-- Scoped replacement preserves the free-value guard. -/
public theorem satIn_renameFree (x : SortedVar ι) (n : Var)
    (φ : RawFormula Rel α ι δ)
    (hFresh : (⟨n, x.sort⟩ : SortedVar ι) ∉ φ.allVars)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    (φ.renameFree x n).SatIn Q I σ ↔
      φ.SatIn Q I (σ.update x (σ ⟨n, x.sort⟩)) := by
  rw [satIn_iff, satIn_iff, sat_renameFree x n φ hFresh,
    freeVars_renameFree x n φ hFresh]
  apply and_congr _ Iff.rfl
  constructor
  · intro h y hy
    have hv := h _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    change σ (if y = x then ⟨n, x.sort⟩ else y) ∈
      Q (if y = x then ⟨n, x.sort⟩ else y).sort at hv
    by_cases hxy : y = x
    · subst y
      rw [if_pos rfl] at hv
      rw [Assignment.update_same]
      exact hv
    · rw [if_neg hxy] at hv
      rw [Assignment.update_ne _ _ hxy]
      exact hv
  · intro h y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    by_cases hzx : z = x
    · subst z
      rw [if_pos rfl]
      simpa only [Assignment.update_same] using h x hz
    · rw [if_neg hzx]
      simpa only [Assignment.update_ne _ _ hzx] using h z hz

/-- Existential alpha-conversion preserves guarded truth. -/
public theorem satIn_exists_rename (x : SortedVar ι) (n : Var)
    (φ : RawFormula Rel α ι δ)
    (hFresh : (⟨n, x.sort⟩ : SortedVar ι) ∉ φ.allVars)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    (RawFormula.exists ⟨n, x.sort⟩ (φ.renameFree x n)).SatIn Q I σ ↔
      (RawFormula.exists x φ).SatIn Q I σ := by
  rw [satIn_iff, satIn_iff, freeVars_exists_rename x n φ hFresh,
    sat_exists_rename x n φ hFresh]

/-- Universal alpha-conversion preserves guarded truth. -/
public theorem satIn_forall_rename (x : SortedVar ι) (n : Var)
    (φ : RawFormula Rel α ι δ)
    (hFresh : (⟨n, x.sort⟩ : SortedVar ι) ∉ φ.allVars)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ)
    (σ : Assignment δ) :
    (RawFormula.forall ⟨n, x.sort⟩ (φ.renameFree x n)).SatIn Q I σ ↔
      (RawFormula.forall x φ).SatIn Q I σ := by
  rw [satIn_iff, satIn_iff, freeVars_forall_rename x n φ hFresh,
    sat_forall_rename x n φ hFresh]

end RelCalc.RawFormula
