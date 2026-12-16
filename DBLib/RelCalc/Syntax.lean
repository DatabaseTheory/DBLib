/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import DBLib.Core.Schema
public import DBLib.Core.Variables
public import DBLib.Core.AssignmentsAndTuples
public import Mathlib.Data.Finset.Basic

/-!
Named relational calculus uses a separate copy of the
variable names at each syntactic sort. Raw syntax records
terms, named relation arguments, and quantifiers without
schema evidence. Independent typing rules justify checked
formulas and query headings. A Boolean formula check
decides the typing judgment from names and sort tags.

Queries name their output attributes explicitly. Their
output variables are exactly the body's free variables;
several attributes may name the same variable. Output
lookup and heading construction read these named lists,
using the first occurrence of a repeated attribute.

Key declarations:

* `RelCalc.RawFormula`
* `RelCalc.Formula`
* `RelCalc.Query`
-/

------------------------------------------------------------
-- Terms
------------------------------------------------------------

namespace RelCalc

/-- Terms are sorted variables or direct domain values. -/
public inductive Term (ι : Type) (δ : ι → Type) where
  /-- A variable of the given sort. -/
  | var (x : SortedVar ι)
  /-- A domain value tagged with its sort. -/
  | const (value : DataValue δ)

end RelCalc

namespace RelCalc.Term

variable {ι : Type} {δ : ι → Type}

/-- Read the syntactic sort of a term. -/
@[expose] public def sort : Term ι δ → ι
  | .var x => x.sort
  | .const value => value.sort

/-- The variables occurring in a term. -/
@[expose] public def freeVars [Sorts ι] : Term ι δ → Finset (SortedVar ι)
  | .var x => {x}
  | .const _ => ∅

/-- The direct constants occurring in a term. -/
@[expose] public def constants : Term ι δ → List (DataValue δ)
  | .var _ => []
  | .const value => [value]

end RelCalc.Term

------------------------------------------------------------
-- Raw Formulas
------------------------------------------------------------

namespace RelCalc

/--
Proof-free formulas use named relation arguments.
A quantifier binds its complete sorted variable.
-/
public inductive RawFormula (Rel α ι : Type) (δ : ι → Type) where
  /-- Truth under every assignment. -/
  | top
  /-- Falsity under every assignment. -/
  | bot
  /-- Equality of two terms. -/
  | eq (left right : Term ι δ)
  /-- A relation atom with arguments named by attribute. -/
  | rel (name : Rel) (args : List (α × Term ι δ))
  /-- Negation of the body. -/
  | neg (body : RawFormula Rel α ι δ)
  /-- Both formulas must hold. -/
  | conj (left right : RawFormula Rel α ι δ)
  /-- At least one formula must hold. -/
  | disj (left right : RawFormula Rel α ι δ)
  /-- The left formula implies the right formula. -/
  | implies (left right : RawFormula Rel α ι δ)
  /-- Existentially bind the sorted variable. -/
  | «exists» (x : SortedVar ι) (body : RawFormula Rel α ι δ)
  /-- Universally bind the sorted variable. -/
  | «forall» (x : SortedVar ι) (body : RawFormula Rel α ι δ)

end RelCalc

namespace RelCalc.RawFormula

variable {Rel α ι : Type} {δ : ι → Type}

/-- Free variables respect the sorts of bound names. -/
@[expose] public def freeVars [Sorts ι] :
    RawFormula Rel α ι δ → Finset (SortedVar ι)
  | .top => ∅
  | .bot => ∅
  | .eq left right => left.freeVars ∪ right.freeVars
  | .rel _ args => (args.map fun arg => arg.2.freeVars).foldr (· ∪ ·) ∅
  | .neg body => body.freeVars
  | .conj left right => left.freeVars ∪ right.freeVars
  | .disj left right => left.freeVars ∪ right.freeVars
  | .implies left right => left.freeVars ∪ right.freeVars
  | .exists x body => body.freeVars.erase x
  | .forall x body => body.freeVars.erase x

/-- Each argument's variables occur freely in the atom. -/
public theorem term_freeVars_subset_rel [Sorts ι] (X : Rel)
    (args : List (α × Term ι δ))
    {a : α} {t : Term ι δ} (h : (a, t) ∈ args) :
    t.freeVars ⊆ (RawFormula.rel X args).freeVars := by
  induction args with
  | nil => cases h
  | cons p ps ih =>
    rcases List.mem_cons.mp h with hPair | hTail
    · cases hPair
      exact Finset.subset_union_left
    · exact (ih hTail).trans Finset.subset_union_right

/-- Collect constants throughout the whole formula. -/
@[expose] public def constants : RawFormula Rel α ι δ → List (DataValue δ)
  | .top => []
  | .bot => []
  | .eq left right => left.constants ++ right.constants
  | .rel _ args => args.flatMap fun arg => arg.2.constants
  | .neg body => body.constants
  | .conj left right => left.constants ++ right.constants
  | .disj left right => left.constants ++ right.constants
  | .implies left right => left.constants ++ right.constants
  | .exists _ body => body.constants
  | .forall _ body => body.constants

end RelCalc.RawFormula

------------------------------------------------------------
-- All Formula Variables
------------------------------------------------------------

namespace RelCalc.RawFormula

variable {Rel α ι : Type} {δ : ι → Type} [Sorts ι]

/--
All variable identities, including unused binder names.
-/
@[expose] public def allVars :
    RawFormula Rel α ι δ → Finset (SortedVar ι)
  | .top => ∅
  | .bot => ∅
  | .eq t u => t.freeVars ∪ u.freeVars
  | .rel _ args => (args.map fun p => p.2.freeVars).foldr (· ∪ ·) ∅
  | .neg φ => φ.allVars
  | .conj φ ψ => φ.allVars ∪ ψ.allVars
  | .disj φ ψ => φ.allVars ∪ ψ.allVars
  | .implies φ ψ => φ.allVars ∪ ψ.allVars
  | .exists x φ => insert x φ.allVars
  | .forall x φ => insert x φ.allVars

/-- Free variables occur among all variable identities. -/
public theorem freeVars_subset_allVars
    (φ : RawFormula Rel α ι δ) : φ.freeVars ⊆ φ.allVars := by
  induction φ with
  | top | bot | eq | rel => exact Finset.Subset.refl _
  | neg φ ih => exact ih
  | conj φ ψ ihφ ihψ | disj φ ψ ihφ ihψ | implies φ ψ ihφ ihψ =>
    exact Finset.union_subset_union ihφ ihψ
  | «exists» x φ ih | «forall» x φ ih =>
    exact (Finset.erase_subset _ _).trans
      (ih.trans (Finset.subset_insert _ _))

end RelCalc.RawFormula

------------------------------------------------------------
-- Formula Well-Formedness
------------------------------------------------------------

namespace RelCalc.RawFormula

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

/--
Typing compares syntactic sorts and checks each named
relation argument against the schema. Quantification
imposes no range-restriction condition.
-/
public inductive WellFormed : RawFormula Rel α ι δ → Schema Rel α ι → Prop where
  /-- Truth is well formed over every schema. -/
  | top {Γ : Schema Rel α ι} : WellFormed .top Γ
  /-- Falsity is well formed over every schema. -/
  | bot {Γ : Schema Rel α ι} : WellFormed .bot Γ
  /-- Equality requires two terms of the same sort. -/
  | eq {Γ : Schema Rel α ι} (left right : Term ι δ)
      (hSort : left.sort = right.sort) : WellFormed (.eq left right) Γ
  /--
  Each attribute of the relation must occur exactly once
  with a term of the declared sort.
  -/
  | rel {Γ : Schema Rel α ι} (X : Γ.relations) (args : List (α × Term ι δ))
      (hDistinct : (args.map Prod.fst).Nodup)
      (hAttrs : (args.map Prod.fst).toFinset = Γ.attrs X)
      (hSorts : ∀ a term, (a, term) ∈ args →
        ∃ ha : a ∈ Γ.attrs X, term.sort = Γ.sort X ⟨a, ha⟩) :
      WellFormed (.rel X.val args) Γ
  /-- Negation preserves well-formedness. -/
  | neg {Γ : Schema Rel α ι} {body : RawFormula Rel α ι δ}
      (hBody : WellFormed body Γ) : WellFormed (.neg body) Γ
  /-- Both conjuncts must be well formed. -/
  | conj {Γ : Schema Rel α ι} {left right : RawFormula Rel α ι δ}
      (hLeft : WellFormed left Γ) (hRight : WellFormed right Γ) :
      WellFormed (.conj left right) Γ
  /-- Both disjuncts must be well formed. -/
  | disj {Γ : Schema Rel α ι} {left right : RawFormula Rel α ι δ}
      (hLeft : WellFormed left Γ) (hRight : WellFormed right Γ) :
      WellFormed (.disj left right) Γ
  /-- Both premise and conclusion must be well formed. -/
  | implies {Γ : Schema Rel α ι} {left right : RawFormula Rel α ι δ}
      (hLeft : WellFormed left Γ) (hRight : WellFormed right Γ) :
      WellFormed (.implies left right) Γ
  /--
  Existential quantification requires a well-formed body.
  -/
  | «exists» {Γ : Schema Rel α ι} (x : SortedVar ι)
      {body : RawFormula Rel α ι δ}
      (hBody : WellFormed body Γ) : WellFormed (.exists x body) Γ
  /--
  Universal quantification requires a well-formed body.
  -/
  | «forall» {Γ : Schema Rel α ι} (x : SortedVar ι)
      {body : RawFormula Rel α ι δ}
      (hBody : WellFormed body Γ) : WellFormed (.forall x body) Γ

end RelCalc.RawFormula

------------------------------------------------------------
-- Formula Checking
------------------------------------------------------------

namespace RelCalc.RawFormula

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

/--
Check term sorts and named relation arguments against
schema headings, without inspecting constant values.
The check needs neither an interpretation nor a decision
procedure for equality of carrier values.
-/
@[expose] public def wellFormed (Γ : Schema Rel α ι) :
    RawFormula Rel α ι δ → Bool
  | .top => true
  | .bot => true
  | .eq left right => decide (left.sort = right.sort)
  | .rel name args =>
      if hName : name ∈ Γ.relations then
        let H := Γ.headingOf ⟨name, hName⟩
        decide (args.map Prod.fst).Nodup &&
          decide ((args.map Prod.fst).toFinset = H.attrs) &&
          args.all (fun (a, term) =>
            decide (Heading.lookup H a = some term.sort))
      else false
  | .neg body => wellFormed Γ body
  | .conj left right => wellFormed Γ left && wellFormed Γ right
  | .disj left right => wellFormed Γ left && wellFormed Γ right
  | .implies left right => wellFormed Γ left && wellFormed Γ right
  | .exists _ body => wellFormed Γ body
  | .forall _ body => wellFormed Γ body

/- The argument scan checks the schema's local sorts. -/
private theorem argumentSorts_iff (H : Heading α ι)
    (args : List (α × Term ι δ)) :
    args.all (fun (a, term) =>
      decide (Heading.lookup H a = some term.sort)) = true ↔
      ∀ a term, (a, term) ∈ args →
        ∃ ha : a ∈ H.attrs, term.sort = H.sort ⟨a, ha⟩ := by
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h a term hMem
    obtain ⟨ha, hSort⟩ := (Heading.lookup_eq_some_iff H a term.sort).mp
      (h (a, term) hMem)
    exact ⟨ha, hSort.symm⟩
  · intro h ⟨a, term⟩ hMem
    obtain ⟨ha, hSort⟩ := h a term hMem
    exact (Heading.lookup_eq_some_iff H a term.sort).mpr ⟨ha, hSort.symm⟩

/-- The Boolean check agrees with the typing judgment. -/
public theorem wellFormed_eq_true_iff (Γ : Schema Rel α ι)
    (φ : RawFormula Rel α ι δ) :
    wellFormed Γ φ = true ↔ φ.WellFormed Γ := by
  induction φ with
  | top => exact iff_of_true rfl .top
  | bot => exact iff_of_true rfl .bot
  | eq left right =>
      simp only [wellFormed, decide_eq_true_eq]
      exact ⟨WellFormed.eq left right, fun h => by cases h; assumption⟩
  | rel name args =>
      by_cases hName : name ∈ Γ.relations
      · simp only [wellFormed, dite_eq_left hName, Bool.and_eq_true,
          decide_eq_true_eq, argumentSorts_iff]
        constructor
        · rintro ⟨⟨hDistinct, hAttrs⟩, hSorts⟩
          exact .rel ⟨name, hName⟩ args hDistinct hAttrs hSorts
        · intro h
          cases h with
          | rel X args hDistinct hAttrs hSorts =>
              exact ⟨⟨hDistinct, hAttrs⟩, hSorts⟩
      · simp only [wellFormed, dite_eq_right hName, Bool.false_eq_true]
        constructor
        · exact False.elim
        · intro h
          cases h with
          | rel X _ _ _ _ => exact hName X.property
  | neg body ih =>
      exact ih.trans ⟨WellFormed.neg, fun h => by cases h; assumption⟩
  | conj left right ihLeft ihRight =>
      simp only [wellFormed, Bool.and_eq_true, ihLeft, ihRight]
      exact ⟨fun ⟨hLeft, hRight⟩ => .conj hLeft hRight,
        fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩
  | disj left right ihLeft ihRight =>
      simp only [wellFormed, Bool.and_eq_true, ihLeft, ihRight]
      exact ⟨fun ⟨hLeft, hRight⟩ => .disj hLeft hRight,
        fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩
  | implies left right ihLeft ihRight =>
      simp only [wellFormed, Bool.and_eq_true, ihLeft, ihRight]
      exact ⟨fun ⟨hLeft, hRight⟩ => .implies hLeft hRight,
        fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩
  | «exists» x body ih =>
      exact ih.trans ⟨WellFormed.exists x,
        fun h => by cases h; assumption⟩
  | «forall» x body ih =>
      exact ih.trans ⟨WellFormed.forall x,
        fun h => by cases h; assumption⟩

/--
Decide formula well-formedness using its Boolean check.
-/
@[reducible] public instance wellFormedDecidable
    (φ : RawFormula Rel α ι δ) (Γ : Schema Rel α ι) :
    Decidable (φ.WellFormed Γ) :=
  decidable_of_iff (wellFormed Γ φ = true)
    (wellFormed_eq_true_iff Γ φ)

end RelCalc.RawFormula

------------------------------------------------------------
-- Checked Formulas
------------------------------------------------------------

namespace RelCalc

/-- A formula with evidence that it respects the schema. -/
public structure Formula {Rel α ι : Type}
    [RelationNames Rel] [Attributes α] [Sorts ι]
    (Γ : Schema Rel α ι) (δ : ι → Type) where
  /-- The underlying proof-free formula. -/
  raw : RawFormula Rel α ι δ
  /-- The formula satisfies the schema's typing rules. -/
  wellFormed : raw.WellFormed Γ

end RelCalc

namespace RelCalc.Formula

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ : ι → Type}

/-- Truth is a formula over every schema. -/
@[expose] public def top : Formula Γ δ := ⟨.top, .top⟩

/-- Falsity is a formula over every schema. -/
@[expose] public def bot : Formula Γ δ := ⟨.bot, .bot⟩

/-- Compare terms of the same syntactic sort. -/
@[expose] public def eq (left right : Term ι δ)
    (hSort : left.sort = right.sort) :
    Formula Γ δ := ⟨.eq left right, .eq left right hSort⟩

/-- Apply a relation to its correctly sorted arguments. -/
@[expose] public def rel (X : Γ.relations) (args : List (α × Term ι δ))
    (hDistinct : (args.map Prod.fst).Nodup)
    (hAttrs : (args.map Prod.fst).toFinset = Γ.attrs X)
    (hSorts : ∀ a term, (a, term) ∈ args →
      ∃ ha : a ∈ Γ.attrs X, term.sort = Γ.sort X ⟨a, ha⟩) : Formula Γ δ :=
  ⟨.rel X.val args, .rel X args hDistinct hAttrs hSorts⟩

/-- Negate a checked formula. -/
@[expose] public def neg (φ : Formula Γ δ) : Formula Γ δ :=
  ⟨.neg φ.raw, .neg φ.wellFormed⟩

/-- Conjoin two checked formulas. -/
@[expose] public def conj (φ ψ : Formula Γ δ) : Formula Γ δ :=
  ⟨.conj φ.raw ψ.raw, .conj φ.wellFormed ψ.wellFormed⟩

/-- Disjoin two checked formulas. -/
@[expose] public def disj (φ ψ : Formula Γ δ) : Formula Γ δ :=
  ⟨.disj φ.raw ψ.raw, .disj φ.wellFormed ψ.wellFormed⟩

/-- Form the implication between two checked formulas. -/
@[expose] public def implies (φ ψ : Formula Γ δ) : Formula Γ δ :=
  ⟨.implies φ.raw ψ.raw, .implies φ.wellFormed ψ.wellFormed⟩

/-- Existentially bind one sorted variable. -/
@[expose] public def «exists» (x : SortedVar ι) (φ : Formula Γ δ) :
    Formula Γ δ :=
  ⟨.exists x φ.raw, .exists x φ.wellFormed⟩

/-- Universally bind one sorted variable. -/
@[expose] public def «forall» (x : SortedVar ι) (φ : Formula Γ δ) :
    Formula Γ δ :=
  ⟨.forall x φ.raw, .forall x φ.wellFormed⟩

end RelCalc.Formula

------------------------------------------------------------
-- Queries and Output Headings
------------------------------------------------------------

namespace RelCalc

/-- A raw query names the variables in its output tuple. -/
public structure RawQuery (Rel α ι : Type) (δ : ι → Type) where
  /-- The formula defining the query. -/
  body : RawFormula Rel α ι δ
  /-- Each output attribute names a sorted variable. -/
  output : List (α × SortedVar ι)

end RelCalc

namespace RelCalc.RawQuery

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type}

/--
A query heading records its distinct output attributes
and their variable sorts. Outputs cover exactly the free
variables, while repeated output variables are allowed.
-/
public structure HasHeading (q : RawQuery Rel α ι δ)
    (Γ : Schema Rel α ι) (H : Heading α ι) : Prop where
  /-- The body respects the schema's typing rules. -/
  wellFormed : q.body.WellFormed Γ
  /-- Output attribute names do not repeat. -/
  distinct : (q.output.map Prod.fst).Nodup
  /-- The heading contains exactly the output names. -/
  attrs : (q.output.map Prod.fst).toFinset = H.attrs
  /-- Each output takes the sort of its variable. -/
  sorts : ∀ a x, (a, x) ∈ q.output →
    ∃ ha : a ∈ H.attrs, x.sort = H.sort ⟨a, ha⟩
  /-- Outputs are exactly the body's free variables. -/
  freeVars : (q.output.map Prod.snd).toFinset = q.body.freeVars

end RelCalc.RawQuery

namespace RelCalc

/-- A checked query stores its justified output heading. -/
public structure Query {Rel α ι : Type}
    [RelationNames Rel] [Attributes α] [Sorts ι]
    (Γ : Schema Rel α ι) (δ : ι → Type) where
  /-- The underlying body and named output list. -/
  raw : RawQuery Rel α ι δ
  /-- The heading assigned to the query's output. -/
  heading : Heading α ι
  /-- The output and body justify the stored heading. -/
  hasHeading : raw.HasHeading Γ heading

end RelCalc

namespace RelCalc.Query

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ : ι → Type}

/- Every heading attribute has a named output variable. -/
theorem output_exists (q : Query Γ δ) (a : q.heading.attrs) :
    ∃ x, (a.val, x) ∈ q.raw.output := by
  have hMem : a.val ∈ (q.raw.output.map Prod.fst).toFinset :=
    q.hasHeading.attrs.symm ▸ a.property
  obtain ⟨⟨b, x⟩, hPair, hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hMem)
  exact ⟨x, hEq ▸ hPair⟩

/-- The sorted variable assigned to an output attribute. -/
public noncomputable def output (q : Query Γ δ) (a : q.heading.attrs) :
    SortedVar ι :=
  Classical.choose (output_exists q a)

/-- Output lookup selects the named variable. -/
public theorem output_mem (q : Query Γ δ) (a : q.heading.attrs) :
    (a.val, q.output a) ∈ q.raw.output :=
  Classical.choose_spec (output_exists q a)

/-- An output variable has its attribute's sort. -/
public theorem output_sort (q : Query Γ δ) (a : q.heading.attrs) :
    (q.output a).sort = q.heading.sort a := by
  obtain ⟨ha, hSort⟩ := q.hasHeading.sorts a.val (q.output a) (q.output_mem a)
  exact hSort

/- Distinct attributes determine their variables. -/
theorem output_unique (q : Query Γ δ) {a : α} {x y : SortedVar ι}
    (hx : (a, x) ∈ q.raw.output) (hy : (a, y) ∈ q.raw.output) : x = y := by
  have hInj := List.inj_on_of_nodup_map q.hasHeading.distinct
  have hPair : (a, x) = (a, y) := hInj hx hy rfl
  exact congrArg Prod.snd hPair

/-- Output variables cover precisely the free variables. -/
public theorem mem_freeVars_iff (q : Query Γ δ) (x : SortedVar ι) :
    x ∈ q.raw.body.freeVars ↔ ∃ a, q.output a = x := by
  constructor
  · intro hx
    rw [← q.hasHeading.freeVars] at hx
    obtain ⟨⟨a, y⟩, hPair, hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    change y = x at hEq
    subst y
    have ha : a ∈ q.heading.attrs := by
      rw [← q.hasHeading.attrs]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, x), hPair, rfl⟩)
    exact ⟨⟨a, ha⟩, output_unique q (q.output_mem ⟨a, ha⟩) hPair⟩
  · rintro ⟨a, rfl⟩
    rw [← q.hasHeading.freeVars]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, q.output_mem a, rfl⟩)

end RelCalc.Query
