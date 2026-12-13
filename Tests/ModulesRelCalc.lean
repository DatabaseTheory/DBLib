/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.RelCalc.AdomSemantics

/-!
Ordinary-import clients use the calculus's typing and
satisfaction APIs. These checks cover sorted identities,
bounded assignments, quantifiers, and finite answers.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Syntax Boundaries
------------------------------------------------------------

section

open RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} {Γ : Schema Rel α ι}

/- Identical names at different sorts remain distinct. -/
example (n : Var) (s t : ι) (h : s ≠ t) :
    (⟨n, s⟩ : SortedVar ι) ≠ ⟨n, t⟩ := by
  intro hEq
  exact h (congrArg SortedVar.sort hEq)

/- Equality typing compares sorts, not their carriers. -/
example (t u : Term ι δ) (hSort : t.sort ≠ u.sort) :
    ¬(RawFormula.eq t u).WellFormed Γ := by
  intro h
  cases h with
  | eq _ _ hEq => exact hSort hEq

/- Relations outside the schema cannot be checked. -/
example (X : Rel) (hX : X ∉ Γ.relations)
    (args : List (α × Term ι δ)) :
    ¬(RawFormula.rel X args).WellFormed Γ := by
  intro h
  cases h with
  | rel Y _ _ _ _ => exact hX Y.property

/- Repeated argument names cannot form a relation atom. -/
example (X : Rel) (a : α) (t u : Term ι δ) :
    ¬(RawFormula.rel X [(a, t), (a, u)]).WellFormed Γ := by
  intro h
  cases h with
  | rel _ _ hDistinct _ _ =>
    simp only [List.map_cons, List.map_nil, List.nodup_cons,
      List.mem_singleton, not_true_eq_false, false_and] at hDistinct

/- An output cannot introduce an unused variable. -/
example (a : α) (x : SortedVar ι) (H : Heading α ι) :
    ¬(RawQuery.mk .top [(a, x)] : RawQuery Rel α ι δ).HasHeading Γ H := by
  intro h
  have hx := h.freeVars
  simp only [List.map_cons, List.map_nil, List.toFinset_cons,
    List.toFinset_nil, RawFormula.freeVars] at hx
  exact Finset.notMem_empty x (hx ▸ Finset.mem_singleton_self x)

end

------------------------------------------------------------
-- Arbitrary Quantifier Domains
------------------------------------------------------------

section

open RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Empty domains make universal quantification vacuous. -/
example (I : Instance Γ δ) (σ : Assignment δ) (x : SortedVar ι)
    (φ : RawFormula Rel α ι δ) :
    (RawFormula.forall x φ).Sat (fun _ => ∅) I σ ∧
      ¬(RawFormula.exists x φ).Sat (fun _ => ∅) I σ := by
  constructor
  · rw [RawFormula.sat_forall]
    intro d hd
    exact False.elim hd
  · rw [RawFormula.sat_exists]
    rintro ⟨d, hd, _⟩
    exact hd

/- A closed equality does not require active constants. -/
example (I : Instance Γ δ) (σ : Assignment δ) (c : DataValue δ) :
    (RawFormula.eq (.const c) (.const c)).SatIn (fun _ => ∅) I σ := by
  fail_if_success unfold RawFormula.SatIn
  rw [RawFormula.satIn_iff]
  constructor
  · intro x hx
    simp only [RawFormula.freeVars, Term.freeVars, Finset.union_self,
      Finset.notMem_empty] at hx
  · rw [RawFormula.sat_eq]

/- A witness must lie in its domain even for equality. -/
example (I : Instance Γ δ) (σ : Assignment δ) (x : SortedVar ι)
    (d : δ x.sort) (Q : (s : ι) → Set (δ s)) (hd : d ∈ Q x.sort) :
    (RawFormula.exists x (.eq (.var x) (.const ⟨x.sort, d⟩))).Sat Q I σ := by
  rw [RawFormula.sat_exists]
  refine ⟨d, hd, ?_⟩
  rw [RawFormula.sat_eq, Term.value_var, Term.value_const,
    Assignment.update_same]

/- Negation cannot admit an out-of-domain free value. -/
example (I : Instance Γ δ) (σ : Assignment δ) (x : SortedVar ι)
    (Q : (s : ι) → Set (δ s)) (hx : σ x ∉ Q x.sort) :
    (RawFormula.neg (.conj (.eq (.var x) (.var x)) .bot)).Sat Q I σ ∧
      ¬(RawFormula.neg (.conj (.eq (.var x) (.var x)) .bot)).SatIn Q I σ := by
  constructor
  · rw [RawFormula.sat_neg, RawFormula.sat_conj, RawFormula.sat_bot]
    exact fun h => h.2
  · intro h
    have hFree := (RawFormula.satIn_iff _ _ _ _).mp h |>.1
    apply hx
    apply hFree x
    simp only [RawFormula.freeVars, Term.freeVars, Finset.union_self,
      Finset.union_empty, Finset.mem_singleton]

/- Public laws compose quantified tautologies. -/
example (I : Instance Γ δ) (σ : Assignment δ) (x : SortedVar ι)
    (Q : (s : ι) → Set (δ s)) (d : δ x.sort) (hd : d ∈ Q x.sort) :
    (RawFormula.conj (.forall x (.eq (.var x) (.var x)))
      (.neg (.forall x .bot))).Sat Q I σ := by
  fail_if_success unfold RawFormula.Sat
  rw [RawFormula.sat_conj]
  constructor
  · rw [RawFormula.sat_forall]
    intro _ _
    rw [RawFormula.sat_eq]
  · rw [RawFormula.sat_neg, RawFormula.sat_forall]
    intro h
    exact (RawFormula.sat_bot _ _ _).mp (h d hd)

end

section

open RelCalc

variable {Rel α ι D : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι] [Domain D]

/- All sorts deliberately share the same Lean carrier. -/
local instance : Interpretation (fun _ : ι => D) where
  domain := fun _ => inferInstance

/- Semantic equality still distinguishes those sorts. -/
example {Γ : Schema Rel α ι} (I : Instance Γ (fun _ => D))
    (σ : Assignment (fun _ : ι => D)) (s t : ι) (hSort : s ≠ t) (d : D) :
    ¬(RawFormula.eq (.const ⟨s, d⟩) (.const ⟨t, d⟩)).Sat
      (fun _ => Set.univ) I σ := by
  rw [RawFormula.sat_eq, Term.value_const, Term.value_const]
  intro h
  exact hSort (congrArg DataValue.sort h)

end

------------------------------------------------------------
-- Active-Domain Answers
------------------------------------------------------------

section

open RelCalc

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- Answer rows inherit their finite-domain constraint. -/
example (q : Query Γ δ) (I : Instance Γ δ)
    (t : SortedTuple q.heading δ) (ht : t ∈ q.answer I)
    (a : q.heading.attrs) : t a ∈ q.adom I (q.heading.sort a) := by
  fail_if_success unfold Query.answer
  exact ((q.mem_answer I t).mp ht).mem_adom a

/- Repeated output variables force equal tagged values. -/
example (q : Query Γ δ) (I : Instance Γ δ)
    (t : SortedTuple q.heading δ) (ht : t ∈ q.answer I)
    (a b : q.heading.attrs) (h : q.output a = q.output b) :
    (⟨q.heading.sort a, t a⟩ : DataValue δ) =
      ⟨q.heading.sort b, t b⟩ := by
  obtain ⟨σ, _, hOutput⟩ := (q.adomSat_iff I t).mp ((q.mem_answer I t).mp ht)
  rw [hOutput a, hOutput b, h]

/- A query constant supplies a subformula's domain. -/
example (q : Query Γ δ) (I : Instance Γ δ) (x : SortedVar ι)
    (d : δ x.sort)
    (hd : (⟨x.sort, d⟩ : DataValue δ) ∈ q.raw.body.constants)
    (σ : Assignment δ) :
    (RawFormula.exists x .top).Sat (q.adom I) I σ := by
  rw [RawFormula.sat_exists]
  exact ⟨d, (q.mem_adom I _ _).mpr (.inl hd),
    (RawFormula.sat_top _ _ _).mpr trivial⟩

/- A checked nullary atom has no output variables. -/
private def nullaryQuery (X : Γ.relations) (hAttrs : Γ.attrs X = ∅) :
    Query Γ δ where
  raw := ⟨.rel X.val [], []⟩
  heading := Heading.empty
  hasHeading := {
    wellFormed := .rel X [] (List.nodup_nil) hAttrs.symm
      (fun _ _ h => False.elim (List.not_mem_nil h))
    distinct := List.nodup_nil
    attrs := rfl
    sorts := fun _ _ h => False.elim (List.not_mem_nil h)
    freeVars := rfl }

/- Nullary answers record exactly relation nonemptiness. -/
private theorem mem_nullaryQuery (X : Γ.relations) (hAttrs : Γ.attrs X = ∅)
    (I : Instance Γ δ) (t : SortedTuple (Heading.empty : Heading α ι) δ) :
    t ∈ (nullaryQuery X hAttrs).answer I ↔ (I X).Nonempty := by
  refine ((nullaryQuery X hAttrs).mem_answer I t).trans ?_
  refine ((nullaryQuery X hAttrs).adomSat_iff I t).trans ?_
  constructor
  · rintro ⟨σ, hSat, _⟩
    have h := (RawFormula.satIn_iff _ _ _ _).mp hSat |>.2
    obtain ⟨Y, hY, u, hu, _⟩ := (RawFormula.sat_rel _ _ _ _ _).mp h
    have hYX : Y = X := Subtype.ext hY
    subst Y
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    refine ⟨fun x => default, ?_, ?_⟩
    · rw [RawFormula.satIn_iff]
      constructor
      · intro x hx
        exact False.elim (Finset.notMem_empty x hx)
      · exact (RawFormula.sat_rel _ _ _ _ _).mpr
          ⟨X, rfl, u, hu, fun _ _ h => False.elim (List.not_mem_nil h)⟩
    · intro a
      exact False.elim (Finset.notMem_empty a.val a.property)

/- A false nullary relation gives the empty answer. -/
example (X : Γ.relations) (hAttrs : Γ.attrs X = ∅)
    (I : Instance Γ δ) (hI : I X = ∅) :
    (nullaryQuery X hAttrs).answer I = ∅ := by
  apply Finset.ext
  intro t
  refine (mem_nullaryQuery X hAttrs I t).trans ?_
  rw [hI]
  simp only [Finset.not_nonempty_empty, Finset.notMem_empty]

/- A true nullary relation gives the unique empty tuple. -/
example (X : Γ.relations) (hAttrs : Γ.attrs X = ∅)
    (I : Instance Γ δ) (hI : (I X).Nonempty)
    (t : SortedTuple (Heading.empty : Heading α ι) δ) :
    (nullaryQuery X hAttrs).answer I = {t} := by
  apply Finset.ext
  intro u
  refine (mem_nullaryQuery X hAttrs I u).trans ?_
  constructor
  · intro _
    apply Finset.mem_singleton.mpr
    funext a
    exact False.elim (Finset.notMem_empty a.val a.property)
  · intro _
    exact hI

end

------------------------------------------------------------
-- Repeated Named Outputs
------------------------------------------------------------

section

open RelCalc

variable {Rel ι : Type} [RelationNames Rel] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/- Two Boolean names label the repeated output columns. -/
local instance : Attributes Bool where
  decEq := inferInstance

/- A constant constraint feeds two named output columns. -/
private def repeatedQuery (Γ : Schema Rel Bool ι)
    (x : SortedVar ι) (d : δ x.sort) : Query Γ δ where
  raw := ⟨.eq (.var x) (.const ⟨x.sort, d⟩), [(false, x), (true, x)]⟩
  heading := ⟨{false, true}, fun _ => x.sort⟩
  hasHeading := {
    wellFormed := .eq _ _ rfl
    distinct := by
      change ([false, true] : List Bool).Nodup
      decide
    attrs := rfl
    sorts := by
      intro a y h
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨Finset.mem_insert_self _ _, rfl⟩
      · exact ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩
    freeVars := by
      simp only [List.map_cons, List.map_nil, List.toFinset_cons,
        List.toFinset_nil, RawFormula.freeVars, Term.freeVars,
        Finset.union_empty, Finset.insert_idem]
      rfl }

/- Both output lookups identify the same variable. -/
omit [Interpretation δ] in
private theorem repeatedQuery_output (Γ : Schema Rel Bool ι)
    (x : SortedVar ι) (d : δ x.sort)
    (a : (repeatedQuery Γ x d).heading.attrs) :
    (repeatedQuery Γ x d).output a = x := by
  have h := (repeatedQuery Γ x d).output_mem a
  change (a.val, (repeatedQuery Γ x d).output a) ∈ [(false, x), (true, x)] at h
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h

/- A concrete checked query returns its constant row. -/
example (Γ : Schema Rel Bool ι) (I : Instance Γ δ)
    (x : SortedVar ι) (d : δ x.sort) :
    (fun _ => d) ∈ (repeatedQuery Γ x d).answer I := by
  let q := repeatedQuery Γ x d
  let σ : Assignment δ := Assignment.update (fun _ => default) x d
  have hDomain : d ∈ q.adom I x.sort := by
    apply (q.mem_adom I _ _).mpr
    left
    change (⟨x.sort, d⟩ : DataValue δ) ∈ [] ++ [⟨x.sort, d⟩]
    exact List.mem_singleton_self _
  apply (q.mem_answer I (fun _ => d)).mpr
  apply (q.adomSat_iff I (fun _ => d)).mpr
  refine ⟨σ, ?_, ?_⟩
  · rw [RawFormula.satIn_iff]
    constructor
    · intro y hy
      change y ∈
        Term.freeVars (.var x : Term ι δ) ∪ Term.freeVars (.const ⟨x.sort, d⟩)
        at hy
      simp only [Term.freeVars, Finset.union_empty, Finset.mem_singleton] at hy
      subst y
      change Assignment.update (fun _ => default) x d x ∈ q.adom I x.sort
      rw [Assignment.update_same]
      exact hDomain
    · change (RawFormula.eq (.var x) (.const ⟨x.sort, d⟩)).Sat _ _ _
      rw [RawFormula.sat_eq, Term.value_var, Term.value_const]
      change
        (⟨x.sort, Assignment.update (fun _ => default) x d x⟩ : DataValue δ) = _
      rw [Assignment.update_same]
  · intro a
    rw [repeatedQuery_output]
    change (⟨x.sort, d⟩ : DataValue δ) =
      ⟨x.sort, Assignment.update (fun _ => default) x d x⟩
    rw [Assignment.update_same]

end

------------------------------------------------------------
-- Named Matching and Answers
------------------------------------------------------------

section

open VariableContext RelCalc.Query

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/- A matching tuple transfers truth between assignments. -/
example {Rel : Type} [RelationNames Rel]
    {Γ : Schema Rel α ι} (φ : RelCalc.RawFormula Rel α ι δ)
    (out : List (α × SortedVar ι)) {H : Heading α ι}
    (hFree : φ.freeVars = (out.map Prod.snd).toFinset)
    (t : SortedTuple H δ) (σ σ' : Assignment δ)
    (h : OutputMatches out σ t) (h' : OutputMatches out σ' t)
    (Q : (s : ι) → Set (δ s)) (I : Instance Γ δ) :
    φ.Sat Q I σ ↔ φ.Sat Q I σ' := by
  apply RelCalc.RawFormula.sat_congr
  intro x hx
  obtain ⟨⟨a, y⟩, hPair, hEq⟩ := List.mem_map.mp
    (List.mem_toFinset.mp (hFree ▸ hx))
  change y = x at hEq
  subst y
  have hValue := ((outputMatches_iff _ _ _).mp h a x hPair).symm.trans
    ((outputMatches_iff _ _ _).mp h' a x hPair)
  exact sigma_mk_injective (Option.some.inj hValue)

/- Answer membership exposes named output correspondence. -/
example {Rel : Type} [RelationNames Rel]
    {Γ : Schema Rel α ι} (q : RelCalc.Query Γ δ)
    (I : Instance Γ δ) (t : SortedTuple q.heading δ) :
    t ∈ q.answer I ↔
      ∃ σ, q.raw.body.SatIn (q.adom I) I σ ∧
        OutputMatches q.raw.output σ t := by
  rw [RelCalc.Query.mem_answer, adomSat_iff_outputMatches]

/- An unsatisfiable body has no answers, even with aliases.
-/
example (q : RelCalc.Query Γ δ) (I : Instance Γ δ)
    (hFalse : ∀ σ, ¬q.raw.body.Sat (q.adom I) I σ) :
    q.answer I = ∅ := by
  apply answer_eq_of_sat q I ∅
  · intro σ
    constructor
    · intro hSat
      exact False.elim (hFalse σ hSat)
    · rintro ⟨t, ht, _⟩
      exact False.elim (Finset.notMem_empty t ht)
  · intro t ht
    exact False.elim (Finset.notMem_empty t ht)
  · intro t ht
    exact False.elim (Finset.notMem_empty t ht)


end
