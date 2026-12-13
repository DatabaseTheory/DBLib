/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Executable.RelCalc.Satisfaction
public import Theory.RelCalc.AdomSemantics
import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi

/-!
A finite reference implementation collects the whole
query's constants and the whole instance's values. It
enumerates assignments to free variables and candidate
output tuples, then checks satisfaction and named outputs.

This deliberately simple algorithm returns Theory's finite
relation representation. Mathematical operations remain
hidden; correctness uses their public characterizations.
-/

namespace RelCalc.Eval

attribute [local instance] DataValue.decEq

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]
variable {Γ : Schema Rel α ι}

/--
Collect every sort-tagged value stored in an instance.

API tags: `kernel-reducible`.
Requires reducing schema, instance, dictionaries,
and the resulting casts between carrier types.
-/
@[expose] public def instanceValues (I : Instance Γ δ) :
    Finset (DataValue δ) :=
  Γ.relations.attach.biUnion fun X =>
    (I X).biUnion fun t =>
      (Γ.attrs X).attach.image fun a => ⟨Γ.sort X a, t a⟩

/-- Stored values are precisely the collected values. -/
public theorem mem_instanceValues (I : Instance Γ δ) (v : DataValue δ) :
    v ∈ instanceValues I ↔
      ∃ X : Γ.relations, ∃ t ∈ I X, ∃ a : Γ.attrs X,
        v = ⟨Γ.sort X a, t a⟩ := by
  simp only [instanceValues, Finset.mem_biUnion, Finset.mem_attach,
    true_and, Finset.mem_image]
  constructor
  · rintro ⟨X, t, ht, a, h⟩
    exact ⟨X, t, ht, a, h.symm⟩
  · rintro ⟨X, t, ht, a, h⟩
    exact ⟨X, t, ht, a, h.symm⟩

/--
Retain the payloads bearing one syntactic sort.

API tags: `kernel-reducible`.
Requires reducing sort and payload equality dictionaries
and the resulting casts between carrier types.
-/
@[expose] public def valuesOfSort (R : Finset (DataValue δ))
    (s : ι) : Finset (δ s) :=
  R.biUnion fun v => if h : v.sort = s then
    {cast (congrArg δ h) v.value} else ∅

/-- Extracting a sort preserves its tagged membership. -/
public theorem mem_valuesOfSort (R : Finset (DataValue δ))
    (s : ι) (d : δ s) :
    d ∈ valuesOfSort R s ↔ (⟨s, d⟩ : DataValue δ) ∈ R := by
  rw [valuesOfSort, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨r, v⟩, hv, hd⟩
    dsimp only [DataValue.sort] at hd
    split at hd
    next h =>
      subst r
      rw [Finset.mem_singleton] at hd
      subst d
      exact hv
    next h => exact (Finset.notMem_empty _ hd).elim
  · intro hd
    refine ⟨⟨s, d⟩, hd, ?_⟩
    simp only [DataValue.sort, dite_true, Finset.mem_singleton,
      cast_eq]

/--
Enumerate one active domain from the whole query and DB.

API tags: `kernel-reducible`.
Requires reducing raw query, schema, instance,
sort and payload equality dictionaries, and casts
between the resulting carrier types.
-/
@[expose] public def adom (q : Query Γ δ) (I : Instance Γ δ)
    (s : ι) : Finset (δ s) :=
  valuesOfSort (q.raw.body.constants.toFinset ∪ instanceValues I) s

/--
Finite active domains implement the mathematical sets.
-/
public theorem mem_adom (q : Query Γ δ) (I : Instance Γ δ)
    (s : ι) (d : δ s) :
    d ∈ adom q I s ↔ d ∈ q.adom I s := by
  simp only [adom, mem_valuesOfSort, Finset.mem_union,
    List.mem_toFinset, mem_instanceValues, Query.mem_adom]

/--
The finite and mathematical active-domain families agree.
-/
public theorem adom_eq (q : Query Γ δ) (I : Instance Γ δ) :
    (fun s => (adom q I s : Set (δ s))) = q.adom I := by
  funext s
  exact Set.ext (mem_adom q I s)

/--
Extend a finite assignment by each domain's default.

API tags: `kernel-reducible`.
Requires reducing variables, values, and dictionaries.
-/
@[expose] public def extend (A : Finset (SortedVar ι))
    (σ : (x : A) → δ x.val.sort) : Assignment δ :=
  fun x => if h : x ∈ A then σ ⟨x, h⟩ else default

/-- Extending preserves values on the finite support. -/
public theorem extend_apply (A : Finset (SortedVar ι))
    (σ : (x : A) → δ x.val.sort) (x : SortedVar ι) (h : x ∈ A) :
    extend A σ x = σ ⟨x, h⟩ := by
  exact dif_pos h

/--
Enumerate a finite product with readable candidate values.

API tags: `kernel-reducible`.
Requires reducing inputs, index equality, and the casts
between carrier types selected by equal indices.
-/
@[expose] public def finiteProduct {κ : Type} [DecidableEq κ]
    [Fintype κ] {F : κ → Type} (Q : ∀ a, Finset (F a)) :
    Finset (∀ a, F a) :=
  /- Extend a product using a carrier-type cast. -/
  let cons (m : Multiset κ) (a : κ) (v : F a)
      (f : ∀ a ∈ m, F a) : ∀ b ∈ a ::ₘ m, F b :=
    fun b hb => if h : b = a then cast (congrArg F h.symm) v
      else f b ((Multiset.mem_cons.mp hb).resolve_left h)
  have hCons (m : Multiset κ) (a : κ) (v : F a)
      (f : ∀ a ∈ m, F a) :
      cons m a v f = Multiset.Pi.cons m a v f := by
    funext b hb
    by_cases h : b = a
    · subst b
      simp only [cons, Multiset.Pi.cons, cast_eq]
    · simp only [cons, Multiset.Pi.cons, dif_neg h]
  /- Enumerate functions with the same carrier casts. -/
  let values (m : Multiset κ) : Multiset (∀ a ∈ m, F a) :=
    m.recOn {Multiset.Pi.empty F}
      (fun a m p => (Q a).val.bind fun v => p.map (cons m a v))
      (by
        intro a b m p
        simp only [hCons]
        by_cases h : a = b
        · subst b
          rfl
        · simp only [Multiset.map_bind, Multiset.map_map,
            Function.comp_apply, Multiset.bind_bind (Q a).val (Q b).val]
          apply Multiset.bind_hcongr
          · rw [Multiset.cons_swap a b]
          intro v _
          apply Multiset.bind_hcongr
          · rw [Multiset.cons_swap a b]
          intro w _
          apply Multiset.map_hcongr
          · rw [Multiset.cons_swap a b]
          intro f _
          exact Multiset.Pi.cons_swap h)
  have hValues (m : Multiset κ) :
      values m = m.pi (fun a => (Q a).val) := by
    induction m using Multiset.induction_on with
    | empty => rfl
    | @cons a m ih =>
      dsimp only [values] at ih ⊢
      rw [Multiset.recOn_cons, Multiset.pi_cons, ih]
      simp only [hCons]
  let p : Finset (∀ a ∈ (Finset.univ : Finset κ), F a) :=
    ⟨values Finset.univ.val, by
      rw [hValues]
      exact (Finset.univ.pi Q).nodup⟩
  p.map ⟨fun f a => f a (Finset.mem_univ a), by
    intro f g h
    funext a ha
    exact congrFun h a⟩

/-- The generated functions form the standard product. -/
public theorem finiteProduct_eq {κ : Type} [DecidableEq κ]
    [Fintype κ] {F : κ → Type} (Q : ∀ a, Finset (F a)) :
    finiteProduct Q = Fintype.piFinset Q := by
  unfold finiteProduct
  extract_lets cons hCons values hValues p
  have hp : p = Finset.univ.pi Q := by
    apply Finset.eq_of_veq
    exact hValues _
  rw [hp]
  rfl

/--
Enumerate assignments of domain values to free variables.

API tags: `kernel-reducible`.
Requires reducing syntax, domains, dictionaries,
and the resulting casts between carrier types.
-/
@[expose] public def assignments (φ : RawFormula Rel α ι δ)
    (Q : (s : ι) → Finset (δ s)) :
    Finset ((x : φ.freeVars) → δ x.val.sort) :=
  finiteProduct fun x => Q x.val.sort

/--
Check a tuple against every named output occurrence.

API tags: `kernel-reducible`.
Requires reducing raw output, stored heading, tuple,
assignment, equality dictionaries, and carrier-type
casts.
-/
@[expose] public def matchOutput (q : Query Γ δ)
    (t : SortedTuple q.heading δ) (σ : Assignment δ) : Bool :=
  q.raw.output.all fun (a, x) =>
    if h : a ∈ q.heading.attrs then
      decide ((⟨q.heading.sort ⟨a, h⟩, t ⟨a, h⟩⟩ : DataValue δ) =
        ⟨x.sort, σ x⟩)
    else false

omit [Interpretation δ] in
/- Distinct output attributes determine their variables. -/
private theorem output_unique (q : Query Γ δ) {a : α}
    {x y : SortedVar ι} (hx : (a, x) ∈ q.raw.output)
    (hy : (a, y) ∈ q.raw.output) : x = y := by
  have h := List.inj_on_of_nodup_map q.hasHeading.distinct hx hy rfl
  exact congrArg Prod.snd h

/-- Output checking agrees with the checked query API. -/
public theorem matchOutput_eq_true (q : Query Γ δ)
    (t : SortedTuple q.heading δ) (σ : Assignment δ) :
    matchOutput q t σ = true ↔
      ∀ a : q.heading.attrs,
        (⟨q.heading.sort a, t a⟩ : DataValue δ) =
          ⟨(q.output a).sort, σ (q.output a)⟩ := by
  rw [matchOutput, List.all_eq_true]
  constructor
  · intro h a
    have hVal := h (a.val, q.output a) (q.output_mem a)
    dsimp only at hVal
    rw [dif_pos a.property, decide_eq_true_eq] at hVal
    exact hVal
  · intro h p hp
    obtain ⟨ha, _⟩ := q.hasHeading.sorts p.1 p.2 hp
    change (if h : p.1 ∈ q.heading.attrs then _ else false) = true
    rw [dif_pos ha, decide_eq_true_eq]
    have hx := output_unique q hp (q.output_mem ⟨p.1, ha⟩)
    rw [hx]
    exact h ⟨p.1, ha⟩

/--
Check a tuple by enumerating finite free assignments.

API tags: `kernel-reducible`.
Requires reducing raw query, stored heading, finite
quantifier domains, instance, tuple, dictionaries,
and the resulting casts between carrier types.
-/
@[expose] public def accepts (q : Query Γ δ)
    (Q : (s : ι) → Finset (δ s)) (I : Instance Γ δ)
    (t : SortedTuple q.heading δ) : Bool :=
  decide (∃ σ ∈ assignments q.raw.body Q,
    evalIn q.raw.body Q I (extend q.raw.body.freeVars σ) = true ∧
      matchOutput q t (extend q.raw.body.freeVars σ) = true)

/-- Finite search captures all satisfying assignments. -/
public theorem accepts_eq_true (q : Query Γ δ)
    (Q : (s : ι) → Finset (δ s)) (I : Instance Γ δ)
    (t : SortedTuple q.heading δ) :
    accepts q Q I t = true ↔
      ∃ σ : Assignment δ,
        q.raw.body.SatIn (fun s => ↑(Q s)) I σ ∧
          ∀ a : q.heading.attrs,
            (⟨q.heading.sort a, t a⟩ : DataValue δ) =
              ⟨(q.output a).sort, σ (q.output a)⟩ := by
  simp only [accepts, decide_eq_true_eq, evalIn_eq_true,
    matchOutput_eq_true]
  constructor
  · rintro ⟨σ, _, hSat, hOut⟩
    exact ⟨extend q.raw.body.freeVars σ, hSat, hOut⟩
  · rintro ⟨σ, hSat, hOut⟩
    let τ : (x : q.raw.body.freeVars) → δ x.val.sort := fun x => σ x.val
    have hAgree : ∀ x ∈ q.raw.body.freeVars,
        extend q.raw.body.freeVars τ x = σ x := by
      intro x hx
      exact extend_apply _ _ x hx
    refine ⟨τ, ?_, ?_, ?_⟩
    · rw [assignments, finiteProduct_eq]
      apply Fintype.mem_piFinset.mpr
      intro x
      exact ((RawFormula.satIn_iff _ _ _ _).mp hSat).1 x.val x.property
    · exact (q.raw.body.satIn_congr _ I hAgree).mpr hSat
    · intro a
      rw [hAgree _ ((q.mem_freeVars_iff _).mpr ⟨a, rfl⟩)]
      exact hOut a

/--
Active-domain tuple checking has the theory predicate.
-/
public theorem accepts_adom_eq_true (q : Query Γ δ) (I : Instance Γ δ)
    (t : SortedTuple q.heading δ) :
    accepts q (adom q I) I t = true ↔ q.AdomSat I t := by
  rw [accepts_eq_true, adom_eq, Query.adomSat_iff]

/--
Enumerate all active tuples and retain satisfying ones.

API tags: `kernel-reducible`.
Requires reducing raw query, stored heading, schema,
instance, equality dictionaries, and carrier-type
casts. Candidate tuples and finite assignments are
enumerated independently.
-/
@[expose] public def answer (q : Query Γ δ) (I : Instance Γ δ) :
    SortedRelation q.heading δ :=
  (finiteProduct fun a : q.heading.attrs =>
    adom q I (q.heading.sort a)).filter fun t =>
      accepts q (adom q I) I t = true

/-- Reference-answer membership is active satisfaction. -/
public theorem mem_answer (q : Query Γ δ) (I : Instance Γ δ)
    (t : SortedTuple q.heading δ) :
    t ∈ answer q I ↔ q.AdomSat I t := by
  rw [answer, Finset.mem_filter, finiteProduct_eq,
    Fintype.mem_piFinset,
    accepts_adom_eq_true]
  exact ⟨And.right, fun h => ⟨fun a =>
    (mem_adom q I _ _).mpr (h.mem_adom a), h⟩⟩

/--
The executable relation equals the mathematical answer.
-/
public theorem answer_eq (q : Query Γ δ) (I : Instance Γ δ) :
    answer q I = q.answer I := by
  apply Finset.ext
  intro t
  rw [mem_answer, Query.mem_answer]

end RelCalc.Eval
