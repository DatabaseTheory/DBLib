/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Theory.RelAlg.Semantics
public import Theory.Core.Interpretation
public import Mathlib.Data.Finset.Prod

/-!
A draft reference evaluator represents tuples by finite
sets of attribute names paired with sort-tagged values.
It computes without transporting results along abstract
heading equalities. Correctness relates these finite
representations to the mathematical denotation.

Execution requires reducible input instances, syntax,
schema headings, and equality dictionaries. Tagged
comparisons use `DataValue.decEq` and require
its carrier-type casts to reduce too. Equal sorts with
definitionally equal carriers satisfy that cast condition;
arbitrary dependent carrier families need not. No finite
carrier or attribute universe is required.
-/

------------------------------------------------------------
-- Finite Tuple Representation
------------------------------------------------------------

namespace RelAlg.Eval

attribute [local instance] DataValue.decEq

variable {Rel α ι : Type} [RelationNames Rel]
variable [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/-- A finite graph of named, sort-tagged tuple values. -/
public abbrev Row (α : Type) {ι : Type} (δ : ι → Type) :=
  Finset (α × DataValue δ)

/-- A finite set of tuple graphs. -/
public abbrev Relation (α : Type) {ι : Type} (δ : ι → Type) :=
  Finset (Row α δ)

/--
Encode a tuple as its finite graph of tagged values.

API tags: `kernel-reducible`.
The tuple, its heading, and equality dictionaries must
support the required reductions. Tagged comparisons
also require the carrier casts in
`DataValue.decEq` to reduce.
-/
@[expose] public def encodeTuple {H : Heading α ι}
    (t : SortedTuple H δ) : Row α δ :=
  H.attrs.attach.image fun a => (a.1, ⟨H.sort a, t a⟩)

/-- A graph contains exactly a tuple's present values. -/
public theorem mem_encodeTuple {H : Heading α ι}
    (t : SortedTuple H δ) (a : α) (v : DataValue δ) :
    (a, v) ∈ encodeTuple t ↔ SortedTuple.value? t a = some v := by
  rw [encodeTuple, Finset.mem_image, SortedTuple.value?_eq_some_iff]
  constructor
  · rintro ⟨b, _, h⟩
    have ha := congrArg Prod.fst h
    cases b with
    | mk b hb =>
      change b = a at ha
      subst b
      exact ⟨hb, congrArg Prod.snd h⟩
  · rintro ⟨h, hv⟩
    exact ⟨⟨a, h⟩, Finset.mem_attach _ _, Prod.ext rfl hv⟩

/- Graph equality detects equality of dependent tuples. -/
private theorem encodeTuple_injective (H : Heading α ι) :
    Function.Injective (encodeTuple (H := H) (δ := δ)) := by
  intro t u h
  apply Tuple.ext
  intro a
  have ht := (mem_encodeTuple t a.1 ⟨H.sort a, t a⟩).mpr
    (SortedTuple.value?_of_mem t a.1 a.2)
  rw [h, mem_encodeTuple, SortedTuple.value?_of_mem u a.1 a.2] at ht
  exact (eq_of_heq ((DataValue.eq_iff _ _).mp
    (Option.some.inj ht)).2).symm

/--
Encode a finite relation by encoding every tuple.

API tags: `kernel-reducible`.
Input tuples, their heading, and equality dictionaries
must support the required reductions. Tagged comparisons
also require the carrier casts in
`DataValue.decEq` to reduce.
-/
@[expose] public def encodeRelation {H : Heading α ι}
    (R : SortedRelation H δ) : Relation α δ :=
  R.image encodeTuple

/-- Relation encoding retains precisely its input tuples. -/
public theorem mem_encodeRelation {H : Heading α ι}
    (R : SortedRelation H δ) (t : SortedTuple H δ) :
    encodeTuple t ∈ encodeRelation R ↔ t ∈ R :=
  Finset.mem_image.trans
    ⟨fun ⟨_, hu, h⟩ => (encodeTuple_injective H h) ▸ hu,
      fun h => ⟨t, h, rfl⟩⟩

/--
Evaluate a condition on a finite tuple graph. Equality
atoms require present values with identical sort tags.

API tags: `kernel-reducible`.
The condition, row, and equality dictionaries must
support the required reductions. Tagged comparisons
also require the carrier casts in
`DataValue.decEq` to reduce.
-/
@[expose] public def condition (φ : Condition α ι δ)
    (t : Row α δ) : Bool :=
  match φ with
  | .top => true
  | .bot => false
  | .equalAttrs a b =>
      decide (∃ p ∈ t, p.1 = a ∧ (b, p.2) ∈ t)
  | .equalConst a c => decide ((a, ⟨c.sort, c.value⟩) ∈ t)
  | .neg φ => !(condition φ t)
  | .conj φ ψ => condition φ t && condition ψ t
  | .disj φ ψ => condition φ t || condition ψ t

/-- Condition execution agrees with satisfaction. -/
public theorem condition_eq_true_iff {H : Heading α ι}
    (φ : Condition α ι δ) (t : SortedTuple H δ) :
    condition φ (encodeTuple t) = true ↔ Condition.Sat H φ t := by
  induction φ with
  | top => exact ⟨fun _ => Condition.sat_top H t, fun _ => rfl⟩
  | bot => exact ⟨Bool.noConfusion, fun h => (Condition.sat_bot H t h).elim⟩
  | equalAttrs a b =>
      rw [Condition.sat_equalAttrs_iff]
      simp only [condition, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨a', v⟩, hMem, ha, hb⟩
        change a' = a at ha
        subst a'
        exact ⟨v, (mem_encodeTuple t a v).mp hMem,
          (mem_encodeTuple t b v).mp hb⟩
      · rintro ⟨v, ha, hb⟩
        exact ⟨(a, v), (mem_encodeTuple t a v).mpr ha,
          rfl, (mem_encodeTuple t b v).mpr hb⟩
  | equalConst a c =>
      simp only [condition, decide_eq_true_eq, mem_encodeTuple,
        Condition.sat_equalConst_iff]
  | neg φ ih =>
      rw [Condition.sat_neg_iff]
      simp only [condition, Bool.not_eq_true', Bool.eq_false_iff]
      exact not_congr ih
  | conj φ ψ ihφ ihψ =>
      simp only [condition, Bool.and_eq_true, ihφ, ihψ,
        Condition.sat_conj_iff]
  | disj φ ψ ihφ ihψ =>
      simp only [condition, Bool.or_eq_true, ihφ, ihψ,
        Condition.sat_disj_iff]

/- Restrict a graph to the requested attribute names. -/
private def project (A : Finset α) (t : Row α δ) : Row α δ :=
  t.filter fun p => p.1 ∈ A

/- Rename a graph's source attribute to its target. -/
private def rename (source target : α) (t : Row α δ) : Row α δ :=
  t.image fun p => (if p.1 = source then target else p.1, p.2)

/- Check equality of all values sharing an attribute. -/
private def agree (t u : Row α δ) : Bool :=
  decide (∀ p ∈ t, ∀ q ∈ u, p.1 = q.1 → p.2 = q.2)

/- Projection of graphs encodes tuple projection. -/
private theorem project_encode {H : Heading α ι}
    (t : SortedTuple H δ) (A : Finset α) (hA : A ⊆ H.attrs) :
    project A (encodeTuple t) = encodeTuple (Tuple.project t A hA) := by
  ext ⟨a, v⟩
  rw [project, Finset.mem_filter, mem_encodeTuple, mem_encodeTuple,
    Tuple.value?_project]
  by_cases h : a ∈ A
  · simp only [h, if_true, and_true]
  · simp only [h, if_false, and_false, reduceCtorEq]

/- Renaming graphs encodes the mathematical renaming. -/
private theorem rename_encode {H : Heading α ι}
    (t : SortedTuple H δ) {source target : α}
    (hSource : source ∈ H.attrs) (hTarget : target ∉ H.attrs) :
    rename source target (encodeTuple t) =
      encodeTuple (Tuple.rename t hSource hTarget) := by
  ext ⟨a, v⟩
  rw [rename, Finset.mem_image, mem_encodeTuple, Tuple.value?_rename]
  have hNe : source ≠ target := fun h => hTarget (h ▸ hSource)
  constructor
  · rintro ⟨⟨b, w⟩, hMem, hPair⟩
    have hw := congrArg Prod.snd hPair
    change w = v at hw
    subst w
    have hb := congrArg Prod.fst hPair
    change (if b = source then target else b) = a at hb
    rw [mem_encodeTuple] at hMem
    by_cases h : b = source
    · subst b
      simp only [ite_true] at hb
      subst a
      simpa only [ite_true] using hMem
    · rw [if_neg h] at hb
      subst b
      have hat : a ≠ target := by
        intro hat
        subst a
        rw [SortedTuple.value?_of_not_mem t target hTarget] at hMem
        cases hMem
      simpa only [if_neg hat, if_neg h] using hMem
  · intro h
    by_cases hat : a = target
    · subst a
      simp only [ite_true] at h
      exact ⟨(source, v), (mem_encodeTuple t source v).mpr h,
        by simp only [ite_true]⟩
    · by_cases has : a = source
      · subst a
        simp only [if_neg hNe, ite_true] at h
        cases h
      · simp only [if_neg hat, if_neg has] at h
        exact ⟨(a, v), (mem_encodeTuple t a v).mpr h,
          by simp only [if_neg has]⟩

/- Finite graph agreement is precisely tuple agreement. -/
private theorem agree_encode {H K : Heading α ι}
    (hCompatible : Heading.Compatible H K)
    (t : SortedTuple H δ) (u : SortedTuple K δ) :
    agree (encodeTuple t) (encodeTuple u) = true ↔
      Tuple.Agree hCompatible t u := by
  rw [agree, decide_eq_true_eq, Tuple.agree_iff]
  constructor
  · intro h a ha hb
    have heq := h (a, ⟨H.sort ⟨a, ha⟩, t ⟨a, ha⟩⟩)
      ((mem_encodeTuple _ _ _).mpr (SortedTuple.value?_of_mem t a ha))
      (a, ⟨K.sort ⟨a, hb⟩, u ⟨a, hb⟩⟩)
      ((mem_encodeTuple _ _ _).mpr (SortedTuple.value?_of_mem u a hb)) rfl
    rw [SortedTuple.value?_of_mem t a ha, SortedTuple.value?_of_mem u a hb]
    exact congrArg some heq
  · intro h ⟨a, v⟩ hv ⟨b, w⟩ hw hab
    change a = b at hab
    subst b
    rw [mem_encodeTuple] at hv hw
    obtain ⟨ha, _⟩ := (SortedTuple.value?_eq_some_iff t a v).mp hv
    obtain ⟨hb, _⟩ := (SortedTuple.value?_eq_some_iff u a w).mp hw
    exact Option.some.inj (hv.symm.trans ((h a ha hb).trans hw))

/- Merging compatible rows is their graph union. -/
private theorem merge_encode {H K : Heading α ι}
    (hCompatible : Heading.Compatible H K)
    (t : SortedTuple H δ) (u : SortedTuple K δ)
    (hAgree : Tuple.Agree hCompatible t u) :
    encodeTuple t ∪ encodeTuple u = encodeTuple (Tuple.merge t u) := by
  ext ⟨a, v⟩
  simp only [Finset.mem_union, mem_encodeTuple]
  by_cases ha : a ∈ H.attrs
  · rw [Tuple.value?_merge_left t u ha]
    constructor
    · rintro (ht | hu)
      · exact ht
      · obtain ⟨hb, _⟩ := (SortedTuple.value?_eq_some_iff u a v).mp hu
        exact ((Tuple.agree_iff hCompatible t u).mp hAgree a ha hb).trans hu
    · exact Or.inl
  · rw [Tuple.value?_merge_of_not_mem_left t u ha,
      SortedTuple.value?_of_not_mem t a ha]
    simp only [reduceCtorEq, false_or]

/- Reindexing a tuple does not alter its graph. -/
private theorem reindex_encode {H K : Heading α ι}
    (h : H = K) (t : SortedTuple K δ) :
    encodeTuple (Tuple.reindex h t) = encodeTuple t := by
  ext ⟨a, v⟩
  simp only [mem_encodeTuple, Tuple.value?_reindex]

/- Filter the cartesian product and merge matching rows. -/
private def join (R S : Relation α δ) : Relation α δ :=
  ((R ×ˢ S).filter fun p => agree p.1 p.2).image fun p => p.1 ∪ p.2

/- Selection commutes with graph encoding. -/
private theorem select_encode {H : Heading α ι}
    (φ : Condition α ι δ) (R : SortedRelation H δ) :
    (encodeRelation R).filter (fun t => condition φ t) =
      encodeRelation (FinRelation.select φ R) := by
  ext r
  simp only [Finset.mem_filter, encodeRelation, Finset.mem_image,
    FinRelation.mem_select]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hφ⟩
    exact ⟨t, ⟨ht, (condition_eq_true_iff φ t).mp hφ⟩, rfl⟩
  · rintro ⟨t, ⟨ht, hφ⟩, rfl⟩
    exact ⟨⟨t, ht, rfl⟩, (condition_eq_true_iff φ t).mpr hφ⟩

/- Projection commutes with graph encoding. -/
private theorem project_relation_encode {H : Heading α ι}
    (R : SortedRelation H δ) (A : Finset α) (hA : A ⊆ H.attrs) :
    (encodeRelation R).image (project A) =
      encodeRelation (FinRelation.project R A hA) := by
  have h : FinRelation.project R A hA =
      R.image (fun t => Tuple.project t A hA) := by
    ext t
    exact (FinRelation.mem_project R A hA t).trans Finset.mem_image.symm
  rw [h]
  simp only [encodeRelation, Finset.image_image, Function.comp_def]
  apply Finset.image_congr
  intro t _
  exact project_encode t A hA

/- Renaming commutes with graph encoding. -/
private theorem rename_relation_encode {H : Heading α ι}
    (R : SortedRelation H δ) {source target : α}
    (hSource : source ∈ H.attrs) (hTarget : target ∉ H.attrs) :
    (encodeRelation R).image (rename source target) =
      encodeRelation (FinRelation.rename R hSource hTarget) := by
  have h : FinRelation.rename R hSource hTarget =
      R.image (fun t => Tuple.rename t hSource hTarget) := by
    ext t
    exact (FinRelation.mem_rename R hSource hTarget t).trans
      Finset.mem_image.symm
  rw [h]
  simp only [encodeRelation, Finset.image_image, Function.comp_def,
    rename_encode _ hSource hTarget]

/- The graph join encodes the mathematical natural join. -/
private theorem join_encode {H K : Heading α ι}
    (hCompatible : Heading.Compatible H K)
    (R : SortedRelation H δ) (S : SortedRelation K δ) :
    join (encodeRelation R) (encodeRelation S) =
      encodeRelation (FinRelation.naturalJoin hCompatible R S) := by
  ext r
  simp only [join, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Prod.exists, encodeRelation,
    Finset.mem_image, FinRelation.mem_naturalJoin]
  constructor
  · rintro ⟨_, _, ⟨⟨⟨t, ht, rfl⟩, ⟨u, hu, rfl⟩⟩, hAgree⟩, hr⟩
    have h := (agree_encode hCompatible t u).mp hAgree
    exact ⟨Tuple.merge t u, ⟨t, ht, u, hu, h, rfl⟩,
      (merge_encode hCompatible t u h).symm.trans hr⟩
  · rintro ⟨_, ⟨t, ht, u, hu, hAgree, rfl⟩, hr⟩
    exact ⟨encodeTuple t, encodeTuple u,
      ⟨⟨⟨t, ht, rfl⟩, ⟨u, hu, rfl⟩⟩,
        (agree_encode hCompatible t u).mpr hAgree⟩,
      (merge_encode hCompatible t u hAgree).trans hr⟩

/- Aligned relations have the same tuple graphs. -/
private theorem reindex_relation_encode {H K : Heading α ι}
    (h : H = K) (R : SortedRelation K δ) :
    encodeRelation (FinRelation.reindex h R) = encodeRelation R := by
  have heq : FinRelation.reindex h R = R.image (Tuple.reindex h) := by
    ext t
    exact (FinRelation.mem_reindex h R t).trans Finset.mem_image.symm
  rw [heq]
  simp only [encodeRelation, Finset.image_image, Function.comp_def,
    reindex_encode]

/- Union commutes with graph encoding. -/
private theorem union_encode {H K : Heading α ι}
    (h : H = K) (R : SortedRelation H δ) (S : SortedRelation K δ) :
    encodeRelation R ∪ encodeRelation S =
      encodeRelation (FinRelation.union h R S) := by
  have heq : FinRelation.union h R S = R ∪ FinRelation.reindex h S := by
    ext t
    exact (FinRelation.mem_union h R S t).trans Finset.mem_union.symm
  rw [heq]
  change R.image encodeTuple ∪ S.image encodeTuple =
    (R ∪ FinRelation.reindex h S).image encodeTuple
  rw [Finset.image_union]
  congr 1
  exact (reindex_relation_encode h S).symm

/- Difference commutes with the faithful graph encoding. -/
private theorem difference_encode {H K : Heading α ι}
    (h : H = K) (R : SortedRelation H δ) (S : SortedRelation K δ) :
    encodeRelation R \ encodeRelation S =
      encodeRelation (FinRelation.difference h R S) := by
  have heq : FinRelation.difference h R S =
      R \ FinRelation.reindex h S := by
    ext t
    exact (FinRelation.mem_difference h R S t).trans Finset.mem_sdiff.symm
  rw [heq]
  change R.image encodeTuple \ S.image encodeTuple =
    (R \ FinRelation.reindex h S).image encodeTuple
  rw [Finset.image_sdiff _ _ (encodeTuple_injective H)]
  congr 1
  exact (reindex_relation_encode h S).symm

/- Singleton tuple graphs contain their one named value. -/
private theorem singleton_encode (a : α) (c : Constant ι δ) :
    encodeTuple (H := Heading.singleton a c.sort) (δ := δ)
      (fun _ => c.value) = {(a, ⟨c.sort, c.value⟩)} := by
  ext ⟨b, v⟩
  rw [mem_encodeTuple, Finset.mem_singleton]
  by_cases h : b = a
  · subst b
    rw [SortedTuple.value?_of_mem _ a (Finset.mem_singleton_self a)]
    simp only [Heading.singleton, Option.some.injEq, Prod.mk.injEq,
      true_and]
    exact eq_comm
  · rw [SortedTuple.value?_of_not_mem _ b]
    · simp only [reduceCtorEq, Prod.mk.injEq, h, false_and]
    · exact fun hb => h (Finset.mem_singleton.mp hb)

/--
Evaluate raw syntax to finite tuple graphs. Missing
relations yield the empty relation. Other malformed raw
inputs are interpreted by the same total graph operations;
semantic correctness is promised for checked syntax.

API tags: `kernel-reducible`.
The syntax, instance relations, schema relation names
and headings, and equality dictionaries must reduce.
Tagged comparisons also require the carrier casts in
`DataValue.decEq` to reduce.
-/
@[expose] public def evalRaw {Γ : Schema Rel α ι}
    (e : RawRAExpr Rel α ι δ) (I : Instance Γ δ) : Relation α δ :=
  match e with
  | .relation name =>
      if h : name ∈ Γ.relations then encodeRelation (I ⟨name, h⟩)
      else ∅
  | .empty _ => ∅
  | .top => {∅}
  | .singleton a c => {{(a, ⟨c.sort, c.value⟩)}}
  | .select φ e => (evalRaw e I).filter fun t => condition φ t
  | .project A e =>
      (evalRaw e I).image fun t => t.filter fun p => p.1 ∈ A
  | .rename source target e =>
      (evalRaw e I).image fun t =>
        t.image fun p => (if p.1 = source then target else p.1, p.2)
  | .join e f =>
      (((evalRaw e I) ×ˢ (evalRaw f I)).filter fun p =>
        decide (∀ x ∈ p.1, ∀ y ∈ p.2, x.1 = y.1 → x.2 = y.2)).image
        fun p => p.1 ∪ p.2
  | .union e f => evalRaw e I ∪ evalRaw f I
  | .difference e f => evalRaw e I \ evalRaw f I

/--
Evaluate a checked expression to finite tuple graphs.
The expression's abstract heading is never evaluated.

API tags: `kernel-reducible`.
The raw syntax, instance relations, schema relation
names and headings, and equality dictionaries must
reduce. Tagged comparisons also require the carrier
casts in `DataValue.decEq` to reduce. The
checked proof and result heading need not reduce.
-/
@[expose] public def eval {Γ : Schema Rel α ι}
    (e : RAExpr Γ δ) (I : Instance Γ δ) : Relation α δ :=
  evalRaw e.raw I

/-- Reference execution encodes the theory denotation. -/
public theorem eval_eq_encode {Γ : Schema Rel α ι}
    (e : RAExpr Γ δ) (I : Instance Γ δ) :
    eval e I = encodeRelation (e.eval I) := by
  induction e using RAExpr.induction with
  | hRelation X =>
      rw [RAExpr.eval_relation]
      simp only [eval, RAExpr.relation, evalRaw, dif_pos X.2]
  | hEmpty H =>
      rw [RAExpr.eval_empty]
      change ∅ = (∅ : SortedRelation H δ).image encodeTuple
      exact (Finset.image_empty _).symm
  | hTop =>
      rw [RAExpr.eval_top]
      change {∅} = Finset.image encodeTuple _
      symm
      refine (Finset.image_singleton _ _).trans ?_
      congr 1
  | hSingleton a c =>
      rw [RAExpr.eval_singleton]
      change {{(a, ⟨c.sort, c.value⟩)}} =
        ({fun _ => c.value} : SortedRelation
          (Heading.singleton a c.sort) δ).image encodeTuple
      symm
      calc
        _ = {encodeTuple (H := Heading.singleton a c.sort)
          (fun _ => c.value)} := Finset.image_singleton _ _
        _ = _ := congrArg (fun t : Row α δ => ({t} : Relation α δ))
          (singleton_encode a c)
  | hSelect e φ hφ ih =>
      rw [RAExpr.eval_select]
      change (eval e I).filter _ = _
      rw [ih]
      exact select_encode φ _
  | hProject e A hA ih =>
      rw [RAExpr.eval_project]
      change (eval e I).image (project A) = _
      rw [ih]
      exact project_relation_encode _ A hA
  | hRename e source target hSource hTarget ih =>
      rw [RAExpr.eval_rename]
      change (eval e I).image (rename source target) = _
      rw [ih]
      exact rename_relation_encode _ hSource hTarget
  | hJoin e f hCompatible ihe ihf =>
      rw [RAExpr.eval_join]
      change join (eval e I) (eval f I) = _
      rw [ihe, ihf]
      exact join_encode hCompatible _ _
  | hUnion e f hHeading ihe ihf =>
      rw [RAExpr.eval_union]
      change eval e I ∪ eval f I = _
      rw [ihe, ihf]
      exact union_encode hHeading _ _
  | hDifference e f hHeading ihe ihf =>
      rw [RAExpr.eval_difference]
      change eval e I \ eval f I = _
      rw [ihe, ihf]
      exact difference_encode hHeading _ _

/-- Executed membership agrees with theory membership. -/
public theorem mem_eval_iff {Γ : Schema Rel α ι}
    (e : RAExpr Γ δ) (I : Instance Γ δ)
    (t : SortedTuple e.heading δ) :
    encodeTuple t ∈ eval e I ↔ t ∈ e.eval I := by
  rw [eval_eq_encode, mem_encodeRelation]

end RelAlg.Eval
