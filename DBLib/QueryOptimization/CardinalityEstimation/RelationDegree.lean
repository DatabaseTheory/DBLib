/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Core.FinRelation
public import DBLib.QueryOptimization.CardinalityEstimation.DegreeConstraint

/-!
Degrees in finite relations. A relation satisfies `(X, Y, N)`
when, among its tuples with any fixed value of `X`, at most
`N` values of `Y` occur.

Attributes in `X` or `Y` that the relation lacks are ignored.
Constraints pass to subrelations, and from a relation to any
relation whose tuples restrict into it. The second fact lets
a query answer inherit the constraints of its inputs.

Key declarations:

* `Tuple.AgreeOn`
* `FinRelation.Satisfies`
-/

noncomputable section

------------------------------------------------------------
-- Agreement of Tuples
------------------------------------------------------------

namespace Tuple

variable {α : Type} [Attributes α] {A : Finset α}
variable {τ : A → Type} [∀ a : A, Domain (τ a)]

/-- Two tuples have the same values on `S`. -/
@[expose] public def AgreeOn (S : Finset α) (t u : Tuple A τ) : Prop :=
  ∀ a : A, a.val ∈ S → t a = u a

/-- Read the attributes of a tuple that belong to `S`. -/
@[expose] public def onto (t : Tuple A τ) (S : Finset α) :
    Tuple (A ∩ S) (fun a => τ ⟨a.val, Finset.mem_of_mem_inter_left a.property⟩) :=
  t.restrict Finset.inter_subset_left

/-- Tuples agree on `S` when their values on `S` are equal. -/
public theorem onto_eq_iff {S : Finset α} {t u : Tuple A τ} :
    t.onto S = u.onto S ↔ t.AgreeOn S u := by
  constructor
  · intro hEq a ha
    exact congrFun hEq ⟨a.val, Finset.mem_inter.mpr ⟨a.property, ha⟩⟩
  · intro hAgree
    funext a
    exact hAgree ⟨a.val, _⟩ (Finset.mem_of_mem_inter_right a.property)

/-- Tuples agree on `B ⊆ A` when their restrictions are equal. -/
public theorem restrict_eq_iff {B : Finset α} (hBA : B ⊆ A) {t u : Tuple A τ} :
    t.restrict hBA = u.restrict hBA ↔ t.AgreeOn B u :=
  ⟨fun hEq a ha => congrFun hEq ⟨a.val, ha⟩,
    fun hAgree => funext fun b => hAgree ⟨b.val, hBA b.property⟩ b.property⟩

/-- Agreement is reflexive. -/
public theorem AgreeOn.refl (S : Finset α) (t : Tuple A τ) : t.AgreeOn S t :=
  fun _ _ => rfl

/-- Agreement is symmetric. -/
public theorem AgreeOn.symm {S : Finset α} {t u : Tuple A τ} (h : t.AgreeOn S u) :
    u.AgreeOn S t :=
  fun a ha => (h a ha).symm

/-- Agreement is transitive. -/
public theorem AgreeOn.trans {S : Finset α} {t u v : Tuple A τ}
    (h : t.AgreeOn S u) (k : u.AgreeOn S v) : t.AgreeOn S v :=
  fun a ha => (h a ha).trans (k a ha)

/-- Agreement passes to smaller sets. -/
public theorem AgreeOn.mono {S T : Finset α} (hST : S ⊆ T) {t u : Tuple A τ}
    (h : t.AgreeOn T u) : t.AgreeOn S u :=
  fun a ha => h a (hST ha)

/-- Agreement on a union is agreement on both parts. -/
public theorem agreeOn_union {S T : Finset α} {t u : Tuple A τ} :
    t.AgreeOn (S ∪ T) u ↔ t.AgreeOn S u ∧ t.AgreeOn T u := by
  constructor
  · exact fun h => ⟨h.mono Finset.subset_union_left, h.mono Finset.subset_union_right⟩
  · rintro ⟨hS, hT⟩ a ha
    exact (Finset.mem_union.mp ha).elim (hS a) (hT a)

/-- All tuples agree on the empty set. -/
public theorem agreeOn_empty (t u : Tuple A τ) : t.AgreeOn ∅ u :=
  fun _ ha => absurd ha (Finset.notMem_empty _)

end Tuple

------------------------------------------------------------
-- Degrees
------------------------------------------------------------

namespace FinRelation

open scoped Classical in
/-- The tuples of `R` that agree with `t` on `S`. -/
@[expose] public def matching {α : Type} [Attributes α] {A : Finset α}
    {τ : A → Type} [∀ a : A, Domain (τ a)]
    (R : FinRelation A τ) (S : Finset α) (t : Tuple A τ) : FinRelation A τ :=
  Finset.filter (fun u => u.AgreeOn S t) R

variable {α : Type} [Attributes α] {A : Finset α}
variable {τ : A → Type} [∀ a : A, Domain (τ a)]

/-- Matching tuples belong to the relation and agree. -/
public theorem mem_matching {R : FinRelation A τ} {S : Finset α} {t u : Tuple A τ} :
    u ∈ R.matching S t ↔ u ∈ R ∧ u.AgreeOn S t := by
  classical
  unfold matching
  exact Finset.mem_filter

/--
The degree of `Y` at `t` given `X`: the number of values of
`Y` among the tuples that agree with `t` on `X`.
-/
@[expose] public def degree (R : FinRelation A τ) (Y X : Finset α) (t : Tuple A τ) : ℕ :=
  ((R.matching X t).image (Tuple.onto · Y)).card

/--
A relation satisfies `(X, Y, N)` when the degree of `Y`
given `X` is at most `N` at each of its tuples.
-/
@[expose] public def Satisfies (R : FinRelation A τ) (c : DegreeConstraint α) : Prop :=
  ∀ t ∈ R, R.degree c.target c.given t ≤ c.bound

/-- A relation's size bounds the number of values on any set. -/
public theorem satisfies_cardinality {R : FinRelation A τ} {N : ℕ} (hN : R.card ≤ N)
    (Y : Finset α) : R.Satisfies (.cardinality Y N) :=
  fun _ _ => Finset.card_image_le.trans
    ((Finset.card_le_card fun _ hu => (mem_matching.mp hu).1).trans hN)

/-- Constraints pass to subrelations. -/
public theorem Satisfies.subset {R S : FinRelation A τ} {c : DegreeConstraint α}
    (h : S.Satisfies c) (hRS : R ⊆ S) : R.Satisfies c := by
  intro t ht
  refine (Finset.card_le_card (Finset.image_subset_image ?_)).trans (h t (hRS ht))
  intro u hu
  obtain ⟨hR, hAgree⟩ := mem_matching.mp hu
  exact mem_matching.mpr ⟨hRS hR, hAgree⟩

/--
Constraints pass from `S` to a relation whose tuples all
restrict into `S`, if `S` has the counted attributes.
-/
public theorem Satisfies.of_restrict {R : FinRelation A τ} {B : Finset α} (hBA : B ⊆ A)
    {S : FinRelation B (fun b => τ ⟨b.val, hBA b.property⟩)} {c : DegreeConstraint α}
    (h : S.Satisfies c) (hTarget : c.target ⊆ B)
    (hRS : ∀ t ∈ R, t.restrict hBA ∈ S) : R.Satisfies c := by
  intro t ht
  refine le_trans ?_ (h (t.restrict hBA) (hRS t ht))
  apply Finset.card_le_card_of_injOn
    (fun v => v.restrict (Finset.inter_subset_inter_right hBA))
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨hR, hAgree⟩ := mem_matching.mp hu
    exact Finset.mem_image.mpr ⟨u.restrict hBA,
      mem_matching.mpr ⟨hRS u hR, fun b hb => hAgree ⟨b.val, hBA b.property⟩ hb⟩, rfl⟩
  · intro v _ w _ hEq
    funext a
    have ha := Finset.mem_inter.mp a.property
    exact congrFun hEq ⟨a.val, Finset.mem_inter.mpr ⟨hTarget ha.2, ha.2⟩⟩

end FinRelation
