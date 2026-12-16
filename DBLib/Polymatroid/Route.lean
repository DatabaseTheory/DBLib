/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.ProofSequence
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.Real.Basic
import DBLib.Polymatroid.Farkas
import DBLib.Polymatroid.IdentityForm
import DBLib.Polymatroid.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.List
import Mathlib.Basic.NNReal.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith

/-!
Routes. A route is a list of source terms `h(Y | X)` that leads
from a starting set `T` to another set: each source term can be
used once its `X` has been reached, and it then reaches `X ∪ Y`.
The elements of the starting set stay available all along.

Suppose that every source term has at most one element in `X`,
and that the source terms bound `h(B)` for every polymatroid.
Then weight one can be routed to every element of `B`.

Key declarations:

* `Polymatroid.IsRoute`
* `Polymatroid.IsRoutable`
* `Polymatroid.isRoutable_of_card_le_one`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

------------------------------------------------------------
-- Routes
------------------------------------------------------------

/--
The source terms in the list lead from the current set `S` to the
set `Z`, where `T` is the starting set. The first source term
`h(Y | X)` needs `X ⊆ S`, and the rest of the list continues from
the current set `T ∪ X ∪ Y`. At the end, `Z` must lie inside the
current set. A route from `T` to `Z` has `S = T`.
-/
@[expose] public def IsRoute (T : Finset V) : Finset V → List (CondTerm V) → Finset V → Prop
  | S, [], Z => Z ⊆ S
  | S, s :: rest, Z => s.given ⊆ S ∧ IsRoute T (T ∪ s.given ∪ s.target) rest Z

/--
Weight one can be routed from `T` to `Z` within the weights `w` of
the source terms. There are finitely many routes with nonnegative
weights `f` that add up to one, and together they use each source
term `h(Y | X)` for at most its weight `w X Y`.
-/
@[expose] public def IsRoutable (w : Finset V → Finset V → ℝ) (T Z : Finset V) : Prop :=
  ∃ (R : Finset (List (CondTerm V))) (f : List (CondTerm V) → ℝ),
    (∀ r ∈ R, IsRoute T T r Z ∧ 0 ≤ f r) ∧ ∑ r ∈ R, f r = 1 ∧
      ∀ X Y, ∑ r ∈ R, f r * r.count ⟨X, Y⟩ ≤ w X Y

/-- A route still works from a larger starting set and a larger current set. -/
public theorem IsRoute.mono {T T' S S' Z : Finset V} {r : List (CondTerm V)}
    (hr : IsRoute T S r Z) (hT : T ⊆ T') (hS : S ⊆ S') : IsRoute T' S' r Z := by
  induction r generalizing S S' with
  | nil => exact Finset.Subset.trans hr hS
  | cons s rest ih =>
    exact ⟨hr.1.trans hS, ih hr.2 (Finset.union_subset_union_left
      (Finset.union_subset_union_left hT))⟩

/-- What can be routed from `T` can be routed from a larger starting set. -/
public theorem IsRoutable.mono {w : Finset V → Finset V → ℝ} {T T' Z : Finset V}
    (h : IsRoutable w T Z) (hT : T ⊆ T') : IsRoutable w T' Z := by
  obtain ⟨R, f, hR, hSum, hCap⟩ := h
  exact ⟨R, f, fun r hr => ⟨(hR r hr).1.mono hT hT, (hR r hr).2⟩, hSum, hCap⟩

/- A route can be extended by a source term whose `X` it reaches. -/
private theorem IsRoute.concat {T S Z : Finset V} {r : List (CondTerm V)} {s : CondTerm V}
    (hr : IsRoute T S r s.given) (hZ : Z ⊆ s.target) : IsRoute T S (r ++ [s]) Z := by
  induction r generalizing S with
  | nil => exact ⟨hr, hZ.trans Finset.subset_union_right⟩
  | cons a rest ih => exact ⟨hr.1, ih hr.2⟩

/- Before a route uses a source term, it has reached its `X`. -/
private theorem IsRoute.prefix {T S Z : Finset V} {a b : List (CondTerm V)} {s : CondTerm V}
    (hr : IsRoute T S (a ++ s :: b) Z) : IsRoute T S a s.given := by
  induction a generalizing S with
  | nil => exact hr.1
  | cons c rest ih => exact ⟨hr.1, ih hr.2⟩

------------------------------------------------------------
-- Distances
------------------------------------------------------------

/- The length of a list of source terms, where `ℓ` gives their lengths. -/
private def len (ℓ : Finset V → Finset V → ℝ) (r : List (CondTerm V)) : ℝ :=
  (r.map fun s => ℓ s.given s.target).sum

omit [DecidableEq V] in
private theorem len_nonneg {ℓ : Finset V → Finset V → ℝ} (hℓ : ∀ X Y, 0 ≤ ℓ X Y)
    (r : List (CondTerm V)) : 0 ≤ len ℓ r := by
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
  exact hℓ _ _

private instance [Fintype V] : Fintype (CondTerm V) :=
  Fintype.ofEquiv (Finset V × Finset V)
    ⟨fun p => ⟨p.1, p.2⟩, fun s => (s.given, s.target), fun _ => rfl, fun _ => rfl⟩

/-
The distance `d` of `v` from the empty set, capped at `z`: the
length of a shortest route without repetitions, or `z` if no such
route is shorter.
-/
private theorem exists_dist [Finite V] {ℓ : Finset V → Finset V → ℝ} (hℓ : ∀ X Y, 0 ≤ ℓ X Y)
    {z : ℝ} (hz : 0 ≤ z) (v : V) : ∃ d : ℝ, 0 ≤ d ∧ d ≤ z ∧
      (∀ r : List (CondTerm V), r.Nodup → IsRoute ∅ ∅ r {v} → d ≤ len ℓ r) ∧
      (d = z ∨ ∃ r : List (CondTerm V), r.Nodup ∧ IsRoute ∅ ∅ r {v} ∧ d = len ℓ r) := by
  classical
  cases nonempty_fintype V
  let R : Finset {r : List (CondTerm V) // r.Nodup} :=
    Finset.univ.filter fun r => IsRoute ∅ ∅ r.val {v}
  have hMem : ∀ r, r ∈ R ↔ IsRoute ∅ ∅ r.val {v} := fun r => by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hShort : ∃ r ∈ R, len ℓ r.val < z
  · obtain ⟨r₀, hr₀, hlt⟩ := hShort
    obtain ⟨r, hr, hMin⟩ := R.exists_min_image (fun r => len ℓ r.val) ⟨r₀, hr₀⟩
    exact ⟨len ℓ r.val, len_nonneg hℓ _, (hMin r₀ hr₀).trans hlt.le,
      fun r' hNodup hr' => hMin ⟨r', hNodup⟩ ((hMem _).mpr hr'),
      .inr ⟨r.val, r.property, (hMem r).mp hr, rfl⟩⟩
  · refine ⟨z, hz, le_rfl, fun r hNodup hr => ?_, .inl rfl⟩
    exact not_lt.mp fun hlt => hShort ⟨⟨r, hNodup⟩, (hMem _).mpr hr, hlt⟩

/-
If source terms with lengths `ℓ` have at most one element in `X`,
and every route without repetitions to some `t ∈ B` has length at
least `z`, then the weighted lengths add up to at least `z`. The
reason is that the largest distance of an element of `X` from the
empty set is a polymatroid `h(X)`, with `h(Y | X) ≤ ℓ X Y`.
-/
private theorem le_sum_of_le_len [Fintype V] {w ℓ : Finset V → Finset V → ℝ} {B : Finset V}
    (hw : ∀ X Y, 0 ≤ w X Y) (hCard : ∀ X Y, w X Y ≠ 0 → X.card ≤ 1)
    (hLe : ∀ h : Polymatroid V, h B ≤ ∑ X, ∑ Y, w X Y * h.cond Y X) {t : V} (ht : t ∈ B)
    (hℓ : ∀ X Y, 0 ≤ ℓ X Y) {z : ℝ}
    (hLen : ∀ r : List (CondTerm V), r.Nodup → IsRoute ∅ ∅ r {t} → z ≤ len ℓ r) :
    z ≤ ∑ X, ∑ Y, w X Y * ℓ X Y := by
  rcases le_total z 0 with hz | hz
  · exact hz.trans (Finset.sum_nonneg fun X _ => Finset.sum_nonneg fun Y _ =>
      mul_nonneg (hw X Y) (hℓ X Y))
  choose d hd hdz hdr hdEq using exists_dist hℓ hz
  -- A source term extends a route to its `X` into a route to each element of its `Y`.
  have hStep : ∀ X Y, X.card ≤ 1 → ∀ v ∈ Y, ∀ c : ℝ, 0 ≤ c → (∀ x ∈ X, d x ≤ c) →
      d v ≤ c + ℓ X Y := by
    intro X Y hX v hv c hc hcX
    have hExtend : ∀ r : List (CondTerm V), r.Nodup → IsRoute ∅ ∅ r X → d v ≤ len ℓ r + ℓ X Y := by
      intro r hNodup hr
      by_cases hMem : (⟨X, Y⟩ : CondTerm V) ∈ r
      · -- The route has used the source term already, so a part of it is enough.
        obtain ⟨a, b, rfl⟩ := List.append_of_mem hMem
        have hPart : (a ++ [(⟨X, Y⟩ : CondTerm V)]).Nodup :=
          hNodup.sublist (List.Sublist.append_left (List.singleton_sublist.mpr
            (List.mem_cons_self)) a)
        have h := hdr v _ hPart (hr.prefix.concat (Finset.singleton_subset_iff.mpr hv))
        have hb := len_nonneg hℓ b
        have hXY := hℓ X Y
        simp only [len, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil] at h hb ⊢
        linarith
      · have h := hdr v (r ++ [⟨X, Y⟩]) (List.nodup_append.mpr ⟨hNodup, List.nodup_singleton _,
          fun a ha b hb hab => hMem (List.mem_singleton.mp hb ▸ hab ▸ ha)⟩)
          (hr.concat (Finset.singleton_subset_iff.mpr hv))
        simpa only [len, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          List.map_nil, List.sum_nil, add_zero] using h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hX with hX | hX
    · obtain rfl := Finset.card_eq_zero.mp hX
      have h := hExtend [] List.nodup_nil (Finset.Subset.refl ∅)
      simp only [len, List.map_nil, List.sum_nil] at h
      linarith
    · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hX
      have hxc := hcX x (Finset.mem_singleton_self x)
      rcases hdEq x with hEq | ⟨r, hNodup, hr, hEq⟩
      · linarith [hdz v, hℓ {x} Y]
      · linarith [hExtend r hNodup hr]
  -- The largest distance in a set is a polymatroid.
  let f : V → NNReal := fun v => ⟨d v, hd v⟩
  let h : Polymatroid V := ofLattice (fun a : NNReal => (a : ℝ)) NNReal.coe_zero
    NNReal.coe_mono (fun a b => by
      change ((max a b : NNReal) : ℝ) + ((min a b : NNReal) : ℝ) ≤ a + b
      exact_mod_cast (max_add_min a b).le) f
  have hMem : ∀ X : Finset V, ∀ x ∈ X, d x ≤ h X := fun X x hx =>
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := f) hx)
  have hCond : ∀ X Y, X.card ≤ 1 → h.cond Y X ≤ ℓ X Y := by
    intro X Y hX
    have hBound : h (X ∪ Y) ≤ h X + ℓ X Y := by
      have hNonneg : 0 ≤ h X + ℓ X Y := add_nonneg (h.nonneg X) (hℓ X Y)
      change (((X ∪ Y).sup f : NNReal) : ℝ) ≤ ((⟨h X + ℓ X Y, hNonneg⟩ : NNReal) : ℝ)
      refine NNReal.coe_le_coe.mpr (Finset.sup_le fun v hv => ?_)
      change d v ≤ h X + ℓ X Y
      rcases Finset.mem_union.mp hv with hv | hv
      · linarith [hMem X v hv, hℓ X Y]
      · exact hStep X Y hX v hv _ (h.nonneg X) (hMem X)
    change h (X ∪ Y) - h X ≤ ℓ X Y
    linarith
  have hzt : z ≤ d t := by
    rcases hdEq t with hEq | ⟨r, hNodup, hr, hEq⟩
    · exact hEq.ge
    · exact hEq ▸ hLen r hNodup hr
  calc z ≤ h B := hzt.trans (hMem B t ht)
    _ ≤ ∑ X, ∑ Y, w X Y * h.cond Y X := hLe h
    _ ≤ ∑ X, ∑ Y, w X Y * ℓ X Y := by
      refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun Y _ => ?_
      by_cases hXY : w X Y = 0
      · rw [hXY, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hCond X Y (hCard X Y hXY)) (hw X Y)

------------------------------------------------------------
-- Existence
------------------------------------------------------------

/--
Suppose that every source term with nonzero weight has at most one
element in `X`, and that `h(B) ≤ ∑ X, ∑ Y, w X Y * h(Y | X)` holds
for every polymatroid. Then weight one can be routed from any
starting set to every element of `B`.
-/
public theorem isRoutable_of_card_le_one [Fintype V] {w : Finset V → Finset V → ℝ} {B : Finset V}
    (hw : ∀ X Y, 0 ≤ w X Y) (hCard : ∀ X Y, w X Y ≠ 0 → X.card ≤ 1)
    (hLe : ∀ h : Polymatroid V, h B ≤ ∑ X, ∑ Y, w X Y * h.cond Y X) {t : V} (ht : t ∈ B)
    (T : Finset V) : IsRoutable w T {t} := by
  classical
  refine IsRoutable.mono ?_ (Finset.empty_subset T)
  let N := {r : List (CondTerm V) // r.Nodup}
  let P := Finset V × Finset V
  let R : Finset N := Finset.univ.filter fun r => IsRoute ∅ ∅ r.val {t}
  have hR : ∀ r, r ∈ R ↔ IsRoute ∅ ∅ r.val {t} := fun r => by
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
  -- A point is a length for each source term, together with a number `z`.
  let E := (P → ℝ) × ℝ
  let coord : P → E →ₗ[ℝ] ℝ := fun p => LinearMap.proj p ∘ₗ LinearMap.fst ℝ (P → ℝ) ℝ
  let num : E →ₗ[ℝ] ℝ := LinearMap.snd ℝ (P → ℝ) ℝ
  have hCoord : ∀ p x, coord p x = x.1 p := fun _ _ => rfl
  have hNum : ∀ x, num x = x.2 := fun _ => rfl
  let route : N → E →ₗ[ℝ] ℝ := fun r =>
    ∑ p : P, (r.val.count ⟨p.1, p.2⟩ : ℝ) • coord p - num
  let total : E →ₗ[ℝ] ℝ := ∑ p : P, w p.1 p.2 • coord p - num
  have hRoute : ∀ r x, route r x = ∑ p : P, (r.val.count ⟨p.1, p.2⟩ : ℝ) * x.1 p - x.2 :=
    fun r x => by
      simp only [route, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, hCoord,
        hNum, smul_eq_mul]
  have hTotal : ∀ x, total x = ∑ p : P, w p.1 p.2 * x.1 p - x.2 := fun x => by
    simp only [total, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, hCoord, hNum,
      smul_eq_mul]
  obtain ⟨c, hc, hEq⟩ := farkas (R.disjSum (Finset.univ : Finset P)) (Sum.elim route coord) total
    (fun x hx => by
      have hℓ : ∀ X Y, 0 ≤ x.1 (X, Y) := fun X Y =>
        hx (.inr (X, Y)) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))
      rw [hTotal, sub_nonneg, Fintype.sum_prod_type]
      refine le_sum_of_le_len (ℓ := fun X Y => x.1 (X, Y)) hw hCard hLe ht hℓ
        fun r hNodup hr => ?_
      have h : 0 ≤ route ⟨r, hNodup⟩ x :=
        hx (.inl ⟨r, hNodup⟩) (Finset.inl_mem_disjSum.mpr ((hR _).mpr hr))
      rw [hRoute, sub_nonneg, Fintype.sum_prod_type] at h
      refine h.trans_eq ?_
      simpa only [Multiset.coe_count, Multiset.map_coe, Multiset.sum_coe, len] using
        sum_count_term_mul (r : Multiset (CondTerm V)) fun X Y => x.1 (X, Y))
  simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, hTotal, hRoute, hCoord] at hEq
  refine ⟨R.map ⟨Subtype.val, Subtype.val_injective⟩,
    fun r => if hr : r.Nodup then c (.inl ⟨r, hr⟩) else 0, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨r', hr', rfl⟩ := Finset.mem_map.mp hr
    refine ⟨(hR r').mp hr', ?_⟩
    change 0 ≤ if hr : r'.val.Nodup then c (.inl ⟨r'.val, hr⟩) else 0
    rw [dite_eq_left r'.property]
    exact hc _ (Finset.inl_mem_disjSum.mpr hr')
  · -- Compare the coefficients of `z`.
    have h := hEq (0, 1)
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_sub, mul_neg, mul_one,
      Finset.sum_neg_distrib, add_zero, neg_inj] at h
    rw [Finset.sum_map]
    refine (Finset.sum_congr rfl fun r _ => ?_).trans h.symm
    exact dite_eq_left r.property
  · -- Compare the coefficients of the length of `h(Y | X)`.
    intro X Y
    have h := hEq (Pi.single (X, Y) 1, 0)
    have hPick : ∀ g : P → ℝ, ∑ p, g p * (Pi.single (X, Y) 1 : P → ℝ) p = g (X, Y) := fun g => by
      rw [Finset.sum_eq_single (X, Y) (fun p _ hp => by rw [Pi.single_eq_of_ne hp, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]
    simp only [hPick, sub_zero] at h
    rw [Finset.sum_map, h]
    refine (Finset.sum_congr rfl fun r _ => ?_).trans_le (le_add_of_nonneg_right
      (hc (.inr (X, Y)) (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))))
    exact congrArg (· * _) (dite_eq_left r.property)

end Polymatroid
