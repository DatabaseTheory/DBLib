/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.BoundDuality
public import Mathlib.LinearAlgebra.Pi
import DBLib.Polymatroid.Farkas
import DBLib.Polymatroid.Lattice
import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
A polynomial-size flow LP for one target B and simple degree constraints.
The dual weights are capacities. For each t in B we route one unit to t,
using a separate copy of the network with the same capacities.

As in the routing argument for short proof sequences, necessity follows
by testing the inequality on a polymatroid of maximum potentials. For
sufficiency we use flow balance to compare the lifted sums before and
after adding t, without enumerating paths or proof sequences.

Key declarations:

* `Polymatroid.IsSimpleFlow`
* `Polymatroid.simple_bound_iff_flow`
* `Polymatroid.dualValues_eq_simpleFlowCosts`
-/

namespace Polymatroid

open Finset

variable {V : Type*} [DecidableEq V] (dc : List (DegreeConstraint V))

/-- One variable per possible transition from the condition of constraint i
to a variable in its target. -/
public abbrev SimpleFlow := (i : Fin dc.length) → (dc.get i).target → ℝ

/-- One unit of flow to t. The empty condition is the source. Balance is
an equality of linear forms on vertex potentials, one equation per vertex.
Each transition contributes its head coordinate minus its tail coordinate.
The source coordinate is zero. -/
public structure IsSimpleFlow (w : Fin dc.length → ℝ) (t : V) (f : SimpleFlow dc) : Prop where
  /-- All flows are nonnegative. -/
  nonneg : ∀ i v, 0 ≤ f i v
  /-- The outgoing transitions of a constraint share its capacity. -/
  capacity : ∀ i, ∑ v, f i v ≤ w i
  /-- Inflow minus outflow is one at t and zero at all other variables. -/
  balance : (∑ i, ∑ v, f i v • ((LinearMap.proj v.val : (V → ℝ) →ₗ[ℝ] ℝ) -
    ∑ x ∈ (dc.get i).given, LinearMap.proj x)) = LinearMap.proj t

variable {dc} {w : Fin dc.length → ℝ} {t : V}

omit [DecidableEq V] in
private theorem empty_or_one {X : Finset V} (h : X.card ≤ 1) : X = ∅ ∨ ∃ x, X = {x} := by
  rw [← card_eq_zero, ← card_eq_one]
  omega

/- A potential increases along each transition by at most the assigned length.
Taking the maximum of the positive parts on each set gives a polymatroid. -/
private theorem potential_le {B : Finset V} (ht : t ∈ B)
    (hs : ∀ d ∈ dc, d.given.card ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hle : ∀ h : Polymatroid V, h B ≤ ∑ i, w i * (dc.get i).toCondTerm.value h)
    (p : V → ℝ) (l : Fin dc.length → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hp : ∀ i, ∀ v ∈ (dc.get i).target, p v ≤ (∑ x ∈ (dc.get i).given, p x) + l i) :
    p t ≤ ∑ i, w i * l i := by
  let d : V → NNReal := fun v => ⟨max (p v) 0, le_max_right _ _⟩
  let h : Polymatroid V := ofLattice (fun a : NNReal => (a : ℝ)) NNReal.coe_zero
    NNReal.coe_mono (fun a b => by
      change ((max a b : NNReal) : ℝ) + ((min a b : NNReal) : ℝ) ≤ a + b
      exact_mod_cast (max_add_min a b).le) d
  have mem (S : Finset V) (v : V) (hv : v ∈ S) : p v ≤ h S :=
    (le_max_left _ 0).trans (NNReal.coe_le_coe.mpr (Finset.le_sup (f := d) hv))
  refine (mem B t ht).trans ((hle h).trans (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (hw i)))
  have hX : ∑ x ∈ (dc.get i).given, p x ≤ h (dc.get i).given := by
    rcases empty_or_one (hs _ (dc.get_mem i)) with he | ⟨x, he⟩
    · rw [he, sum_empty, h.map_empty]
    · rw [he, sum_singleton]
      exact mem _ _ (mem_singleton_self _)
  rw [CondTerm.value, cond, sub_le_iff_le_add, add_comm]
  let b : NNReal := ⟨h (dc.get i).given + l i, add_nonneg (h.nonneg _) (hl i)⟩
  change (((_ ∪ _ : Finset V).sup d : NNReal) : ℝ) ≤ (b : ℝ)
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun v hv => NNReal.coe_le_coe.mp ?_)
  refine max_le ?_ b.val_nonneg
  rcases mem_union.mp hv with hv | hv
  · exact (mem _ v hv).trans (le_add_of_nonneg_right (hl i))
  · exact (hp i v hv).trans (add_le_add_left hX _)

/- Farkas multipliers for the potential inequalities are the transition flows.
The multipliers for nonnegative lengths account for unused capacity. -/
private theorem flow_of_bound {B : Finset V} (ht : t ∈ B)
    (hs : ∀ d ∈ dc, d.given.card ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (hle : ∀ h : Polymatroid V, h B ≤ ∑ i, w i * (dc.get i).toCondTerm.value h) :
    ∃ f, IsSimpleFlow dc w t f := by
  let I := Fin dc.length
  let A := (i : I) × ↥(dc.get i).target
  let E := (V → ℝ) × (I → ℝ)
  let p : V → E →ₗ[ℝ] ℝ := fun v => LinearMap.proj v ∘ₗ LinearMap.fst _ _ _
  let l : I → E →ₗ[ℝ] ℝ := fun i => LinearMap.proj i ∘ₗ LinearMap.snd _ _ _
  let a : A → E →ₗ[ℝ] ℝ := fun e =>
    (∑ x ∈ (dc.get e.1).given, p x) + l e.1 - p e.2.val
  obtain ⟨u, hu, he⟩ := farkas univ (Sum.elim a l) ((∑ i, w i • l i) - p t) (by
    intro x hx
    rw [LinearMap.sub_apply, LinearMap.sum_apply, sub_nonneg]
    apply potential_le ht hs hw hle x.1 x.2 (fun i => hx (.inr i) (mem_univ _))
    intro i v hv
    have hi : 0 ≤ a ⟨i, ⟨v, hv⟩⟩ x := hx (.inl ⟨i, ⟨v, hv⟩⟩) (mem_univ _)
    simp only [a, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply] at hi
    exact sub_nonneg.mp hi)
  have hp (v) (x : E) : p v x = x.1 v := rfl
  have hl (i) (x : E) : l i x = x.2 i := rfl
  simp only [A, Fintype.sum_sum_type, Fintype.sum_sigma, Sum.elim_inl, Sum.elim_inr, a,
    LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, hp, hl] at he
  refine ⟨fun i v => u (.inl ⟨i, v⟩), fun i v => hu _ (mem_univ _), ?_, ?_⟩
  · intro i
    have hi := he (0, Pi.single i 1)
    simp only [Pi.zero_apply, sum_const_zero, zero_add, sub_zero, ← sum_mul] at hi
    simp [Pi.single_apply, mul_ite] at hi
    exact hi.ge.trans' (le_add_of_nonneg_right (hu (.inr i) (mem_univ _)))
  · apply LinearMap.ext
    intro x
    have hi := he (x, 0)
    simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_sub, add_zero] at hi
    apply neg_injective
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.proj_apply, smul_eq_mul, ← sum_neg_distrib, ← mul_neg, neg_sub]
    exact hi.symm

/- Multiply the potential increases by the flows and sum. Balance cancels
all intermediate potentials, leaving only the potential at the sink. -/
omit [DecidableEq V] in
private theorem IsSimpleFlow.le_sum {f : SimpleFlow dc} (hf : IsSimpleFlow dc w t f)
    (p : V → ℝ) (l : Fin dc.length → ℝ) (hl : ∀ i, 0 ≤ l i)
    (hp : ∀ i, ∀ v ∈ (dc.get i).target, p v ≤ (∑ x ∈ (dc.get i).given, p x) + l i) :
    p t ≤ ∑ i, w i * l i := by
  have he := LinearMap.congr_fun hf.balance p
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.proj_apply, smul_eq_mul] at he
  rw [← he]
  refine sum_le_sum fun i _ => le_trans ?_
    (mul_le_mul_of_nonneg_right (hf.capacity i) (hl i))
  rw [sum_mul]
  exact sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mpr (hp i v.val v.property)) (hf.nonneg i v)

/- This is the inequality D_T ≥ D_{T ∪ {t}} from the proof of Theorem 17.
The potential of v measures how much knowing v reduces the cost of t. -/
private theorem lift_one {f : SimpleFlow dc} (hf : IsSimpleFlow dc w t f)
    (hs : ∀ d ∈ dc, d.given.card ≤ 1) (h : Polymatroid V) (T : Finset V) :
    h (insert t T) + (∑ i, w i * h.cond (dc.get i).target (insert t T ∪ (dc.get i).given)) ≤
      h T + ∑ i, w i * h.cond (dc.get i).target (T ∪ (dc.get i).given) := by
  let p := fun v => h.cond {t} T - h.cond {t} (T ∪ {v})
  let l := fun i => h.cond (dc.get i).target (T ∪ (dc.get i).given) -
    h.cond (dc.get i).target (insert t T ∪ (dc.get i).given)
  have hl (i) : 0 ≤ l i := sub_nonneg.mpr (h.cond_anti_mono _
    (union_subset_union (subset_insert t T) Subset.rfl))
  have hp (i) (v) (hv : v ∈ (dc.get i).target) :
      p v ≤ (∑ x ∈ (dc.get i).given, p x) + l i := by
    let X := (dc.get i).given
    let Y := (dc.get i).target
    have he : ∑ x ∈ X, p x = h.cond {t} T - h.cond {t} (T ∪ X) := by
      have hc : X.card ≤ 1 := hs _ (dc.get_mem i)
      rcases empty_or_one hc with he | ⟨x, he⟩
      · rw [he, sum_empty, union_empty, sub_self]
      · rw [he, sum_singleton]
    have ha := h.cond_anti_mono {t} (show T ∪ {v} ⊆ T ∪ X ∪ Y from
      union_subset (subset_union_left.trans subset_union_left)
        ((singleton_subset_iff.mpr hv).trans subset_union_right))
    have hd : l i = h.cond {t} (T ∪ X) - h.cond {t} (T ∪ X ∪ Y) := by
      change h.cond Y (T ∪ X) - h.cond Y (insert t T ∪ X) = _
      simp only [cond, union_singleton, insert_union]
      ring
    change p v ≤ (∑ x ∈ X, p x) + l i
    rw [he, hd]
    unfold p
    linarith only [ha]
  have ht := hf.le_sum p l hl hp
  have hz : p t = h (insert t T) - h T := by simp [p, cond]
  rw [hz] at ht
  simp only [l, mul_sub, sum_sub_distrib] at ht
  linarith only [ht]

/-- With simple conditions and nonnegative weights, the single-target inequality
holds exactly when each variable of B can receive one unit of flow. -/
public theorem simple_bound_iff_flow (B : Finset V)
    (hs : ∀ d ∈ dc, d.given.card ≤ 1) (hw : ∀ i, 0 ≤ w i) :
    (∀ h : Polymatroid V, h B ≤ ∑ i, w i * (dc.get i).toCondTerm.value h) ↔
    ∀ t ∈ B, ∃ f, IsSimpleFlow dc w t f := by
  refine ⟨fun hle _ ht => flow_of_bound ht hs hw hle, ?_⟩
  intro hr h
  let D (T : Finset V) := h T + ∑ i, w i * h.cond (dc.get i).target (T ∪ (dc.get i).given)
  have step : D B ≤ D ∅ := by
    induction B using Finset.induction_on with
    | empty => exact le_rfl
    | @insert t T _ ih =>
      obtain ⟨f, hf⟩ := hr t (mem_insert_self _ _)
      exact (lift_one hf hs h T).trans (ih fun v hv => hr v (mem_insert_of_mem hv))
  have hb : h B ≤ D B := le_add_of_nonneg_right (sum_nonneg fun i _ =>
    mul_nonneg (hw i) (h.cond_nonneg _ _))
  simpa only [D, h.map_empty, zero_add, empty_union, CondTerm.value] using hb.trans step

variable (dc)

/-- Objective values of the flow LP. Choose the capacities once and allow each
target variable to use them in full in its own flow. -/
@[expose] public def simpleFlowCosts (B : Finset V) : Set ℝ :=
  {z | ∃ w : Fin dc.length → ℝ, (∀ i, 0 ≤ w i) ∧
    (∀ t ∈ B, ∃ f, IsSimpleFlow dc w t f) ∧ ∑ i, w i * (dc.get i).bound = z}

/-- For a single target B and simple constraints, the flow LP has exactly the
feasible costs of the dual, including when both programs are infeasible. -/
public theorem dualValues_eq_simpleFlowCosts (B : Finset V) (hs : ∀ d ∈ dc, d.given.card ≤ 1) :
    dualValues dc [B] = simpleFlowCosts dc B := by
  ext z
  constructor
  · rintro ⟨lam, w, hd, rfl⟩
    refine ⟨w, hd.cond_nonneg, (simple_bound_iff_flow B hs hd.cond_nonneg).1 ?_, rfl⟩
    have ht : lam 0 = 1 := by simpa using hd.target_sum
    intro h
    simpa [ht] using hd.le h
  · rintro ⟨w, hw, hr, rfl⟩
    refine ⟨fun _ => 1, w, ⟨fun _ => zero_le_one, by simp, hw, fun h => ?_⟩, rfl⟩
    simpa using (simple_bound_iff_flow B hs hw).2 hr h

/-- The flow LP attains the finite polymatroid bound for a single target
and simple degree constraints. -/
public theorem simple_bound_duality [Finite V] (B : Finset V)
    (hs : ∀ d ∈ dc, d.given.card ≤ 1) (hb : HasFiniteBound dc [B]) :
    ∃ M, IsGreatest (primalValues dc [B]) M ∧ IsLeast (simpleFlowCosts dc B) M := by
  rw [← dualValues_eq_simpleFlowCosts dc B hs]
  exact bound_duality dc [B] hb

end Polymatroid
