/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.Bound
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
A reduction from reachability between proper four-colorings to the single-target
polymatroid bound. Near a common upper bound H, the marginal of one
extra variable can change only slightly in a recoloring. In the other direction,
a component of the recoloring graph gives a polymatroid attaining H.

For n vertices the construction uses 4n + 2 variables and 20n + 3 constraints.
Each bound can be computed by scanning vertices and conflicts (at most four
per edge plus one). H is polynomial in n, and the threshold H − 1/(4^n + 1)
has O(n) bits. Only the proof of the reverse implication uses reachability
to define a witness. The instance itself never enumerates colorings.

Lean verifies the equivalence and size bounds. The polynomial running time
and the PSPACE-hardness of the source problem are external to this proof.
See Bonsma and Cereceda, “Finding paths between graph colourings”, Theoretical
Computer Science 410 (2009), 5215–5226, doi 10.1016/j.tcs.2009.08.023.

Key declarations:

* `Polymatroid.Recoloring.graph`
* `Polymatroid.Recoloring.constraints`
* `Polymatroid.Recoloring.reduction`
-/

namespace Polymatroid.Recoloring

open Finset SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Proper four-colorings are adjacent when they differ at exactly one vertex. -/
@[expose] public def graph : SimpleGraph (G.Coloring (Fin 4)) where
  Adj a b := a ≠ b ∧ ∃ v, ∀ u, u ≠ v → a u = b u
  symm := by
    constructor
    rintro a b ⟨hne, v, h⟩
    exact ⟨hne.symm, v, fun u hu => (h u hu).symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- One variable per vertex and color, a forbidden variable w and a marker z. -/
public abbrev Ground (V : Type*) := (V × Fin 4) ⊕ Bool

private abbrev x (v : V) (i : Fin 4) : Ground V := .inl (v, i)
private abbrev w : Ground V := .inr false
private abbrev z : Ground V := .inr true

variable [DecidableEq V] [Fintype V] [DecidableRel G.Adj]

private def state (a : G.Coloring (Fin 4)) : Finset (Ground V) :=
  univ.image fun v => x v (a v)

private def covered (S : Finset (Ground V)) := univ.filter fun v => ∃ i, x v i ∈ S

private def conflicts : Finset (Finset (Ground V)) :=
  insert {w} ((univ.filter fun p : V × V × Fin 4 => G.Adj p.1 p.2.1).image
    fun p => {x p.1 p.2.2, x p.2.1 p.2.2})

private def bad (S : Finset (Ground V)) := (conflicts G).filter fun e => e ⊆ S

/- Counting ordered pairs of conflicts gives the square of the conflict count.
This supplies a unit of slack even if C and D contain different conflicts. -/
private def pairs (S : Finset (Ground V)) := bad G S ×ˢ bad G S

private def M := (conflicts G).card ^ 2 + 1

private def base (S : Finset (Ground V)) :=
  (S.erase z).card * M G + (covered S).card - (pairs G S).card

/-- The common integer upper bound H, attained when the colorings are disconnected. -/
public def ceiling := base G univ

private def B (v : V) (i : Fin 4) : Finset (Ground V) :=
  univ.filter fun p => p ≠ x v i ∧ ∀ u, G.Adj v u → p ≠ x u i

omit [DecidableRel G.Adj] in
private theorem mem_state (a : G.Coloring (Fin 4)) (v : V) (i : Fin 4) :
    x v i ∈ state G a ↔ a v = i := by
  simp [state, x]

private theorem mem_bad (S : Finset (Ground V)) (e : Finset (Ground V)) :
    e ∈ bad G S ↔ (e = {w} ∨ ∃ v u i, G.Adj v u ∧ {x v i, x u i} = e) ∧ e ⊆ S := by
  simp [bad, conflicts, eq_comm]

omit [DecidableRel G.Adj] in
private theorem state_full (a : G.Coloring (Fin 4)) : covered (state G a) = univ := by
  ext v
  simp [covered, mem_state]

private theorem state_clean (a : G.Coloring (Fin 4)) : bad G (state G a) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  rcases (mem_bad G _ _).mp he with ⟨rfl | ⟨v, u, i, hv, rfl⟩, hs⟩
  · have := hs (mem_singleton_self _)
    simp [state, x, w] at this
  · exact a.valid hv (((mem_state G a v i).mp (hs (by simp))).trans
      ((mem_state G a u i).mp (hs (by simp))).symm)

private theorem proper_choice {S : Finset (Ground V)} (hc : bad G S = ∅)
    (f : V → Fin 4) (hf : ∀ u, x u (f u) ∈ S) {v u : V} (hv : G.Adj v u) : f v ≠ f u := by
  intro heq
  have hmem : {x v (f v), x u (f v)} ∈ bad G S :=
    (mem_bad G _ _).mpr ⟨.inr ⟨v, u, _, hv, rfl⟩,
      insert_subset (hf v) (singleton_subset_iff.mpr (heq.symm ▸ hf u))⟩
  simp [hc] at hmem

/- All choices of one color per vertex in a conflict-free set are proper.
Changing the choices one at a time keeps them in the same component. -/
private theorem connected_inside {S : Finset (Ground V)} (hc : bad G S = ∅)
    (a b : G.Coloring (Fin 4)) (ha : state G a ⊆ S) (hb : state G b ⊆ S) :
    (graph G).Reachable a b := by
  suffices ∀ D : Finset V, ∀ c : G.Coloring (Fin 4), state G c ⊆ S →
      (∀ u ∉ D, c u = b u) → (graph G).Reachable c b from this univ a ha (by simp)
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro c _ he
    have : c = b := DFunLike.ext _ _ fun u => he u (notMem_empty _)
    exact this ▸ Reachable.refl _
  | @insert v D _ ih =>
    intro c hsub he
    let f (u : V) := if u = v then b u else c u
    have hf (u : V) : x u (f u) ∈ S := by
      unfold f
      split
      · exact hb ((mem_state G b _ _).mpr rfl)
      · exact hsub ((mem_state G c _ _).mpr rfl)
    let d : G.Coloring (Fin 4) := Coloring.mk f (proper_choice G hc f hf)
    have hd : state G d ⊆ S := by
      intro p hp
      obtain ⟨u, _, rfl⟩ := mem_image.mp hp
      exact hf u
    have hcd : (graph G).Reachable c d := by
      by_cases h : c = d
      · exact h ▸ Reachable.refl _
      · exact Adj.reachable (G := graph G) ⟨h, v, fun u hu => (ite_eq_right hu).symm⟩
    refine hcd.trans (ih d hd ?_)
    intro u hu
    change f u = b u
    by_cases h : u = v
    · exact ite_eq_left h
    · exact (ite_eq_right h).trans (he u (by simp [h, hu]))

------------------------------------------------------------
-- The integer part of the witness
------------------------------------------------------------

omit [DecidableRel G.Adj] in
private theorem covered_mono {C D : Finset (Ground V)} (h : C ⊆ D) :
    covered C ⊆ covered D := by
  intro v hv
  obtain ⟨hu, i, hi⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨hu, i, h hi⟩

private theorem bad_mono {C D : Finset (Ground V)} (h : C ⊆ D) :
    bad G C ⊆ bad G D :=
  fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans h⟩

private theorem pairs_le (S : Finset (Ground V)) : (pairs G S).card < M G := by
  rw [pairs, card_product, M, sq]
  have h := card_le_card (filter_subset (fun e => e ⊆ S) (conflicts G))
  exact Nat.lt_succ_of_le (Nat.mul_le_mul h h)

private theorem base_eq (S : Finset (Ground V)) :
    base G S + (pairs G S).card = (S.erase z).card * M G + (covered S).card := by
  apply Nat.sub_add_cancel
  by_cases he : S.erase z = ∅
  · have hb : bad G S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e h
      rcases (mem_bad G S e).mp h with ⟨rfl | ⟨v, u, i, _, rfl⟩, hs⟩
      · have : w ∈ S.erase z := mem_erase.mpr ⟨by simp [w, z], hs (by simp)⟩
        simp [he] at this
      · have : x v i ∈ S.erase z := mem_erase.mpr ⟨by simp [x, z], hs (by simp)⟩
        simp [he] at this
    simp [pairs, hb]
  · have h := Nat.mul_le_mul_right (M G) (show 1 ≤ (S.erase z).card from
      card_pos.mpr (ne_empty_iff_nonempty.mp he))
    rw [one_mul] at h
    exact (pairs_le G S).le.trans (h.trans (Nat.le_add_right _ _))

private theorem base_strict {C D : Finset (Ground V)} (h : C ⊆ D)
    (hs : C.erase z ⊂ D.erase z) : base G C < base G D := by
  have hm := Nat.mul_le_mul_right (M G) (Nat.succ_le_of_lt (card_lt_card hs))
  rw [Nat.succ_mul] at hm
  have hu := card_le_card (covered_mono h)
  have hc := base_eq G C
  have hd := base_eq G D
  have hp := pairs_le G D
  omega

private theorem bad_insert_z (S : Finset (Ground V)) : bad G (insert z S) = bad G S := by
  ext e
  rw [mem_bad, mem_bad]
  apply and_congr_right
  rintro (rfl | ⟨v, u, i, _, rfl⟩) <;> simp [insert_subset_iff, x, w, z]

private theorem insert_z (S : Finset (Ground V)) : base G (insert z S) = base G S := by
  have hc : covered (insert z S) = covered S := by ext; simp [covered, x, z]
  have hb := bad_insert_z G S
  simp [base, pairs, hb, hc]

private theorem base_mono {C D : Finset (Ground V)} (h : C ⊆ D) :
    base G C ≤ base G D := by
  rcases (erase_subset_erase z h).eq_or_ssubset with he | hs
  · have hi : insert z C = insert z D := by
      simpa using congrArg (insert z) he
    rw [← insert_z G C, hi, insert_z]
  · exact (base_strict G h hs).le

/- Equality in submodularity requires equality in both counting bounds.
The first tracks vertices covered by the intersection, and the second tracks
ordered pairs of conflicts contained in the union. -/
private theorem base_slack (C D : Finset (Ground V)) :
    base G (C ∪ D) + base G (C ∩ D) ≤ base G C + base G D ∧
    (base G (C ∪ D) + base G (C ∩ D) = base G C + base G D →
      covered C ∩ covered D = covered (C ∩ D) ∧
      pairs G (C ∪ D) = pairs G C ∪ pairs G D) := by
  have hc : covered (C ∪ D) = covered C ∪ covered D := by
    ext
    simp [covered, exists_or]
  have hi : covered (C ∩ D) ⊆ covered C ∩ covered D :=
    subset_inter (covered_mono inter_subset_left) (covered_mono inter_subset_right)
  have hp : pairs G (C ∩ D) = pairs G C ∩ pairs G D := by
    ext ⟨e, f⟩
    simp only [pairs, mem_product, bad, mem_filter, subset_inter_iff, mem_inter]
    tauto
  have hm {S T : Finset (Ground V)} (h : S ⊆ T) : pairs G S ⊆ pairs G T :=
    product_subset_product (bad_mono G h) (bad_mono G h)
  have hu : pairs G C ∪ pairs G D ⊆ pairs G (C ∪ D) :=
    union_subset (hm subset_union_left) (hm subset_union_right)
  have her : C.erase z ∩ D.erase z = (C ∩ D).erase z := by ext; simp; tauto
  have hcard := congrArg (· * M G) (card_union_add_card_inter (C.erase z) (D.erase z))
  rw [← erase_union_distrib, her, add_mul, add_mul] at hcard
  have h1 := base_eq G C
  have h2 := base_eq G D
  have h3 := base_eq G (C ∪ D)
  have h4 := base_eq G (C ∩ D)
  rw [hc] at h3
  rw [hp] at h4
  have h5 := card_union_add_card_inter (covered C) (covered D)
  have h6 := card_union_add_card_inter (pairs G C) (pairs G D)
  have h7 := card_le_card hi
  have h8 := card_le_card hu
  exact ⟨by omega, fun _ => ⟨(eq_of_subset_of_card_le hi (by omega)).symm,
    (eq_of_subset_of_card_le hu (by omega)).symm⟩⟩

------------------------------------------------------------
-- The marginal of z distinguishes recoloring components
------------------------------------------------------------

/- A set is blocked once it covers all vertices and either contains a conflict
or represents a coloring outside the starting component. The marginal of z
is zero on blocked sets and one elsewhere. -/
private def blocked (a : G.Coloring (Fin 4)) (S : Finset (Ground V)) : Prop :=
  covered S = univ ∧ (bad G S ≠ ∅ ∨
    ∃ b : G.Coloring (Fin 4), state G b ⊆ S ∧ ¬(graph G).Reachable a b)

private theorem blocked_mono (a : G.Coloring (Fin 4)) {C D : Finset (Ground V)}
    (h : C ⊆ D) (hc : blocked G a C) : blocked G a D := by
  refine ⟨eq_univ_of_forall (fun v => covered_mono h (hc.1.symm ▸ mem_univ v)), ?_⟩
  rcases hc.2 with hb | ⟨b, hs, hn⟩
  · exact .inl (ne_empty_iff_nonempty.mpr
      ((ne_empty_iff_nonempty.mp hb).mono (bad_mono G h)))
  · exact .inr ⟨b, hs.trans h, hn⟩

/- At zero slack two blocked sets must have a blocked intersection.
Otherwise the intersection is valid. At least one side has no conflict,
since two conflicts, one on each side, would give an extra ordered pair. -/
private theorem blocked_inter (a : G.Coloring (Fin 4)) {C D : Finset (Ground V)}
    (hc : blocked G a C) (hd : blocked G a D)
    (he : base G (C ∪ D) + base G (C ∩ D) = base G C + base G D) :
    blocked G a (C ∩ D) := by
  obtain ⟨hi, hu⟩ := (base_slack G C D).2 he
  have full : covered (C ∩ D) = univ := by rw [← hi, hc.1, hd.1, inter_self]
  refine ⟨full, or_iff_not_imp_left.mpr ?_⟩
  intro hn
  have clean := not_ne_iff.mp hn
  have hex (v : V) : ∃ i, x v i ∈ C ∩ D :=
    (mem_filter.mp (show v ∈ covered (C ∩ D) by rw [full]; exact mem_univ _)).2
  choose f hf using hex
  let b : G.Coloring (Fin 4) := Coloring.mk f (proper_choice G clean f hf)
  have hb : state G b ⊆ C ∩ D := by
    intro p hp
    obtain ⟨v, _, rfl⟩ := mem_image.mp hp
    exact hf v
  refine ⟨b, hb, fun hab => ?_⟩
  have conflict {S : Finset (Ground V)} (h : blocked G a S) (hs : C ∩ D ⊆ S) :
      (bad G S).Nonempty := by
    apply ne_empty_iff_nonempty.mp
    intro hzero
    obtain ⟨c, hsub, hnot⟩ := h.2.resolve_left (not_not.mpr hzero)
    exact hnot (hab.trans (connected_inside G hzero b c (hb.trans hs) hsub))
  obtain ⟨e, he⟩ := conflict hc inter_subset_left
  obtain ⟨f', hf'⟩ := conflict hd inter_subset_right
  have hp : (e, f') ∈ pairs G (C ∪ D) :=
    mem_product.mpr ⟨bad_mono G subset_union_left he, bad_mono G subset_union_right hf'⟩
  have hnot {r} (h : r ∈ bad G C) (h' : r ∈ bad G D) : False := by
    have : r ∈ bad G (C ∩ D) :=
      mem_filter.mpr ⟨(mem_filter.mp h).1, subset_inter (mem_filter.mp h).2 (mem_filter.mp h').2⟩
    simp [clean] at this
  rw [hu] at hp
  rcases mem_union.mp hp with h | h
  · exact hnot (mem_product.mp h).2 hf'
  · exact hnot he (mem_product.mp h).1

open scoped Classical in
private noncomputable def bonus (a : G.Coloring (Fin 4)) (S : Finset (Ground V)) : ℕ :=
  if z ∈ S ∧ ¬blocked G a S then 1 else 0

private theorem value_mono (a : G.Coloring (Fin 4)) {C D : Finset (Ground V)} (hs : C ⊆ D) :
    base G C + bonus G a C ≤ base G D + bonus G a D := by
  have hm := base_mono G hs
  unfold bonus
  split_ifs with hc hd
  · omega
  · have hlt : C.erase z ⊂ D.erase z := by
      refine ⟨erase_subset_erase z hs, fun h => ?_⟩
      have h' : D ⊆ C := by
        intro p hp
        by_cases he : p = z
        · exact he.symm ▸ hc.1
        · exact (mem_erase.mp (h (mem_erase.mpr ⟨he, hp⟩))).2
      exact hd ⟨hs hc.1, fun hb => hc.2 (blocked_mono G a h' hb)⟩
    exact base_strict G hs hlt |>.trans_le (Nat.le_add_right _ _)
  all_goals omega

/- A loss of one unit at the intersection can only hurt when both sides
are blocked. In that case blocked_inter rules out zero slack. -/
private theorem value_submodular (a : G.Coloring (Fin 4)) (C D : Finset (Ground V)) :
    base G (C ∪ D) + bonus G a (C ∪ D) + (base G (C ∩ D) + bonus G a (C ∩ D)) ≤
      base G C + bonus G a C + (base G D + bonus G a D) := by
  have hl := (base_slack G C D).1
  have hu : bonus G a (C ∪ D) ≤ bonus G a C + bonus G a D := by
    unfold bonus
    split_ifs with h h1 h2 <;> try omega
    rename_i hD
    rcases mem_union.mp h.1 with hm | hm
    · exact (h1 ⟨hm, fun b => h.2 (blocked_mono G a subset_union_left b)⟩).elim
    · exact (hD ⟨hm, fun b => h.2 (blocked_mono G a subset_union_right b)⟩).elim
  by_cases hi : z ∈ C ∩ D ∧ ¬blocked G a (C ∩ D)
  · have h1 : bonus G a (C ∩ D) = 1 := by simp [bonus, hi]
    have h2 : bonus G a (C ∪ D) ≤ bonus G a C := by
      have hm := (mem_inter.mp hi.1).1
      unfold bonus
      split_ifs with h hc <;> try omega
      exact (hc ⟨hm, fun b => h.2 (blocked_mono G a subset_union_left b)⟩).elim
    have h3 : bonus G a (C ∪ D) ≤ bonus G a D := by
      have hm := (mem_inter.mp hi.1).2
      unfold bonus
      split_ifs with h hd <;> try omega
      exact (hd ⟨hm, fun b => h.2 (blocked_mono G a subset_union_right b)⟩).elim
    by_cases hc : blocked G a C
    · by_cases hd : blocked G a D
      · have hne := lt_of_le_of_ne hl fun e => hi.2 (blocked_inter G a hc hd e)
        omega
      · have : bonus G a D = 1 := by simp [bonus, (mem_inter.mp hi.1).2, hd]
        omega
    · have : bonus G a C = 1 := by simp [bonus, (mem_inter.mp hi.1).1, hc]
      omega
  · have : bonus G a (C ∩ D) = 0 := by unfold bonus; exact ite_eq_right hi
    omega

private noncomputable def witness (a : G.Coloring (Fin 4)) : Polymatroid (Ground V) where
  toFun S := ↑(base G S + bonus G a S)
  map_empty := by simp [base, covered, bonus]
  mono _ _ h := Nat.cast_le.mpr (value_mono G a h)
  submodular C D := by
    rw [← Nat.cast_add, ← Nat.cast_add]
    exact Nat.cast_le.mpr (value_submodular G a C D)

------------------------------------------------------------
-- Marginals at the sets used in the constraints
------------------------------------------------------------

private theorem bonus_forbidden (a : G.Coloring (Fin 4)) {S : Finset (Ground V)}
    (hw : w ∈ S) (h : covered S = univ) : bonus G a S = 0 := by
  have hb : {w} ∈ bad G S := (mem_bad G _ _).mpr ⟨.inl rfl, singleton_subset_iff.mpr hw⟩
  have : blocked G a S := ⟨h, .inl (ne_empty_iff_nonempty.mpr ⟨_, hb⟩)⟩
  simp [bonus, this]

private theorem witness_univ (a : G.Coloring (Fin 4)) :
    witness G a univ = ceiling G := by
  have h : covered (univ : Finset (Ground V)) = univ := by ext; simp [covered]
  change ((base G univ + bonus G a univ : ℕ) : ℝ) = _
  rw [bonus_forbidden G a (mem_univ _) h, add_zero]
  rfl

omit [DecidableRel G.Adj] in
private theorem marker_out (a : G.Coloring (Fin 4)) : z ∉ state G a := by
  simp [state, x, z]

private theorem state_lt (a : G.Coloring (Fin 4)) : base G (state G a) < ceiling G := by
  apply base_strict G (subset_univ _)
  apply (ssubset_iff_of_subset (erase_subset_erase z (subset_univ _))).mpr
  exact ⟨w, by simp [w, z], by simp [state, x, w]⟩

private theorem witness_start (a : G.Coloring (Fin 4)) :
    witness G a (state G a) = base G (state G a) ∧
    witness G a (insert z (state G a)) = (base G (state G a) : ℝ) + 1 := by
  have hn : ¬blocked G a (insert z (state G a)) := by
    have hz : bad G (insert z (state G a)) = ∅ := by
      rw [bad_insert_z, state_clean]
    intro h
    obtain ⟨b, hs, hab⟩ := h.2.resolve_left (not_not.mpr hz)
    exact hab (connected_inside G hz a b (subset_insert _ _) hs)
  simp [witness, bonus, marker_out, hn, insert_z]

private theorem witness_end (a b : G.Coloring (Fin 4)) (hn : ¬(graph G).Reachable a b) :
    (witness G a).cond {z} (state G b) = 0 := by
  have h : blocked G a (insert z (state G b)) :=
    ⟨eq_univ_of_forall fun v => covered_mono (subset_insert _ _)
      ((state_full G b).symm ▸ mem_univ v), .inr ⟨b, subset_insert _ _, hn⟩⟩
  simp [cond, witness, bonus, marker_out, h, insert_z]

omit [DecidableRel G.Adj] in
private theorem covered_insert {S : Finset (Ground V)} {v : V} {j : Fin 4}
    (h : x v j ∈ S) (i : Fin 4) : covered (insert (x v i) S) = covered S := by
  refine Subset.antisymm ?_ (covered_mono (subset_insert _ _))
  intro u hu
  obtain ⟨hm, c, hc⟩ := mem_filter.mp hu
  rcases mem_insert.mp hc with he | he
  · have : u = v := (Prod.mk.inj (Sum.inl.inj he)).1
    subst u
    exact mem_filter.mpr ⟨hm, j, h⟩
  · exact mem_filter.mpr ⟨hm, c, he⟩

private theorem witness_old (a : G.Coloring (Fin 4)) (v : V) (i j : Fin 4) :
    (witness G a).cond {x v i} {x v j} ≤ M G := by
  let C : Finset (Ground V) := {x v j}
  let D := insert (x v i) C
  have hcard : (D.erase z).card ≤ (C.erase z).card + 1 := by
    rw [show D.erase z = insert (x v i) (C.erase z) from erase_insert_of_ne (by simp [x, z])]
    exact card_insert_le _ _
  have hm := Nat.mul_le_mul_right (M G) hcard
  rw [Nat.add_mul, one_mul] at hm
  have hc : covered D = covered C := covered_insert (mem_singleton_self _) i
  have hs : bad G C ⊆ bad G D := bad_mono G (subset_insert _ _)
  have hp : (pairs G C).card ≤ (pairs G D).card := card_le_card (product_subset_product hs hs)
  have h1 := base_eq G C
  have h2 := base_eq G D
  have hle : base G D ≤ M G + base G C := by rw [hc] at h2; omega
  have hd : bonus G a D = 0 := by simp [bonus, D, C, x, z]
  rw [cond, union_singleton]
  change (↑(base G D + bonus G a D) : ℝ) - ↑(base G C + bonus G a C) ≤ _
  rw [hd, sub_le_iff_le_add, ← Nat.cast_add, Nat.cast_le]
  omega

/- B already includes z. Each vertex has at least three colors in B,
and no neighbor of v has color i there. -/
private theorem full_B (v : V) (i : Fin 4) : covered (B G v i) = univ := by
  apply eq_univ_of_forall
  intro u
  obtain ⟨j, hj⟩ := exists_ne i
  exact mem_filter.mpr ⟨mem_univ _, j, by simp [B, x, hj]⟩

private theorem base_B (v : V) (i : Fin 4) :
    base G (insert (x v i) (B G v i)) = base G (B G v i) + M G := by
  let C := B G v i
  let D := insert (x v i) C
  have hs : C ⊆ D := subset_insert _ _
  have hbad : bad G D = bad G C := by
    refine Subset.antisymm ?_ (bad_mono G hs)
    intro e he
    rw [mem_bad] at he ⊢
    refine ⟨he.1, ?_⟩
    obtain ⟨rfl | ⟨u, r, j, hu, rfl⟩, h⟩ := he
    · simp [C, B, x, w]
    · have h1 := mem_insert.mp (h (mem_insert_self _ _))
      have h2 := mem_insert.mp (h (mem_insert_of_mem (mem_singleton_self _)))
      simp only [x, Sum.inl.injEq, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨rfl, rfl⟩ | h1
      · rcases h2 with ⟨rfl, _⟩ | h2
        · exact (hu.ne rfl).elim
        · exact ((mem_filter.mp h2).2.2 _ hu rfl).elim
      · rcases h2 with ⟨rfl, rfl⟩ | h2
        · exact ((mem_filter.mp h1).2.2 _ hu.symm rfl).elim
        · exact insert_subset h1 (singleton_subset_iff.mpr h2)
  have hc : covered D = covered C :=
    eq_of_subset_of_card_le (by rw [show covered C = univ from full_B G v i]; exact subset_univ _)
      (card_le_card (covered_mono hs))
  have hp : pairs G D = pairs G C := by rw [pairs, hbad, pairs]
  have hcard : (D.erase z).card = (C.erase z).card + 1 := by
    rw [show D.erase z = insert (x v i) (C.erase z) from erase_insert_of_ne (by simp [x, z]),
      card_insert_of_notMem (by simp [C, B])]
  have h1 := base_eq G C
  have h2 := base_eq G D
  rw [hc, hp, hcard, Nat.add_mul, one_mul] at h2
  change base G D = base G C + M G
  omega

------------------------------------------------------------
-- The single-target instance
------------------------------------------------------------

private def dc (S T : Finset (Ground V)) (k : ℕ) : DegreeConstraint (Ground V) :=
  ⟨⟨S, T⟩, k, Nat.cast_nonneg _⟩

private def rows (p : V × Fin 4) :=
  let v := p.1
  let i := p.2
  let C := B G v i
  [dc ∅ C (base G C),
   dc (insert (x v i) C) univ (ceiling G - base G (insert (x v i) C))] ++
   ((univ.erase i).sort (· ≤ ·)).map fun j => dc {x v j} {x v i} (M G)

/-- The degree constraints for start and end colorings a and b. For each possible
new color, two rows bound the terms on either side of its marginal at B, and
three rows bound its marginal given each possible old color. -/
public def build (a b : G.Coloring (Fin 4)) (colors : List (V × Fin 4)) :=
  [dc ∅ (state G a) (base G (state G a)),
   dc (insert z (state G a)) univ (ceiling G - (base G (state G a) + 1)),
   dc (state G b) {z} 0] ++ colors.flatMap (rows G)

/-- The instance with all vertex-color pairs enumerated once in arbitrary order. -/
public noncomputable def constraints (a b : G.Coloring (Fin 4)) :=
  build G a b univ.toList

/-- The number of degree constraints is linear in the number of vertices. -/
public theorem constraints_length (a b : G.Coloring (Fin 4)) :
    (constraints G a b).length = 20 * Fintype.card V + 3 := by
  simp [constraints, build, List.length_flatMap, rows, card_erase_of_mem, Fintype.card_prod]
  omega

/-- The threshold's integer part is polynomial in the vertex count. The bound
counts both orientations of each possible edge and includes the singleton conflict. -/
public theorem ceiling_le :
    ceiling G ≤ (Fintype.card V * 4 + 2) *
      ((Fintype.card V * (Fintype.card V * 4) + 1) ^ 2 + 1) + Fintype.card V := by
  have hc : (conflicts G).card ≤ Fintype.card V * (Fintype.card V * 4) + 1 := by
    unfold conflicts
    apply (card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply card_image_le.trans
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      (card_le_univ (univ.filter fun p : V × V × Fin 4 => G.Adj p.1 p.2.1))
  have he : ((univ : Finset (Ground V)).erase z).card ≤ Fintype.card V * 4 + 2 := by
    simp [Ground, Fintype.card_sum, Fintype.card_prod]
  exact (Nat.sub_le _ _).trans (Nat.add_le_add
    (Nat.mul_le_mul he (Nat.add_le_add_right (Nat.pow_le_pow_left hc 2) 1)) (card_le_univ _))

/-- Each constraint has a nonnegative integer bound at most H. -/
public theorem constraints_bounds (a b : G.Coloring (Fin 4)) (d : DegreeConstraint (Ground V))
    (hd : d ∈ constraints G a b) : ∃ k : ℕ, d.bound = k ∧ k ≤ ceiling G := by
  have hle (S : Finset (Ground V)) : base G S ≤ ceiling G := base_mono G (subset_univ _)
  simp only [constraints, build, rows, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with (rfl | rfl | rfl) | ⟨⟨v, i⟩, _, (rfl | rfl) | ⟨j, _, rfl⟩⟩
  · exact ⟨_, rfl, hle _⟩
  · exact ⟨_, rfl, Nat.sub_le _ _⟩
  · exact ⟨0, rfl, Nat.zero_le _⟩
  · exact ⟨_, rfl, hle _⟩
  · exact ⟨_, rfl, Nat.sub_le _ _⟩
  · have h := hle (insert (x v i) (B G v i))
    rw [base_B] at h
    exact ⟨M G, rfl, by omega⟩

private theorem feasible_iff (a b : G.Coloring (Fin 4)) (h : Polymatroid (Ground V)) :
    h.Satisfies (constraints G a b) ↔
      h (state G a) ≤ base G (state G a) ∧
      h.cond univ (insert z (state G a)) ≤ (ceiling G : ℝ) - (base G (state G a) + 1 : ℝ) ∧
      h.cond {z} (state G b) ≤ 0 ∧
      ∀ v i, h (B G v i) ≤ base G (B G v i) ∧
        h.cond univ (insert (x v i) (B G v i)) ≤
          (ceiling G : ℝ) - (base G (insert (x v i) (B G v i)) : ℝ) ∧
        ∀ j, j ≠ i → h.cond {x v i} {x v j} ≤ M G := by
  have hle (S : Finset (Ground V)) : base G S ≤ ceiling G := base_mono G (subset_univ _)
  simp only [Satisfies, constraints, build, List.mem_append, or_imp, forall_and, List.mem_flatMap,
    List.mem_map, forall_exists_index, and_imp, mem_toList, mem_univ, forall_const,
    List.mem_cons, List.not_mem_nil, rows, Prod.forall]
  simp [dc, cond_empty, and_assoc, Nat.cast_sub (state_lt G a), Nat.cast_sub (hle _)]

private theorem feasible (a b : G.Coloring (Fin 4)) (hn : ¬(graph G).Reachable a b) :
    (witness G a).Satisfies (constraints G a b) := by
  rw [feasible_iff]
  refine ⟨(witness_start G a).1.le, ?_, (witness_end G a b hn).le, fun v i => ?_⟩
  · simp [cond, witness_univ, (witness_start G a).2]
  · have hw : w ∈ B G v i := by simp [B, x, w]
    have hzero {S} (hs : B G v i ⊆ S) : witness G a S = base G S := by
      have hcov : covered S = univ := eq_univ_of_forall fun u =>
        covered_mono hs ((full_B G v i).symm ▸ mem_univ u)
      simp [witness, bonus_forbidden G a (hs hw) hcov]
    refine ⟨(hzero (Subset.refl _)).le, ?_, fun j _ => witness_old G a v i j⟩
    simp [cond, witness_univ, hzero (subset_insert (x v i) _)]

------------------------------------------------------------
-- Following a path
------------------------------------------------------------

/-- On a nonempty graph every feasible polymatroid has value at most H.
Take any one change of color and use the three bounds associated to it. -/
public theorem ceiling_upper [Nonempty V] (a b : G.Coloring (Fin 4))
    (h : Polymatroid (Ground V)) (hf : h.Satisfies (constraints G a b)) :
    h univ ≤ ceiling G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  obtain ⟨hB, hr, ho⟩ := ((feasible_iff G a b h).mp hf).2.2.2 v 0
  have hm : x v 1 ∈ B G v 0 := by simp [B, x]
  have hc := (h.cond_anti_mono {x v 0} (singleton_subset_iff.mpr hm)).trans (ho 1 (by decide))
  rw [cond, union_singleton] at hc
  rw [cond, union_eq_right.mpr (subset_univ _), base_B, Nat.cast_add] at hr
  linarith

/- Add the new color, then delete the old color. The old singleton lies
inside the starting state, which in turn lies inside B for the new color.
The constraints at those two extremes bound the drop in the marginal of z. -/
private theorem step_drop (a b : G.Coloring (Fin 4)) (h : Polymatroid (Ground V))
    (hf : h.Satisfies (constraints G a b)) {c d : G.Coloring (Fin 4)}
    (hadj : (graph G).Adj c d) :
    h.cond {z} (state G c) - h.cond {z} (state G d) ≤ (ceiling G : ℝ) - h univ := by
  obtain ⟨hne, v, he⟩ := hadj
  have hv : c v ≠ d v := by
    intro hh
    apply hne
    exact DFunLike.ext _ _ fun u => by
      by_cases hu : u = v
      · exact hu.symm ▸ hh
      · exact he u hu
  let i := d v
  let S := state G c
  have hc : S ⊆ B G v i := by
    intro p hp
    obtain ⟨u, _, rfl⟩ := mem_image.mp hp
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro hxu
      obtain ⟨rfl, hi⟩ := Prod.mk.inj (Sum.inl.inj hxu)
      exact hv hi
    · intro r hr hxr
      obtain ⟨rfl, hi⟩ := Prod.mk.inj (Sum.inl.inj hxr)
      exact d.valid hr (hi.symm.trans (he _ hr.ne.symm))
  have hz : insert z S ⊆ B G v i := insert_subset (by simp [B, z, x]) hc
  have hd : state G d ⊆ insert (x v i) S := by
    intro p hp
    obtain ⟨u, _, rfl⟩ := mem_image.mp hp
    by_cases hu : u = v
    · subst u
      exact mem_insert_self _ _
    · exact mem_insert_of_mem ((mem_state G c _ _).mpr (he u hu))
  obtain ⟨hB, hrest, hold⟩ := ((feasible_iff G a b h).mp hf).2.2.2 v i
  have hlow : (M G : ℝ) - ((ceiling G : ℝ) - h univ) ≤ h.cond {x v i} (B G v i) := by
    rw [cond, union_singleton]
    rw [cond, union_eq_right.mpr (subset_univ _), base_B, Nat.cast_add] at hrest
    linarith
  have h1 := hlow.trans (h.cond_anti_mono _ hz)
  have h2 : h.cond {x v i} S ≤ M G :=
    (h.cond_anti_mono _ (singleton_subset_iff.mpr ((mem_state G c v _).mpr rfl))).trans
      (hold _ hv)
  have h3 := h.cond_anti_mono {z} hd
  change h.cond {z} S - _ ≤ _
  rw [cond, union_singleton] at h1 h2
  simp only [cond, union_singleton] at h3 ⊢
  rw [insert_comm] at h1
  linarith

private theorem path_drop (a b : G.Coloring (Fin 4)) (h : Polymatroid (Ground V))
    (hf : h.Satisfies (constraints G a b)) {c d : G.Coloring (Fin 4)}
    (p : (graph G).Walk c d) :
    h.cond {z} (state G c) - h.cond {z} (state G d) ≤
      p.length * ((ceiling G : ℝ) - h univ) := by
  induction p with
  | nil => simp
  | cons hadj p ih =>
    rw [Walk.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith [step_drop G a b h hf hadj]

omit [DecidableRel G.Adj] [DecidableEq V] in
private theorem short_path {a b : G.Coloring (Fin 4)} (hr : (graph G).Reachable a b) :
    ∃ p : (graph G).Walk a b, p.length ≤ 4 ^ Fintype.card V := by
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hi : Function.Injective (fun c : G.Coloring (Fin 4) => (c : V → Fin 4)) :=
    DFunLike.coe_injective
  have hcard := Nat.card_le_card_of_injective _ hi
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := V),
    Nat.card_eq_fintype_card (α := Fin 4), Fintype.card_fin] at hcard
  exact ⟨p, hp.length_lt_natCard.le.trans hcard⟩

/-- If the end coloring is reachable, summing the changes of the marginal of z
over a simple recoloring path forces a gap of at least `1 / (4^n + 1)` below H. -/
public theorem reachable_upper (a b : G.Coloring (Fin 4)) (hr : (graph G).Reachable a b)
    (h : Polymatroid (Ground V)) (hf : h.Satisfies (constraints G a b)) :
    h univ ≤ (ceiling G : ℝ) - 1 / (4 ^ Fintype.card V + 1) := by
  obtain ⟨p, hp⟩ := short_path G hr
  have hd := path_drop G a b h hf p
  obtain ⟨hstart, hrest, hend, _⟩ := (feasible_iff G a b h).mp hf
  rw [cond, union_eq_right.mpr (subset_univ _)] at hrest
  have hlo : 1 ≤ ((ceiling G : ℝ) - h univ) * (p.length + 1 : ℝ) := by
    rw [cond, union_singleton] at hd
    linarith
  have hgap : 0 ≤ (ceiling G : ℝ) - h univ := by
    exact nonneg_of_mul_nonneg_left (zero_le_one.trans hlo) (by positivity)
  have hlen : (p.length : ℝ) ≤ 4 ^ Fintype.card V := by exact_mod_cast hp
  rw [le_sub_comm, div_le_iff₀ (by positivity)]
  exact hlo.trans (mul_le_mul_of_nonneg_left (add_le_add_left hlen _) hgap)

/-- In the absence of a path the component indicator yields a feasible polymatroid
whose value on the whole ground set is H. -/
public theorem unreachable_attains (a b : G.Coloring (Fin 4))
    (hn : ¬(graph G).Reachable a b) :
    (ceiling G : ℝ) ∈ primalValues (constraints G a b) [univ] := by
  refine ⟨witness G a, feasible G a b hn, fun S hS => ?_⟩
  rw [List.mem_singleton.mp hS, witness_univ]

/-- A proper four-coloring a can be changed into b by recoloring one vertex at a
time exactly when the constructed single-target bound is at most H − 1/(4^n + 1). -/
public theorem reduction (a b : G.Coloring (Fin 4)) :
    (graph G).Reachable a b ↔
      (ceiling G : ℝ) - 1 / (4 ^ Fintype.card V + 1) ∈
        upperBounds (primalValues (constraints G a b) [univ]) := by
  constructor
  · rintro hr _ ⟨h, hf, ht⟩
    exact (ht _ (by simp)).trans (reachable_upper G a b hr h hf)
  · intro hu
    by_contra hn
    have hle := hu (unreachable_attains G a b hn)
    exact (sub_lt_self _ (by positivity)).not_ge hle

/-- Any list covering all vertex-color pairs gives the same reduction.
The list may be supplied in the input order, with repetitions. -/
public theorem build_reduction (a b : G.Coloring (Fin 4)) (colors : List (V × Fin 4))
    (hall : ∀ p, p ∈ colors) :
    (graph G).Reachable a b ↔
      (ceiling G : ℝ) - 1 / (4 ^ Fintype.card V + 1) ∈
        upperBounds (primalValues (build G a b colors) [univ]) := by
  have hm (d) : d ∈ build G a b colors ↔ d ∈ constraints G a b := by
    simp only [constraints, build, List.mem_append, List.mem_flatMap, mem_toList, mem_univ, hall]
  simp only [reduction G a b, primalValues, Satisfies, hm]

end Polymatroid.Recoloring
