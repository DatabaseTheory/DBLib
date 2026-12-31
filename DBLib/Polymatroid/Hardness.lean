/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.Bound
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Finset.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A reduction from Independent Set to deciding an upper bound on the polymatroid
bound. The variables represent the vertices and edges of a simple graph, plus
three auxiliary variables. An independent set gives an upper bound by
submodularity. A polymatroid counting incidences attains the best such bound.

Key declarations:

* `Polymatroid.IndependentSet.constraints`
* `Polymatroid.IndependentSet.optimum`
* `Polymatroid.IndependentSet.reduction`
-/

namespace Polymatroid.IndependentSet

open Finset

variable {V : Type*} (G : SimpleGraph V)

/-- The variables for a graph, with 0, 1 and 2 denoting a, b and z. -/
public abbrev Ground := V ⊕ G.edgeSet ⊕ Fin 3

variable [DecidableEq V] [Fintype V] [DecidableRel G.Adj]

private def inc (v : V) : Finset G.edgeSet := univ.filter fun e => v ∈ e.val

private def touch (S : Finset V) := S.biUnion (inc G)

private def deg (S : Finset V) := ∑ v ∈ S, G.degree v

private abbrev m := Fintype.card G.edgeSet

private abbrev D := Fintype.card V + 2 * m G

omit [DecidableEq V] in
private theorem deg_all : deg G univ = 2 * m G := by
  rw [deg, G.sum_degrees_eq_twice_card_edges]
  simp [SimpleGraph.edgeFinset, m]

private theorem inc_card (v : V) : (inc G v).card = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree]
  refine card_bij (fun e _ => e.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
  · intro e he
    exact SimpleGraph.mem_incidenceFinset.mpr (G.edge_mem_incidenceSet_iff.mpr
      (mem_filter.mp he).2)
  · intro e he
    let f : G.edgeSet := ⟨e, SimpleGraph.mem_edgeFinset.mp (G.incidenceFinset_subset v he)⟩
    exact ⟨f, mem_filter.mpr ⟨mem_univ _, G.edge_mem_incidenceSet_iff.mp
      (SimpleGraph.mem_incidenceFinset.mp he)⟩, rfl⟩

private theorem touch_le (S : Finset V) : (touch G S).card ≤ deg G S := by
  unfold touch
  apply card_biUnion_le.trans
  simp [inc_card, deg]

private theorem touch_eq {S : Finset V} (hs : G.IsIndepSet S) :
    (touch G S).card = deg G S := by
  have hd : (S : Set V).PairwiseDisjoint (inc G) := by
    intro v hv w hw hne
    refine Finset.disjoint_left.mpr fun e he hf => hs hv hw hne ?_
    exact G.adj_of_mem_incidenceSet hne
      (G.edge_mem_incidenceSet_iff.mpr (mem_filter.mp he).2)
      (G.edge_mem_incidenceSet_iff.mpr (mem_filter.mp hf).2)
  simp [touch, card_biUnion hd, inc_card, deg]

/- If S contains an edge, deleting one endpoint loses strictly fewer
covered edges than its degree. Repeat until the set is independent. -/
private theorem overlap (S : Finset V) :
    S.card + (touch G S).card ≤ G.indepNum + deg G S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : G.IsIndepSet S
    · rw [touch_eq G hs]
      exact Nat.add_le_add_right hs.card_le_indepNum _
    rw [SimpleGraph.isIndepSet_iff, Set.Pairwise] at hs
    push Not at hs
    obtain ⟨v, hv, w, hw, hne, hadj⟩ := hs
    let T := S.erase v
    have ht := ih T (erase_ssubset hv)
    let e : G.edgeSet := ⟨s(v, w), hadj⟩
    have he : e ∈ inc G v ∩ touch G T := by
      refine mem_inter.mpr ⟨?_, mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hne.symm, hw⟩, ?_⟩⟩ <;>
        simp [inc, e]
    have hi := card_pos.mpr ⟨e, he⟩
    have hc := card_union_add_card_inter (inc G v) (touch G T)
    rw [inc_card] at hc
    have hnot : v ∉ T := notMem_erase _ _
    have hS : S = insert v T := (insert_erase hv).symm
    rw [hS, card_insert_of_notMem hnot, show touch G (insert v T) = inc G v ∪ touch G T from
      biUnion_insert, show deg G (insert v T) = G.degree v + deg G T from sum_insert hnot]
    omega

------------------------------------------------------------
-- The instance
------------------------------------------------------------

private def pack (S : Finset V) (Q : Finset G.edgeSet) (R : Finset (Fin 3)) :
    Finset (Ground G) := S.disjSum (Q.disjSum R)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem pack_union (S T : Finset V) (Q P : Finset G.edgeSet) (R L : Finset (Fin 3)) :
    pack G S Q R ∪ pack G T P L = pack G (S ∪ T) (Q ∪ P) (R ∪ L) := by
  ext (v | e | r) <;> simp [pack]

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
private theorem pack_mono {S T : Finset V} {Q P : Finset G.edgeSet} {R L : Finset (Fin 3)}
    (hs : S ⊆ T) (hq : Q ⊆ P) (hr : R ⊆ L) : pack G S Q R ⊆ pack G T P L :=
  disjSum_mono hs (disjSum_mono hq hr)

private def dc (X Y : Finset (Ground G)) (c : ℕ) : DegreeConstraint (Ground G) :=
  ⟨⟨X, Y⟩, c, Nat.cast_nonneg _⟩

private def vertexRows (v : V) :=
  let y := pack G {v} ∅ ∅
  [dc G ∅ y (G.degree v + 1), dc G (pack G ∅ ∅ {0, 2}) y (G.degree v),
   dc G (pack G ∅ ∅ {1, 2}) y (G.degree v),
   dc G (pack G {v} ∅ {0, 1}) (pack G ∅ (inc G v) ∅) 0]

/-- The instance uses only the graph's degrees and incidences. One zero bound
per vertex enforces all dependencies from a, b and that vertex to its incident edges. -/
public def build (vertices : List V) (edges : List G.edgeSet) :
    List (DegreeConstraint (Ground G)) :=
  [dc G ∅ (pack G ∅ ∅ {0, 2}) (2 * D G), dc G ∅ (pack G ∅ ∅ {1, 2}) (2 * D G),
   dc G (pack G univ ∅ {2}) univ (D G + m G), dc G (pack G ∅ univ {0, 1}) univ 0] ++
  vertices.flatMap (vertexRows G) ++
  edges.map (fun e => dc G ∅ (pack G ∅ {e} ∅) 1)

/-- The constraints with the vertices and edges enumerated in arbitrary order. -/
public noncomputable def constraints := build G univ.toList univ.toList

/-- The number of constraints is linear in the numbers of vertices and edges. -/
public theorem constraints_length :
    (constraints G).length = 4 + 4 * Fintype.card V + Fintype.card G.edgeSet := by
  simp [constraints, build, List.length_flatMap, vertexRows, Nat.mul_comm]
  omega

/-- Every right-hand side is an integer at most four times the ground set size. -/
public theorem constraints_bounds (d : DegreeConstraint (Ground G)) (hd : d ∈ constraints G) :
    ∃ c : ℕ, d.bound = c ∧ c ≤ 4 * Fintype.card (Ground G) := by
  have hsize : Fintype.card (Ground G) = Fintype.card V + (m G + 3) := by
    simp only [Ground, Fintype.card_sum, Fintype.card_fin, m]
  have hdv (v : V) : G.degree v ≤ m G := by
    rw [← inc_card]
    exact card_le_univ _
  rw [hsize]
  simp only [constraints, build, List.mem_append, List.mem_flatMap, List.mem_map,
    vertexRows, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with ((rfl | rfl | rfl | rfl) | ⟨v, _, rfl | rfl | rfl | rfl⟩) | ⟨e, _, rfl⟩
  all_goals
    simp only [dc, D]
    refine ⟨_, rfl, ?_⟩
    first | omega | have := hdv v; omega

private theorem feasible_iff (h : Polymatroid (Ground G)) :
    h.Satisfies (constraints G) ↔
    h (pack G ∅ ∅ {0, 2}) ≤ 2 * (D G : ℝ) ∧
    h (pack G ∅ ∅ {1, 2}) ≤ 2 * (D G : ℝ) ∧
    h.cond univ (pack G univ ∅ {2}) ≤ (D G : ℝ) + m G ∧
    h.cond univ (pack G ∅ univ {0, 1}) ≤ 0 ∧
    (∀ v, h (pack G {v} ∅ ∅) ≤ (G.degree v : ℝ) + 1 ∧
      h.cond (pack G {v} ∅ ∅) (pack G ∅ ∅ {0, 2}) ≤ G.degree v ∧
      h.cond (pack G {v} ∅ ∅) (pack G ∅ ∅ {1, 2}) ≤ G.degree v ∧
      h.cond (pack G ∅ (inc G v) ∅) (pack G {v} ∅ {0, 1}) ≤ 0) ∧
    (∀ e, h (pack G ∅ {e} ∅) ≤ 1) := by
  simp only [Satisfies, constraints, build, List.mem_append, or_imp, forall_and,
    List.mem_flatMap, List.mem_map, forall_exists_index, and_imp, Finset.mem_toList,
    Finset.mem_univ, forall_const, List.mem_cons, List.not_mem_nil, vertexRows]
  simp [dc, cond_empty, and_assoc]

------------------------------------------------------------
-- Upper bound
------------------------------------------------------------

private theorem extend {U ι : Type*} [DecidableEq U]
    (h : Polymatroid U) (X Z : Finset U) (S : Finset ι) (f : ι → Finset U)
    (b : ι → ℝ) (cover : ∀ x ∈ Z, x ∉ X → ∃ i ∈ S, x ∈ f i)
    (cost : ∀ i ∈ S, h.cond (f i) X ≤ b i) :
    h Z ≤ h X + ∑ i ∈ S, b i := by
  classical
  have hs : Z ⊆ X ∪ S.biUnion f := by
    intro x hx
    by_cases he : x ∈ X
    · exact mem_union_left _ he
    · exact mem_union_right _ (mem_biUnion.mpr (cover x hx he))
  apply (h.mono hs).trans
  clear hs cover
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [biUnion_insert, union_comm (f i), ← union_assoc, ← h.composition, sum_insert hi]
    have h1 := ih (fun j hj => cost j (mem_insert_of_mem hj))
    have h2 := (h.cond_anti_mono (f i) (subset_union_left (s₁ := X) (s₂ := S.biUnion f))).trans
      (cost i (mem_insert_self _ _))
    linarith

private theorem upper (h : Polymatroid (Ground G)) (hh : h.Satisfies (constraints G)) :
    h univ ≤ 3 * (D G : ℝ) + m G - G.indepNum / 2 := by
  obtain ⟨ha, hb, hz, he, hv, hw⟩ := (feasible_iff G h).mp hh
  obtain ⟨S, hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  let A := pack G S ∅ {0, 2}
  let B := pack G S ∅ {1, 2}
  let Z := pack G S ∅ {2}
  have side (R : Finset (Fin 3)) (hr : h (pack G ∅ ∅ R) ≤ 2 * (D G : ℝ))
      (hc : ∀ v, h.cond (pack G {v} ∅ ∅) (pack G ∅ ∅ R) ≤ G.degree v) :
      h (pack G S ∅ R) ≤ 2 * (D G : ℝ) + deg G S := by
    refine (extend h _ _ S (fun v => pack G {v} ∅ ∅) (fun v => (G.degree v : ℝ))
      ?_ (fun v _ => hc v)).trans (add_le_add hr ?_)
    · rintro (v | e | r) <;> simp [pack]
    · simp [deg]
  have hA : h A ≤ _ := side _ ha (fun v => (hv v).2.1)
  have hB : h B ≤ _ := side _ hb (fun v => (hv v).2.2.1)
  have hZ : h Z ≤ h (A ∩ B) := by
    apply h.mono
    exact subset_inter (pack_mono G Subset.rfl Subset.rfl (by decide))
      (pack_mono G Subset.rfl Subset.rfl (by decide))
  -- Complete the intersection by the missing vertices.
  have hzv := extend h Z (pack G univ ∅ {2}) (univ \ S)
    (fun v => pack G {v} ∅ ∅) (fun v => (G.degree v : ℝ) + 1)
    (by rintro (v | e | r) <;> simp [Z, pack])
    (fun v _ => (h.cond_le _ _).trans (hv v).1)
  rw [sum_sdiff_eq_sub (subset_univ S)] at hzv
  have hd (T : Finset V) : ∑ v ∈ T, ((G.degree v : ℝ) + 1) = (deg G T : ℝ) + T.card := by
    simp [sum_add_distrib, deg]
  rw [hd, hd, deg_all, card_univ, hs.card_eq] at hzv
  -- Edges incident to S are free once both a and b are present.
  have hcost (e : G.edgeSet) : h.cond (pack G ∅ {e} ∅) (A ∪ B) ≤
      if e ∉ touch G S then (1 : ℝ) else 0 := by
    split
    · exact (h.cond_le _ _).trans (hw e)
    · rename_i hn
      obtain ⟨v, hvS, hve⟩ := mem_biUnion.mp (of_not_not hn : e ∈ S.biUnion (inc G))
      have hsub : pack G {v} ∅ {0, 1} ⊆ A ∪ B := by
        unfold A B
        rw [pack_union, union_self]
        exact pack_mono G (singleton_subset_iff.mpr hvS) (empty_subset _) (by decide)
      apply (h.cond_anti_mono _ hsub).trans
      apply le_trans _ (hv v).2.2.2
      unfold cond
      exact sub_le_sub (h.mono (union_subset_union Subset.rfl
        (pack_mono G Subset.rfl (singleton_subset_iff.mpr hve) Subset.rfl))) le_rfl
  have hab := extend h (A ∪ B) (pack G ∅ univ {0, 1}) univ
    (fun e => pack G ∅ {e} ∅) (fun e => if e ∉ touch G S then (1 : ℝ) else 0)
    (by rintro (v | e | r) <;> simp [A, B, pack]; grind) (fun e _ => hcost e)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one,
    show univ.filter (fun e => e ∉ touch G S) = univ \ touch G S by ext; simp,
    card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub (card_le_univ _),
    touch_eq G hs.isIndepSet] at hab
  rw [cond, union_eq_right.mpr (subset_univ _)] at hz he
  change h (pack G ∅ univ {0, 1}) ≤ h (A ∪ B) + ((m G : ℝ) - deg G S) at hab
  have hD : (D G : ℝ) = Fintype.card V + 2 * (m G : ℝ) := by simp [D]
  push_cast at hzv
  linarith [h.submodular A B]

------------------------------------------------------------
-- Building the extremal polymatroid
------------------------------------------------------------

section

variable {U : Type*} [DecidableEq U]

private def Good (f : Finset U → ℝ) : Prop :=
  Monotone f ∧ ∀ X Y, f (X ∪ Y) + f (X ∩ Y) ≤ f X + f Y

private def switch (a : U) (f g : Finset U → ℝ) (X : Finset U) :=
  if a ∈ X then g X else f X

/- Switch from f to g at a. A nonnegative, decreasing gain preserves
monotonicity and submodularity, even if the two functions are not normalized. -/
private theorem good_switch {f g : Finset U → ℝ} (a : U) (hf : Good f) (hg : Good g)
    (hle : ∀ X, f X ≤ g X) (hd : Antitone fun X => g X - f X) :
    Good (switch a f g) := by
  constructor
  · intro X Y h
    by_cases ha : a ∈ X
    · simpa only [switch, ha, h ha, ite_true] using hg.1 h
    · unfold switch
      rw [ite_eq_right ha]
      split
      · exact (hf.1 h).trans (hle Y)
      · exact hf.1 h
  · intro X Y
    by_cases hx : a ∈ X <;> by_cases hy : a ∈ Y <;>
      simp only [switch, mem_union, mem_inter, hx, hy, or_self, and_self, or_true, true_or,
        and_false, false_and, ite_true, ite_false]
    · exact hg.2 X Y
    · linarith only [hf.2 X Y, hd (subset_union_left (s₁ := X) (s₂ := Y))]
    · linarith only [hf.2 X Y, hd (subset_union_right (s₁ := X) (s₂ := Y))]
    · exact hf.2 X Y

/- Switching twice uses three rows. The gain of the second switch must
also be no larger than that of the first at the same set. -/
private theorem good_three {f g k : Finset U → ℝ} (a b : U)
    (hf : Good f) (hg : Good g) (hk : Good k)
    (hfg : ∀ X, f X ≤ g X) (hgk : ∀ X, g X ≤ k X)
    (hd : Antitone fun X => g X - f X) (he : Antitone fun X => k X - g X)
    (hgap : ∀ X, k X - g X ≤ g X - f X) :
    Good (switch a (switch b f g) (switch b g k)) := by
  refine good_switch a (good_switch b hf hg hfg hd) (good_switch b hg hk hgk he) ?_ ?_
  · intro X
    unfold switch
    split
    · exact hgk X
    · exact hfg X
  · intro X Y h
    unfold switch
    by_cases hx : b ∈ X
    · simpa only [hx, h hx, ite_true] using he h
    · simp only [hx, ite_false]
      split
      · exact (hgap Y).trans (hd h)
      · exact hd h

end

private def covered (X : Finset (Ground G)) := touch G X.toLeft ∪ X.toRight.toLeft

private def total (X : Finset (Ground G)) : ℝ :=
  (deg G X.toLeft : ℝ) + X.toRight.toLeft.card

private theorem covered_mono : Monotone (covered G) := by
  intro X Y h
  exact union_subset_union (biUnion_subset_biUnion_of_subset_left _ (toLeft_subset_toLeft h))
    (toLeft_subset_toLeft (toRight_subset_toRight h))

private theorem covered_union (X Y : Finset (Ground G)) :
    covered G (X ∪ Y) = covered G X ∪ covered G Y := by
  simp only [covered, touch, toLeft_union, toRight_union, union_biUnion]
  ac_rfl

private theorem covered_good : Good fun X => ((covered G X).card : ℝ) := by
  refine ⟨fun _ _ h => Nat.cast_le.mpr (card_le_card (covered_mono G h)), ?_⟩
  intro X Y
  have h : covered G (X ∩ Y) ⊆ covered G X ∩ covered G Y :=
    subset_inter (covered_mono G inter_subset_left) (covered_mono G inter_subset_right)
  simp only [covered_union]
  exact_mod_cast (Nat.add_le_add_left (card_le_card h) _).trans_eq
    (card_union_add_card_inter (covered G X) (covered G Y))

private theorem total_good : Good (total G) := by
  constructor
  · intro X Y h
    apply add_le_add
    · exact Nat.cast_le.mpr (sum_le_sum_of_subset (toLeft_subset_toLeft h))
    · exact Nat.cast_le.mpr (card_le_card (toLeft_subset_toLeft (toRight_subset_toRight h)))
  · intro X Y
    simp only [total, toLeft_union, toRight_union, toLeft_inter, toRight_inter]
    have he : deg G (X.toLeft ∪ Y.toLeft) + deg G (X.toLeft ∩ Y.toLeft) =
        deg G X.toLeft + deg G Y.toLeft := sum_union_inter
    have hc := card_union_add_card_inter X.toRight.toLeft Y.toRight.toLeft
    norm_cast
    omega

/- The number of newly covered edges is bounded by the new incidences. -/
private theorem covered_increment {X Y : Finset (Ground G)} (h : X ⊆ Y) :
    ((covered G Y).card : ℝ) ≤ (covered G X).card + (total G Y - total G X) := by
  have he : covered G Y = covered G (Y \ X) ∪ covered G X := by
    rw [← covered_union, sdiff_union_of_subset h]
  have hc := card_union_le (covered G (Y \ X)) (covered G X)
  rw [← he] at hc
  have hu : (covered G (Y \ X)).card ≤ deg G (Y \ X).toLeft + (Y \ X).toRight.toLeft.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (touch_le G _) _)
  have hd : deg G (Y \ X).toLeft + deg G X.toLeft = deg G Y.toLeft := by
    rw [toLeft_sdiff]
    exact sum_sdiff (toLeft_subset_toLeft h)
  have hq : (Y \ X).toRight.toLeft.card + X.toRight.toLeft.card = Y.toRight.toLeft.card := by
    rw [toRight_sdiff, toLeft_sdiff]
    exact card_sdiff_add_card_eq_card (toLeft_subset_toLeft (toRight_subset_toRight h))
  unfold total
  rw [← add_sub_assoc, le_sub_iff_add_le]
  norm_cast
  omega

noncomputable section

private def flag (r : Fin 3) : Ground G := .inr (.inr r)

private def extra (X : Finset (Ground G)) : ℝ :=
  (X.toLeft.card : ℝ) + if flag G 2 ∈ X then (D G : ℝ) - G.indepNum / 2 else 0

private def first (X : Finset (Ground G)) : ℝ := total G X + extra G X

private def middle (X : Finset (Ground G)) : ℝ := 2 * (D G : ℝ) + total G X

private def lastRow (X : Finset (Ground G)) : ℝ :=
  3 * (D G : ℝ) - G.indepNum / 2 + (covered G X).card

private def value := switch (flag G 0) (switch (flag G 1) (first G) (middle G))
  (switch (flag G 1) (middle G) (lastRow G))

private theorem value_good : Good (value G) := by
  obtain ⟨S, hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  have hα : (G.indepNum : ℝ) ≤ Fintype.card V := by
    rw [← hs.card_eq]
    exact Nat.cast_le.mpr (card_le_univ S)
  have hD : (D G : ℝ) = Fintype.card V + 2 * (m G : ℝ) := by simp [D]
  have hm : (0 : ℝ) ≤ m G := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ G.indepNum := Nat.cast_nonneg _
  have hpos : 0 ≤ (D G : ℝ) - G.indepNum / 2 := by linarith
  have hExtra : Good (extra G) := by
    constructor
    · intro X Y h
      apply add_le_add (Nat.cast_le.mpr (card_le_card (toLeft_subset_toLeft h)))
      by_cases hx : flag G 2 ∈ X
      · simp [hx, h hx]
      · simp only [hx, ite_false]
        split <;> first | exact hpos | exact le_rfl
    · intro X Y
      have hc : ((X.toLeft ∪ Y.toLeft).card : ℝ) + (X.toLeft ∩ Y.toLeft).card =
          (X.toLeft.card : ℝ) + Y.toLeft.card := by
        exact_mod_cast card_union_add_card_inter _ _
      simp only [extra, toLeft_union, toLeft_inter, mem_union, mem_inter]
      by_cases hx : flag G 2 ∈ X <;> by_cases hy : flag G 2 ∈ Y <;>
        simp [hx, hy] <;> linarith only [hc]
  have hExtraLe (X : Finset (Ground G)) :
      extra G X ≤ (X.toLeft.card : ℝ) + ((D G : ℝ) - G.indepNum / 2) := by
    unfold extra
    split <;> linarith only [hpos]
  have hT := total_good G
  have hC := covered_good G
  refine good_three _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine ⟨fun _ _ h => add_le_add (hT.1 h) (hExtra.1 h), fun X Y => ?_⟩
    unfold first
    linarith only [hT.2 X Y, hExtra.2 X Y]
  · refine ⟨fun _ _ h => add_le_add le_rfl (hT.1 h), fun X Y => ?_⟩
    unfold middle
    linarith only [hT.2 X Y]
  · refine ⟨fun _ _ h => add_le_add le_rfl (hC.1 h), fun X Y => ?_⟩
    unfold lastRow
    linarith only [hC.2 X Y]
  · intro X
    have hnX : (X.toLeft.card : ℝ) ≤ Fintype.card V := Nat.cast_le.mpr (card_le_univ _)
    unfold first middle
    linarith [hExtraLe X]
  · intro X
    have hq : (X.toRight.toLeft.card : ℝ) ≤ (covered G X).card :=
      Nat.cast_le.mpr (card_le_card subset_union_right)
    have hd : (deg G X.toLeft : ℝ) ≤ 2 * (m G : ℝ) := by
      have hu : deg G X.toLeft ≤ deg G univ := sum_le_sum_of_subset (subset_univ _)
      rw [deg_all] at hu
      exact_mod_cast hu
    unfold middle total lastRow
    linarith
  · intro X Y h
    simp only [middle, first]
    linarith only [hExtra.1 h]
  · intro X Y h
    simp only [middle, lastRow]
    linarith only [covered_increment G h]
  · intro X
    have ho : (X.toLeft.card : ℝ) + (covered G X).card ≤ G.indepNum + total G X := by
      have hc : (covered G X).card ≤ (touch G X.toLeft).card + X.toRight.toLeft.card :=
        card_union_le _ _
      have hs' := overlap G X.toLeft
      unfold total
      norm_cast
      omega
    unfold first middle lastRow
    linarith only [ho, hExtraLe X]

private def witness : Polymatroid (Ground G) where
  toFun := value G
  map_empty := by
    have he : (∅ : Finset (Ground G)) = pack G ∅ ∅ ∅ := by ext; simp [pack]
    rw [he]
    simp only [value, switch, first, total, extra, flag, pack, inr_mem_disjSum,
      toLeft_disjSum, toRight_disjSum]
    simp [deg]
  mono := fun _ _ h => (value_good G).1 h
  submodular := (value_good G).2

private theorem witness_pack (S : Finset V) (Q : Finset G.edgeSet) (R : Finset (Fin 3)) :
    witness G (pack G S Q R) =
      if 0 ∈ R ∧ 1 ∈ R then
        3 * (D G : ℝ) - G.indepNum / 2 + (touch G S ∪ Q).card
      else if 0 ∈ R ∨ 1 ∈ R then 2 * (D G : ℝ) + ((deg G S : ℝ) + Q.card)
      else (deg G S : ℝ) + Q.card + ((S.card : ℝ) +
        if 2 ∈ R then (D G : ℝ) - G.indepNum / 2 else 0) := by
  change value G _ = _
  simp only [value, switch, first, total, middle, extra, lastRow, covered, flag, pack,
    inr_mem_disjSum, toLeft_disjSum, toRight_disjSum]
  by_cases h0 : 0 ∈ R <;> by_cases h1 : 1 ∈ R <;> simp [h0, h1]

private theorem witness_univ :
    witness G univ = 3 * (D G : ℝ) + m G - G.indepNum / 2 := by
  have he : (univ : Finset (Ground G)) = pack G univ univ univ := by
    simp [pack]
  rw [he, witness_pack]
  simp only [mem_univ, and_self, ite_true, union_eq_right.mpr (subset_univ _), card_univ]
  unfold m
  ring

private theorem feasible : (witness G).Satisfies (constraints G) := by
  rw [feasible_iff]
  simp only [cond, union_eq_right.mpr (subset_univ _), pack_union, witness_pack, witness_univ]
  simp [deg_all, show deg G ∅ = 0 by simp [deg],
    show ∀ v, deg G {v} = G.degree v by simp [deg],
    show ∀ v, touch G {v} = inc G v by simp [touch]]
  constructor <;> linarith

end

/-- The exact maximum on the constructed instance, including the empty graph. -/
public theorem optimum :
    IsGreatest (primalValues (constraints G) [univ])
      (3 * (Fintype.card V : ℝ) + 7 * Fintype.card G.edgeSet - G.indepNum / 2) := by
  have he : 3 * (Fintype.card V : ℝ) + 7 * Fintype.card G.edgeSet - G.indepNum / 2 =
      3 * (D G : ℝ) + m G - G.indepNum / 2 := by
    unfold D m
    push_cast
    ring
  rw [he]
  refine ⟨⟨witness G, feasible G, ?_⟩, ?_⟩
  · intro B hB
    rw [List.mem_singleton.mp hB, witness_univ]
  · rintro t ⟨h, hh, ht⟩
    exact (ht _ (by simp)).trans (upper G h hh)

/-- The many-one reduction. G has an independent set of size at least k exactly
when the indicated threshold is an upper bound on all feasible primal values. -/
public theorem reduction (k : ℕ) :
    k ≤ G.indepNum ↔
      3 * (Fintype.card V : ℝ) + 7 * Fintype.card G.edgeSet - k / 2 ∈
        upperBounds (primalValues (constraints G) [univ]) := by
  constructor
  · intro hk t ht
    have hk' : (k : ℝ) ≤ G.indepNum := Nat.cast_le.mpr hk
    exact ((optimum G).2 ht).trans (by linarith)
  · intro hb
    have he := hb (optimum G).1
    exact (Nat.cast_le (α := ℝ)).mp (by linarith)

/-- The reduction works on explicit input lists in any order. In particular the
construction need not choose an ordering of the graph or compute its independence number. -/
public theorem build_reduction (vertices : List V) (edges : List G.edgeSet)
    (hv : ∀ v : V, v ∈ vertices) (he : ∀ e : G.edgeSet, e ∈ edges) (k : ℕ) :
    k ≤ G.indepNum ↔
      3 * (Fintype.card V : ℝ) + 7 * Fintype.card G.edgeSet - k / 2 ∈
        upperBounds (primalValues (build G vertices edges) [univ]) := by
  have eq : primalValues (build G vertices edges) [univ] = primalValues (constraints G) [univ] := by
    have hm (d) : d ∈ build G vertices edges ↔ d ∈ constraints G := by
      simp only [constraints, build, List.mem_append, List.mem_flatMap, List.mem_map,
        Finset.mem_toList, Finset.mem_univ, hv, he]
    simp only [primalValues, Satisfies, hm]
  rw [eq, reduction]

end Polymatroid.IndependentSet
