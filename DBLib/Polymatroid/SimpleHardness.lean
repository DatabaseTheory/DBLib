/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.Symmetrization
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
-- Share the private covering and submodularity arguments of the one-target reduction.
import all DBLib.Polymatroid.Hardness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Independent Set reduces to the polymatroid bound with two targets and simple
degree constraints. First maximize the sum of the values of two sets. Orient
each edge both ways, so the incoming and outgoing arcs of an independent set
are disjoint. This gives the upper bound by submodularity. For the matching
polymatroid the key submodularity inequality counts arcs internal to a set.
Finally, apply symmetrization with divisor one to keep the integer bounds.

Key declarations:

* `Polymatroid.SimpleHardness.constraints_simple`
* `Polymatroid.SimpleHardness.sum_optimum`
* `Polymatroid.SimpleHardness.optimum`
* `Polymatroid.SimpleHardness.reduction`
-/

namespace Polymatroid.SimpleHardness

open Finset
open IndependentSet (Good switch good_switch extend)

variable {V : Type*} (G : SimpleGraph V)

/-- The variables of one copy are vertices, directed edges and two flags a and b. -/
public abbrev Ground := V ⊕ G.Dart ⊕ Bool

variable [DecidableEq V] [Fintype V] [DecidableRel G.Adj]

private abbrev m := Fintype.card G.edgeSet
private abbrev H := 4 * m G
private def deg (S : Finset V) := ∑ v ∈ S, G.degree v

omit [DecidableEq V] in
private theorem arc_count : Fintype.card G.Dart = 2 * m G := by
  simpa [SimpleGraph.edgeFinset, m] using G.dart_card_eq_twice_card_edges

omit [DecidableEq V] in
private theorem deg_all : deg G univ = 2 * m G :=
  G.dart_card_eq_sum_degrees.symm.trans (arc_count G)

private def endpoint (b : Bool) (e : G.Dart) := if b then e.snd else e.fst

/- false selects outgoing arcs, true selects incoming arcs. -/
private def arcs (b : Bool) (S : Finset V) :=
  univ.filter fun e : G.Dart => endpoint G b e ∈ S

private theorem mem_arcs (b : Bool) (S : Finset V) (e : G.Dart) :
    e ∈ arcs G b S ↔ endpoint G b e ∈ S := by simp [arcs]

private theorem arcs_card (b : Bool) (S : Finset V) :
    (arcs G b S).card = deg G S := by
  rw [card_eq_sum_card_fiberwise (f := endpoint G b) (t := S)
    (fun e he => (mem_arcs G b S e).mp he)]
  refine sum_congr rfl fun v hv => ?_
  have eq : {e ∈ arcs G b S | endpoint G b e = v} =
      ({e : G.Dart | endpoint G b e = v} : Finset _) := by
    ext e
    simp only [mem_filter, mem_arcs, mem_univ, true_and]
    exact and_iff_right_of_imp fun h => h.symm ▸ hv
  rw [eq, ← G.dart_fst_fiber_card_eq_degree v]
  cases b
  · rfl
  · exact card_bij' (fun e _ => e.symm) (fun e _ => e.symm)
      (by simp [endpoint]) (by simp [endpoint]) (by simp) (by simp)

/- Deleting the tails of internal arcs leaves an independent set. -/
private theorem internal (S : Finset V) :
    S.card ≤ G.indepNum + (arcs G false S ∩ arcs G true S).card := by
  let F := arcs G false S ∩ arcs G true S
  let T := F.image (fun e => e.fst)
  have hi : G.IsIndepSet (S \ T : Finset V) := by
    intro u hu v hv _ huv
    obtain ⟨huS, huT⟩ := mem_sdiff.mp hu
    exact huT (mem_image.mpr ⟨⟨(u, v), huv⟩, mem_inter.mpr
      ⟨(mem_arcs G _ _ _).mpr huS, (mem_arcs G _ _ _).mpr (mem_sdiff.mp hv).1⟩, rfl⟩)
  rw [← card_sdiff_add_card_inter S T]
  exact Nat.add_le_add hi.card_le_indepNum ((card_le_card inter_subset_right).trans card_image_le)

private theorem independent {S : Finset V} (hs : G.IsIndepSet S) :
    Disjoint (arcs G false S) (arcs G true S) := by
  refine disjoint_left.mpr fun e hx hy => ?_
  exact hs ((mem_arcs G false S e).mp hx) ((mem_arcs G true S e).mp hy)
    e.fst_ne_snd e.adj

private def pack (S : Finset V) (F : Finset G.Dart) (R : Finset Bool) :
    Finset (Ground G) := S.disjSum (F.disjSum R)

omit [Fintype V] [DecidableRel G.Adj] in
private theorem pack_union (S T : Finset V) (F L : Finset G.Dart) (R Q : Finset Bool) :
    pack G S F R ∪ pack G T L Q = pack G (S ∪ T) (F ∪ L) (R ∪ Q) := by
  ext (v | e | b) <;> simp [pack]

private def dc (X Y : Finset (Ground G)) (c : ℕ) : DegreeConstraint (Ground G) :=
  ⟨⟨X, Y⟩, c, Nat.cast_nonneg _⟩

private def sideRow (v : V) (b : Bool) :=
  dc G (pack G ∅ ∅ {b}) (pack G {v} (arcs G b {v}) ∅) (3 * G.degree v - 1)

private def rows (v : V) :=
  [dc G ∅ (pack G {v} ∅ ∅) (4 * G.degree v - 1), sideRow G v false, sideRow G v true]

/-- Two unconditional flag bounds, one unit bound per arc and three rows per vertex.
The two conditional rows use only a or only b. -/
public noncomputable def singleCopy : List (DegreeConstraint (Ground G)) :=
  [dc G ∅ (pack G ∅ ∅ {false}) (H G), dc G ∅ (pack G ∅ ∅ {true}) (H G)] ++
  univ.toList.flatMap (rows G) ++
  univ.toList.map (fun e => dc G ∅ (pack G ∅ {e} ∅) 1)

/-- The first target consists of the vertices. -/
public def vertices := pack G univ ∅ ∅

/-- The second target consists of all arcs and both flags. -/
public def rest := pack G ∅ univ univ

private theorem feasible_iff (hd : ∀ v, 0 < G.degree v) (h : Polymatroid (Ground G)) :
    h.Satisfies (singleCopy G) ↔
    (∀ b, h (pack G ∅ ∅ {b}) ≤ (H G : ℝ)) ∧
    (∀ v, h (pack G {v} ∅ ∅) ≤ 4 * (G.degree v : ℝ) - 1 ∧
      ∀ b, h.cond (pack G {v} (arcs G b {v}) ∅) (pack G ∅ ∅ {b}) ≤
        3 * (G.degree v : ℝ) - 1) ∧
    (∀ e, h (pack G ∅ {e} ∅) ≤ 1) := by
  have h3 (v) : 1 ≤ 3 * G.degree v := by have := hd v; omega
  have h4 (v) : 1 ≤ 4 * G.degree v := by have := hd v; omega
  simp only [Satisfies, singleCopy, List.mem_append, or_imp, forall_and,
    List.mem_flatMap, List.mem_map, forall_exists_index, and_imp, Finset.mem_toList,
    Finset.mem_univ, forall_const, List.mem_cons, List.not_mem_nil, or_false, rows]
  simp [dc, sideRow, cond_empty, Nat.cast_sub (h3 _), Nat.cast_sub (h4 _), and_assoc, forall_and]

------------------------------------------------------------
-- Upper bound on the sum
------------------------------------------------------------

omit [DecidableEq V] in
private theorem costs (c : ℝ) (S : Finset V) :
    ∑ v ∈ S, (c * (G.degree v : ℝ) - 1) = c * deg G S - S.card := by
  simp [sum_sub_distrib, ← mul_sum, deg]

private theorem upper (hd : ∀ v, 0 < G.degree v) (h : Polymatroid (Ground G))
    (hh : h.Satisfies (singleCopy G)) :
    h (vertices G) + h (rest G) ≤ 18 * (m G : ℝ) - Fintype.card V - G.indepNum := by
  obtain ⟨hb, hv, he⟩ := (feasible_iff G hd h).mp hh
  obtain ⟨S, hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
  let X (b) := pack G S (arcs G b S) {b}
  have side (b) : h (X b) ≤ (H G : ℝ) + (3 * deg G S - (S.card : ℝ)) := by
    rw [← costs]
    refine (extend h (pack G ∅ ∅ {b}) _ S (fun v => pack G {v} (arcs G b {v}) ∅)
      _ ?_ (fun v _ => (hv v).2 b)).trans (add_le_add (hb b) le_rfl)
    rintro (v | e | r) <;> simp [X, pack, mem_arcs]
  -- Complete the intersection to the vertex target.
  have hS : h (pack G S ∅ ∅) ≤ h (X false ∩ X true) := by
    apply h.mono
    exact subset_inter (disjSum_mono Subset.rfl (disjSum_mono (empty_subset _) (empty_subset _)))
      (disjSum_mono Subset.rfl (disjSum_mono (empty_subset _) (empty_subset _)))
  have hV := extend h (pack G S ∅ ∅) (vertices G) (univ \ S) (fun v => pack G {v} ∅ ∅)
    (fun v => 4 * (G.degree v : ℝ) - 1)
    (by rintro (v | e | r) <;> simp [vertices, pack])
    (fun v _ => (h.cond_le _ _).trans (hv v).1)
  rw [sum_sdiff_eq_sub (subset_univ S), costs, costs, deg_all, card_univ] at hV
  -- Each arc incident to S is already present in the union.
  let F := arcs G false S ∪ arcs G true S
  have hF : F.card = deg G S + deg G S := by
    unfold F
    rw [card_union_of_disjoint (independent G hs.isIndepSet),
      arcs_card, arcs_card]
  have hR := extend h (X false ∪ X true) (rest G) (univ \ F)
    (fun e => pack G ∅ {e} ∅) (fun _ => 1)
    (by
      rintro (v | e | r)
      · simp [rest, pack]
      · simp [X, rest, pack, F]
      · cases r <;> simp [X, pack])
    (fun e _ => (h.cond_le _ _).trans (he e))
  rw [sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset (subset_univ F), card_univ,
    Nat.cast_sub (card_le_univ F), hF, arc_count] at hR
  have ha := side false
  have hc := side true
  unfold H at ha hc
  push_cast at ha hc hV hR
  linarith only [ha, hc, hS, hV, hR, h.submodular (X false) (X true),
    congrArg Nat.cast (α := ℕ) (β := ℝ) hs.card_eq]

------------------------------------------------------------
-- The four rows of the extremal polymatroid
------------------------------------------------------------

noncomputable section

private def incident (b : Bool) (X : Finset (Ground G)) := arcs G b X.toLeft
private def chosen (X : Finset (Ground G)) := X.toRight.toLeft
private def covered (b : Bool) (X : Finset (Ground G)) := incident G b X ∪ chosen G X
private def both (X : Finset (Ground G)) := incident G false X ∪ covered G true X
private def full (X : Finset (Ground G)) :=
  incident G false X ∩ incident G true X ∩ chosen G X

private def excess (X : Finset (Ground G)) : ℝ := (deg G X.toLeft : ℝ) - X.toLeft.card

private def first (X : Finset (Ground G)) : ℝ :=
  4 * (deg G X.toLeft : ℝ) - X.toLeft.card + (chosen G X).card - (full G X).card

private def middle (b : Bool) (X : Finset (Ground G)) : ℝ :=
  (H G : ℝ) + excess G X + deg G X.toLeft + (covered G b X).card

private def lastRow (X : Finset (Ground G)) : ℝ :=
  2 * (H G : ℝ) - G.indepNum + (both G X).card

private theorem incident_mono (b) : Monotone (incident G b) := by
  intro X Y h e he
  exact (mem_arcs G _ _ _).mpr (toLeft_subset_toLeft h ((mem_arcs G _ _ _).mp he))

omit [DecidableEq V] [Fintype V] [DecidableRel G.Adj] in
private theorem chosen_mono : Monotone (chosen G) :=
  fun _ _ h => toLeft_subset_toLeft (toRight_subset_toRight h)

private theorem covered_mono (b) : Monotone (covered G b) :=
  fun _ _ h => union_subset_union (incident_mono G b h) (chosen_mono G h)

private theorem incident_union (b) (X Y : Finset (Ground G)) :
    incident G b (X ∪ Y) = incident G b X ∪ incident G b Y := by
  ext
  simp [incident, mem_arcs]

private theorem covered_union (b) (X Y : Finset (Ground G)) :
    covered G b (X ∪ Y) = covered G b X ∪ covered G b Y := by
  simp only [covered, incident_union, chosen, toRight_union, toLeft_union]
  ac_rfl

omit [DecidableEq V] in
private theorem deg_mono {X Y : Finset (Ground G)} (h : X ⊆ Y) :
    deg G X.toLeft ≤ deg G Y.toLeft :=
  sum_le_sum_of_subset (toLeft_subset_toLeft h)

omit [DecidableEq V] in
private theorem excess_mono (hd : ∀ v, 0 < G.degree v) : Monotone (excess G) := by
  intro X Y h
  rw [excess, excess, ← one_mul (deg G X.toLeft : ℝ), ← one_mul (deg G Y.toLeft : ℝ),
    ← costs, ← costs]
  apply sum_le_sum_of_subset_of_nonneg (toLeft_subset_toLeft h)
  intro v _ _
  rw [one_mul, sub_nonneg]
  exact_mod_cast hd v

private theorem cast_sum {a b c d : ℕ} (h : a + b = c + d) :
    (a : ℝ) + b = (c : ℝ) + d := by exact_mod_cast h

/- Each arc counted by full has all three of its variables present, so the
count is supermodular. The other cardinalities in the first row are modular. -/
private theorem first_sub (X Y : Finset (Ground G)) :
    first G (X ∪ Y) + first G (X ∩ Y) ≤ first G X + first G Y := by
  have hm : Monotone (full G) := fun _ _ h =>
    inter_subset_inter (inter_subset_inter (incident_mono G _ h) (incident_mono G _ h))
      (chosen_mono G h)
  have h1 : full G X ∪ full G Y ⊆ full G (X ∪ Y) :=
    union_subset (hm subset_union_left) (hm subset_union_right)
  have h2 : full G X ∩ full G Y ⊆ full G (X ∩ Y) := by
    intro e
    simp only [full, incident, mem_arcs, chosen, toLeft_inter, toRight_inter, mem_inter]
    tauto
  have hf : ((full G X).card : ℝ) + (full G Y).card ≤
      (full G (X ∪ Y)).card + ((full G (X ∩ Y)).card : ℝ) := by
    exact_mod_cast (card_union_add_card_inter _ _).symm.le.trans
      (Nat.add_le_add (card_le_card h1) (card_le_card h2))
  have hd : deg G (X.toLeft ∪ Y.toLeft) + deg G (X.toLeft ∩ Y.toLeft) =
      deg G X.toLeft + deg G Y.toLeft := sum_union_inter
  have hc := card_union_add_card_inter X.toLeft Y.toLeft
  have hq := card_union_add_card_inter X.toRight.toLeft Y.toRight.toLeft
  simp only [first, chosen, toLeft_union, toLeft_inter, toRight_union, toRight_inter]
  linarith only [hf, cast_sum hd, cast_sum hc, cast_sum hq]

/- The other rows use coverage functions. -/
private theorem coverage {U W : Type*} [DecidableEq U] [DecidableEq W]
    (f : Finset U → Finset W) (hm : Monotone f) (hu : ∀ X Y, f (X ∪ Y) = f X ∪ f Y) :
    Good fun X => ((f X).card : ℝ) := by
  refine ⟨fun _ _ h => Nat.cast_le.mpr (card_le_card (hm h)), ?_⟩
  intro X Y
  have hi : f (X ∩ Y) ⊆ f X ∩ f Y := subset_inter (hm inter_subset_left) (hm inter_subset_right)
  simp only [hu]
  exact_mod_cast (Nat.add_le_add_left (card_le_card hi) _).trans_eq
    (card_union_add_card_inter _ _)

private theorem middle_good (hd : ∀ v, 0 < G.degree v) (b) : Good (middle G b) := by
  have hc := coverage (covered G b) (covered_mono G b) (covered_union G b)
  constructor
  · intro X Y h
    exact add_le_add (add_le_add (add_le_add le_rfl (excess_mono G hd h))
      (Nat.cast_le.mpr (deg_mono G h))) (hc.1 h)
  · intro X Y
    have he : deg G (X.toLeft ∪ Y.toLeft) + deg G (X.toLeft ∩ Y.toLeft) =
        deg G X.toLeft + deg G Y.toLeft := sum_union_inter
    have hs := card_union_add_card_inter X.toLeft Y.toLeft
    simp only [middle, excess, toLeft_union, toLeft_inter]
    linarith only [hc.2 X Y, cast_sum he, cast_sum hs]

private theorem last_good : Good (lastRow G) := by
  have hc := coverage (both G) (fun _ _ h =>
    union_subset_union (incident_mono G _ h) (covered_mono G _ h)) (by
      intro X Y
      simp only [both, incident_union, covered_union]
      ac_rfl)
  refine ⟨fun _ _ h => add_le_add le_rfl (hc.1 h), ?_⟩
  intro X Y
  unfold lastRow
  linarith only [hc.2 X Y]

------------------------------------------------------------
-- Gains from adding a flag
------------------------------------------------------------

private theorem first_gain (b : Bool) (X : Finset (Ground G)) :
    middle G b X - first G X = (H G : ℝ) -
      (incident G (!b) X ∪ (incident G b X ∩ chosen G X)).card := by
  have hi : incident G (!b) X ∩ (incident G b X ∩ chosen G X) = full G X := by
    cases b <;> simp only [Bool.not_false, Bool.not_true, full] <;> ac_rfl
  have hp := cast_sum (card_union_add_card_inter (incident G b X) (chosen G X))
  have hq := cast_sum (card_union_add_card_inter (incident G (!b) X)
    (incident G b X ∩ chosen G X))
  rw [hi] at hq
  have hc (r) : (incident G r X).card = deg G X.toLeft := arcs_card G r _
  rw [hc] at hp hq
  unfold middle excess first covered
  linarith only [hp, hq]

private theorem second_gain (b : Bool) (X : Finset (Ground G)) :
    lastRow G X - middle G b X = (H G : ℝ) - G.indepNum - excess G X -
      (incident G (!b) X ∩ covered G b X).card := by
  have hu : incident G (!b) X ∪ covered G b X = both G X := by
    cases b <;> simp only [Bool.not_false, Bool.not_true, both, covered]
    ac_rfl
  have hc := cast_sum (card_union_add_card_inter (incident G (!b) X) (covered G b X))
  rw [hu, show (incident G (!b) X).card = _ from arcs_card G (!b) X.toLeft] at hc
  unfold middle lastRow
  linarith only [hc]

private theorem first_step (b) :
    (∀ X, first G X ≤ middle G b X) ∧ Antitone (fun X => middle G b X - first G X) := by
  constructor
  · intro X
    rw [← sub_nonneg, first_gain, sub_nonneg, Nat.cast_le]
    apply (card_le_univ _).trans
    rw [arc_count]
    unfold H
    omega
  · intro X Y h
    simp only [first_gain]
    exact sub_le_sub_left (Nat.cast_le.mpr (card_le_card (union_subset_union
      (incident_mono G _ h) (inter_subset_inter (incident_mono G _ h) (chosen_mono G h))))) _

private theorem second_step (hd : ∀ v, 0 < G.degree v) (b) :
    (∀ X, middle G b X ≤ lastRow G X) ∧ Antitone (fun X => lastRow G X - middle G b X) := by
  constructor
  · intro X
    rw [← sub_nonneg, second_gain]
    obtain ⟨S, hs⟩ := SimpleGraph.exists_isNIndepSet_indepNum (G := G)
    have ha : (G.indepNum : ℝ) ≤ Fintype.card V := by
      rw [← hs.card_eq]
      exact Nat.cast_le.mpr (card_le_univ S)
    have he := excess_mono G hd (subset_univ X)
    have ht : (univ : Finset (Ground G)).toLeft = univ := by ext; simp
    unfold excess at he ⊢
    rw [ht, deg_all, card_univ] at he
    have hc := Nat.cast_le (α := ℝ) |>.mpr (card_le_univ (incident G (!b) X ∩ covered G b X))
    rw [arc_count] at hc
    unfold H
    push_cast at he hc ⊢
    linarith only [ha, he, hc]
  · intro X Y h
    simp only [second_gain]
    exact sub_le_sub (sub_le_sub_left (excess_mono G hd h) _)
      (Nat.cast_le.mpr (card_le_card (inter_subset_inter
        (incident_mono G _ h) (covered_mono G _ h))))

/- The gap between the two gains is α(G) - |S| plus the number of internal arcs. -/
private theorem gap (X : Finset (Ground G)) :
    lastRow G X - middle G true X ≤ middle G false X - first G X := by
  rw [second_gain, first_gain, Bool.not_false, Bool.not_true]
  let P := incident G false X
  let Q := incident G true X
  let F := chosen G X
  have hu : Q ∪ (P ∩ (Q ∪ F)) = Q ∪ (P ∩ F) := by ext; simp; tauto
  have hi : Q ∩ (P ∩ (Q ∪ F)) = P ∩ Q := by ext; simp; tauto
  have hc := cast_sum (card_union_add_card_inter Q (P ∩ (Q ∪ F)))
  rw [hu, hi, show Q.card = deg G X.toLeft from arcs_card G true _] at hc
  have hs : (X.toLeft.card : ℝ) ≤ G.indepNum + ((P ∩ Q).card : ℝ) := by
    exact_mod_cast internal G X.toLeft
  unfold excess covered
  linarith only [hc, hs]

private def flag (b : Bool) : Ground G := .inr (.inr b)

private def value := switch (flag G false)
  (switch (flag G true) (first G) (middle G true))
  (switch (flag G true) (middle G false) (lastRow G))

private theorem value_good (hd : ∀ v, 0 < G.degree v) : Good (value G) := by
  have hf : Good (first G) := by
    refine ⟨?_, first_sub G⟩
    intro X Y h
    linarith only [(middle_good G hd false).1 h, (first_step G false).2 h]
  refine good_switch _ (good_switch _ hf (middle_good G hd true)
    (first_step G true).1 (first_step G true).2)
    (good_switch _ (middle_good G hd false) (last_good G)
      (second_step G hd false).1 (second_step G hd false).2) ?_ ?_
  · intro X
    unfold switch
    split
    · exact (second_step G hd true).1 X
    · exact (first_step G false).1 X
  · intro X Y h
    unfold switch
    by_cases hx : flag G true ∈ X
    · simpa only [hx, h hx, ite_true] using (second_step G hd true).2 h
    · simp only [hx, ite_false]
      split
      · exact (gap G Y).trans ((first_step G false).2 h)
      · exact (first_step G false).2 h

private def witness (hd : ∀ v, 0 < G.degree v) : Polymatroid (Ground G) where
  toFun := value G
  map_empty := by
    rw [show (∅ : Finset (Ground G)) = pack G ∅ ∅ ∅ by ext; simp [pack]]
    simp only [value, switch, first, chosen, full, flag, pack, inr_mem_disjSum,
      toLeft_disjSum, toRight_disjSum]
    simp [deg]
  mono := fun _ _ h => (value_good G hd).1 h
  submodular := (value_good G hd).2

private theorem witness_first (hd : ∀ v, 0 < G.degree v) (S : Finset V) (F : Finset G.Dart) :
    witness G hd (pack G S F ∅) = 4 * (deg G S : ℝ) - S.card + F.card -
      (arcs G false S ∩ arcs G true S ∩ F).card := by
  change value G _ = _
  simp only [value, switch, first, full, incident, chosen, pack, flag, inr_mem_disjSum,
    toLeft_disjSum, toRight_disjSum, notMem_empty, ite_false]

private theorem witness_middle (hd : ∀ v, 0 < G.degree v) (b : Bool) (S : Finset V) :
    witness G hd (pack G S (arcs G b S) {b}) =
      (H G : ℝ) + (3 * (deg G S : ℝ) - S.card) := by
  change value G _ = _
  cases b <;>
    simp only [value, switch, middle, covered, incident, chosen, excess, pack, flag,
      inr_mem_disjSum, toLeft_disjSum, toRight_disjSum, mem_singleton, Bool.false_eq_true,
      Bool.true_eq_false, ite_false, ite_true, union_self, arcs_card] <;>
    ring

private theorem feasible (hd : ∀ v, 0 < G.degree v) :
    (witness G hd).Satisfies (singleCopy G) := by
  have ha (b) : witness G hd (pack G ∅ ∅ {b}) = (H G : ℝ) := by
    simpa [arcs, deg] using witness_middle G hd b ∅
  rw [feasible_iff G hd]
  refine ⟨fun b => (ha b).le, fun v => ⟨?_, ?_⟩, ?_⟩
  · rw [witness_first]
    simp [deg]
  · intro b
    rw [cond, pack_union, empty_union, empty_union, union_empty, witness_middle, ha]
    simp [deg]
  · intro e
    rw [witness_first]
    simp [arcs, deg]

private theorem witness_sum (hd : ∀ v, 0 < G.degree v) :
    witness G hd (vertices G) + witness G hd (rest G) =
      18 * (m G : ℝ) - Fintype.card V - G.indepNum := by
  have hr : witness G hd (rest G) = 2 * (H G : ℝ) - G.indepNum + Fintype.card G.Dart := by
    change value G _ = _
    simp only [value, switch, lastRow, rest, flag, pack, inr_mem_disjSum, mem_univ,
      ite_true, both, covered, chosen, toRight_disjSum, toLeft_disjSum,
      union_eq_right.mpr (subset_univ _), card_univ]
  rw [hr, vertices, witness_first, deg_all, inter_empty, card_empty, card_univ, arc_count]
  unfold H
  push_cast
  ring

end

/-- On graphs without isolated vertices the maximum sum of the two target values
in a single copy is exactly `18m - n - α(G)`. -/
public theorem sum_optimum (hd : ∀ v, 0 < G.degree v) :
    IsGreatest {z : ℝ | ∃ h : Polymatroid (Ground G), h.Satisfies (singleCopy G) ∧
      h (vertices G) + h (rest G) = z}
      (18 * (Fintype.card G.edgeSet : ℝ) - Fintype.card V - G.indepNum) := by
  refine ⟨⟨witness G hd, feasible G hd, witness_sum G hd⟩, ?_⟩
  rintro _ ⟨h, hh, rfl⟩
  exact upper G hd h hh

------------------------------------------------------------
-- Symmetrization with two copies
------------------------------------------------------------

private def original (i : Fin 2) := if i = 0 then vertices G else rest G

/-- Two disjoint copies of the degree constraints, with the same integer bounds. -/
public noncomputable def constraints := Symmetrization.constraints 2 1 (singleCopy G)

/-- Each target takes the vertices in one copy and the arcs and flags in the other. -/
public def targets := Symmetrization.targets (original G)

/-- The two targets partition the ground set. -/
public theorem targets_partition :
    ∃ B C, targets G = [B, C] ∧ Disjoint B C ∧ B ∪ C = univ := by
  have cases_j (j : Fin 2) : j = 0 ∨ j = 1 := by omega
  refine ⟨Symmetrization.target (original G) 0, Symmetrization.target (original G) 1,
    rfl, disjoint_left.mpr ?_, ?_⟩
  · rintro ⟨j, x⟩
    simp only [Symmetrization.mem_target, original]
    rcases cases_j j with rfl | rfl <;> rcases x with v | e | b <;>
      simp [vertices, rest, pack]
  · ext ⟨j, x⟩
    simp only [mem_union, Symmetrization.mem_target, original, mem_univ, iff_true]
    rcases cases_j j with rfl | rfl <;> rcases x with v | e | b <;>
      simp [vertices, rest, pack]

/-- All conditions have size at most one. -/
public theorem constraints_simple (d) (hd : d ∈ constraints G) : d.given.card ≤ 1 := by
  have hs (r) (hr : r ∈ singleCopy G) : r.given.card ≤ 1 := by
    simp only [singleCopy, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false, rows] at hr
    rcases hr with (((rfl | rfl) | ⟨v, _, rfl | rfl | rfl⟩) | ⟨e, _, rfl⟩) <;>
      simp only [sideRow, dc, pack, card_disjSum, card_empty, card_singleton] <;> decide
  obtain ⟨r, hr, he, _⟩ := Symmetrization.row_spec hd
  exact he.trans_le (hs r hr)

/-- Every bound is an integer of size linear in the number of edges. -/
public theorem constraints_bounds (d) (hd : d ∈ constraints G) :
    ∃ c : ℕ, d.bound = c ∧ c ≤ 4 * Fintype.card G.edgeSet + 1 := by
  have hv (v : V) : G.degree v ≤ m G := by
    simpa [SimpleGraph.edgeFinset, m] using G.degree_le_card_edgeFinset v
  have hs (r) (hr : r ∈ singleCopy G) : ∃ c : ℕ, r.bound = c ∧ c ≤ 4 * m G + 1 := by
    simp only [singleCopy, List.mem_append, List.mem_flatMap, List.mem_map,
      List.mem_cons, List.not_mem_nil, or_false, rows] at hr
    rcases hr with (((rfl | rfl) | ⟨v, _, rfl | rfl | rfl⟩) | ⟨e, _, rfl⟩)
    all_goals
      simp only [sideRow, dc, H]
      refine ⟨_, rfl, ?_⟩
      first | omega | have := hv v; omega
  obtain ⟨r, hr, _, he⟩ := Symmetrization.row_spec hd
  rw [he, Nat.cast_one, div_one]
  exact hs r hr

/-- The number of constraints is linear in the number of vertices and edges. -/
public theorem constraints_length :
    (constraints G).length = 2 * (2 + 3 * Fintype.card V + 2 * Fintype.card G.edgeSet) := by
  rw [constraints, Symmetrization.constraints_length]
  simp only [List.length_append, List.length_map, singleCopy,
    List.length_flatMap, rows, List.length_cons, List.length_nil, List.map_const',
    List.sum_replicate, smul_eq_mul, length_toList, card_univ, arc_count]
  unfold m
  omega

/-- The exact polymatroid bound of the two-target instance for a graph with no
isolated vertices. The construction uses only the graph, independently of α(G). -/
public theorem optimum (hd : ∀ v, 0 < G.degree v) :
    IsGreatest (primalValues (constraints G) (targets G))
      (18 * (Fintype.card G.edgeSet : ℝ) - Fintype.card V - G.indepNum) := by
  rw [constraints, targets, Symmetrization.optimum_iff]
  simpa only [Fin.sum_univ_two, original, ite_true, one_ne_zero, ite_false, Nat.cast_one,
    div_one] using sum_optimum G hd

/-- Independent Set reduces to deciding an upper bound with two disjoint targets
and simple degree constraints. Isolated vertices can be removed before the reduction. -/
public theorem reduction (hd : ∀ v, 0 < G.degree v) (k : ℕ) :
    k ≤ G.indepNum ↔
      18 * (Fintype.card G.edgeSet : ℝ) - Fintype.card V - k ∈
        upperBounds (primalValues (constraints G) (targets G)) := by
  constructor
  · intro hk t ht
    exact ((optimum G hd).2 ht).trans (sub_le_sub_left (Nat.cast_le.mpr hk) _)
  · intro hb
    have he := hb (optimum G hd).1
    exact (Nat.cast_le (α := ℝ)).mp (by linarith)

end Polymatroid.SimpleHardness
