/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.ProofRounds
public import DBLib.Polymatroid.IdentityForm
import DBLib.Polymatroid.ConicDecomposition
import DBLib.Polymatroid.PostponeMonotonicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Bounding the depth of integral proofs. Split the inequality into small
parts, postpone monotonicity and process all available unconditional terms
together. Decompositions come first, then submodularities and finally
compositions. Every three rounds decrease the remaining work by at least
the number of outstanding targets.

Key declarations:

* `Polymatroid.Balanced.exists_without_monotonicity`
* `Polymatroid.Balanced.counting_bounds`
* `Polymatroid.Balanced.exists_three_rounds`
* `Polymatroid.Balanced.exists_half_targets`
* `Polymatroid.IsIntegralShannonFlow.exists_proofRounds`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

private abbrev Bag (V : Type*) := Multiset (CondTerm V)

/-- The bag of unconditional terms corresponding to a bag of target sets. -/
@[expose] public def targetTerms (A : Multiset (Finset V)) : Multiset (CondTerm V) :=
  A.map fun W => ⟨∅, W⟩

omit [DecidableEq V] in
private theorem whole_add (A B : Multiset (Finset V)) :
    targetTerms (A + B) = targetTerms A + targetTerms B := Multiset.map_add _ _ _

omit [DecidableEq V] in
private theorem whole_cons (W : Finset V) (A : Multiset (Finset V)) :
    targetTerms (W ::ₘ A) = {⟨∅, W⟩} + targetTerms A := by
  simp only [targetTerms, Multiset.map_cons, Multiset.singleton_add]

private def Batch (D E : Bag V) := ProofRound (termWeights D) (termWeights E)

private theorem Batch.idle (D : Bag V) : Batch D D :=
  ProofRound.idle fun _ _ => Nat.cast_nonneg _

private theorem Batch.step (s : ProofStep V) : Batch s.consumes s.produces := by
  simpa only [one_smul, Batch] using ProofRound.step s zero_le_one

private theorem Batch.add {D E D' E' : Bag V} (h : Batch D E) (h' : Batch D' E') :
    Batch (D + D') (E + E') := by
  rw [Batch, termWeights_add, termWeights_add]
  exact ProofRound.add h h'

/- The first two rounds operate on the designated unconditional terms A.
The third also has access to the remaining terms D. -/
private def Three (A : Multiset (Finset V)) (D E : Bag V) : Prop :=
  ∃ B C, Batch (targetTerms A) B ∧ Batch B C ∧ Batch (C + D) E

/- Add a branch consuming W and possibly an extra term I. Its first two
rounds may make a residual term R available to the other branches. -/
private theorem Three.extend {A : Multiset (Finset V)} {D E B C I R O : Bag V}
    {W : Finset V} (h : Three A (R + D) E)
    (h₁ : Batch {⟨∅, W⟩} B) (h₂ : Batch B (C + R)) (h₃ : Batch (C + I) O) :
    Three (W ::ₘ A) (I + D) (O + E) := by
  obtain ⟨B', C', hb, hc, he⟩ := h
  rw [Three, whole_cons]
  refine ⟨_, C + R + C', h₁.add hb, h₂.add hc, ?_⟩
  rw [show C + R + C' + (I + D) = C + I + (C' + (R + D)) by ac_rfl]
  exact h₃.add he

private theorem Three.keep {A : Multiset (Finset V)} {D E : Bag V} {W : Finset V}
    (h : Three A D E) : Three (W ::ₘ A) D ({⟨∅, W⟩} + E) := by
  simpa only [zero_add, add_zero] using Three.extend (W := W) (R := 0) (I := 0)
    (C := {⟨∅, W⟩}) (D := D) (by rw [zero_add]; exact h) (Batch.idle _)
    (by rw [add_zero]; exact Batch.idle _) (Batch.idle _)

private theorem Batch.compose (W Y : Finset V) :
    Batch ({⟨∅, W⟩} + {⟨W, Y⟩}) {⟨∅, W ∪ Y⟩} := by
  rw [Multiset.singleton_add, ← Multiset.insert_eq_cons]
  exact Batch.step (ProofStep.composition W Y)

private theorem Three.compose {A : Multiset (Finset V)} {D E : Bag V} {W Y : Finset V}
    (h : Three A D E) :
    Three (W ::ₘ A) ({⟨W, Y⟩} + D) ({⟨∅, W ∪ Y⟩} + E) := by
  have hh : Three A (0 + D) E := (zero_add D).symm ▸ h
  have he : Batch {⟨∅, W⟩} ({⟨∅, W⟩} + (0 : Bag V)) := by
    rw [add_zero]
    exact Batch.idle _
  exact Three.extend hh (Batch.idle _) he (Batch.compose W Y)

private theorem Three.split {A : Multiset (Finset V)} {D E : Bag V} {W J : Finset V}
    (h : Three A ({⟨J, W⟩} + D) E) :
    Three (W ::ₘ A) D ({⟨∅, W ∩ J⟩} + E) := by
  have h₁ := Batch.step (ProofStep.decomposition (W ∩ J) W)
  rw [ProofStep.consumes, Finset.union_eq_right.mpr Finset.inter_subset_left] at h₁
  have h₂ := (Batch.idle ({⟨∅, W ∩ J⟩} : Bag V)).add
    (Batch.step (ProofStep.submodularity (W ∩ J) W J))
  rw [ProofStep.produces, Finset.union_eq_right.mpr Finset.inter_subset_right] at h₂
  simpa only [zero_add, add_zero] using Three.extend (I := 0) h h₁ h₂ (Batch.idle _)

------------------------------------------------------------
-- One Pass Over the Unconditional Terms
------------------------------------------------------------

/- F holds the unconditional outputs reserved for the next pass.
They participate in the identity but cannot be selected for a step. -/
private theorem process (A : Multiset (Finset V)) {Z F : Multiset (Finset V)}
    {D : Bag V} {S : Multiset (Finset V × Finset V)} (ha : ∅ ∉ A)
    (h : Balanced Z (targetTerms A + D + targetTerms F) 0 S) :
    ∃ P Z' E S', Z = P + Z' ∧ Three A D (targetTerms P + E) ∧ Balanced Z' (E + targetTerms F) 0 S' ∧
      E.card + 2 * S'.card ≤ D.card + 2 * S.card := by
  induction A using Multiset.induction_on generalizing Z D S F with
  | empty =>
    have he : targetTerms (0 : Multiset (Finset V)) = 0 := rfl
    rw [he, zero_add] at h
    refine ⟨0, Z, D, S, (zero_add _).symm, ?_, h, le_rfl⟩
    rw [Three, he, zero_add]
    exact ⟨0, 0, Batch.idle _, Batch.idle _, by rw [zero_add]; exact Batch.idle _⟩
  | cons W A ih =>
    have hw : W ≠ ∅ := fun e => ha (Multiset.mem_cons.mpr (.inl e.symm))
    have ha' : ∅ ∉ A := fun e => ha (Multiset.mem_cons_of_mem e)
    rw [whole_cons, add_assoc, add_assoc, ← add_assoc (targetTerms A), Multiset.singleton_add] at h
    by_cases hz : W ∈ Z
    · obtain ⟨Z, rfl⟩ := Multiset.exists_cons_of_mem hz
      have h' : Balanced Z (targetTerms A + D + targetTerms F) 0 S := fun g hg => by
        have hh := h g hg
        simp only [Multiset.map_cons, Multiset.sum_cons, condVal, Finset.empty_union, hg] at hh ⊢
        linarith
      obtain ⟨P, Z', E, S', rfl, ht, hb, hn⟩ := ih ha' h'
      refine ⟨W ::ₘ P, Z', E, S', by rw [Multiset.cons_add], ?_, hb, hn⟩
      rw [whole_cons, add_assoc]
      exact ht.keep
    rcases h.cancel hw hz with ⟨X, Y, M, hm, _⟩ | ⟨J, S₁, hs, hv, _⟩ | ⟨Y, D₁, hd⟩
    · simp at hm
    · -- Decompose W. The term h(W | J) can be used by a composition in this pass.
      have h' : Balanced Z (targetTerms A + ({⟨J, W⟩} + D) + targetTerms ((W ∩ J) ::ₘ F)) 0 S₁ := by
        intro g hg
        have hh := h g hg
        rw [hv] at hh
        rw [whole_cons]
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons,
          Multiset.map_singleton, Multiset.sum_singleton, condVal, subVal, Finset.empty_union,
          hg, Finset.union_comm J W] at hh ⊢
        linarith
      obtain ⟨P, Z', E, S', rfl, ht, hb, hn⟩ := ih ha' h'
      refine ⟨P, Z', {⟨∅, W ∩ J⟩} + E, S', rfl, ?_, ?_, ?_⟩
      · rw [add_left_comm]
        exact ht.split
      · rw [whole_cons, ← add_assoc, add_comm E] at hb
        exact hb
      · simp only [Multiset.card_add, Multiset.card_singleton] at hn ⊢
        omega
    · -- A term conditioned on W cannot be in either bag of unconditional terms.
      have hmem : (⟨W, Y⟩ : CondTerm V) ∈ targetTerms A + D + targetTerms F := by
        rw [hd]; exact Multiset.mem_cons_self _ _
      have hnw : ∀ U, (⟨W, Y⟩ : CondTerm V) ∉ targetTerms U := fun U hu => by
        obtain ⟨_, _, e⟩ := Multiset.mem_map.mp hu
        exact hw (congrArg CondTerm.given e.symm)
      obtain ⟨D, rfl⟩ := Multiset.exists_cons_of_mem
        (((Multiset.mem_add.mp hmem).resolve_right (hnw F) |> Multiset.mem_add.mp).resolve_left
          (hnw A))
      have h' : Balanced Z (targetTerms A + D + targetTerms ((W ∪ Y) ::ₘ F)) 0 S := by
        intro g hg
        have hh := h g hg
        rw [whole_cons]
        simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons,
          Multiset.map_singleton, Multiset.sum_singleton, condVal, Finset.empty_union, hg] at hh ⊢
        linarith
      obtain ⟨P, Z', E, S', rfl, ht, hb, hn⟩ := ih ha' h'
      refine ⟨P, Z', {⟨∅, W ∪ Y⟩} + E, S', rfl, ?_, ?_, ?_⟩
      · rw [add_left_comm, ← Multiset.singleton_add]
        exact ht.compose
      · rw [whole_cons, ← add_assoc, add_comm E] at hb
        exact hb
      · simp only [Multiset.card_add, Multiset.card_singleton, Multiset.card_cons]
        omega

------------------------------------------------------------
-- Measuring the Work Left
------------------------------------------------------------

/- Evaluate the identity at g(X) = |X|². A genuine source contributes at
least one and an incomparable pair contributes at least two on the same side. -/
private theorem work_le [Fintype V] {Z : Multiset (Finset V)} {D : Bag V}
    {S : Multiset (Finset V × Finset V)} (h : Balanced Z D 0 S)
    (hd : ∀ t ∈ D, ¬ t.target ⊆ t.given) (hs : ∀ p ∈ S, ¬ p.1 ⊆ p.2 ∧ ¬ p.2 ⊆ p.1) :
    D.card + 2 * S.card ≤ (Fintype.card V) ^ 2 * Z.card := by
  let g := fun X : Finset V => (X.card : ℝ) ^ 2
  have hh := h g (by simp [g])
  have hD := Multiset.card_nsmul_le_sum (s := D.map (condVal g)) (a := (1 : ℝ)) fun x hx => by
    obtain ⟨⟨X, Y⟩, ht, rfl⟩ := Multiset.mem_map.mp hx
    have hc : (X.card : ℝ) + 1 ≤ (X ∪ Y).card := by
      exact_mod_cast Finset.card_lt_card (show X ⊂ X ∪ Y from
        ⟨Finset.subset_union_left, fun e => hd _ ht (Finset.subset_union_right.trans e)⟩)
    simp only [condVal, g]
    nlinarith [Nat.cast_nonneg (α := ℝ) X.card]
  have hS := Multiset.sum_le_card_nsmul (S.map (subVal g)) (-2 : ℝ) fun x hx => by
    obtain ⟨⟨X, Y⟩, hp, rfl⟩ := Multiset.mem_map.mp hx
    have h₁ : ((X ∩ Y).card : ℝ) + 1 ≤ X.card := by
      exact_mod_cast Finset.card_lt_card (show X ∩ Y ⊂ X from
        ⟨Finset.inter_subset_left, fun e => (hs _ hp).1 (e.trans Finset.inter_subset_right)⟩)
    have h₂ : ((X ∩ Y).card : ℝ) + 1 ≤ Y.card := by
      exact_mod_cast Finset.card_lt_card (show X ∩ Y ⊂ Y from
        ⟨Finset.inter_subset_right, fun e => (hs _ hp).2 (e.trans Finset.inter_subset_left)⟩)
    have hu : ((X ∪ Y).card : ℝ) = X.card + Y.card - (X ∩ Y).card := by
      rw [eq_sub_iff_add_eq]
      exact_mod_cast Finset.card_union_add_card_inter X Y
    simp only [subVal, g, hu]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]
  have hZ := Multiset.sum_le_card_nsmul (Z.map g) ((Fintype.card V : ℝ) ^ 2) fun x hx => by
    obtain ⟨X, _, rfl⟩ := Multiset.mem_map.mp hx
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr X.card_le_univ) _
  simp only [Multiset.card_map, nsmul_eq_mul, Multiset.map_zero, Multiset.sum_zero] at hh hD hS hZ
  have he : (D.card : ℝ) + 2 * S.card ≤ (Fintype.card V : ℝ) ^ 2 * Z.card := by linarith
  exact_mod_cast he

/- Evaluate at the indicator of nonempty sets to count the available
unconditional terms. -/
private theorem split_whole {Z : Multiset (Finset V)} {D : Bag V}
    {S : Multiset (Finset V × Finset V)} (h : Balanced Z D 0 S) (hz : ∅ ∉ Z)
    (hd : ∀ t ∈ D, ¬ t.target ⊆ t.given) :
    ∃ A E, D = targetTerms A + E ∧ ∅ ∉ A ∧ (∀ t ∈ E, t.given ≠ ∅) ∧ Z.card ≤ A.card := by
  let U := D.filter fun t => t.given = ∅
  let E := D.filter fun t => ¬ t.given = ∅
  let A := U.map CondTerm.target
  have ha : ∅ ∉ A := by
    intro ha
    obtain ⟨t, ht, he⟩ := Multiset.mem_map.mp ha
    exact hd t (Multiset.mem_filter.mp ht).1 (he ▸ Finset.empty_subset _)
  have he : D = targetTerms A + E := by
    have hw : targetTerms A = U := by
      rw [targetTerms, show A = U.map CondTerm.target from rfl, Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' U]
      exact Multiset.map_congr rfl fun t ht => by
        simp only [Function.comp_def, ← (Multiset.mem_filter.mp ht).2]
    rw [hw]
    exact (Multiset.filter_add_not _ _).symm
  refine ⟨A, E, he, ha, fun _ ht => (Multiset.mem_filter.mp ht).2, ?_⟩
  let g : Finset V → ℝ := fun X => if X = ∅ then 0 else 1
  have hh := h g (ite_eq_left rfl)
  have hZ : (Z.map g).sum = Z.card := by
    rw [Multiset.map_congr rfl fun B hB => ite_eq_right fun e : B = ∅ => hz (e ▸ hB),
      Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one]
  have hE : (E.map (condVal g)).sum = 0 := by
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
    have ht' : t.given ≠ ∅ := (Multiset.mem_filter.mp ht).2
    simp [condVal, g, ht']
  have hS : 0 ≤ (S.map (subVal g)).sum := by
    refine Multiset.sum_nonneg fun x hx => ?_
    obtain ⟨⟨X, Y⟩, _, rfl⟩ := Multiset.mem_map.mp hx
    by_cases hx : X = ∅
    · simp [subVal, g, hx]
    by_cases hy : Y = ∅
    · simp [subVal, g, hy]
    simp only [subVal, g, hx, hy, ite_false, Finset.union_eq_empty, false_and]
    split <;> norm_num
  have hA := Multiset.sum_le_card_nsmul ((targetTerms A).map (condVal g)) (1 : ℝ) fun x hx => by
    obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hx
    simp only [condVal, g]
    split_ifs <;> norm_num
  rw [he, Multiset.map_add, Multiset.sum_add, hE, hZ, Multiset.map_zero, Multiset.sum_zero] at hh
  rw [Multiset.card_map, targetTerms, Multiset.card_map, nsmul_eq_mul] at hA
  unfold targetTerms at hh
  exact Nat.cast_le (α := ℝ) |>.mp (by linarith)

/--
In a monotonicity-free identity with no trivial terms or empty targets,
the number of source terms plus twice the number of submodularities is
at most n² times the target count. The unconditional part of the source
bag contains at least as many occurrences as the target bag.
-/
public theorem Balanced.counting_bounds [Fintype V] {Z : Multiset (Finset V)}
    {D : Multiset (CondTerm V)} {S : Multiset (Finset V × Finset V)}
    (h : Balanced Z D 0 S) (hz : ∅ ∉ Z) (hd : ∀ t ∈ D, ¬ t.target ⊆ t.given)
    (hs : ∀ p ∈ S, ¬ p.1 ⊆ p.2 ∧ ¬ p.2 ⊆ p.1) :
    D.card + 2 * S.card ≤ Fintype.card V ^ 2 * Z.card ∧
      ∃ A E, D = targetTerms A + E ∧ ∅ ∉ A ∧ (∀ t ∈ E, t.given ≠ ∅) ∧ Z.card ≤ A.card :=
  ⟨work_le h hd hs, split_whole h hz hd⟩

private theorem clean {Z : Multiset (Finset V)} {D : Bag V}
    {S : Multiset (Finset V × Finset V)} (h : Balanced Z D 0 S) :
    ∃ D' S', Balanced Z D' 0 S' ∧ D' ≤ D ∧ S' ≤ S ∧
      (∀ t ∈ D', ¬ t.target ⊆ t.given) ∧ (∀ p ∈ S', ¬ p.1 ⊆ p.2 ∧ ¬ p.2 ⊆ p.1) := by
  let d := fun t : CondTerm V => ¬ t.target ⊆ t.given
  let s := fun p : Finset V × Finset V => ¬ p.1 ⊆ p.2 ∧ ¬ p.2 ⊆ p.1
  refine ⟨D.filter d, S.filter s, ?_, Multiset.filter_le _ _, Multiset.filter_le _ _,
    fun _ ht => (Multiset.mem_filter.mp ht).2, fun _ hp => (Multiset.mem_filter.mp hp).2⟩
  intro g hg
  have hh := h g hg
  have hd : ((D.filter fun t => ¬ d t).map (condVal g)).sum = 0 := by
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
    have he : t.target ⊆ t.given := not_not.mp (Multiset.mem_filter.mp ht).2
    rw [condVal, Finset.union_eq_left.mpr he, sub_self]
  have hs : ((S.filter fun p => ¬ s p).map (subVal g)).sum = 0 := by
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨⟨X, Y⟩, hp, rfl⟩ := Multiset.mem_map.mp hx
    by_cases hxy : X ⊆ Y
    · rw [subVal, Finset.union_eq_right.mpr hxy, Finset.inter_eq_left.mpr hxy]
      ring
    have hyx : Y ⊆ X := by
      by_contra he
      exact (Multiset.mem_filter.mp hp).2 ⟨hxy, he⟩
    rw [subVal, Finset.union_eq_left.mpr hyx, Finset.inter_eq_right.mpr hyx]
    ring
  rw [← Multiset.filter_add_not d D, ← Multiset.filter_add_not s S, Multiset.map_add,
    Multiset.map_add, Multiset.sum_add, Multiset.sum_add, hd, hs, add_zero, add_zero] at hh
  exact hh

private def Reaches (r : ℕ) (D : Bag V) (Z : Multiset (Finset V)) : Prop :=
  ∃ E, ProofRounds r (termWeights D) (termWeights E) ∧ targetTerms Z ≤ E

private theorem Reaches.extra {r : ℕ} {D : Bag V} {Z : Multiset (Finset V)}
    (h : Reaches r D Z) (C : Bag V) (P : Multiset (Finset V)) :
    Reaches r (targetTerms P + D + C) (P + Z) := by
  obtain ⟨E, he, hz⟩ := h
  refine ⟨targetTerms P + E + C, ?_, ?_⟩
  · simp only [termWeights_add]
    exact ((ProofRounds.idle r (w := termWeights (targetTerms P)) fun _ _ =>
      Nat.cast_nonneg _).add he).add (.idle _ fun _ _ => Nat.cast_nonneg _)
  · rw [whole_add]
    exact (add_le_add le_rfl hz).trans (Multiset.le_add_right _ _)

private theorem Three.rounds {A : Multiset (Finset V)} {D E : Bag V} (h : Three A D E) :
    ProofRounds 3 (termWeights (targetTerms A + D)) (termWeights E) := by
  obtain ⟨B, C, hb, hc, he⟩ := h
  exact .cons (hb.add (.idle D)) (.cons (hc.add (.idle D))
    (.cons he (.nil fun _ _ => Nat.cast_nonneg _)))

private theorem Reaches.prefix {r k : ℕ} {D E : Bag V} {Z : Multiset (Finset V)}
    (h : Reaches r E Z) (h' : ProofRounds k (termWeights D) (termWeights E)) :
    Reaches (k + r) D Z := by
  obtain ⟨_, ht, hz⟩ := h
  exact ⟨_, h'.append ht, hz⟩

variable [Fintype V]

/--
One pass of three rounds sets aside targets P and unused terms C.
The remaining sources E balance the remaining targets Z' without
monotonicity. The work decreases by at least the original target count,
even if the pass sets aside no targets.
-/
public theorem Balanced.exists_three_rounds {Z : Multiset (Finset V)}
    {D : Multiset (CondTerm V)} {S : Multiset (Finset V × Finset V)}
    (h : Balanced Z D 0 S) (hz : ∅ ∉ Z) :
    ∃ P Z' E S' C, Z = P + Z' ∧ Balanced Z' E 0 S' ∧
      E.card + 2 * S'.card + Z.card ≤ min (D.card + 2 * S.card) (Fintype.card V ^ 2 * Z.card) ∧
      ProofRounds 3 (termWeights D) (termWeights (targetTerms P + E + C)) := by
  obtain ⟨D', S₀, hb, hd, hs, hd', hs'⟩ := clean h
  obtain ⟨hw, A, U, hu, ha, _, hn⟩ := hb.counting_bounds hz hd' hs'
  have he : targetTerms (0 : Multiset (Finset V)) = 0 := rfl
  rw [hu] at hb hd hw
  obtain ⟨P, Z', E, S', hp, ht, hb', hw'⟩ := process A (F := 0) ha
    (by rw [he, add_zero]; exact hb)
  rw [he, add_zero] at hb'
  refine ⟨P, Z', E, S', D - (targetTerms A + U), hp, hb', ?_, ?_⟩
  · have h₁ := Multiset.card_le_card hd
    have h₂ := Multiset.card_le_card hs
    simp only [targetTerms, Multiset.card_add, Multiset.card_map] at h₁ hw
    omega
  · obtain ⟨C, rfl⟩ := exists_add_of_le hd
    rw [add_tsub_cancel_left, termWeights_add, termWeights_add (targetTerms P + E)]
    exact ht.rounds.add (.idle _ fun _ _ => Nat.cast_nonneg _)

------------------------------------------------------------
-- Halving the Number of Targets
------------------------------------------------------------

/- Until at most q targets remain, each pass removes at least q + 1
units of work. Carry the targets already met through subsequent passes. -/
private theorem phase (q k : ℕ) {Z : Multiset (Finset V)} {D : Bag V}
    {S : Multiset (Finset V × Finset V)} (h : Balanced Z D 0 S) (hz : ∅ ∉ Z)
    (hk : min (D.card + 2 * S.card) (Fintype.card V ^ 2 * Z.card) ≤ k * (q + 1)) :
    ∃ P Z' E S' C, Z = P + Z' ∧ Balanced Z' E 0 S' ∧ Z'.card ≤ q ∧
      ProofRounds (3 * k) (termWeights D) (termWeights (targetTerms P + E + C)) := by
  induction k generalizing Z D S with
  | zero =>
    obtain ⟨_, _, _, _, _, _, _, hl, _⟩ := h.exists_three_rounds hz
    have := hl.trans hk
    refine ⟨0, Z, D, S, 0, (zero_add _).symm, h, by omega, ?_⟩
    simp only [targetTerms, Multiset.map_zero, zero_add, add_zero]
    exact .idle _ fun _ _ => Nat.cast_nonneg _
  | succ k ih =>
    by_cases hsmall : Z.card ≤ q
    · refine ⟨0, Z, D, S, 0, (zero_add _).symm, h, hsmall, ?_⟩
      simp only [targetTerms, Multiset.map_zero, zero_add, add_zero]
      exact .idle _ fun _ _ => Nat.cast_nonneg _
    obtain ⟨P, Z₁, E, S₁, C, hp, hb, hl, hr⟩ := h.exists_three_rounds hz
    have hz₁ : ∅ ∉ Z₁ := fun he => hz (hp ▸ Multiset.mem_add.mpr (.inr he))
    rw [Nat.succ_mul k] at hk
    obtain ⟨Q, Z', F, S', C', hq, hb', hn, ht⟩ := ih hb hz₁
      ((min_le_left _ _).trans (by have := hl.trans hk; omega))
    refine ⟨P + Q, Z', F, S', C' + C, by rw [hp, hq, add_assoc], hb', hn, ?_⟩
    rw [Nat.mul_succ, add_comm (3 * k), whole_add, add_assoc (targetTerms P),
      ← add_assoc _ C', add_assoc (targetTerms P)]
    apply hr.append
    simp only [termWeights_add]
    exact ((ProofRounds.idle _ (w := termWeights (targetTerms P)) fun _ _ =>
      Nat.cast_nonneg _).add (by simpa only [termWeights_add] using ht)).add
        (.idle _ fun _ _ => Nat.cast_nonneg _)

/--
In at most 6 n² rounds, set aside at least half of the targets of a
monotonicity-free identity with no empty target. The residual identity
has no monotonicity terms and at most half as many targets.
-/
public theorem Balanced.exists_half_targets {Z : Multiset (Finset V)}
    {D : Multiset (CondTerm V)} {S : Multiset (Finset V × Finset V)}
    (h : Balanced Z D 0 S) (hz : ∅ ∉ Z) :
    ∃ P Z' E S' C, Z = P + Z' ∧ Balanced Z' E 0 S' ∧ Z'.card ≤ Z.card / 2 ∧
      ProofRounds (6 * Fintype.card V ^ 2) (termWeights D)
        (termWeights (targetTerms P + E + C)) := by
  rw [show 6 * Fintype.card V ^ 2 = 3 * (2 * Fintype.card V ^ 2) by ring]
  apply phase _ _ h hz
  apply (min_le_right _ _).trans
  rw [mul_comm 2, mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/- Repeated halving exhausts any bag with fewer than 2 ^ j targets. -/
private theorem depth (j : ℕ) {Z : Multiset (Finset V)} {D : Bag V}
    {S : Multiset (Finset V × Finset V)} (h : Balanced Z D 0 S) (hz : ∅ ∉ Z)
    (hn : Z.card < 2 ^ j) : Reaches (6 * Fintype.card V ^ 2 * j) D Z := by
  induction j generalizing Z D S with
  | zero =>
    rw [pow_zero] at hn
    rw [Multiset.card_eq_zero.mp (show Z.card = 0 by omega)]
    exact ⟨D, .idle _ fun _ _ => Nat.cast_nonneg _, Multiset.zero_le _⟩
  | succ j ih =>
    obtain ⟨P, Z', E, S', C, hp, hb, hhalf, hr⟩ := h.exists_half_targets hz
    have hz' : ∅ ∉ Z' := fun he => hz (hp ▸ Multiset.mem_add.mpr (.inr he))
    rw [pow_succ] at hn
    have ht := ih hb hz' (by omega)
    rw [hp, Nat.mul_succ, add_comm (_ * j)]
    exact (ht.extra C P).prefix hr

------------------------------------------------------------
-- The First and Last Rounds
------------------------------------------------------------

omit [Fintype V] in
private theorem lift_sources {D D' : Bag V}
    (h : Multiset.Rel (fun s t => s.given ⊆ t.given ∧ s.target = t.target) D D') :
    Batch D D' := by
  induction h with
  | zero => exact Batch.idle _
  | @cons t u _ _ h _ ih =>
    have hs := Batch.step (ProofStep.submodularity t.given t.target u.given)
    rw [ProofStep.consumes, ProofStep.produces, Finset.union_eq_right.mpr h.1] at hs
    have he : (⟨u.given, t.target⟩ : CondTerm V) = u := by rw [h.2]
    rw [he] at hs
    rw [← Multiset.singleton_add, ← Multiset.singleton_add]
    exact hs.add ih

omit [Fintype V] in
private theorem lower_targets {Z Z' : Multiset (Finset V)} (h : Multiset.Rel (· ⊆ ·) Z Z') :
    Batch (targetTerms Z') (targetTerms Z) ∧ (∅ ∉ Z → ∅ ∉ Z') := by
  induction h with
  | zero => exact ⟨Batch.idle _, id⟩
  | @cons X Y _ _ h _ ih =>
    have hs := Batch.step (ProofStep.monotonicity X Y)
    rw [ProofStep.consumes, ProofStep.produces, Finset.union_eq_right.mpr h] at hs
    rw [whole_cons, whole_cons]
    refine ⟨hs.add ih.1, fun hz he => ?_⟩
    rcases Multiset.mem_cons.mp he with he | he
    · subst Y
      exact hz (Multiset.mem_cons.mpr (.inl (Finset.subset_empty.mp h).symm))
    · exact ih.2 (fun h' => hz (Multiset.mem_cons_of_mem h')) he

omit [Fintype V] in
/- Once postponed, a monotonicity down to the empty set can be treated as
an additional target. Ignore trivial monotonicities. -/
private theorem extra_targets {Z : Multiset (Finset V)} {D : Bag V}
    {M S : Multiset (Finset V × Finset V)} (h : Balanced Z D M S)
    (hm : ∀ p ∈ M, p.1 = ∅) (hz : ∅ ∉ Z) :
    ∃ T, Z ≤ T ∧ ∅ ∉ T ∧ Balanced T D 0 S := by
  let U := M.map Prod.snd
  let T := U.filter (· ≠ ∅)
  refine ⟨Z + T, Multiset.le_add_right _ _, fun he => ?_, fun g hg => ?_⟩
  · exact (Multiset.mem_filter.mp ((Multiset.mem_add.mp he).resolve_left hz)).2 rfl
  have ht : (T.map g).sum = (M.map (monoVal g)).sum := by
    have he : (U.map g) = M.map (monoVal g) := by
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun p hp => by simp [monoVal, hm p hp, hg]
    rw [← he]
    have hzero : ((U.filter fun X => ¬ X ≠ ∅).map g).sum = 0 := by
      refine Multiset.sum_eq_zero fun x hx => ?_
      obtain ⟨X, hx₁, rfl⟩ := Multiset.mem_map.mp hx
      have he : X = ∅ := not_not.mp (Multiset.mem_filter.mp hx₁).2
      rw [he, hg]
    conv_rhs => rw [← Multiset.filter_add_not (· ≠ ∅) U, Multiset.map_add,
      Multiset.sum_add, hzero, add_zero]
  rw [Multiset.map_add, Multiset.sum_add, ht, Multiset.map_zero, Multiset.sum_zero, add_zero]
  exact h g hg

omit [Fintype V] in
/--
Eliminate monotonicity from the identity at the cost of one initial
and one final round. The initial round preserves the source count.
The final round recovers all the original targets from the new targets,
possibly leaving extra terms.
-/
public theorem Balanced.exists_without_monotonicity [Finite V] {Z : Multiset (Finset V)}
    {D : Multiset (CondTerm V)} {M S : Multiset (Finset V × Finset V)}
    (h : Balanced Z D M S) (hz : ∅ ∉ Z) :
    ∃ D' T S' C, D'.card = D.card ∧ ∅ ∉ T ∧ Balanced T D' 0 S' ∧
      ProofRound (termWeights D) (termWeights D') ∧
      ProofRound (termWeights (targetTerms T)) (termWeights (targetTerms Z + C)) := by
  obtain ⟨Z', D', M', S', hb, hZ, hD, hm⟩ := h.exists_postponed
  obtain ⟨ht, hz'⟩ := lower_targets hZ
  obtain ⟨T, hzt, h0, hbal⟩ := extra_targets hb hm (hz' hz)
  obtain ⟨C, rfl⟩ := exists_add_of_le hzt
  refine ⟨D', _, S', targetTerms C, (Multiset.card_eq_card_of_rel hD).symm, h0, hbal,
    lift_sources hD, ?_⟩
  rw [whole_add]
  exact ht.add (Batch.idle _)

/- The number of targets, including extra ones, is at most the original
number of sources. Increasing their conditioning sets preserves this count. -/
private theorem small_depth {Z : Multiset (Finset V)} {D : Bag V}
    {M S : Multiset (Finset V × Finset V)} (h : Balanced Z D M S) (hz : ∅ ∉ Z)
    {j : ℕ} (hn : D.card < 2 ^ j) :
    Reaches (6 * Fintype.card V ^ 2 * j + 2) D Z := by
  obtain ⟨D', T, S', C, hc, h0, hbal, hfirst, hlast⟩ := h.exists_without_monotonicity hz
  have hsize : T.card < 2 ^ j := by
    obtain ⟨U, _, hu, hd, _, hd', hs'⟩ := clean hbal
    obtain ⟨_, A, E, he, _, _, ha⟩ := hu.counting_bounds h0 hd' hs'
    have hle := Multiset.card_le_card hd
    rw [he, Multiset.card_add, targetTerms, Multiset.card_map, hc] at hle
    omega
  obtain ⟨E, he, hzE⟩ := depth j hbal h0 hsize
  obtain ⟨F, rfl⟩ := exists_add_of_le hzE
  refine ⟨targetTerms Z + C + F, ?_, (Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)⟩
  have ht : Batch (targetTerms T) (targetTerms Z + C) := hlast
  exact .cons hfirst (he.append (.cons (ht.add (Batch.idle F))
    (.nil fun _ _ => Nat.cast_nonneg _)))

private theorem part_depth {lam : Finset V → ℕ} {w : Finset V → Finset V → ℕ}
    (h0 : lam ∅ = 0) (hw : (∑ X, ∑ Y, w X Y) ≤ 5 ^ (2 ^ Fintype.card V))
    (h : 0 < ∑ B, lam B → ∃ μ σ, IsIntegralShannonFlow lam w μ σ) :
    ∃ v, ProofRounds (18 * Fintype.card V ^ 2 * 2 ^ Fintype.card V + 2)
      (fun X Y => (w X Y : ℝ)) v ∧ ∀ B, (lam B : ℝ) ≤ v ∅ B := by
  by_cases hp : 0 < ∑ B, lam B
  · obtain ⟨μ, σ, hi⟩ := h hp
    obtain ⟨Z, hZ, _⟩ := exists_count_eq lam
    obtain ⟨D, hD⟩ := exists_count_term_eq w
    have hz : ∅ ∉ Z := fun he => (Multiset.count_pos.mpr he).ne' ((hZ ∅).trans h0)
    rw [← show (fun B => Z.count B) = lam from funext hZ,
      ← show (fun X Y => D.count ⟨X, Y⟩) = w from funext fun X => funext (hD X)] at hi
    obtain ⟨M, S, hb, _, _⟩ := hi.exists_balanced
    have hd : D.card < 2 ^ (3 * 2 ^ Fintype.card V) := by
      rw [← sum_count_term, pow_mul]
      simp only [hD]
      exact hw.trans_lt (Nat.pow_lt_pow_left (by decide) (Nat.two_pow_pos _).ne')
    obtain ⟨E, he, hle⟩ := small_depth hb hz hd
    rw [show 6 * Fintype.card V ^ 2 * (3 * 2 ^ Fintype.card V) =
      18 * Fintype.card V ^ 2 * 2 ^ Fintype.card V by ring] at he
    refine ⟨termWeights E, ?_, fun B => Nat.cast_le.mpr ?_⟩
    · have heq : termWeights D = fun X Y => (w X Y : ℝ) := by
        funext X Y
        rw [termWeights, hD]
      rwa [heq] at he
    · rw [← hZ B, ← Multiset.count_map_eq_count' (fun B => (⟨∅, B⟩ : CondTerm V)) Z
        (fun _ _ e => congrArg CondTerm.target e) B]
      exact Multiset.count_le_of_le _ hle
  · refine ⟨_, .idle _ fun _ _ => Nat.cast_nonneg _, fun B => Nat.cast_le.mpr ?_⟩
    exact (Finset.single_le_sum (f := lam) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ B)).trans ((not_lt.mp hp).trans (Nat.zero_le _))

/--
Every integral Shannon-flow inequality on n variables with no empty
target has a weighted proof in at most 18 n² 2ⁿ + 2 parallel rounds.
Empty rounds pad shorter proofs to the same depth.
-/
public theorem IsIntegralShannonFlow.exists_proofRounds {lam : Finset V → ℕ}
    {w μ σ : Finset V → Finset V → ℕ} (h : IsIntegralShannonFlow lam w μ σ)
    (h0 : lam ∅ = 0) :
    ∃ v, ProofRounds (18 * Fintype.card V ^ 2 * 2 ^ Fintype.card V + 2)
      (fun X Y => (w X Y : ℝ)) v ∧ ∀ B, (lam B : ℝ) ≤ v ∅ B := by
  obtain ⟨n, c, a, b, hc, hp, ha, hb⟩ := h.exists_bounded_decomposition h0
  simp only [ha, hb]
  exact ProofRounds.conic_combination (a := fun i X Y => (b i X Y : ℝ))
    (lam := fun i B => (a i B : ℝ)) (fun i => (hc i).le)
    fun i => ⟨_, le_rfl, part_depth (hp i).1 (hp i).2.1 (hp i).2.2⟩

end Polymatroid
