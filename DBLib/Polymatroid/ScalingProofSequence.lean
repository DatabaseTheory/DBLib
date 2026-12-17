/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.IdentityForm
public import DBLib.Polymatroid.Route
public import DBLib.Polymatroid.WeightedProofSequence
public import DBLib.Polymatroid.WitnessSize
public import Mathlib.Data.Nat.Log
import DBLib.Polymatroid.HeavyTerm
import DBLib.Polymatroid.ProofSequenceExistence
import DBLib.Polymatroid.SourceSize
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Short proof sequences for arbitrary integral Shannon-flow
inequalities. The number of steps depends on the weights only
through the logarithm of the number of targets.

Fix a threshold `θ`. A push follows a route of source terms with
weight at least `θ` to a target or to a submodularity term with
weight at least `θ`, and uses up `θ` units of it. All steps of the
push have weight `θ`, so their number does not depend on `θ`.

A phase repeats pushes with the same threshold until at most half
of the targets are left. At the start of a phase, unneeded source
terms are set aside, so that the witness is small and few pushes
are enough. When few targets are left, a proof sequence with steps
of unit weight finishes the proof.

Key declarations:

* `Polymatroid.IsRoute.exists_walk`
* `Polymatroid.Balanced.exists_weightedProves`
* `Polymatroid.IsIntegralShannonFlow.exists_weightedProves`
-/

namespace Polymatroid

variable {V : Type*} [DecidableEq V]

------------------------------------------------------------
-- Moving along a Route
------------------------------------------------------------

/--
Let the source terms in `r` lead from `S` to `Z`. Then at most
`2 * r.length + 1` steps turn `h(S)` and these source terms into
`h(Z)` and some other terms `ℰ`. Nothing is lost: both sides are
equal for every set function that vanishes on the empty set.
-/
public theorem IsRoute.exists_walk {S Z : Finset V} {r : List (CondTerm V)}
    (hr : IsRoute ∅ S r Z) :
    ∃ (steps : List (ProofStep V)) (ℰ : Multiset (CondTerm V)),
      steps.length ≤ 2 * r.length + 1 ∧
      IsProofSequence steps ((⟨∅, S⟩ : CondTerm V) ::ₘ ↑r) (⟨∅, Z⟩ ::ₘ ℰ) ∧
      ∀ g : Finset V → ℝ, g ∅ = 0 →
        g S + ((r : Multiset (CondTerm V)).map (condVal g)).sum =
          g Z + (ℰ.map (condVal g)).sum := by
  induction r generalizing S with
  | nil =>
    have hZ : Z ∪ S = S := Finset.union_eq_right.mpr hr
    have h := (ProofStep.decomposition Z S).isProofSequence 0
    simp only [ProofStep.consumes, ProofStep.produces, hZ, zero_add] at h
    refine ⟨_, {⟨Z, S⟩}, le_rfl, h, fun g _ => ?_⟩
    simp only [Multiset.coe_nil, Multiset.map_zero, Multiset.sum_zero, Multiset.map_singleton,
      Multiset.sum_singleton, condVal, hZ]
    ring
  | cons s rest ih =>
    obtain ⟨X, Y⟩ := s
    obtain ⟨hX, hRest⟩ := hr
    rw [Finset.empty_union] at hRest
    obtain ⟨steps, ℰ, hLen, hSeq, hSum⟩ := ih hRest
    have hXS : X ∪ S = S := Finset.union_eq_right.mpr hX
    have h₁ := (ProofStep.decomposition X S).isProofSequence ({⟨X, Y⟩} + ↑rest)
    have h₂ := (ProofStep.composition X Y).isProofSequence ({⟨X, S⟩} + ↑rest)
    have h₃ := hSeq.add_right {⟨X, S⟩}
    simp only [ProofStep.consumes, ProofStep.produces, Multiset.insert_eq_cons, hXS,
      ← Multiset.singleton_add] at h₁ h₂ h₃
    have h := (h₁.append_of_eq h₂ (by abel)).append_of_eq h₃ (by abel)
    refine ⟨[.decomposition X S] ++ [.composition X Y] ++ steps, ⟨X, S⟩ ::ₘ ℰ, ?_, ?_,
      fun g hg => ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · convert h using 1
      · simp only [← Multiset.cons_coe, ← Multiset.singleton_add]
        abel
      · simp only [← Multiset.singleton_add]
        abel
    · have h := hSum g hg
      simp only [← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons, condVal, hXS] at h ⊢
      linarith

/-
A route from the empty set to a nonempty set starts with a source
term `h(Y)`, so no `h(∅)` is needed.
-/
private theorem IsRoute.exists_walk_empty {Z : Finset V} {r : List (CondTerm V)}
    (hr : IsRoute ∅ ∅ r Z) (hZ : Z ≠ ∅) :
    ∃ (steps : List (ProofStep V)) (ℰ : Multiset (CondTerm V)),
      steps.length ≤ 2 * r.length ∧ IsProofSequence steps ↑r (⟨∅, Z⟩ ::ₘ ℰ) ∧
      ∀ g : Finset V → ℝ, g ∅ = 0 →
        ((r : Multiset (CondTerm V)).map (condVal g)).sum = g Z + (ℰ.map (condVal g)).sum := by
  cases r with
  | nil => exact absurd (Finset.subset_empty.mp hr) hZ
  | cons s rest =>
    obtain ⟨X, Y⟩ := s
    obtain ⟨hX, hRest⟩ := hr
    obtain rfl := Finset.subset_empty.mp hX
    rw [Finset.empty_union, Finset.empty_union] at hRest
    obtain ⟨steps, ℰ, hLen, hSeq, hSum⟩ := hRest.exists_walk
    refine ⟨steps, ℰ, ?_, hSeq, fun g hg => ?_⟩
    · rw [List.length_cons]
      omega
    · rw [← hSum g hg, ← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons, condVal,
        Finset.empty_union, hg, sub_zero]

------------------------------------------------------------
-- One Push
------------------------------------------------------------

/- The weights of a bag of terms. -/
private def weights (𝒟 : Multiset (CondTerm V)) (X Y : Finset V) : ℝ := 𝒟.count ⟨X, Y⟩

/- The targets as terms. -/
private def targetTerms (𝒵 : Multiset (Finset V)) : Multiset (CondTerm V) :=
  𝒵.map fun B => ⟨∅, B⟩

private theorem weights_add (𝒟 𝒟' : Multiset (CondTerm V)) :
    weights (𝒟 + 𝒟') = fun X Y => weights 𝒟 X Y + weights 𝒟' X Y := by
  funext X Y
  simp only [weights, Multiset.count_add, Nat.cast_add]

/- Terms that no step touches can be added. -/
private theorem exists_add {steps : List (WeightedStep V)} {𝒟 𝒟' : Multiset (CondTerm V)}
    (h : IsWeightedProofSequence steps (weights 𝒟) (weights 𝒟')) (ℛ : Multiset (CondTerm V)) :
    IsWeightedProofSequence steps (weights (𝒟 + ℛ)) (weights (𝒟' + ℛ)) := by
  rw [weights_add, weights_add]
  exact h.add_right fun X Y => Nat.cast_nonneg _

/- Run a proof sequence with weight `θ` for every step. -/
private theorem exists_scaled {steps : List (ProofStep V)} {𝒟 𝒟' : Multiset (CondTerm V)}
    (h : IsProofSequence steps 𝒟 𝒟') (θ : ℕ) (ℛ : Multiset (CondTerm V)) :
    ∃ steps' : List (WeightedStep V), steps'.length = steps.length ∧
      IsWeightedProofSequence steps' (weights (θ • 𝒟 + ℛ)) (weights (θ • 𝒟' + ℛ)) := by
  have hScale : ∀ 𝒟 : Multiset (CondTerm V),
      weights (θ • 𝒟) = fun X Y => (θ : ℝ) * 𝒟.count ⟨X, Y⟩ := fun 𝒟 => by
    funext X Y
    rw [weights, Multiset.count_nsmul, Nat.cast_mul]
  refine ⟨_, ?_, exists_add (by
    rw [hScale, hScale]
    exact h.isWeightedProofSequence.scale (Nat.cast_nonneg (α := ℝ) θ)) ℛ⟩
  rw [List.length_map, List.length_map]

/- A bag contains `θ` copies of a bag without repetitions if each member occurs `θ` times. -/
private theorem nsmul_le {α : Type*} [DecidableEq α] {θ : ℕ} {s t : Multiset α} (hs : s.Nodup)
    (h : ∀ a ∈ s, θ ≤ t.count a) : θ • s ≤ t := by
  refine Multiset.le_iff_count.mpr fun a => ?_
  rw [Multiset.count_nsmul]
  by_cases ha : a ∈ s
  · rw [Multiset.count_eq_one_of_mem hs ha, mul_one]
    exact h a ha
  · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
    exact Nat.zero_le _

variable [Fintype V]

/-
One push. If more than `3 * 4 ^ n * θ` targets are left, then few
steps of weight `θ` produce targets `𝒬` that can be set aside, or
use up a submodularity term. The targets and the submodularity
terms together become fewer by `θ`.
-/
private theorem Balanced.exists_push {𝒵 : Multiset (Finset V)} {𝒟 : Multiset (CondTerm V)}
    {ℳ 𝒮 : Multiset (Finset V × Finset V)} (hBal : Balanced 𝒵 𝒟 ℳ 𝒮) (h𝒵 : ∅ ∉ 𝒵) {θ : ℕ}
    (hθ : 0 < θ) (hlt : 3 * 4 ^ Fintype.card V * θ < 𝒵.card) :
    ∃ (steps : List (WeightedStep V)) (𝒵' 𝒬 : Multiset (Finset V)) (𝒟' : Multiset (CondTerm V))
      (𝒮' : Multiset (Finset V × Finset V)), steps.length ≤ 2 * 2 ^ Fintype.card V + 2 ∧
      IsWeightedProofSequence steps (weights 𝒟) (weights (𝒟' + targetTerms 𝒬)) ∧
      Balanced 𝒵' 𝒟' ℳ 𝒮' ∧ 𝒵 = 𝒵' + 𝒬 ∧ 𝒵'.card + 𝒮'.card + θ ≤ 𝒵.card + 𝒮.card := by
  -- Follow a short route to a set `Z`.
  have hWalk : ∀ {Z}, IsHeavilyReachable (weights 𝒟) θ Z → Z ≠ ∅ →
      ∃ (steps : List (ProofStep V)) (𝒰 ℰ ℛ : Multiset (CondTerm V)),
        steps.length ≤ 2 * 2 ^ Fintype.card V ∧ θ • 𝒰 + ℛ = 𝒟 ∧
        IsProofSequence steps 𝒰 (⟨∅, Z⟩ ::ₘ ℰ) ∧ ∀ g : Finset V → ℝ, g ∅ = 0 →
          (𝒰.map (condVal g)).sum = g Z + (ℰ.map (condVal g)).sum := by
    rintro Z ⟨r, hHeavy, hr⟩ hZ
    obtain ⟨r, hSub, hr, hNodup⟩ := hr.exists_short
    obtain ⟨steps, ℰ, hLen, hSeq, hSum⟩ := hr.exists_walk_empty hZ
    obtain ⟨ℛ, hℛ⟩ := Multiset.le_iff_exists_add.mp (nsmul_le (θ := θ) (t := 𝒟)
      (Multiset.coe_nodup.mpr (List.Nodup.of_map _ hNodup)) fun s hs =>
        Nat.cast_le.mp (hHeavy s (hSub.subset (Multiset.mem_coe.mp hs))))
    refine ⟨steps, ↑r, ℰ, ℛ, hLen.trans (Nat.mul_le_mul_left 2 ?_), hℛ.symm, hSeq, hSum⟩
    rw [← List.length_map (f := CondTerm.given), ← Fintype.card_finset]
    exact hNodup.length_le_card
  have h𝒵₀ : 𝒵 ≠ 0 := fun h => by
    rw [h, Multiset.card_zero] at hlt
    exact Nat.not_lt_zero _ hlt
  obtain ⟨μ, σ, hInt, hσ, _⟩ := hBal.isIntegralShannonFlow h𝒵₀
  rcases exists_heavy_target_or_submodularity (θ := θ)
    (hInt.witness.map Nat.cast_zero Nat.mono_cast) hInt.excess_eq (Nat.cast_nonneg θ) (by
      rw [← Nat.cast_sum, Multiset.sum_count_eq_card fun B _ => Finset.mem_univ B]
      exact_mod_cast hlt) with ⟨B, hB, hHeavy⟩ | ⟨I, J, hI, hJ, hIJ, hHeavy⟩
  · -- Produce a target and set it aside.
    have hHeavy := Nat.cast_le.mp hHeavy
    have hB₀ : B ≠ ∅ := fun h => h𝒵 (h ▸ Multiset.count_pos.mp (hθ.trans_le hHeavy))
    obtain ⟨steps, 𝒰, ℰ, ℛ, hLen, rfl, hSeq, hSum⟩ := hWalk hB hB₀
    obtain ⟨𝒵', rfl⟩ := Multiset.le_iff_exists_add.mp (nsmul_le (θ := θ) (s := {B}) (t := 𝒵)
      (Multiset.nodup_singleton B) fun A hA => Multiset.mem_singleton.mp hA ▸ hHeavy)
    obtain ⟨steps', hLen', hSeq'⟩ := exists_scaled hSeq θ ℛ
    refine ⟨steps', 𝒵', θ • {B}, θ • ℰ + ℛ, 𝒮, by omega, ?_, fun g hg => ?_,
      add_comm _ _, ?_⟩
    · convert hSeq' using 2
      rw [targetTerms, Multiset.map_nsmul, Multiset.map_singleton, ← Multiset.singleton_add,
        nsmul_add]
      abel
    · have h := hBal g hg
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
        hSum g hg, Multiset.map_singleton, Multiset.sum_singleton, nsmul_add] at h ⊢
      linarith
    · simp only [Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton]
      omega
  · -- Use up a submodularity term.
    have hHeavy := (Nat.cast_le.mp hHeavy).trans (hσ I J)
    have hI₀ : I ≠ ∅ := fun h => hIJ (by rwa [h, Finset.empty_union])
    obtain ⟨steps, 𝒰, ℰ, ℛ, hLen, rfl, hSeq, hSum⟩ := hWalk hI hI₀
    obtain ⟨𝒮', rfl⟩ := Multiset.le_iff_exists_add.mp (nsmul_le (θ := θ) (s := {(I, J)}) (t := 𝒮)
      (Multiset.nodup_singleton _) fun p hp => Multiset.mem_singleton.mp hp ▸ hHeavy)
    have h₁ := (ProofStep.decomposition (I ∩ J) I).isProofSequence ℰ
    have h₂ := (ProofStep.submodularity (I ∩ J) I J).isProofSequence ({⟨∅, I ∩ J⟩} + ℰ)
    simp only [ProofStep.consumes, ProofStep.produces, Multiset.insert_eq_cons,
      Finset.union_eq_right.mpr (Finset.inter_subset_left (s₁ := I) (s₂ := J)),
      Finset.union_eq_right.mpr (Finset.inter_subset_right (s₁ := I) (s₂ := J)),
      ← Multiset.singleton_add] at h₁ h₂ hSeq
    obtain ⟨steps', hLen', hSeq'⟩ := exists_scaled
      ((hSeq.append_of_eq h₁ (by abel)).append_of_eq h₂ (by abel)) θ ℛ
    refine ⟨steps', 𝒵, 0, θ • ({⟨∅, I ∩ J⟩} + ℰ + {⟨J, I⟩}) + ℛ, 𝒮', ?_, ?_, fun g hg => ?_,
      (add_zero 𝒵).symm, ?_⟩
    · simp only [List.length_append, List.length_singleton] at hLen'
      omega
    · simpa only [targetTerms, Multiset.map_zero, add_zero] using hSeq'
    · have h := hBal g hg
      simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
        hSum g hg, Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul] at h ⊢
      simp only [condVal, subVal, Finset.empty_union, hg, Finset.union_comm J I] at h ⊢
      linarith
    · simp only [Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton]
      omega

------------------------------------------------------------
-- One Phase
------------------------------------------------------------

/-
One phase. Pushes with the same threshold `θ` are repeated until
at most `3 * 4 ^ n * θ` targets are left. The targets `𝒬` are set
aside. Each push uses up `θ` targets or submodularity terms.
-/
private theorem Balanced.exists_phase {𝒵 : Multiset (Finset V)} {𝒟 : Multiset (CondTerm V)}
    {ℳ 𝒮 : Multiset (Finset V × Finset V)} (hBal : Balanced 𝒵 𝒟 ℳ 𝒮) (h𝒵 : ∅ ∉ 𝒵) {θ : ℕ}
    (hθ : 0 < θ) :
    ∃ (steps : List (WeightedStep V)) (𝒵' 𝒬 : Multiset (Finset V)) (𝒟' : Multiset (CondTerm V))
      (𝒮' : Multiset (Finset V × Finset V)),
      θ * steps.length ≤ (2 * 2 ^ Fintype.card V + 2) * (𝒵.card + 𝒮.card) ∧
      IsWeightedProofSequence steps (weights 𝒟) (weights (𝒟' + targetTerms 𝒬)) ∧
      Balanced 𝒵' 𝒟' ℳ 𝒮' ∧ 𝒵 = 𝒵' + 𝒬 ∧ 𝒵'.card ≤ 3 * 4 ^ Fintype.card V * θ := by
  induction hm : 𝒵.card + 𝒮.card using Nat.strong_induction_on generalizing 𝒵 𝒟 𝒮 with
  | _ m ih =>
  by_cases hlt : 3 * 4 ^ Fintype.card V * θ < 𝒵.card
  · obtain ⟨steps₁, 𝒵₁, 𝒬₁, 𝒟₁, 𝒮₁, hLen₁, hSeq₁, hBal₁, rfl, hCard⟩ := hBal.exists_push h𝒵 hθ hlt
    obtain ⟨steps₂, 𝒵₂, 𝒬₂, 𝒟₂, 𝒮₂, hLen₂, hSeq₂, hBal₂, rfl, hDone⟩ := ih _ (by omega) hBal₁
      (fun h => h𝒵 (Multiset.mem_add.mpr (.inl h))) rfl
    refine ⟨steps₁ ++ steps₂, 𝒵₂, 𝒬₂ + 𝒬₁, 𝒟₂, 𝒮₂, ?_, ?_, hBal₂, add_assoc _ _ _, hDone⟩
    · rw [List.length_append, mul_add]
      calc θ * steps₁.length + θ * steps₂.length
          ≤ θ * (2 * 2 ^ Fintype.card V + 2) + (2 * 2 ^ Fintype.card V + 2) *
            ((𝒵₂ + 𝒬₂).card + 𝒮₁.card) := Nat.add_le_add (Nat.mul_le_mul_left θ hLen₁) hLen₂
        _ = (2 * 2 ^ Fintype.card V + 2) * ((𝒵₂ + 𝒬₂).card + 𝒮₁.card + θ) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (hCard.trans_eq hm)
    · have h := hSeq₁.append (exists_add hSeq₂ (targetTerms 𝒬₁))
      rwa [add_assoc, targetTerms, targetTerms, ← Multiset.map_add] at h
  · refine ⟨[], 𝒵, 0, 𝒟, 𝒮, Nat.zero_le _, ?_, hBal, (add_zero 𝒵).symm, not_lt.mp hlt⟩
    rw [targetTerms, Multiset.map_zero, add_zero]
    rfl

------------------------------------------------------------
-- All Phases
------------------------------------------------------------

/- The witness can be replaced by a small one. -/
private theorem Balanced.exists_small_witness {𝒵 : Multiset (Finset V)}
    {𝒟 : Multiset (CondTerm V)} {ℳ 𝒮 : Multiset (Finset V × Finset V)}
    (hBal : Balanced 𝒵 𝒟 ℳ 𝒮) (h𝒵 : 𝒵 ≠ 0) :
    ∃ ℳ' 𝒮', Balanced 𝒵 𝒟 ℳ' 𝒮' ∧ 𝒮'.card ≤ (Fintype.card V + 1).choose 2 * 𝒟.card := by
  obtain ⟨μ, σ, hInt, _⟩ := hBal.isIntegralShannonFlow h𝒵
  have hSize := hInt.sum_witness_le
  obtain ⟨ℳ', 𝒮', hBal', _, hCard⟩ := hInt.exists_balanced
  rw [sum_count_term] at hSize
  exact ⟨ℳ', 𝒮', hBal', by omega⟩

private theorem choose_two_le {n : ℕ} (hn : 0 < n) : (n + 1).choose 2 ≤ n ^ 2 := by
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  exact Nat.div_le_of_le_mul (by nlinarith)

/- The number of steps in a phase. -/
private theorem phase_length_le {n θ l z s : ℕ} (hn : 0 < n) (hθ : 0 < θ)
    (hLen : θ * l ≤ (2 * 2 ^ n + 2) * (z + s)) (hs : s ≤ n ^ 4 * z) (hz : z ≤ 12 * 4 ^ n * θ) :
    l ≤ 72 * n ^ 4 * 8 ^ n := by
  have h₂ : 2 ≤ 2 ^ n := Nat.le_self_pow hn.ne' 2
  have hPow : (8 : ℕ) ^ n = 2 ^ n * 4 ^ n := by
    rw [← mul_pow]
    norm_num
  have hz' : z ≤ n ^ 4 * z := Nat.le_mul_of_pos_left z (pow_pos hn 4)
  refine Nat.le_of_mul_le_mul_left (c := θ) ?_ hθ
  calc θ * l ≤ (2 * 2 ^ n + 2) * (z + s) := hLen
    _ ≤ (3 * 2 ^ n) * (2 * (n ^ 4 * z)) := Nat.mul_le_mul (by omega) (by omega)
    _ ≤ (3 * 2 ^ n) * (2 * (n ^ 4 * (12 * 4 ^ n * θ))) := by gcongr
    _ = θ * (72 * n ^ 4 * 8 ^ n) := by rw [hPow]; ring

/- All phases together. The targets end up in the bag of terms. -/
private theorem Balanced.exists_sequence {𝒵 : Multiset (Finset V)} {𝒟 : Multiset (CondTerm V)}
    {ℳ 𝒮 : Multiset (Finset V × Finset V)} (hBal : Balanced 𝒵 𝒟 ℳ 𝒮) (h𝒵 : ∅ ∉ 𝒵) :
    ∃ (steps : List (WeightedStep V)) (𝒟' : Multiset (CondTerm V)),
      steps.length ≤ 72 * Fintype.card V ^ 4 * 8 ^ Fintype.card V * (1 + Nat.log 2 𝒵.card) ∧
      IsWeightedProofSequence steps (weights 𝒟) (weights (𝒟' + targetTerms 𝒵)) := by
  induction hm : 𝒵.card using Nat.strong_induction_on generalizing 𝒵 𝒟 ℳ 𝒮 with
  | _ m ih =>
  subst hm
  by_cases h𝒵₀ : 𝒵 = 0
  · refine ⟨[], 𝒟, Nat.zero_le _, ?_⟩
    rw [h𝒵₀, targetTerms, Multiset.map_zero, add_zero]
    rfl
  have hn : 0 < Fintype.card V := by
    obtain ⟨B, hB⟩ := Multiset.exists_mem_of_ne_zero h𝒵₀
    obtain ⟨v, _⟩ := Finset.nonempty_iff_ne_empty.mpr fun h : B = ∅ => h𝒵 (h ▸ hB)
    exact Fintype.card_pos_iff.mpr ⟨v⟩
  set n := Fintype.card V
  -- Set aside the source terms that are not needed.
  obtain ⟨𝒟₁, ℳ₁, 𝒮₁, hLe, hBal₁, h𝒟₁⟩ := hBal.exists_few_source_terms
  obtain ⟨ℛ, rfl⟩ := Multiset.le_iff_exists_add.mp hLe
  by_cases hFew : 𝒵.card < 6 * 4 ^ n
  · -- Few targets are left, so steps of unit weight are enough.
    obtain ⟨μ, σ, hInt, _⟩ := hBal₁.isIntegralShannonFlow h𝒵₀
    obtain ⟨steps, ⟨𝒟₂, hSeq, hMem⟩, hLen⟩ := hInt.exists_short_proof h𝒵
    obtain ⟨ℰ, rfl⟩ := Multiset.le_iff_exists_add.mp hMem
    refine ⟨steps.map fun s => ⟨1, s⟩, ℰ + ℛ, ?_, ?_⟩
    · rw [List.length_map]
      have h₁ : 1 + 3 * (n + 1).choose 2 ≤ 4 * n ^ 2 := by
        have := choose_two_le hn
        have := pow_pos hn 2
        omega
      calc steps.length ≤ (1 + 3 * (n + 1).choose 2) * 𝒟₁.card := hLen
        _ ≤ (4 * n ^ 2) * (n ^ 2 * (6 * 4 ^ n)) :=
          Nat.mul_le_mul h₁ (h𝒟₁.trans (Nat.mul_le_mul_left _ hFew.le))
        _ = 24 * n ^ 4 * 4 ^ n := by ring
        _ ≤ 72 * n ^ 4 * 8 ^ n := by gcongr <;> norm_num
        _ ≤ _ := Nat.le_mul_of_pos_right _ (by omega)
    · have h := exists_add hSeq.isWeightedProofSequence ℛ
      rwa [add_assoc, add_comm (Multiset.map _ 𝒵)] at h
  · -- A phase leaves at most half of the targets.
    rw [not_lt] at hFew
    obtain ⟨ℳ₂, 𝒮₂, hBal₂, h𝒮₂⟩ := hBal₁.exists_small_witness h𝒵₀
    have hPos : 0 < 6 * 4 ^ n := by positivity
    set θ := 𝒵.card / (6 * 4 ^ n)
    have hθ : 0 < θ := Nat.div_pos hFew hPos
    have hLower : 6 * 4 ^ n * θ ≤ 𝒵.card := Nat.mul_div_le _ _
    have hUpper : 𝒵.card < 6 * 4 ^ n * (θ + 1) := Nat.lt_mul_div_succ _ hPos
    obtain ⟨steps₁, 𝒵', 𝒬, 𝒟', 𝒮', hLen₁, hSeq₁, hBal', hSplit, hHalf⟩ := hBal₂.exists_phase h𝒵 hθ
    have hHalf' : 𝒵'.card ≤ 𝒵.card / 2 := by
      rw [Nat.le_div_iff_mul_le two_pos]
      nlinarith
    have hTwo : 2 ≤ 𝒵.card := by omega
    obtain ⟨steps₂, 𝒟₂, hLen₂, hSeq₂⟩ := ih 𝒵'.card (by omega) hBal'
      (fun h => h𝒵 (hSplit ▸ Multiset.mem_add.mpr (.inl h))) rfl
    refine ⟨steps₁ ++ steps₂, 𝒟₂ + ℛ, ?_, ?_⟩
    · have hSteps₁ := phase_length_le hn hθ hLen₁ (h𝒮₂.trans ((Nat.mul_le_mul
        (choose_two_le hn) h𝒟₁).trans_eq (by ring))) (by nlinarith)
      have hLog : 1 + Nat.log 2 𝒵'.card ≤ Nat.log 2 𝒵.card := by
        have h₁ := Nat.log_mono_right (b := 2) hHalf'
        rw [Nat.log_div_base] at h₁
        have h₂ := Nat.log_pos one_lt_two hTwo
        omega
      rw [List.length_append, mul_add, mul_one]
      exact Nat.add_le_add hSteps₁ (hLen₂.trans (Nat.mul_le_mul_left _ hLog))
    · have h := exists_add (hSeq₁.append (exists_add hSeq₂ (targetTerms 𝒬))) ℛ
      convert h using 2
      rw [hSplit, targetTerms, targetTerms, targetTerms, Multiset.map_add]
      abel

/--
Short proof sequences. An integral Shannon-flow inequality with
source terms `𝒟` and targets `𝒵` has a weighted proof sequence
whose length is at most `72 * n ^ 4 * 8 ^ n` times one plus the
logarithm of the number of targets, where `n` is the size of `V`.
-/
public theorem Balanced.exists_weightedProves {𝒵 : Multiset (Finset V)}
    {𝒟 : Multiset (CondTerm V)} {ℳ 𝒮 : Multiset (Finset V × Finset V)}
    (hBal : Balanced 𝒵 𝒟 ℳ 𝒮) (h𝒵 : ∅ ∉ 𝒵) :
    ∃ steps : List (WeightedStep V),
      WeightedProves steps (fun X Y => 𝒟.count ⟨X, Y⟩) (fun B => 𝒵.count B) ∧
      steps.length ≤ 72 * Fintype.card V ^ 4 * 8 ^ Fintype.card V * (1 + Nat.log 2 𝒵.card) := by
  obtain ⟨steps, 𝒟', hLen, hSeq⟩ := hBal.exists_sequence h𝒵
  refine ⟨steps, ⟨_, hSeq, fun B => Nat.cast_le.mpr ?_⟩, hLen⟩
  have hInj : Function.Injective fun B : Finset V => (⟨∅, B⟩ : CondTerm V) :=
    fun _ _ h => congrArg CondTerm.target h
  rw [Multiset.count_add, targetTerms, Multiset.count_map_eq_count' _ 𝒵 hInj B]
  exact Nat.le_add_left _ _

/-- The same bound for an integral Shannon-flow inequality given by its weights. -/
public theorem IsIntegralShannonFlow.exists_weightedProves {lam : Finset V → ℕ}
    {w μ σ : Finset V → Finset V → ℕ} (hInt : IsIntegralShannonFlow lam w μ σ)
    (hEmpty : lam ∅ = 0) :
    ∃ steps : List (WeightedStep V),
      WeightedProves steps (fun X Y => (w X Y : ℝ)) (fun B => (lam B : ℝ)) ∧
      steps.length ≤
        72 * Fintype.card V ^ 4 * 8 ^ Fintype.card V * (1 + Nat.log 2 (∑ B, lam B)) := by
  obtain ⟨𝒵, h𝒵, hCard⟩ := exists_count_eq lam
  obtain ⟨𝒟, h𝒟⟩ := exists_count_term_eq w
  obtain rfl : (fun B => 𝒵.count B) = lam := funext h𝒵
  obtain rfl : (fun X Y => 𝒟.count ⟨X, Y⟩) = w := funext fun X => funext fun Y => h𝒟 X Y
  obtain ⟨ℳ, 𝒮, hBal, _, _⟩ := hInt.exists_balanced
  rw [← hCard]
  exact hBal.exists_weightedProves (Multiset.count_eq_zero.mp hEmpty)

end Polymatroid
