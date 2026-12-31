/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

public import DBLib.Polymatroid.SparseRounds
import DBLib.Polymatroid.IntegralSolution
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Joint sparsification of a sequence of rounds. Cut the proof at each
intermediate unconditional term. A piece may receive or give away
unconditional weight at each cut. Follow conditional terms through the
cuts, splitting their weight among later uses and contracting consecutive
increases of the conditioning set. Each piece then needs at most three
steps. Carathéodory's theorem for cones preserves the endpoints and the
net transfer at each cut using only a few pieces.

Key declarations:

* `Polymatroid.ProofRounds.exists_jointly_sparse_sequence`
* `Polymatroid.IsShannonFlowInequality.exists_short_weightedProves`
-/

namespace Polymatroid

namespace Joint

private abbrev Weights (V : Type*) := Finset V → Finset V → ℝ
private abbrev Row (V : Type*) := Finset V → ℝ
private abbrev Transfers (V : Type*) (r : ℕ) := Fin r → Row V

variable {V : Type*} [DecidableEq V] {w u v z : Weights V} {k l m r : ℕ}

/- One uninterrupted part of a proof, with an upper bound on its length. -/
private def Run (w u : Weights V) (k : ℕ) : Prop :=
  (∀ X Y, 0 ≤ w X Y) ∧ ∃ s, IsWeightedProofSequence s w u ∧ s.length ≤ k

private theorem Run.idle (hw : ∀ X Y, 0 ≤ w X Y) : Run w w 0 :=
  ⟨hw, [], rfl, le_rfl⟩

private theorem Run.add (h : Run w u k) (g : Run v z l) : Run (w + v) (u + z) (k + l) := by
  obtain ⟨hw, s, hs, hn⟩ := h
  obtain ⟨hv, t, ht, hm⟩ := g
  exact ⟨fun X Y => add_nonneg (hw X Y) (hv X Y), _, hs.add ht hw hv,
    by rw [List.length_append]; exact Nat.add_le_add hn hm⟩

private theorem Run.append (h : Run w u k) (g : Run u v l) : Run w v (k + l) := by
  obtain ⟨hw, s, hs, hn⟩ := h
  obtain ⟨_, t, ht, hm⟩ := g
  exact ⟨hw, _, hs.append ht, by rw [List.length_append]; exact Nat.add_le_add hn hm⟩

private theorem Run.scale (h : Run w u k) {c : ℝ} (hc : 0 ≤ c) : Run (c • w) (c • u) k := by
  obtain ⟨hw, s, hs, hn⟩ := h
  exact ⟨fun X Y => mul_nonneg hc (hw X Y), _, hs.scale hc, by rwa [List.length_map]⟩

private theorem Run.mono (h : Run w u k) (hk : k ≤ l) : Run w u l := by
  obtain ⟨hw, s, hs, hn⟩ := h
  exact ⟨hw, s, hs, hn.trans hk⟩

private theorem Run.step (s : ProofStep V) {c : ℝ} (hc : 0 ≤ c) :
    Run (c • termWeights s.consumes) (c • termWeights s.produces) 1 := by
  refine ⟨fun _ _ => mul_nonneg hc (Nat.cast_nonneg _), [⟨c, s⟩], ?_, le_rfl⟩
  refine ⟨hc, fun _ _ => le_rfl, ?_⟩
  simp [IsWeightedProofSequence, WeightedStep.apply, funext_iff, termWeights]

------------------------------------------------------------
-- Unconditional Transfers Between Rounds
------------------------------------------------------------

private def put (a : Row V) : Weights V := fun X => if X = ∅ then a else 0

private theorem put_add (a b : Row V) : put (a + b) = put a + put b := by
  funext X
  by_cases h : X = ∅ <;> simp [put, h]

private theorem put_scale (c : ℝ) (a : Row V) : put (c • a) = c • put a := by
  funext X
  by_cases h : X = ∅ <;> simp [put, h]

private theorem put_zero : put (0 : Row V) = 0 := by
  funext X
  simp [put]

omit [DecidableEq V] in
private theorem cons_add {a b : Row V} {f g : Transfers V r} :
    Fin.cons a f + Fin.cons b g = (Fin.cons (a + b) (f + g) : Transfers V (r + 1)) := by
  funext i
  cases i using Fin.cases <;> simp

omit [DecidableEq V] in
private theorem cons_zero :
    (Fin.cons (0 : Row V) (0 : Transfers V r) : Transfers V (r + 1)) = 0 := by
  funext i
  cases i using Fin.cases <;> simp

/- At a cut a positive transfer supplies weight to this piece and a
negative transfer hands weight to another piece. Each Run starts from
nonnegative weights, including the transfer from the preceding cut. -/
private inductive Plan : {r : ℕ} → Weights V → Transfers V r → Weights V → ℕ → Prop
  | last {w u : Weights V} {k : ℕ} : Run w u k → Plan w (0 : Transfers V 0) u k
  | next {r : ℕ} {w u v : Weights V} {a : Row V} {k l m : ℕ} {f : Transfers V r} :
      Run w u k → Plan (u + put a) f v l → k + l ≤ m →
      Plan w (Fin.cons a f : Transfers V (r + 1)) v m

variable {f g : Transfers V r}

private theorem Plan.nonneg (h : Plan w f u k) : ∀ X Y, 0 ≤ w X Y := by
  cases h with
  | last hs => exact hs.1
  | next hs _ _ => exact hs.1

private theorem Plan.mono (h : Plan w f u k) (hk : k ≤ l) : Plan w f u l := by
  cases h with
  | last hs => exact .last (hs.mono hk)
  | next hs ht hn => exact .next hs ht (hn.trans hk)

private theorem Plan.scale (h : Plan w f u k) {c : ℝ} (hc : 0 ≤ c) :
    Plan (c • w) (c • f) (c • u) k := by
  induction h with
  | last hs =>
    rw [smul_zero]
    exact .last (hs.scale hc)
  | @next r w u v a k l m f hs _ hn ih =>
    have he : c • (Fin.cons a f : Transfers V (r + 1)) = Fin.cons (c • a) (c • f) := by
      funext i
      cases i using Fin.cases <;> simp
    rw [he]
    rw [smul_add, ← put_scale] at ih
    exact .next (hs.scale hc) ih hn

private theorem Plan.add (h : Plan w f u k) (h' : Plan v g z l) :
    Plan (w + v) (f + g) (u + z) (k + l) := by
  induction h generalizing v z l with
  | last hs =>
    cases h' with
    | last ht =>
      rw [add_zero]
      exact .last (hs.add ht)
  | next hs _ hn ih =>
    cases h' with
    | next ht hu hm =>
      rw [cons_add]
      have hh := ih hu
      rw [add_add_add_comm, ← put_add] at hh
      exact .next (hs.add ht) hh (by omega)

private theorem Plan.idle (r : ℕ) (hw : ∀ X Y, 0 ≤ w X Y) :
    Plan w (0 : Transfers V r) w 0 := by
  induction r with
  | zero => exact .last (.idle hw)
  | succ r ih =>
    rw [← cons_zero]
    exact .next (.idle hw) (by rw [put_zero, add_zero]; exact ih) (le_refl 0)

private theorem Plan.run (h : Plan w f u k) (hf : f = 0) : Run w u k := by
  induction h with
  | last hs => exact hs
  | @next r w u v a k l m f hs _ hn ih =>
    have ha : a = 0 := by simpa using congrFun hf 0
    have he : f = 0 := by
      funext i
      simpa using congrFun hf i.succ
    have ht := ih he
    rw [ha, put_zero, add_zero] at ht
    exact (hs.append ht).mono hn

------------------------------------------------------------
-- Following One Conditional Term
------------------------------------------------------------

private def unitAt (X Y : Finset V) (c : ℝ) : Weights V :=
  c • termWeights {⟨X, Y⟩}

private theorem unit_apply (X Y : Finset V) (c : ℝ) (A B : Finset V) :
    unitAt X Y c A B = if X = A ∧ Y = B then c else 0 := by
  simp [unitAt, termWeights, Multiset.count_singleton, CondTerm.mk.injEq, eq_comm, mul_ite]

private theorem unit_self (X Y : Finset V) (c : ℝ) : unitAt X Y c X Y = c := by
  simp [unit_apply]

private theorem unit_scale (X Y : Finset V) (c d : ℝ) :
    d • unitAt X Y c = unitAt X Y (d * c) := by rw [unitAt, smul_smul, unitAt]

private theorem unit_zero (X Y : Finset V) : unitAt X Y 0 = 0 := zero_smul _ _

private theorem unit_add (X Y : Finset V) (c d : ℝ) :
    unitAt X Y (c + d) = unitAt X Y c + unitAt X Y d := add_smul _ _ _

private theorem unit_nonneg (X Y : Finset V) {c : ℝ} (hc : 0 ≤ c) :
    ∀ A B, 0 ≤ unitAt X Y c A B := fun _ _ => mul_nonneg hc (Nat.cast_nonneg _)

private theorem unit_pair (X Y : Finset V) (c : ℝ) :
    c • termWeights ({⟨∅, X⟩, ⟨X, Y⟩} : Multiset (CondTerm V)) =
      unitAt ∅ X c + unitAt X Y c := by
  rw [Multiset.insert_eq_cons, ← Multiset.singleton_add, termWeights_add, smul_add]
  rfl

private theorem Run.lift {X T : Finset V} (Y : Finset V) {c : ℝ} (hc : 0 ≤ c) (ht : T ⊆ X) :
    Run (unitAt T Y c) (unitAt X Y c) 1 := by
  have h := Run.step (ProofStep.submodularity T Y X) hc
  rw [ProofStep.produces, Finset.union_eq_right.mpr ht] at h
  exact h

/- A conditional input can enter earlier in a chain of submodularities.
Allowing every smaller conditioning set T here lets one step replace
the entire chain, leaving at most one composition. -/
private structure Piece (X Y : Finset V) (c : ℝ) (f : Transfers V r) (u : Weights V) : Prop where
  plan : Plan (unitAt X Y c) f u 3
  lift : X ≠ ∅ → ∀ T, T ⊆ X → Plan (unitAt T Y c) f u 2

private theorem Piece.scale {X Y : Finset V} {c d : ℝ} (h : Piece X Y c f u) (hd : 0 ≤ d) :
    Piece X Y (d * c) (d • f) (d • u) := by
  refine ⟨?_, fun hx T ht => ?_⟩
  · rw [← unit_scale]
    exact h.plan.scale hd
  · rw [← unit_scale]
    exact (h.lift hx T ht).scale hd

private theorem Piece.nonneg {X Y : Finset V} {c : ℝ} (h : Piece X Y c f u) : 0 ≤ c :=
  (h.plan.nonneg X Y).trans_eq (unit_self X Y c)

/- A finite sum of pieces. Each starts with a single term, possibly
of weight zero if its inputs come entirely from transfers. -/
private inductive Bundle (r : ℕ) : Weights V → Transfers V r → Weights V → Prop
  | one {X Y : Finset V} {c : ℝ} {f : Transfers V r} {u : Weights V} :
      Piece X Y c f u → Bundle r (unitAt X Y c) f u
  | add {w v u z : Weights V} {f g : Transfers V r} :
      Bundle r w f u → Bundle r v g z → Bundle r (w + v) (f + g) (u + z)

private theorem Bundle.nonneg (h : Bundle r w f u) : ∀ X Y, 0 ≤ w X Y := by
  induction h with
  | one p => exact p.plan.nonneg
  | add _ _ ih ih' => exact fun X Y => add_nonneg (ih X Y) (ih' X Y)

private theorem Bundle.empty (h : Plan (0 : Weights V) f u 3) :
    Bundle r 0 f u := by
  rw [← unit_zero (∅ : Finset V) ∅] at h ⊢
  exact .one ⟨h, fun he => (he rfl).elim⟩

/- Split every piece according to the fraction requested at its input. -/
private theorem Bundle.divide (h : Bundle r w f u) (p : Weights V)
    (hp : ∀ X Y, 0 ≤ p X Y) (hp' : ∀ X Y, p X Y ≤ 1) :
    ∃ f₁ f₂ u₁ u₂, f = f₁ + f₂ ∧ u = u₁ + u₂ ∧
      Bundle r (fun X Y => p X Y * w X Y) f₁ u₁ ∧
      Bundle r (fun X Y => (1 - p X Y) * w X Y) f₂ u₂ := by
  induction h with
  | @one X Y c f u h =>
    have he (q : Weights V) : (fun A B => q A B * unitAt X Y c A B) =
        unitAt X Y (q X Y * c) := by
      funext A B
      rw [unit_apply, unit_apply]
      split
      · next e => rw [e.1, e.2]
      · exact mul_zero _
    rw [he p, he (fun A B => 1 - p A B)]
    refine ⟨_, _, _, _, ?_, ?_, .one (h.scale (hp X Y)),
      .one (h.scale (sub_nonneg.mpr (hp' X Y)))⟩ <;>
      rw [← add_smul, add_sub_cancel, one_smul]
  | add _ _ ih ih' =>
    obtain ⟨_, _, _, _, rfl, rfl, h₁, h₂⟩ := ih
    obtain ⟨_, _, _, _, rfl, rfl, g₁, g₂⟩ := ih'
    refine ⟨_, _, _, _, add_add_add_comm _ _ _ _, add_add_add_comm _ _ _ _, ?_, ?_⟩
    · simp only [Pi.add_apply, mul_add]
      exact h₁.add g₁
    · simp only [Pi.add_apply, mul_add]
      exact h₂.add g₂

private theorem Bundle.split (h : Bundle r (w + v) f u)
    (hw : ∀ X Y, 0 ≤ w X Y) (hv : ∀ X Y, 0 ≤ v X Y) :
    ∃ f₁ f₂ u₁ u₂, f = f₁ + f₂ ∧ u = u₁ + u₂ ∧ Bundle r w f₁ u₁ ∧ Bundle r v f₂ u₂ := by
  let p := fun X Y => w X Y / (w X Y + v X Y)
  have hp : ∀ X Y, 0 ≤ p X Y := fun X Y => div_nonneg (hw X Y) (add_nonneg (hw X Y) (hv X Y))
  have hp' : ∀ X Y, p X Y ≤ 1 := fun X Y =>
    div_le_one_of_le₀ (le_add_of_nonneg_right (hv X Y)) (add_nonneg (hw X Y) (hv X Y))
  have he (X Y) : p X Y * (w + v) X Y = w X Y := by
    by_cases h0 : w X Y + v X Y = 0
    · rw [Pi.add_apply, Pi.add_apply, h0, mul_zero]
      linarith [hw X Y, hv X Y]
    exact div_mul_cancel₀ _ h0
  have he' (X Y) : (1 - p X Y) * (w + v) X Y = v X Y := by
    rw [sub_mul, he, one_mul, Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
  simpa only [he, he'] using h.divide p hp hp'

------------------------------------------------------------
-- Extending the Pieces Backwards by One Round
------------------------------------------------------------

private theorem Plan.wait (h : Plan w f u k) : Plan w (Fin.cons 0 f : Transfers V (r + 1)) u k :=
  .next (.idle h.nonneg) (by rw [put_zero, add_zero]; exact h) (by omega)

private theorem Bundle.wait (h : Bundle r w f u) :
    Bundle (r + 1) w (Fin.cons 0 f) u := by
  induction h with
  | one p => exact .one ⟨p.plan.wait, fun hx T ht => (p.lift hx T ht).wait⟩
  | add _ _ ih ih' =>
    have hh := ih.add ih'
    rwa [cons_add, zero_add] at hh

/- Extend each share of a single term separately. The new input and
the transfer across the new cut are both proportional to that share. -/
private theorem Bundle.extend {X Y : Finset V} {c : ℝ}
    (h : Bundle r (unitAt X Y c) f u) (b : Weights V) (a : Row V)
    (step : ∀ {d : ℝ} {g : Transfers V r} {z : Weights V}, Piece X Y d g z →
      Bundle (r + 1) (d • b) (Fin.cons (d • a) g) z) :
    Bundle (r + 1) (c • b) (Fin.cons (c • a) f) u := by
  suffices aux : ∀ {v : Weights V}, Bundle r v f u →
      (∀ A B, ¬ (X = A ∧ Y = B) → v A B = 0) →
      Bundle (r + 1) (v X Y • b) (Fin.cons (v X Y • a) f) u by
    simpa only [unit_self] using aux h (fun A B he => by rw [unit_apply, ite_eq_right he])
  clear h
  intro v hv
  induction hv with
  | @one A B d g z p =>
    intro hs
    by_cases he : X = A ∧ Y = B
    · obtain ⟨rfl, rfl⟩ := he
      rw [unit_self]
      exact step p
    have hd := (unit_self A B d).symm.trans (hs A B he)
    have hp := p.plan.wait
    rw [hd, unit_zero] at hp
    rw [hd, unit_zero, Pi.zero_apply, Pi.zero_apply, zero_smul, zero_smul]
    exact .empty hp
  | add h₁ h₂ ih ih' =>
    intro hs
    have hzero (A B : Finset V) (he : ¬ (X = A ∧ Y = B)) := hs A B he
    have hl := ih fun A B he => by
      have hh := hzero A B he
      rw [Pi.add_apply, Pi.add_apply] at hh
      linarith [h₁.nonneg A B, h₂.nonneg A B]
    have hr := ih' fun A B he => by
      have hh := hzero A B he
      rw [Pi.add_apply, Pi.add_apply] at hh
      linarith [h₁.nonneg A B, h₂.nonneg A B]
    have hh := hl.add hr
    rwa [cons_add, ← add_smul, ← add_smul] at hh

private def delta (Y : Finset V) : Row V := unitAt ∅ Y 1 ∅

private theorem put_delta (Y : Finset V) (c : ℝ) :
    put (c • delta Y) = unitAt ∅ Y c := by
  funext A B
  by_cases he : A = ∅
  · simp [put, delta, he, unit_apply, mul_ite]
  simp [put, he, Ne.symm he, unit_apply]

private theorem put_neg (a : Row V) : put (-a) = -put a := by
  funext A
  by_cases he : A = ∅ <;> simp [put, he]

/- When the next piece starts with an unconditional term, obtain all
of it through the cut. The preceding piece gives away the same amount. -/
private theorem Bundle.receive {Y : Finset V} {c : ℝ} (h : Bundle r (unitAt ∅ Y c) f u) :
    Bundle (r + 1) 0 (Fin.cons (c • delta Y) f) u := by
  rw [← show c • (0 : Weights V) = 0 from smul_zero c]
  apply h.extend
  intro d g z p
  rw [smul_zero]
  apply Bundle.empty
  exact .next (.idle fun _ _ => le_rfl) (by rw [zero_add, put_delta]; exact p.plan) (le_refl 3)

private theorem Plan.give {a : Row V} (h : Run w (put a) k) :
    Plan w (Fin.cons (-a) (0 : Transfers V r) : Transfers V (r + 1)) 0 k := by
  refine .next h (l := 0) ?_ (le_refl k)
  rw [put_neg, add_neg_cancel]
  exact .idle _ fun _ _ => le_rfl

private theorem Bundle.join {a : Row V}
    (h : Bundle (r + 1) w (Fin.cons (-a) (0 : Transfers V r)) 0)
    (g : Bundle (r + 1) 0 (Fin.cons a f) u) :
    Bundle (r + 1) w (Fin.cons 0 f) u := by
  have hh := h.add g
  rwa [cons_add, neg_add_cancel, add_zero, zero_add, zero_add] at hh

private theorem Bundle.whole_step {X : Finset V} {c : ℝ} {a : Row V}
    (s : Run (unitAt ∅ X c) (put a) 1) (h : Bundle (r + 1) 0 (Fin.cons a f) u) :
    Bundle (r + 1) (unitAt ∅ X c) (Fin.cons 0 f) u :=
  Bundle.join (.one ⟨(Plan.give s).mono (by decide), fun he => (he rfl).elim⟩) h

private theorem Bundle.compose {X Y : Finset V} {c : ℝ} (hc : 0 ≤ c)
    (h : Bundle r (unitAt ∅ (X ∪ Y) c) f u) :
    Bundle (r + 2) (unitAt ∅ X c + unitAt X Y c) (Fin.cons 0 (Fin.cons 0 f)) u := by
  -- The unconditional input h(X) is drawn from the preceding cut.
  have hs := Run.step (ProofStep.composition X Y) hc
  rw [ProofStep.consumes, unit_pair, ProofStep.produces] at hs
  have ht : Run (unitAt ∅ X c + unitAt X Y c) (put (c • delta (X ∪ Y))) 1 := by
    rw [put_delta]
    exact hs
  let a := c • delta X
  let b := c • delta (X ∪ Y)
  have hp (T : Finset V) (hT : T ⊆ X) :
      Plan (unitAt T Y c) (Fin.cons a (Fin.cons (-b) (0 : Transfers V r)) :
        Transfers V (r + 2)) 0 2 := by
    refine .next (Run.lift Y hc hT) (l := 1) ?_ (le_refl 2)
    rw [show put a = unitAt ∅ X c from put_delta X c, add_comm (unitAt X Y c)]
    exact Plan.give ht
  have h₁ : Bundle (r + 2) (unitAt ∅ X c)
      (Fin.cons (-a) (0 : Transfers V (r + 1))) 0 := by
    have hi : Run (unitAt ∅ X c) (put a) 0 := by
      rw [show put a = unitAt ∅ X c from put_delta X c]
      exact .idle (unit_nonneg _ _ hc)
    exact .one ⟨(Plan.give hi).mono (by decide), fun he => (he rfl).elim⟩
  have h₂ : Bundle (r + 2) (unitAt X Y c)
      (Fin.cons a (Fin.cons (-b) (0 : Transfers V r))) 0 :=
    .one ⟨(hp X (Finset.Subset.refl X)).mono (by decide), fun _ => hp⟩
  have hh := (h₁.add h₂).add h.receive.wait
  change Bundle (r + 2) _ (_ + Fin.cons 0 (Fin.cons b f)) _ at hh
  rw [cons_add, neg_add_cancel, zero_add, cons_add, cons_add, neg_add_cancel, zero_add,
    zero_add, add_zero, zero_add, zero_add] at hh
  exact hh

private theorem Bundle.decompose {X Y : Finset V} {c : ℝ} (hc : 0 ≤ c)
    (h : Bundle r (unitAt ∅ X c + unitAt X Y c) f u) :
    Bundle (r + 1) (unitAt ∅ (X ∪ Y) c) (Fin.cons 0 f) u := by
  obtain ⟨f₁, f₂, u₁, u₂, rfl, rfl, h₁, h₂⟩ :=
    h.split (unit_nonneg _ _ hc) (unit_nonneg _ _ hc)
  have hs (d : ℝ) (hd : 0 ≤ d) :
      Run (unitAt ∅ (X ∪ Y) d) (unitAt ∅ X d + unitAt X Y d) 1 := by
    have ht := Run.step (ProofStep.decomposition X Y) hd
    rw [ProofStep.produces, unit_pair] at ht
    exact ht
  by_cases hx : X = ∅
  · subst X
    have hh := h₁.receive.add h₂.receive
    rw [cons_add, zero_add] at hh
    apply Bundle.whole_step _ hh
    rw [put_add, put_delta, put_delta]
    exact hs c hc
  -- Each share of h(Y | X) is produced by a matching decomposition.
  have hp : Bundle (r + 1) (unitAt ∅ (X ∪ Y) c) (Fin.cons (-(c • delta X)) f₂) u₂ := by
    rw [← smul_neg, unitAt]
    apply h₂.extend
    intro d g z p
    rw [smul_neg]
    refine Bundle.one (X := ∅) (Y := X ∪ Y) (c := d)
      ⟨.next (hs d p.nonneg) (l := 2) ?_ (le_refl 3), fun he => (he rfl).elim⟩
    rw [put_neg, put_delta, add_right_comm (unitAt ∅ X d), add_neg_cancel, zero_add]
    exact p.lift hx X (Finset.Subset.refl X)
  have hh := h₁.receive.add hp
  rwa [cons_add, add_neg_cancel, zero_add] at hh

private theorem Bundle.condition {X Y Z : Finset V} {c : ℝ}
    (h : Bundle r (unitAt (X ∪ Z) Y c) f u) :
    Bundle (r + 1) (unitAt X Y c) (Fin.cons 0 f) u := by
  by_cases hx : X ∪ Z = ∅
  · have he : X ∪ Z = X := hx.trans (Finset.union_eq_empty.mp hx).1.symm
    rw [he] at h
    exact h.wait
  rw [← show c • (0 : Row V) = 0 from smul_zero c, unitAt]
  apply h.extend
  intro d g z p
  rw [smul_zero]
  have hp (T : Finset V) (ht : T ⊆ X) :=
    (p.lift hx T (ht.trans Finset.subset_union_left)).wait
  exact .one ⟨(hp X (Finset.Subset.refl X)).mono (by decide), fun _ => hp⟩

/- Two cuts per round allow a composition to take its whole input
before the step and give away its whole output afterwards. -/
private theorem Bundle.prepend (hr : ProofRound w v) (h : Bundle r v f u) :
    Bundle (r + 2) w (Fin.cons 0 (Fin.cons 0 f)) u := by
  induction hr generalizing f u with
  | idle _ => exact h.wait.wait
  | @step s c hc =>
    cases s with
    | composition X Y =>
      rw [ProofStep.consumes, unit_pair]
      exact Bundle.compose (X := X) (Y := Y) hc h
    | decomposition X Y =>
      rw [ProofStep.produces, unit_pair] at h
      exact (Bundle.decompose hc h).wait
    | submodularity X Y Z =>
      exact (Bundle.condition (X := X) (Y := Y) (Z := Z) (c := c) h).wait
    | monotonicity X Y =>
      have hs := Run.step (ProofStep.monotonicity X Y) hc
      have ht : Run (unitAt ∅ (X ∪ Y) c) (put (c • delta X)) 1 := by
        rw [put_delta]
        exact hs
      exact (Bundle.whole_step ht (Bundle.receive (Y := X) (c := c) h)).wait
  | add h₁ h₂ ih ih' =>
    have out {a b : Weights V} (ha : ProofRound a b) : ∀ X Y, 0 ≤ b X Y := by
      obtain ⟨_, hs⟩ := ha.exists_sequence
      exact hs.nonneg ha.nonneg
    obtain ⟨_, _, _, _, rfl, rfl, hp, hq⟩ := h.split (out h₁) (out h₂)
    have hh := (ih hp).add (ih' hq)
    rwa [cons_add, cons_add, zero_add] at hh

section

variable [Finite V]

/- At the final boundary, each remaining term is a piece of its own. -/
private theorem terminal (hw : ∀ X Y, 0 ≤ w X Y) : Bundle 0 w 0 w := by
  let := Fintype.ofFinite V
  let p := fun t : Finset V × Finset V => unitAt t.1 t.2 (w t.1 t.2)
  have hs (E : Finset (Finset V × Finset V)) : Bundle 0 (∑ t ∈ E, p t) 0 (∑ t ∈ E, p t) := by
    induction E using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact .empty ((Plan.idle 0 fun _ _ => le_rfl).mono (Nat.zero_le _))
    | insert t E he ih =>
      have hp : Bundle 0 (p t) 0 (p t) := by
        refine .one ⟨.last ((Run.idle (unit_nonneg _ _ (hw t.1 t.2))).mono (Nat.zero_le _)),
          fun _ T ht => .last ((Run.lift _ (hw t.1 t.2) ht).mono (by decide))⟩
      rw [Finset.sum_insert he]
      simpa only [zero_add] using hp.add ih
  have he : ∑ t, p t = w := by
    funext A B
    simp only [Finset.sum_apply, p, unit_apply, ← Prod.mk.injEq, Prod.mk.eta,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simpa only [he] using hs Finset.univ

private theorem pieces (h : ProofRounds r w u) : Bundle (2 * r) w 0 u := by
  induction h with
  | nil hw => exact terminal hw
  | cons hr _ ih =>
    rw [Nat.mul_succ]
    simpa only [cons_zero] using ih.prepend hr

end

------------------------------------------------------------
-- Sparsifying the Sum of the Pieces
------------------------------------------------------------

private theorem Bundle.parts (h : Bundle r w f u) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → Weights V) (b : ι → Transfers V r)
      (d : ι → Weights V), (∀ i, Plan (a i) (b i) (d i) 3) ∧
      (∑ i, a i) = w ∧ (∑ i, b i) = f ∧ (∑ i, d i) = u := by
  induction h with
  | @one X Y c f u p =>
    refine ⟨Unit, inferInstance, fun _ => unitAt X Y c, fun _ => f, fun _ => u,
      fun _ => p.plan, ?_, ?_, ?_⟩ <;> simp
  | add _ _ ih ih' =>
    obtain ⟨ι, _, a, b, d, hp, rfl, rfl, rfl⟩ := ih
    obtain ⟨κ, _, a', b', d', hp', rfl, rfl, rfl⟩ := ih'
    refine ⟨ι ⊕ κ, inferInstance, Sum.elim a a', Sum.elim b b', Sum.elim d d', ?_, ?_, ?_, ?_⟩
    · rintro (i | j)
      · exact hp i
      · exact hp' j
    all_goals simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

private theorem sum_plans {ι : Type*} (E : Finset ι) {a d : ι → Weights V}
    {b : ι → Transfers V r} (hp : ∀ i, Plan (a i) (b i) (d i) 3) :
    Plan (∑ i ∈ E, a i) (∑ i ∈ E, b i) (∑ i ∈ E, d i) (3 * E.card) := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, mul_zero]
    exact .idle r fun _ _ => le_rfl
  | insert i E he ih =>
    simp only [Finset.sum_insert he, Finset.card_insert_of_notMem he, Nat.mul_succ]
    rw [add_comm (3 * E.card)]
    exact (hp i).add ih

/- Only the endpoints and the net transfer at each cut must be preserved.
There is no coordinate for a conditional term at an intermediate cut. -/
private abbrev Coord (V : Type*) (r : ℕ) :=
  (Finset V × Finset V) ⊕ (Fin r × Finset V) ⊕ (Finset V × Finset V)

private theorem compress [Fintype V] (h : Bundle r w f u) :
    Plan w f u (3 * (4 ^ Fintype.card V + r * 2 ^ Fintype.card V + 4 ^ Fintype.card V)) := by
  classical
  obtain ⟨ι, _, a, b, d, hp, rfl, rfl, rfl⟩ := h.parts
  let col : ι → Coord V r → ℝ := fun i => Sum.elim (fun p => a i p.1 p.2)
    (Sum.elim (fun p => b i p.1 p.2) fun p => d i p.1 p.2)
  obtain ⟨x, hx, heq, hind, _⟩ := exists_basic_solution col (x := fun _ => (1 : ℝ))
    (fun _ => zero_le_one)
  let E := Finset.univ.filter fun i => x i ≠ 0
  have hn : E.card ≤ 4 ^ Fintype.card V + r * 2 ^ Fintype.card V + 4 ^ Fintype.card V := by
    apply (card_support_le_of_linearIndepOn hind).trans
    simp only [Coord, Fintype.card_sum, Fintype.card_prod, Fintype.card_finset, Fintype.card_fin,
      ← mul_pow, add_assoc]
    exact le_rfl
  have hs : ∑ i ∈ E, x i • col i = ∑ i, col i := by
    simp only [one_smul] at heq
    refine Eq.trans ?_ heq
    refine Finset.sum_subset (Finset.subset_univ _) fun i hi he => ?_
    have hz : x i = 0 := by_contra fun e => he (Finset.mem_filter.mpr ⟨hi, e⟩)
    rw [hz, zero_smul]
  have ha : ∑ i ∈ E, x i • a i = ∑ i, a i := by
    funext X Y
    simpa only [Finset.sum_apply, Pi.smul_apply, col, Sum.elim_inl] using
      congrFun hs (.inl (X, Y))
  have hb : ∑ i ∈ E, x i • b i = ∑ i, b i := by
    funext t X
    simpa only [Finset.sum_apply, Pi.smul_apply, col, Sum.elim_inl, Sum.elim_inr] using
      congrFun hs (.inr (.inl (t, X)))
  have hd : ∑ i ∈ E, x i • d i = ∑ i, d i := by
    funext X Y
    simpa only [Finset.sum_apply, Pi.smul_apply, col, Sum.elim_inr] using
      congrFun hs (.inr (.inr (X, Y)))
  rw [← ha, ← hb, ← hd]
  exact (sum_plans E fun i => (hp i).scale (hx i)).mono (Nat.mul_le_mul_left _ hn)

end Joint

variable {V : Type*} [DecidableEq V] [Fintype V] {w u : Finset V → Finset V → ℝ}

/--
Sparsifying r rounds together preserves their initial and final weights
and uses at most 6 (4ⁿ + r · 2ⁿ) weighted proof steps on n variables.
-/
public theorem ProofRounds.exists_jointly_sparse_sequence {r : ℕ} (h : ProofRounds r w u) :
    ∃ steps, IsWeightedProofSequence steps w u ∧
      steps.length ≤ 6 * (4 ^ Fintype.card V + r * 2 ^ Fintype.card V) := by
  have hr := (Joint.compress (Joint.pieces h)).run rfl
  obtain ⟨_, steps, hs, hn⟩ := hr
  exact ⟨steps, hs, hn.trans_eq (by ring)⟩

/--
A Shannon-flow inequality with real weights on n variables and no empty
target has a weighted proof sequence of length at most
(108 n² + 6) 4ⁿ + 12 · 2ⁿ.
-/
public theorem IsShannonFlowInequality.exists_short_weightedProves {lam : Finset V → ℝ}
    (h : IsShannonFlowInequality lam w) (h0 : lam ∅ = 0) :
    ∃ steps, WeightedProves steps w lam ∧
      steps.length ≤ (108 * Fintype.card V ^ 2 + 6) * 4 ^ Fintype.card V +
        12 * 2 ^ Fintype.card V := by
  obtain ⟨_, hr, hz⟩ := h.exists_proofRounds h0
  obtain ⟨steps, hs, hn⟩ := hr.exists_jointly_sparse_sequence
  refine ⟨steps, ⟨_, hs, hz⟩, hn.trans_eq ?_⟩
  rw [show (4 : ℕ) = 2 * 2 by decide, mul_pow]
  ring

end Polymatroid
