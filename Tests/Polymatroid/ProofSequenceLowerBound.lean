/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.ProofSequenceLowerBound
import DBLib.Polymatroid.JointSparsification

/-!
The lower-bound example admits a proof by the general upper bound.
For n ≥ 4, every proof of that example needs at least half of 3^n steps.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

open Polymatroid

private theorem half_bound (n : ℕ) (hn : 4 ≤ n) :
    2 * 2 ^ (n + 1) ≤ 3 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    simp only [pow_succ]
    omega

example (V : Type*) [DecidableEq V] [Fintype V] (hn : 4 ≤ Fintype.card V) :
    ∃ (w : Finset V → Finset V → ℝ) (lam : Finset V → ℝ),
      (∀ X Y, 0 < w X Y ↔ Disjoint X Y) ∧
      (∃ steps, WeightedProves steps w lam) ∧
      ∀ steps, WeightedProves steps w lam → 3 ^ Fintype.card V ≤ 2 * steps.length := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w, h, hsupport, hlower⟩ := exists_shannonFlow_with_length_lower_bound V
  obtain ⟨steps, hs, _⟩ := h.exists_short_weightedProves (by simp)
  refine ⟨w, _, hsupport, ⟨steps, hs⟩, fun s hp => ?_⟩
  have hlen := hlower s hp
  have hhalf := half_bound _ hn
  omega
