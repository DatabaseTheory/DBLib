/-
Copyright (c) 2026 Hung Q. Ngo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hung Q. Ngo
-/
module

import DBLib.Polymatroid.Recoloring

/-!
A single isolated vertex can change colors. On the complete graph on four
vertices a permutation of the four colors is frozen. Check the threshold in
both directions and the attained value on the disconnected instance.
-/

/- Regression modules intentionally export nothing. -/
set_option linter.privateModule false

namespace RecoloringTests

open Polymatroid Polymatroid.Recoloring SimpleGraph Finset

private abbrev isolated : SimpleGraph (Fin 1) := ⊥

private def paint (i : Fin 4) : isolated.Coloring (Fin 4) :=
  Coloring.mk (fun _ => i) (by simp [isolated])

example : (ceiling isolated : ℝ) - 1 / (4 ^ Fintype.card (Fin 1) + 1) ∈
    upperBounds (primalValues (constraints isolated (paint 0) (paint 1)) [univ]) := by
  apply (reduction isolated _ _).mp
  apply Adj.reachable
  refine ⟨fun h => ?_, 0, fun u hu => (hu (Subsingleton.elim _ _)).elim⟩
  have : (0 : Fin 4) = 1 := congrArg (fun c : isolated.Coloring (Fin 4) => c 0) h
  exact absurd this (by decide)

/- A repeated vertex-color pair in an explicit enumeration is harmless. -/
example : (ceiling isolated : ℝ) - 1 / (4 ^ Fintype.card (Fin 1) + 1) ∈
    upperBounds (primalValues
      (build isolated (paint 0) (paint 0) [(0, 2), (0, 3), (0, 0), (0, 1), (0, 1)]) [univ]) :=
  (build_reduction isolated _ _ _ (by decide)).mp (Reachable.refl _)

private abbrev clique : SimpleGraph (Fin 4) := ⊤

private def paintAll (e : Equiv.Perm (Fin 4)) : clique.Coloring (Fin 4) :=
  Coloring.mk e (fun h => e.injective.ne h.ne)

private abbrev start := paintAll 1
private abbrev finish := paintAll (Equiv.swap 0 1)

private theorem frozen : ¬(graph clique).Reachable start finish := by
  rintro ⟨p⟩
  have fixed {c} (q : (graph clique).Walk start c) : start = c := by
    cases q with
    | nil => rfl
    | @cons _ d _ h _ =>
      obtain ⟨hne, v, he⟩ := h
      exfalso
      apply hne
      apply DFunLike.ext
      intro u
      by_cases hu : u = v
      · subst u
        change v = d v
        by_contra hne
        have hh : clique.Adj v (d v) := hne
        exact d.valid hh (he (d v) (Ne.symm hne))
      · exact he u hu
  have : (0 : Fin 4) = Equiv.swap (0 : Fin 4) 1 0 :=
    congrArg (fun c : clique.Coloring (Fin 4) => c 0) (fixed p)
  simp at this

example : (ceiling clique : ℝ) - 1 / (4 ^ Fintype.card (Fin 4) + 1) ∉
    upperBounds (primalValues (constraints clique start finish) [univ]) :=
  mt (reduction clique start finish).mpr frozen

example : IsGreatest (primalValues (constraints clique start finish) [univ])
    (ceiling clique : ℝ) := by
  refine ⟨unreachable_attains clique start finish frozen, ?_⟩
  rintro _ ⟨h, hf, ht⟩
  exact (ht _ (by simp)).trans (ceiling_upper clique start finish h hf)

end RecoloringTests
