/-
Copyright (c) 2026 Paris Koutris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paris Koutris
-/
module

public import DBLib.CQ.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Lattice

/-!
Let `q` and `p` be conjunctive queries with the same output
heading, and let `V` and `W` be their sets of variables. A
homomorphism from `q` to `p` is a sort-preserving map `θ`
from `V` to terms over `W`. Extend `θ` to all terms by
`θ(c) = c` for every constant `c`, and to tuples and atoms
entry by entry. Then `θ` must satisfy:

* `θ(A)` is in the body of `p` for every atom `A` in the
  body of `q`;
* `θ` maps the head of `q` to the head of `p`.

The canonical instance of `p` is its body, read as an
instance over terms. A homomorphism from `q` to `p` exists
exactly when the head of `p` is an answer to `q` on this
instance. This holds without any assumption on the domains.

The homomorphism theorem of Chandra and Merlin states that
`p` is contained in `q` exactly when there is a homomorphism
from `q` to `p`. It assumes that the domain of every sort is
infinite. Over a finite domain, containment may hold with no
homomorphism, because there are too few values to keep the
variables of `p` distinct. Safety is not required.

The proof freezes the variables of `p` to distinct values
that avoid the constants of both queries. Avoiding only the
constants of `p` is not enough: a frozen variable could then
be mistaken for a constant of `q`.

Key declarations:

* `CQ.Hom`
* `CQ.canonical`
* `CQ.nonempty_hom_iff_isAnswer`
* `CQ.exists_frozen`
* `CQ.contained_iff_nonempty_hom`
* `CQ.contained_iff_isAnswer_canonical`
-/

------------------------------------------------------------
-- Homomorphisms
------------------------------------------------------------

namespace CQ

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ U V W : ι → Type}
variable [Interpretation δ]
variable [∀ s, DecidableEq (U s)] [∀ s, DecidableEq (V s)]
variable [∀ s, DecidableEq (W s)]
variable {H : Heading α ι}

/--
A homomorphism from `q` to `p` is a substitution that maps
body atoms to body atoms and the head to the head.
-/
public structure Hom (q : CQ Γ δ V H) (p : CQ Γ δ W H) where
  /-- The substitution of a term of `p` for each variable of `q`. -/
  toFun : Term.Valuation V (Term δ W)
  /-- Every body atom of `q` becomes a body atom of `p`. -/
  map_body : ∀ A ∈ q.body, A.map (Term.subst toFun) ∈ p.body
  /-- The head of `q` becomes the head of `p`. -/
  map_head : q.head.map (Term.subst toFun) = p.head

namespace Hom

/-- A substitution determines its homomorphism. -/
@[ext] public theorem ext {q : CQ Γ δ V H} {p : CQ Γ δ W H}
    {f g : q.Hom p} (h : ∀ s x, f.toFun s x = g.toFun s x) :
    f = g := by
  cases f
  cases g
  congr
  exact funext fun s => funext (h s)

/-- The identity substitutes each variable for itself. -/
@[expose] public def id (q : CQ Γ δ V H) : q.Hom q where
  toFun := fun _ x => .var x
  map_body := fun A hA => by
    rw [Atom.map_eq_self fun v _ => Term.subst_var v.value]
    exact hA
  map_head := SortedTuple.map_eq_self fun v _ => Term.subst_var v.value

/- Substituting twice applies the composite to tuples. -/
private theorem map_lift_subst {ε : ι → Type} [Interpretation ε]
    {K : Heading α ι} (γ : (s : ι) → δ s → ε s)
    (σ : Term.Valuation W ε) (θ : Term.Valuation V (Term δ W))
    (t : SortedTuple K (Term δ V)) :
    (t.map (Term.subst θ)).map (Term.lift γ σ) =
      t.map (Term.lift γ fun s x => Term.lift γ σ s (θ s x)) :=
  funext fun a => Term.lift_subst γ σ θ (t a)

/- Substituting twice applies the composite to atoms. -/
private theorem atom_map_lift_subst {ε : ι → Type} [Interpretation ε]
    (γ : (s : ι) → δ s → ε s) (σ : Term.Valuation W ε)
    (θ : Term.Valuation V (Term δ W)) (A : Atom Γ (Term δ V)) :
    (A.map (Term.subst θ)).map (Term.lift γ σ) =
      A.map (Term.lift γ fun s x => Term.lift γ σ s (θ s x)) :=
  congrArg (Atom.mk A.rel) (map_lift_subst γ σ θ A.args)

/-- Homomorphisms compose by successive substitution. -/
@[expose] public def comp {q : CQ Γ δ U H} {p : CQ Γ δ V H}
    {r : CQ Γ δ W H} (g : p.Hom r) (f : q.Hom p) : q.Hom r where
  toFun := fun s x => Term.subst g.toFun s (f.toFun s x)
  map_body := fun A hA => by
    rw [← atom_map_lift_subst]
    exact g.map_body _ (f.map_body A hA)
  map_head := by
    rw [← map_lift_subst, f.map_head, g.map_head]

end Hom

/-- Composing a satisfying valuation with a homomorphism satisfies the source body. -/
public theorem Sat.comp_hom {ε : ι → Type} [Interpretation ε]
    {q : CQ Γ δ V H} {p : CQ Γ δ W H} {γ : (s : ι) → δ s → ε s}
    {I : Instance Γ ε} {σ : Term.Valuation W ε}
    (h : p.Sat γ I σ) (f : q.Hom p) :
    q.Sat γ I (fun s x => Term.lift γ σ s (f.toFun s x)) := by
  intro A hA
  rw [← Hom.atom_map_lift_subst]
  exact h _ (f.map_body A hA)

/--
Every answer to `p` is an answer to `q` whenever there is a
homomorphism from `q` to `p`.
-/
public theorem IsAnswer.comp_hom {ε : ι → Type} [Interpretation ε]
    {q : CQ Γ δ V H} {p : CQ Γ δ W H} {γ : (s : ι) → δ s → ε s}
    {I : Instance Γ ε} {t : SortedTuple H ε}
    (h : p.IsAnswer γ I t) (f : q.Hom p) : q.IsAnswer γ I t := by
  obtain ⟨σ, hBody, hHead⟩ := h
  refine ⟨fun s x => Term.lift γ σ s (f.toFun s x), hBody.comp_hom f, ?_⟩
  rw [← Hom.map_lift_subst, f.map_head, hHead]

/-- A homomorphism from `q` to `p` contains `p` in `q`. -/
public theorem Hom.contained {q : CQ Γ δ V H} {p : CQ Γ δ W H}
    (f : q.Hom p) : p.Contained q :=
  fun _ _ ht => IsAnswer.comp_hom ht f

end CQ

------------------------------------------------------------
-- Canonical Instances
------------------------------------------------------------

namespace CQ

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ V W : ι → Type}
variable [Interpretation δ]
variable [∀ s, DecidableEq (V s)] [∀ s, DecidableEq (W s)]
variable {H : Heading α ι}

/--
The canonical instance of a query is its body, read as a
database. Each variable is treated as a value of its own,
and constants stay as they are. For example, the body of
`q(x) :- R(x, y), R(y, 5)` gives the instance in which `R`
contains exactly the tuples `(x, y)` and `(y, 5)`.
-/
public noncomputable def canonical (p : CQ Γ δ W H) :
    Instance Γ (Term δ W) :=
  Instance.ofAtoms p.body

/-- The canonical instance holds exactly the body atoms. -/
public theorem holds_canonical (p : CQ Γ δ W H)
    (A : Atom Γ (Term δ W)) : A.Holds p.canonical ↔ A ∈ p.body :=
  Instance.holds_ofAtoms p.body A

/--
A homomorphism from `q` to `p` exists exactly when the head
of `p` is an answer to `q` on the canonical instance of `p`.
-/
public theorem nonempty_hom_iff_isAnswer (q : CQ Γ δ V H)
    (p : CQ Γ δ W H) :
    Nonempty (q.Hom p) ↔
      q.IsAnswer (fun _ c => .const c) p.canonical p.head := by
  constructor
  · rintro ⟨f⟩
    exact ⟨f.toFun,
      fun A hA => (holds_canonical p _).mpr (f.map_body A hA), f.map_head⟩
  · rintro ⟨θ, hBody, hHead⟩
    exact ⟨⟨θ, fun A hA => (holds_canonical p _).mp (hBody A hA), hHead⟩⟩

end CQ

------------------------------------------------------------
-- Freezing Variables
------------------------------------------------------------

namespace CQ

/-
In an infinite domain, finitely many variables can take
distinct values outside a finite set. The second function
recovers each such variable and reads other values as
constants.
-/
private theorem exists_freezing {ι : Type} {δ W : ι → Type} {s : ι}
    [Infinite (δ s)] {X : Set (W s)} (hX : X.Finite)
    {C : Set (δ s)} (hC : C.Finite) :
    ∃ (ν : W s → δ s) (ρ : δ s → Term δ W s),
      (∀ x ∈ X, ρ (ν x) = .var x) ∧ ∀ c ∈ C, ρ c = .const c := by
  classical
  have := hX.to_subtype
  have := hC.infinite_compl.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  let j : X ↪ (Cᶜ : Set (δ s)) :=
    (e.toEmbedding.trans Fin.valEmbedding).trans (Infinite.natEmbedding _)
  obtain ⟨d⟩ : Nonempty (δ s) := inferInstance
  refine ⟨fun x => if h : x ∈ X then (j ⟨x, h⟩).val else d,
    fun c => if h : ∃ x, (j x).val = c then .var h.choose.val
      else .const c, ?_, ?_⟩
  · intro x hx
    have hExists : ∃ y, (j y).val = (j ⟨x, hx⟩).val := ⟨_, rfl⟩
    simp only [dite_eq_left hx, dite_eq_left hExists]
    have hEq := j.injective (Subtype.ext hExists.choose_spec)
    exact congrArg (fun y : X => Term.var y.val) hEq
  · intro c hc
    have hNot : ¬ ∃ x, (j x).val = c :=
      fun ⟨x, hx⟩ => (j x).property (hx ▸ hc)
    simp only [dite_eq_right hNot]

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ W : ι → Type}
variable [Interpretation δ] [∀ s, DecidableEq (W s)]
variable {H : Heading α ι}

/--
Over infinite domains, a query `p` has a single instance and
answer that test for homomorphisms into `p`. The test is
valid for every query whose constants lie in the given finite
sets `C`.
-/
public theorem exists_frozen [∀ s, Infinite (δ s)] (p : CQ Γ δ W H)
    (C : (s : ι) → Set (δ s)) (hC : ∀ s, (C s).Finite) :
    ∃ (I : Instance Γ δ) (t : SortedTuple H δ), t ∈ p.answers I ∧
      ∀ {V : ι → Type} [∀ s, DecidableEq (V s)] (q : CQ Γ δ V H),
        (∀ s, q.constants s ⊆ C s) → t ∈ q.answers I →
          Nonempty (q.Hom p) := by
  -- Freeze the variables of `p` by `ν`, with partial inverse `ρ`.
  choose ν ρ hVar hConst using fun s => exists_freezing (δ := δ) (W := W)
    (p.finite_vars s) ((hC s).union (p.finite_constants s))
  have hThaw : ∀ v ∈ p.terms,
      ρ v.sort (Term.eval ν v.sort v.value) = v.value := by
    rintro ⟨s, x | c⟩ hv
    · exact hVar s x hv
    · exact hConst s c (Or.inr hv)
  refine ⟨Instance.ofAtoms (p.body.map (Atom.map (Term.eval ν))),
    p.head.map (Term.eval ν), ⟨ν, ?_, rfl⟩, ?_⟩
  · intro A hA
    exact (Instance.holds_ofAtoms _ _).mpr (Multiset.mem_map_of_mem _ hA)
  -- Thawing a valuation that satisfies `q` gives a homomorphism.
  intro V _ q hq ⟨σ, hBody, hHead⟩
  have hSubst : ∀ v ∈ q.terms,
      ρ v.sort (Term.eval σ v.sort v.value) =
        Term.subst (fun s x => ρ s (σ s x)) v.sort v.value := by
    rintro ⟨s, x | c⟩ hv
    · rfl
    · exact hConst s c (Or.inl (hq s hv))
  refine ⟨⟨fun s x => ρ s (σ s x), ?_, ?_⟩⟩
  · intro A hA
    obtain ⟨B, hB, hBA⟩ := Multiset.mem_map.mp
      ((Instance.holds_ofAtoms _ _).mp (hBody A hA))
    have hEq : A.map (Term.subst fun s x => ρ s (σ s x)) = B := by
      calc
        _ = (A.map (Term.eval σ)).map ρ := by
          rw [Atom.map_map]
          exact (Atom.map_congr fun v hv =>
            hSubst v (q.atom_values_subset_terms hA hv)).symm
        _ = (B.map (Term.eval ν)).map ρ := by rw [hBA]
        _ = B := by
          rw [Atom.map_map]
          exact Atom.map_eq_self fun v hv =>
            hThaw v (p.atom_values_subset_terms hB hv)
    rw [hEq]
    exact hB
  · calc
      _ = (q.head.map (Term.eval σ)).map ρ := by
        rw [SortedTuple.map_map]
        exact (SortedTuple.map_congr fun v hv =>
          hSubst v (q.head_values_subset_terms hv)).symm
      _ = (p.head.map (Term.eval ν)).map ρ := by rw [hHead]
      _ = p.head := by
        rw [SortedTuple.map_map]
        exact SortedTuple.map_eq_self fun v hv =>
          hThaw v (p.head_values_subset_terms hv)

end CQ

------------------------------------------------------------
-- The Homomorphism Theorem
------------------------------------------------------------

namespace CQ

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ V W : ι → Type}
variable [Interpretation δ] [∀ s, Infinite (δ s)]
variable [∀ s, DecidableEq (V s)] [∀ s, DecidableEq (W s)]
variable {H : Heading α ι}

/--
**Homomorphism theorem** (Chandra–Merlin). Over infinite
domains, `p` is contained in `q` exactly when there is a
homomorphism from `q` to `p`.
-/
public theorem contained_iff_nonempty_hom (p : CQ Γ δ W H)
    (q : CQ Γ δ V H) : p.Contained q ↔ Nonempty (q.Hom p) := by
  constructor
  · intro h
    obtain ⟨I, t, ht, hTest⟩ :=
      p.exists_frozen q.constants q.finite_constants
    exact hTest q (fun _ => Set.Subset.rfl) (h I ht)
  · rintro ⟨f⟩
    exact f.contained

/--
Over infinite domains, `p` is contained in `q` exactly when evaluating `q`
on the canonical instance of `p` produces the head of `p`.
-/
public theorem contained_iff_isAnswer_canonical (p : CQ Γ δ W H) (q : CQ Γ δ V H) :
    p.Contained q ↔ q.IsAnswer (fun _ c => .const c) p.canonical p.head :=
  (contained_iff_nonempty_hom p q).trans (nonempty_hom_iff_isAnswer q p)

/--
Over infinite domains, queries are equivalent exactly when
there are homomorphisms in both directions.
-/
public theorem equivalent_iff_nonempty_hom (p : CQ Γ δ W H)
    (q : CQ Γ δ V H) :
    p.Equivalent q ↔ Nonempty (q.Hom p) ∧ Nonempty (p.Hom q) := by
  rw [equivalent_iff_contained, contained_iff_nonempty_hom,
    contained_iff_nonempty_hom]

end CQ
