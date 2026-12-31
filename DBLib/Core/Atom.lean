/-
Copyright (c) 2026 Paris Koutris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paris Koutris
-/
module

public import DBLib.Core.Instance
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Range

/-!
An atom is a relation name applied to a tuple of terms, such
as `R(x, 5)`. A fact is an atom without variables, such as
`R(3, 5)`. Both are instances of `Atom`, which allows entries
from any family of domains.

Applying a function to every entry of an atom gives a new
atom. For example, sending `x` to `3` turns `R(x, 5)` into
`R(3, 5)`. Evaluation and substitution both work this way.
The function must map each entry to one of the same sort.
Mapping respects identities and composition, and depends
only on the entries that occur.

An atom holds in an instance when its tuple belongs to the
named relation. Conversely, a finite multiset of atoms
determines the instance containing exactly those atoms.

Key declarations:

* `SortedTuple.map`
* `Atom`
* `Atom.map`
* `Atom.Holds`
* `Instance.ofAtoms`
-/

------------------------------------------------------------
-- Mapping Tuple Entries
------------------------------------------------------------

namespace SortedTuple

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ ε ζ : ι → Type}
variable [Interpretation δ] [Interpretation ε] [Interpretation ζ]
variable {H : Heading α ι}

/-- Apply a sort-preserving function to every entry. -/
@[expose] public def map (f : (s : ι) → δ s → ε s)
    (t : SortedTuple H δ) : SortedTuple H ε :=
  fun a => f (H.sort a) (t a)

/-- Each entry of a mapped tuple is mapped separately. -/
public theorem map_apply (f : (s : ι) → δ s → ε s)
    (t : SortedTuple H δ) (a : H.attrs) :
    map f t a = f (H.sort a) (t a) := rfl

/-- Mapping twice applies the composite function. -/
public theorem map_map (g : (s : ι) → ε s → ζ s)
    (f : (s : ι) → δ s → ε s) (t : SortedTuple H δ) :
    map g (map f t) = map (fun s d => g s (f s d)) t := rfl

/-- The entries of a tuple, tagged by their sorts. -/
@[expose] public def values (t : SortedTuple H δ) : Set (DataValue δ) :=
  Set.range fun a => ⟨H.sort a, t a⟩

/-- Each attribute contributes its entry to the values. -/
public theorem mem_values (t : SortedTuple H δ) (a : H.attrs) :
    (⟨H.sort a, t a⟩ : DataValue δ) ∈ t.values :=
  ⟨a, rfl⟩

/-- A tuple has finitely many entries. -/
public theorem finite_values (t : SortedTuple H δ) : t.values.Finite :=
  Set.finite_range _

/-- Functions agreeing on a tuple's entries map it alike. -/
public theorem map_congr {f g : (s : ι) → δ s → ε s}
    {t : SortedTuple H δ}
    (h : ∀ v ∈ t.values, f v.sort v.value = g v.sort v.value) :
    map f t = map g t :=
  funext fun a => h _ (mem_values t a)

/-- A function fixing a tuple's entries fixes the tuple. -/
public theorem map_eq_self {f : (s : ι) → δ s → δ s}
    {t : SortedTuple H δ}
    (h : ∀ v ∈ t.values, f v.sort v.value = v.value) :
    map f t = t :=
  funext fun a => h _ (mem_values t a)

end SortedTuple

------------------------------------------------------------
-- Atoms
------------------------------------------------------------

/--
An atom applies a schema relation to a tuple over its
heading, with entries from the family `δ`.
-/
public structure Atom {Rel α ι : Type}
    [RelationNames Rel] [Attributes α] [Sorts ι]
    (Γ : Schema Rel α ι) (δ : ι → Type) [Interpretation δ] where
  /-- The schema relation named by the atom. -/
  rel : Γ.relations
  /-- The argument at each attribute of the relation. -/
  args : SortedTuple (Γ.headingOf rel) δ

namespace Atom

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ ε ζ : ι → Type}
variable [Interpretation δ] [Interpretation ε] [Interpretation ζ]

/-- Apply a sort-preserving function to every argument. -/
@[expose] public def map (f : (s : ι) → δ s → ε s)
    (A : Atom Γ δ) : Atom Γ ε :=
  ⟨A.rel, A.args.map f⟩

/-- Mapping twice applies the composite function. -/
public theorem map_map (g : (s : ι) → ε s → ζ s)
    (f : (s : ι) → δ s → ε s) (A : Atom Γ δ) :
    (A.map f).map g = A.map fun s d => g s (f s d) := rfl

/-- The arguments of an atom, tagged by their sorts. -/
@[expose] public def values (A : Atom Γ δ) : Set (DataValue δ) :=
  A.args.values

/-- An atom has finitely many arguments. -/
public theorem finite_values (A : Atom Γ δ) : A.values.Finite :=
  A.args.finite_values

/-- Functions agreeing on an atom's arguments map it alike. -/
public theorem map_congr {f g : (s : ι) → δ s → ε s} {A : Atom Γ δ}
    (h : ∀ v ∈ A.values, f v.sort v.value = g v.sort v.value) :
    A.map f = A.map g :=
  congrArg (Atom.mk A.rel) (SortedTuple.map_congr h)

/-- A function fixing an atom's arguments fixes the atom. -/
public theorem map_eq_self {f : (s : ι) → δ s → δ s} {A : Atom Γ δ}
    (h : ∀ v ∈ A.values, f v.sort v.value = v.value) :
    A.map f = A :=
  congrArg (Atom.mk A.rel) (SortedTuple.map_eq_self h)

end Atom

------------------------------------------------------------
-- Atoms and Instances
------------------------------------------------------------

namespace Atom

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ : ι → Type} [Interpretation δ]

/--
An atom holds in an instance when its arguments form a
tuple of the named relation.
-/
@[expose] public def Holds (A : Atom Γ δ) (I : Instance Γ δ) : Prop :=
  A.args ∈ I A.rel

/-- Holding is membership in the named relation. -/
public theorem holds_iff (A : Atom Γ δ) (I : Instance Γ δ) :
    A.Holds I ↔ A.args ∈ I A.rel :=
  Iff.rfl

end Atom

namespace Instance

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ : ι → Type} [Interpretation δ]

/-- Instance inclusion preserves exactly the atoms held. -/
public theorem le_iff_holds {I J : Instance Γ δ} :
    I ≤ J ↔ ∀ A : Atom Γ δ, A.Holds I → A.Holds J :=
  ⟨fun h A hA => h A.rel hA, fun h X t ht => h ⟨X, t⟩ ht⟩

/-- An instance holds finitely many atoms. -/
public theorem finite_holds (I : Instance Γ δ) :
    {A : Atom Γ δ | A.Holds I}.Finite := by
  refine (Set.finite_range fun p : Σ X : Γ.relations, I X =>
    (⟨p.1, p.2.val⟩ : Atom Γ δ)).subset ?_
  intro A hA
  exact ⟨⟨A.rel, A.args, hA⟩, rfl⟩

/- One relation receives finitely many of the atoms. -/
private theorem finite_tuples (B : Multiset (Atom Γ δ))
    (X : Γ.relations) : {t | (⟨X, t⟩ : Atom Γ δ) ∈ B}.Finite := by
  classical
  have hAtoms : {A | A ∈ B}.Finite :=
    B.toFinset.finite_toSet.subset fun _ hA => Multiset.mem_toFinset.mpr hA
  refine hAtoms.preimage fun t _ u _ h => ?_
  cases h
  rfl

/--
The instance containing exactly the listed atoms. Repeated
atoms contribute a single tuple.
-/
public noncomputable def ofAtoms (B : Multiset (Atom Γ δ)) :
    Instance Γ δ :=
  fun X => (finite_tuples B X).toFinset

/-- The atoms held are exactly the listed atoms. -/
public theorem holds_ofAtoms (B : Multiset (Atom Γ δ)) (A : Atom Γ δ) :
    A.Holds (ofAtoms B) ↔ A ∈ B :=
  Set.Finite.mem_toFinset (finite_tuples B A.rel)

end Instance
