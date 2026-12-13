/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

public import Executable.RelAlg.Semantics
public import Mathlib.Data.Finset.Basic

/-!
Decode finite tuple graphs into genuine finite relations
at a supplied computational heading. Well-formedness
certificates justify unique lookup without supplying
runtime data. Encoding and decoding are inverse on
well-formed graphs.
-/

namespace RelAlg.Eval

attribute [local instance] DataValue.decEq

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/-- A row is the graph of a tuple at the given heading. -/
public def RowWF (H : Heading α ι) (r : Row α δ) : Prop :=
  ∃ t : SortedTuple H δ, encodeTuple t = r

/-- Well-formed rows are precisely encoded tuples. -/
public theorem rowWF_iff (H : Heading α ι) (r : Row α δ) :
    RowWF H r ↔ ∃ t : SortedTuple H δ, encodeTuple t = r :=
  Iff.rfl

/-- Encoding a tuple produces a well-formed graph. -/
public theorem rowWF_encodeTuple {H : Heading α ι}
    (t : SortedTuple H δ) : RowWF H (encodeTuple t) :=
  ⟨t, rfl⟩

/-- Every graph in an encoded relation is well-formed. -/
public theorem rowWF_of_mem_encodeRelation {H : Heading α ι}
    (R : SortedRelation H δ) {r : Row α δ}
    (hr : r ∈ encodeRelation R) : RowWF H r := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr
  exact rowWF_encodeTuple t

/- Each attribute has exactly one graph entry. -/
private theorem rowWF_unique {H : Heading α ι} {r : Row α δ}
    (h : RowWF H r) (a : H.attrs) :
    ∃! p, p ∈ r ∧ p.1 = a.1 := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨(a.1, ⟨H.sort a, t a⟩), ⟨?_, rfl⟩, ?_⟩
  · exact (mem_encodeTuple _ _ _).mpr
      (SortedTuple.value?_of_mem t a.1 a.2)
  · rintro ⟨b, v⟩ ⟨hMem, hName⟩
    change b = a.1 at hName
    subst b
    have hValue := (mem_encodeTuple t a.1 v).mp hMem
    rw [SortedTuple.value?_of_mem t a.1 a.2] at hValue
    exact Prod.ext rfl (Option.some.inj hValue).symm

/- A graph entry carries its heading's declared sort. -/
private theorem rowWF_sort {H : Heading α ι} {r : Row α δ}
    (h : RowWF H r) (a : H.attrs) (p : α × DataValue δ)
    (hMem : p ∈ r) (hName : p.1 = a.1) :
    p.2.sort = H.sort a := by
  obtain ⟨t, rfl⟩ := h
  rcases p with ⟨b, v⟩
  change b = a.1 at hName
  subst b
  have hValue := (mem_encodeTuple t a.1 v).mp hMem
  rw [SortedTuple.value?_of_mem t a.1 a.2] at hValue
  exact congrArg Sigma.fst (Option.some.inj hValue).symm

/--
Recover a tuple by scanning each attribute's unique entry.

API tags: `kernel-reducible`.
The row, heading, attribute equality, and carrier-type
casts must reduce. Equal sorts with definitionally equal
carriers satisfy the cast condition. The certificate
may remain opaque; no tuple is chosen from its witness.
-/
@[expose] public def decodeTuple (H : Heading α ι)
    (r : Row α δ) (h : RowWF H r) : SortedTuple H δ :=
  fun a =>
    let p := r.choose (fun p => p.1 = a.1) (by exact rowWF_unique h a)
    cast (by
      exact congrArg δ (rowWF_sort h a p
        (r.choose_mem (fun p => p.1 = a.1) (rowWF_unique h a))
        (r.choose_property (fun p => p.1 = a.1) (rowWF_unique h a))))
      p.2.value

/-- Decoding an encoded tuple recovers its values. -/
public theorem decodeTuple_encodeTuple {H : Heading α ι}
    (t : SortedTuple H δ) :
    decodeTuple H (encodeTuple t) (rowWF_encodeTuple t) = t := by
  funext a
  have hChoose : (encodeTuple t).choose (fun p => p.1 = a.1)
      (rowWF_unique (rowWF_encodeTuple t) a) =
      (a.1, ⟨H.sort a, t a⟩) := by
    apply (rowWF_unique (rowWF_encodeTuple t) a).unique
    · exact Finset.choose_spec _ _ _
    · exact ⟨(mem_encodeTuple _ _ _).mpr
        (SortedTuple.value?_of_mem t a.1 a.2), rfl⟩
  apply eq_of_heq
  unfold decodeTuple
  exact (cast_heq _ _).trans
    ((DataValue.eq_iff _ _).mp (congrArg Prod.snd hChoose)).2

/-- Encoding a decoded well-formed row recovers it. -/
public theorem encodeTuple_decodeTuple (H : Heading α ι)
    (r : Row α δ) (h : RowWF H r) :
    encodeTuple (decodeTuple H r h) = r := by
  obtain ⟨t, rfl⟩ := h
  rw [decodeTuple_encodeTuple]

/--
Decode a finite relation without comparing tuple functions.

API tags: `kernel-reducible`.
Each row must satisfy `decodeTuple`'s input conditions.
The well-formedness certificate may remain opaque.
-/
@[expose] public def decodeRelation (H : Heading α ι)
    (R : Relation α δ) (h : ∀ r ∈ R, RowWF H r) :
    SortedRelation H δ :=
  R.attach.map ⟨fun r => decodeTuple H r.1 (h r.1 r.2), by
    intro r s hEq
    apply Subtype.ext
    have := congrArg encodeTuple hEq
    simpa only [encodeTuple_decodeTuple] using this⟩

/-- Encoding a decoded relation recovers its graphs. -/
public theorem encodeRelation_decodeRelation (H : Heading α ι)
    (R : Relation α δ) (h : ∀ r ∈ R, RowWF H r) :
    encodeRelation (decodeRelation H R h) = R := by
  ext r
  simp only [encodeRelation, decodeRelation, Finset.mem_image,
    Finset.mem_map, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨t, ⟨s, rfl⟩, hEq⟩
    change encodeTuple (decodeTuple H s.1 (h s.1 s.2)) = r at hEq
    rw [encodeTuple_decodeTuple] at hEq
    exact hEq ▸ s.2
  · intro hr
    exact ⟨decodeTuple H r (h r hr), ⟨⟨r, hr⟩, rfl⟩,
      encodeTuple_decodeTuple H r (h r hr)⟩

/-- Decoding an encoded relation recovers its tuples. -/
public theorem decodeRelation_encodeRelation {H : Heading α ι}
    (R : SortedRelation H δ) :
    decodeRelation H (encodeRelation R)
      (fun _ hr => rowWF_of_mem_encodeRelation R hr) = R := by
  ext t
  rw [← mem_encodeRelation, encodeRelation_decodeRelation,
    mem_encodeRelation]

end RelAlg.Eval
