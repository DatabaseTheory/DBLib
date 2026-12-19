/-
Copyright (c) 2026 Paris Koutris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paris Koutris
-/
module

public import DBLib.Core.Atom
public import DBLib.Core.Term
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range

/-!
A conjunctive query `Ans(u) :- R₁(u₁), ..., Rₙ(uₙ)` has a
head tuple and a finite multiset of body atoms, both over
terms. Head entries may be constants and may repeat a
variable. The body may be empty. Variables outside the head
are read existentially.

A valuation of the variables produces an answer when every
body atom holds in the instance. Answers use set semantics,
so repeated atoms do not affect them. The body is a multiset
because annotated semantics distinguish repetitions.

Valuations range over the whole domain of each sort. A query
is safe when its head variables occur in its body. Safety is
a separate condition, needed only for finiteness: the answers
to a safe query form a finite relation.

Containment compares answers on every instance over a fixed
interpretation `δ`. The two queries may use different
families of variables.

Key declarations:

* `CQ`
* `CQ.Sat`
* `CQ.IsAnswer`
* `CQ.answers`
* `CQ.IsSafe`
* `CQ.eval`
* `CQ.Contained`
-/

------------------------------------------------------------
-- Conjunctive Queries
------------------------------------------------------------

/--
A conjunctive query with output heading `H`, constants from
`δ`, and variables from `V`.
-/
public structure CQ {Rel α ι : Type}
    [RelationNames Rel] [Attributes α] [Sorts ι]
    (Γ : Schema Rel α ι) (δ V : ι → Type)
    [Interpretation δ] [∀ s, DecidableEq (V s)]
    (H : Heading α ι) where
  /-- The term at each output attribute. -/
  head : SortedTuple H (Term δ V)
  /-- The atoms that must hold, with their multiplicities. -/
  body : Multiset (Atom Γ (Term δ V))

------------------------------------------------------------
-- Occurring Terms
------------------------------------------------------------

namespace CQ

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ V : ι → Type}
variable [Interpretation δ] [∀ s, DecidableEq (V s)]
variable {H : Heading α ι}

/-- The set of body atoms, without multiplicities. -/
@[expose] public def atoms (q : CQ Γ δ V H) :
    Set (Atom Γ (Term δ V)) :=
  {A | A ∈ q.body}

/-- A query has finitely many body atoms. -/
public theorem finite_atoms (q : CQ Γ δ V H) : q.atoms.Finite := by
  classical
  exact q.body.toFinset.finite_toSet.subset
    fun _ hA => Multiset.mem_toFinset.mpr hA

/-- The terms in the head or body, tagged by their sorts. -/
@[expose] public def terms (q : CQ Γ δ V H) :
    Set (DataValue (Term δ V)) :=
  q.head.values ∪ ⋃ A ∈ q.atoms, A.values

/-- Every head entry is a term of the query. -/
public theorem head_values_subset_terms (q : CQ Γ δ V H) :
    q.head.values ⊆ q.terms :=
  Set.subset_union_left

/-- Every argument of a body atom is a term of the query. -/
public theorem atom_values_subset_terms (q : CQ Γ δ V H)
    {A : Atom Γ (Term δ V)} (hA : A ∈ q.body) :
    A.values ⊆ q.terms :=
  fun _ hv => Or.inr (Set.mem_biUnion (show A ∈ q.atoms from hA) hv)

/-- A query has finitely many terms. -/
public theorem finite_terms (q : CQ Γ δ V H) : q.terms.Finite :=
  q.head.finite_values.union
    (q.finite_atoms.biUnion fun A _ => A.finite_values)

/-- The variables of sort `s` occurring in the query. -/
@[expose] public def vars (q : CQ Γ δ V H) (s : ι) : Set (V s) :=
  {x | (⟨s, .var x⟩ : DataValue (Term δ V)) ∈ q.terms}

/-- Finitely many variables of each sort occur. -/
public theorem finite_vars (q : CQ Γ δ V H) (s : ι) :
    (q.vars s).Finite := by
  refine q.finite_terms.preimage fun x _ y _ h => ?_
  cases h
  rfl

/-- The constants of sort `s` occurring in the query. -/
@[expose] public def constants (q : CQ Γ δ V H) (s : ι) : Set (δ s) :=
  {c | (⟨s, .const c⟩ : DataValue (Term δ V)) ∈ q.terms}

/-- Finitely many constants of each sort occur. -/
public theorem finite_constants (q : CQ Γ δ V H) (s : ι) :
    (q.constants s).Finite := by
  refine q.finite_terms.preimage fun c _ d _ h => ?_
  cases h
  rfl

end CQ

------------------------------------------------------------
-- Satisfaction and Answers
------------------------------------------------------------

namespace CQ

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ ε V : ι → Type}
variable [Interpretation δ] [Interpretation ε]
variable [∀ s, DecidableEq (V s)]
variable {H : Heading α ι}

/--
A valuation satisfies a query when every interpreted body
atom holds in the instance. The head plays no role.
-/
@[expose] public def Sat (q : CQ Γ δ V H)
    (γ : (s : ι) → δ s → ε s) (I : Instance Γ ε) (σ : Term.Valuation V ε) : Prop :=
  ∀ A ∈ q.body, (A.map (Term.lift γ σ)).Holds I

/-- A satisfying valuation still satisfies the body when the instance grows. -/
public theorem Sat.mono {q : CQ Γ δ V H}
    {γ : (s : ι) → δ s → ε s} {I J : Instance Γ ε} {σ : Term.Valuation V ε}
    (h : q.Sat γ I σ) (hIJ : I ≤ J) : q.Sat γ J σ :=
  fun A hA => Instance.le_iff_holds.mp hIJ _ (h A hA)

/--
When every constant denotes itself, the body holds exactly
when every atom holds after evaluating its terms.
-/
public theorem sat_iff (q : CQ Γ δ V H) (I : Instance Γ δ)
    (σ : Term.Valuation V δ) :
    q.Sat (fun _ c => c) I σ ↔
      ∀ A ∈ q.body, (A.map (Term.eval σ)).Holds I :=
  Iff.rfl

/--
A tuple is an answer when some valuation satisfies the query
and sends its head to the tuple. The instance may range over
any family `ε` in which `γ` interprets constants.
-/
@[expose] public def IsAnswer (q : CQ Γ δ V H)
    (γ : (s : ι) → δ s → ε s) (I : Instance Γ ε)
    (t : SortedTuple H ε) : Prop :=
  ∃ σ : Term.Valuation V ε,
    q.Sat γ I σ ∧
      q.head.map (Term.lift γ σ) = t

/-- An answer remains an answer when the instance grows. -/
public theorem IsAnswer.mono {q : CQ Γ δ V H}
    {γ : (s : ι) → δ s → ε s} {I J : Instance Γ ε}
    {t : SortedTuple H ε} (h : q.IsAnswer γ I t) (hIJ : I ≤ J) :
    q.IsAnswer γ J t := by
  obtain ⟨σ, hBody, hHead⟩ := h
  exact ⟨σ, hBody.mono hIJ, hHead⟩

/--
The answers on a database instance, where every constant
denotes itself. The set may be infinite for an unsafe query.
-/
@[expose] public def answers (q : CQ Γ δ V H) (I : Instance Γ δ) :
    Set (SortedTuple H δ) :=
  {t | q.IsAnswer (fun _ c => c) I t}

/-- Answers are the head values of satisfying valuations. -/
public theorem mem_answers (q : CQ Γ δ V H) (I : Instance Γ δ)
    (t : SortedTuple H δ) :
    t ∈ q.answers I ↔
      ∃ σ : Term.Valuation V δ,
        q.Sat (fun _ c => c) I σ ∧
          q.head.map (Term.eval σ) = t :=
  Iff.rfl

/-- Conjunctive queries are monotone. -/
public theorem answers_mono (q : CQ Γ δ V H) {I J : Instance Γ δ}
    (hIJ : I ≤ J) : q.answers I ⊆ q.answers J :=
  fun _ ht => IsAnswer.mono ht hIJ

end CQ

------------------------------------------------------------
-- Safety and Finite Answers
------------------------------------------------------------

namespace CQ

variable {Rel α ι : Type}
variable [RelationNames Rel] [Attributes α] [Sorts ι]
variable {Γ : Schema Rel α ι} {δ V : ι → Type}
variable [Interpretation δ] [∀ s, DecidableEq (V s)]
variable {H : Heading α ι}

/--
A query is safe when every variable of its head occurs in
some body atom. Head constants are unrestricted.
-/
@[expose] public def IsSafe (q : CQ Γ δ V H) : Prop :=
  ∀ (s : ι) (x : V s),
    (⟨s, .var x⟩ : DataValue (Term δ V)) ∈ q.head.values →
      ∃ A ∈ q.body, (⟨s, .var x⟩ : DataValue (Term δ V)) ∈ A.values

/- A safe answer uses stored values and head constants. -/
private theorem IsSafe.entry_mem {q : CQ Γ δ V H} (hq : q.IsSafe)
    {I : Instance Γ δ} {t : SortedTuple H δ} (ht : t ∈ q.answers I)
    (a : H.attrs) :
    (⟨H.sort a, t a⟩ : DataValue δ) ∈
        (⋃ A ∈ {A : Atom Γ δ | A.Holds I}, A.values) ∨
      q.head a = .const (t a) := by
  obtain ⟨σ, hBody, rfl⟩ := ht
  cases hTerm : q.head a with
  | const c =>
    right
    rw [SortedTuple.map_apply, hTerm, Term.lift_const]
  | var x =>
    left
    obtain ⟨A, hA, b, hb⟩ := hq _ x ⟨a, congrArg (Sigma.mk _) hTerm⟩
    refine Set.mem_biUnion (hBody A hA) ⟨b, ?_⟩
    have hValue := congrArg (fun v : DataValue (Term δ V) =>
      (⟨v.sort, Term.eval σ v.sort v.value⟩ : DataValue δ)) hb
    rw [SortedTuple.map_apply, hTerm]
    exact hValue

/-- A safe query has finitely many answers. -/
public theorem IsSafe.finite_answers {q : CQ Γ δ V H} (hq : q.IsSafe)
    (I : Instance Γ δ) : (q.answers I).Finite := by
  have hStored : (⋃ A ∈ {A : Atom Γ δ | A.Holds I}, A.values).Finite :=
    (Instance.finite_holds I).biUnion fun A _ => A.finite_values
  have hEntry (a : H.attrs) : {d : δ (H.sort a) |
      (⟨H.sort a, d⟩ : DataValue δ) ∈
          (⋃ A ∈ {A : Atom Γ δ | A.Holds I}, A.values) ∨
        q.head a = .const d}.Finite := by
    rw [Set.ofPred_or]
    refine (hStored.preimage fun _ _ _ _ h => sigma_mk_injective h).union
      (Set.Subsingleton.finite fun c hc d hd => ?_)
    exact Term.const.inj ((show q.head a = .const c from hc).symm.trans hd)
  exact (Set.Finite.pi' hEntry).subset fun t ht a => hq.entry_mem ht a

/-- The finite relation of answers to a safe query. -/
public noncomputable def eval (q : CQ Γ δ V H) (hq : q.IsSafe)
    (I : Instance Γ δ) : SortedRelation H δ :=
  (hq.finite_answers I).toFinset

/-- Evaluation contains exactly the query's answers. -/
public theorem mem_eval (q : CQ Γ δ V H) (hq : q.IsSafe)
    (I : Instance Γ δ) (t : SortedTuple H δ) :
    t ∈ q.eval hq I ↔ t ∈ q.answers I :=
  Set.Finite.mem_toFinset (hq.finite_answers I)

end CQ

------------------------------------------------------------
-- Containment and Equivalence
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
`p` is contained in `q` when every answer to `p` is an answer
to `q`, on every instance over the fixed domains `δ`.
-/
@[expose] public def Contained (p : CQ Γ δ V H) (q : CQ Γ δ W H) :
    Prop :=
  ∀ I : Instance Γ δ, p.answers I ⊆ q.answers I

/-- Every query is contained in itself. -/
public theorem Contained.refl (q : CQ Γ δ V H) : q.Contained q :=
  fun _ => Set.Subset.rfl

/-- Containment composes. -/
public theorem Contained.trans {p : CQ Γ δ U H} {q : CQ Γ δ V H}
    {r : CQ Γ δ W H} (hpq : p.Contained q) (hqr : q.Contained r) :
    p.Contained r :=
  fun I => (hpq I).trans (hqr I)

/-- Equivalent queries have the same answers everywhere. -/
@[expose] public def Equivalent (p : CQ Γ δ V H) (q : CQ Γ δ W H) :
    Prop :=
  ∀ I : Instance Γ δ, p.answers I = q.answers I

/-- Equivalence is containment in both directions. -/
public theorem equivalent_iff_contained (p : CQ Γ δ V H)
    (q : CQ Γ δ W H) :
    p.Equivalent q ↔ p.Contained q ∧ q.Contained p :=
  ⟨fun h => ⟨fun I => (h I).subset, fun I => (h I).symm.subset⟩,
    fun h I => (h.1 I).antisymm (h.2 I)⟩

end CQ
