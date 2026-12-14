/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Executable.RelAlg.Decoding

/-!
Ordinary-import kernel regressions decode finite graphs
into actual tuples and finite relations. Opaque validity
proofs remain outside the computational path.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

namespace RelAlgDecodingTests

open RelAlg.Eval

attribute [local instance] DataValue.decEq

/- Generic tuple equality needs no finite value carriers. -/
example {α ι : Type} [Attributes α] [Sorts ι]
    {δ : ι → Type} [Interpretation δ] (H : Heading α ι) :
    DecidableEq (SortedTuple H δ) := inferInstance

/- Boolean attribute names have computational equality. -/
@[reducible] private def attributes : Attributes Bool where
  decEq := inferInstance

/- Sort tags distinguish numbers from strings. -/
@[reducible] private def sorts : Sorts Bool where
  decEq := inferInstance

/- The two sorts have genuinely different carriers. -/
private abbrev carrier : Bool → Type
  | false => Nat
  | true => String

/- Both infinite carriers have reducing dictionaries. -/
@[reducible] private def interpretation : Interpretation carrier where
  domain s := by
    cases s <;> exact { inhabited := inferInstance, decEq := inferInstance }

attribute [local instance] attributes sorts interpretation

/- Concrete indexed carriers reuse the interpretation. -/
local instance (s : Bool) : Domain (carrier s) := interpretation.domain s

/- Each attribute has its corresponding Boolean sort. -/
private abbrev heading : Heading Bool Bool :=
  ⟨{false, true}, fun a => a.1⟩

/- The first tuple mixes a natural number and a string. -/
private def first : SortedTuple heading carrier
  | ⟨false, _⟩ => 7
  | ⟨true, _⟩ => "seven"

/- The second tuple provides a distinct relation member. -/
private def second : SortedTuple heading carrier
  | ⟨false, _⟩ => 9
  | ⟨true, _⟩ => "nine"

/- This graph is given directly rather than encoded. -/
private def firstRow : Row Bool carrier :=
  {(false, ⟨false, 7⟩), (true, ⟨true, "seven"⟩)}

/- The second graph reverses its attribute entry order. -/
private def secondRow : Row Bool carrier :=
  {(true, ⟨true, "nine"⟩), (false, ⟨false, 9⟩)}

/- A theorem certificate is opaque during execution. -/
private theorem firstWF : RowWF heading firstRow :=
  (rowWF_iff _ _).mpr ⟨first, by decide⟩

/- Two explicit graphs form the input relation. -/
private def rows : Relation Bool carrier := {firstRow, secondRow}

/- The input certificates follow from graph encoding. -/
private theorem rowsWF : ∀ r ∈ rows, RowWF heading r := by
  have hRows : rows = encodeRelation {first, second} := by decide
  intro r hr
  rw [hRows] at hr
  exact rowWF_of_mem_encodeRelation {first, second} hr

/- Decoding returns the original dependent Finset type. -/
private def decoded : SortedRelation heading carrier :=
  decodeRelation heading rows rowsWF

/- Numeric tuple access executes through the certificate. -/
example : decodeTuple heading firstRow firstWF ⟨false, by decide⟩ = 7 := by
  decide

/- String access uses the other interpreted carrier. -/
example : decodeTuple heading firstRow firstWF ⟨true, by decide⟩ =
    "seven" := by
  decide

/- Decoded function equality is checked pointwise. -/
example : decodeTuple heading firstRow firstWF = first := by decide

/- The output retains both distinct tuples. -/
example : decoded.card = 2 := by decide

/- Finite relation membership accepts the first tuple. -/
example : first ∈ decoded := by decide

/- Finite relation membership accepts the second tuple. -/
example : second ∈ decoded := by decide

/- An altered value is absent from the decoded relation. -/
example : (fun | ⟨false, _⟩ => 8 | ⟨true, _⟩ => "seven") ∉ decoded := by
  decide

/- Clients can compose execution with tuple projection. -/
example : decoded.image (fun t => t ⟨false, by decide⟩) = {7, 9} := by
  decide

/- Re-encoding the decoded relation computes its graphs. -/
example : encodeRelation decoded = rows := by decide

/- The relation roundtrip also supports abstract proofs. -/
example (R : SortedRelation heading carrier) :
    decodeRelation heading (encodeRelation R)
      (fun _ hr => rowWF_of_mem_encodeRelation R hr) = R :=
  decodeRelation_encodeRelation R

/- An empty input satisfies the row invariant vacuously. -/
private theorem emptyWF :
    ∀ r ∈ (∅ : Relation Bool carrier), RowWF heading r := by
  intro r hr
  exact (Finset.notMem_empty r hr).elim

/- Decoding an empty relation does not invent a tuple. -/
example : decodeRelation heading ∅ emptyWF = ∅ := by decide

/- Nullary headings have exactly one possible tuple. -/
private abbrev nullary : Heading Bool Bool := Heading.empty

/- The unique nullary tuple supplies no payloads. -/
private def emptyTuple : SortedTuple nullary carrier := Tuple.empty

/- The true nullary relation is a singleton empty graph. -/
private def trueRows : Relation Bool carrier := {∅}

/- The nullary graph has an opaque validity certificate. -/
private theorem trueRowsWF : ∀ r ∈ trueRows, RowWF nullary r := by
  intro r hr
  have hRows : trueRows = encodeRelation {emptyTuple} := by decide
  rw [hRows] at hr
  exact rowWF_of_mem_encodeRelation {emptyTuple} hr

/- The true nullary answer remains a singleton relation. -/
example : decodeRelation nullary trueRows trueRowsWF = {emptyTuple} := by
  decide

/- Nullary truth differs from the empty false relation. -/
example : (decodeRelation nullary trueRows trueRowsWF).card = 1 := by
  decide

/- False nullary output contains no empty tuple. -/
example : decodeRelation (δ := carrier) nullary ∅
    (by intro r hr; exact (Finset.notMem_empty r hr).elim) = ∅ := by
  decide

end RelAlgDecodingTests

namespace RelAlgDecodingTests.UnorderedIdentifiers

open RelAlg.Eval

attribute [local instance] DataValue.decEq

/- Attribute identifiers have unordered presentations. -/
@[reducible] private def attributes : Attributes (Finset Bool) where
  decEq := inferInstance

/- Sort identifiers also have unordered presentations. -/
@[reducible] private def sorts : Sorts (Finset Bool) where
  decEq := inferInstance

/- Every sort uses the same ordinary numeric carrier. -/
private abbrev carrier : Finset Bool → Type := fun _ => Nat

/- Finite-set equality and numeric equality both reduce. -/
@[reducible] private def interpretation : Interpretation carrier where
  domain _ := { inhabited := inferInstance, decEq := inferInstance }

attribute [local instance] attributes sorts interpretation

/- The heading uses one presentation of its identifiers. -/
private abbrev heading : Heading (Finset Bool) (Finset Bool) :=
  Heading.singleton {false, true} {false, true}

/- The input reverses both identifier presentations. -/
private def row : Row (Finset Bool) carrier :=
  {({true, false}, ⟨{true, false}, 12⟩)}

/- Graph validity uses extensional identifier equality. -/
private theorem rowWF : RowWF heading row :=
  (rowWF_iff _ _).mpr ⟨fun _ => 12, by decide⟩

/- Lookup tolerates equal but nonidentical index terms. -/
example : decodeTuple heading row rowWF ⟨{true, false}, by decide⟩ = 12 := by
  decide

/- Carrier-type transport exposes the numeric value. -/
example : decodeTuple heading row rowWF ⟨{false, true}, by decide⟩ ≠ 13 := by
  decide

/- The singleton graph also has a relation certificate. -/
private theorem relationWF : ∀ r ∈ ({row} : Relation (Finset Bool) carrier),
    RowWF heading r := by
  intro r hr
  obtain rfl := Finset.mem_singleton.mp hr
  exact rowWF

/- Finite relation equality computes on this case. -/
example : decodeRelation heading {row} relationWF = {fun _ => 12} := by
  decide

end RelAlgDecodingTests.UnorderedIdentifiers
