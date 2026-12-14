/-
Copyright (c) 2026 Jesse Comer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Comer, Paris Koutris, Pierre Senellart
-/
module

import Theory.Core.AssignmentsAndTuples

/-!
Ordinary clients of named assignment/tuple correspondence.
Empty outputs, heterogeneous carriers, sorted identities,
aliases, and assignment extension use only Core laws.
-/

/- This regression module intentionally exports no API. -/
set_option linter.privateModule false

------------------------------------------------------------
-- Generic Named Outputs
------------------------------------------------------------

section

open VariableContext

variable {α ι : Type} [Attributes α] [Sorts ι]
variable {δ : ι → Type} [Interpretation δ]

/- Empty outputs determine the unique nullary tuple. -/
example (σ : Assignment δ) :
    ∃! t : SortedTuple (Heading.empty : Heading α ι) δ,
      OutputMatches [] σ t := by
  apply existsUnique_tuple [] σ Heading.empty
  · exact List.nodup_nil
  · rfl
  · intro a x hMem
    exact False.elim (List.not_mem_nil hMem)


/- A matching tuple is unique for a typed output list. -/
example (out : List (α × SortedVar ι)) (σ : Assignment δ)
    (H : Heading α ι) (hDistinct : (out.map Prod.fst).Nodup)
    (hAttrs : (out.map Prod.fst).toFinset = H.attrs)
    (hSorts : ∀ a x, (a, x) ∈ out →
      ∃ ha : a ∈ H.attrs, x.sort = H.sort ⟨a, ha⟩)
    (t : SortedTuple H δ) (hMatches : OutputMatches out σ t) :
    ∀ u : SortedTuple H δ, OutputMatches out σ u → u = t := by
  obtain ⟨v, _, hUnique⟩ :=
    existsUnique_tuple out σ H hDistinct hAttrs hSorts
  intro u hu
  exact (hUnique u hu).trans (hUnique t hMatches).symm

end

------------------------------------------------------------
-- Heterogeneous Values and Sorted Identities
------------------------------------------------------------

section

open VariableContext

/- Two attribute names supply a small concrete heading. -/
local instance : Attributes Bool where
  decEq := inferInstance

/- Same-named variables remain distinct across sorts. -/
local instance : Sorts Bool where
  decEq := inferInstance

/- The two sorts have different interpreted value types. -/
private abbrev carriers : Bool → Type
  | false => Nat
  | true => Bool

/- Carrier dictionaries supply defaults and equality. -/
local instance (s : Bool) : Domain (carriers s) := by
  cases s
  · exact { inhabited := inferInstance, decEq := inferInstance }
  · exact { inhabited := inferInstance, decEq := inferInstance }

/- Interpret both sorts with their carrier dictionaries. -/
local instance : Interpretation carriers where
  domain := inferInstance

/- Attribute names select their syntactic sorts. -/
private def mixedHeading : Heading Bool Bool :=
  ⟨{false, true}, fun a => a.val⟩

/- Equal names at distinct sorts label separate columns. -/
private def mixedOutput : List (Bool × SortedVar Bool) :=
  [(false, ⟨0, false⟩), (true, ⟨0, true⟩)]

/- Column values exercise the two different carriers. -/
private def mixedTuple : SortedTuple mixedHeading carriers
  | ⟨false, _⟩ => (7 : Nat)
  | ⟨true, _⟩ => true

/- Initial values differ from the target tuple. -/
private def baseAssignment : Assignment carriers
  | ⟨_, false⟩ => 42
  | ⟨_, true⟩ => false

/- Every output variable has its column's sort. -/
private theorem mixedOutput_sorts :
    ∀ a x, (a, x) ∈ mixedOutput →
      ∃ ha : a ∈ mixedHeading.attrs,
        x.sort = mixedHeading.sort ⟨a, ha⟩ := by
  intro a x hMem
  simp only [mixedOutput, List.mem_cons, List.not_mem_nil,
    or_false] at hMem
  rcases hMem with h | h
  · cases h
    exact ⟨by decide, rfl⟩
  · cases h
    exact ⟨by decide, rfl⟩

/- Extension preserves unlisted names in both carriers. -/
example : ∃ σ : Assignment carriers,
    OutputMatches mixedOutput σ mixedTuple ∧
      σ ⟨1, false⟩ = 42 ∧ σ ⟨1, true⟩ = false := by
  obtain ⟨σ, hMatches, hOutside⟩ := exists_assignment mixedOutput
    mixedTuple baseAssignment mixedOutput_sorts (by decide)
  exact ⟨σ, hMatches, hOutside ⟨1, false⟩ (by decide),
    hOutside ⟨1, true⟩ (by decide)⟩

/- Range restrictions transfer to heterogeneous tuples. -/
example (σ : Assignment carriers)
    (hMatches : OutputMatches mixedOutput σ mixedTuple)
    (Q : (s : Bool) → Set (carriers s)) :
    (∀ x ∈ mixedOutput.map Prod.snd, σ x ∈ Q x.sort) ↔
      ∀ a : mixedHeading.attrs,
        mixedTuple a ∈ Q (mixedHeading.sort a) :=
  hMatches.range_iff rfl Q

/- An arbitrary assignment determines both column values. -/
example (σ : Assignment carriers) :
    ∃! t : SortedTuple mixedHeading carriers,
      OutputMatches mixedOutput σ t :=
  existsUnique_tuple mixedOutput σ mixedHeading (by decide) rfl
    mixedOutput_sorts

------------------------------------------------------------
-- Repeated Output Variables
------------------------------------------------------------

/- Two attributes carry the same syntactic sort. -/
private def aliasHeading : Heading Bool Bool :=
  ⟨{false, true}, fun _ => false⟩

/- One variable supplies both output columns. -/
private def aliasOutput : List (Bool × SortedVar Bool) :=
  [(false, ⟨0, false⟩), (true, ⟨0, false⟩)]

/- Shared variables agree with both column sorts. -/
private theorem aliasOutput_sorts :
    ∀ a x, (a, x) ∈ aliasOutput →
      ∃ ha : a ∈ aliasHeading.attrs,
        x.sort = aliasHeading.sort ⟨a, ha⟩ := by
  intro a x hMem
  simp only [aliasOutput, List.mem_cons, List.not_mem_nil,
    or_false] at hMem
  rcases hMem with h | h
  · cases h
    exact ⟨by decide, rfl⟩
  · cases h
    exact ⟨by decide, rfl⟩

/- Agreement allows aliases in both output lists. -/
example (σ : Assignment carriers)
    (t : SortedTuple aliasHeading carriers)
    (hMatches : OutputMatches aliasOutput σ t) :
    ∀ a x y, (a, x) ∈ aliasOutput → (a, y) ∈ aliasOutput →
      (⟨x.sort, σ x⟩ : DataValue carriers) = ⟨y.sort, σ y⟩ := by
  rw [outputMatches_iff] at hMatches
  intro a x y hx hy
  exact Option.some.inj
    ((hMatches a x hx).symm.trans (hMatches a y hy))

/- Left aliases survive extension on fresh right names. -/
example : ∃ t : SortedTuple aliasHeading carriers,
    ∃ σ : Assignment carriers,
      OutputMatches aliasOutput σ t ∧
      OutputMatches [(false, ⟨1, false⟩), (true, ⟨2, false⟩)] σ t ∧
      σ ⟨0, false⟩ = 42 ∧ σ ⟨9, true⟩ = false := by
  let right : List (Bool × SortedVar Bool) :=
    [(false, ⟨1, false⟩), (true, ⟨2, false⟩)]
  have hSorts : ∀ a x, (a, x) ∈ right →
      ∃ ha : a ∈ aliasHeading.attrs,
        x.sort = aliasHeading.sort ⟨a, ha⟩ := by
    intro a x hx
    simp only [right, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h | h
    · cases h
      exact ⟨by decide, rfl⟩
    · cases h
      exact ⟨by decide, rfl⟩
  obtain ⟨t, hLeft, _⟩ := existsUnique_tuple aliasOutput baseAssignment
    aliasHeading (by decide) rfl aliasOutput_sorts
  obtain ⟨σ, hRight, hOutside⟩ :=
    exists_assignment right t baseAssignment hSorts (by decide)
  have hLeft' : OutputMatches aliasOutput σ t := by
    rw [outputMatches_iff]
    intro a x hx
    have hxVar : x = ⟨0, false⟩ := by
      simp only [aliasOutput, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with h | h <;> exact (Prod.mk.inj h).2
    rw [hOutside x (by rw [hxVar]; decide)]
    exact (outputMatches_iff _ _ _).mp hLeft a x hx
  exact ⟨t, σ, hLeft', hRight, hOutside ⟨0, false⟩ (by decide),
    hOutside ⟨9, true⟩ (by decide)⟩

/- Repeated variables still determine a unique tuple. -/
example (σ : Assignment carriers) :
    ∃! t : SortedTuple aliasHeading carriers,
      OutputMatches aliasOutput σ t :=
  existsUnique_tuple aliasOutput σ aliasHeading (by decide) rfl
    aliasOutput_sorts

/- Unequal columns cannot realize the same variable. -/
private def inconsistentTuple : SortedTuple aliasHeading carriers
  | ⟨false, _⟩ => (1 : Nat)
  | ⟨true, _⟩ => (2 : Nat)

/- Aliasing prevents some tuple-to-assignment extensions. -/
example : ¬∃ σ : Assignment carriers,
    OutputMatches aliasOutput σ inconsistentTuple := by
  rintro ⟨σ, hMatches⟩
  rw [outputMatches_iff] at hMatches
  have hLeft := hMatches false ⟨0, false⟩ (by decide)
  have hRight := hMatches true ⟨0, false⟩ (by decide)
  rw [SortedTuple.value?_of_mem inconsistentTuple false
    (by decide)] at hLeft
  rw [SortedTuple.value?_of_mem inconsistentTuple true
    (by decide)] at hRight
  have hTagged := Option.some.inj (hLeft.trans hRight.symm)
  have hValues : (1 : Nat) = 2 := eq_of_heq (Sigma.mk.inj hTagged).2
  exact (by decide : (1 : Nat) ≠ 2) hValues

end
