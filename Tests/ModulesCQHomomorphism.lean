/-
Copyright (c) 2026 Paris Koutris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paris Koutris
-/
module

import DBLib.CQ.Homomorphism

/-!
For a binary relation, compare the diagonal query `p(x) :- R(x,x)` with the
projection `q(x) :- R(x,y)`. The substitution identifying the variables maps
`q` to `p`. A single off-diagonal fact witnesses strict containment.
-/

set_option linter.privateModule false

local instance : RelationNames Unit where
  decEq := inferInstance
local instance : Sorts Unit where
  decEq := inferInstance
local instance : Attributes Bool where
  decEq := inferInstance

private abbrev dataCarrier := fun _ : Unit => Nat
private abbrev varCarrier := fun _ : Unit => Bool

local instance : Interpretation dataCarrier where
  domain := fun _ =>
    { inhabited := inferInstanceAs (Inhabited Nat), decEq := inferInstanceAs (DecidableEq Nat) }

private abbrev schema : Schema Unit Bool Unit where
  relations := {()}
  headingOf _ := ⟨{false, true}, fun _ => ()⟩

private abbrev output : Heading Bool Unit := ⟨{false}, fun _ => ()⟩

/- Variables false and true stand for x and y, respectively. -/
private abbrev atom (arg : Bool → Bool) : Atom schema (Term dataCarrier varCarrier) :=
  ⟨⟨(), by decide⟩, fun a => .var (arg a.val)⟩

private abbrev p : CQ schema dataCarrier varCarrier output :=
  ⟨fun _ => .var false, {atom (fun _ => false)}⟩

private abbrev q : CQ schema dataCarrier varCarrier output :=
  ⟨fun _ => .var false, {atom id}⟩

private def identify : q.Hom p where
  toFun := fun _ _ => .var false
  map_body := by
    intro A hA
    obtain rfl := Multiset.mem_singleton.mp hA
    exact Multiset.mem_singleton.mpr rfl
  map_head := rfl

example : p.Contained q :=
  (CQ.contained_iff_nonempty_hom p q).2 ⟨identify⟩

/- The instance contains exactly R(0,1). -/
private abbrev coordinate (a : Bool) : Nat := if a then 1 else 0
private abbrev db : Instance schema dataCarrier := fun _ => {fun a => coordinate a.val}
private abbrev zeroTuple : SortedTuple output dataCarrier := fun _ => 0

private theorem projection_returns_zero : zeroTuple ∈ q.answers db := by
  refine ⟨fun _ => coordinate, ?_, rfl⟩
  intro A hA
  obtain rfl := Multiset.mem_singleton.mp hA
  exact Finset.mem_singleton.mpr rfl

private theorem diagonal_has_no_answers (t : SortedTuple output dataCarrier) :
    t ∉ p.answers db := by
  rintro ⟨σ, hBody, _⟩
  have h := hBody (atom (fun _ => false)) (Multiset.mem_singleton_self _)
  have hRow := Finset.mem_singleton.mp h
  have hLeft : σ () false = 0 := congrFun hRow ⟨false,
    by change false ∈ ({false, true} : Finset Bool); decide⟩
  have hRight : σ () false = 1 := congrFun hRow ⟨true,
    by change true ∈ ({false, true} : Finset Bool); decide⟩
  exact Nat.zero_ne_one (hLeft.symm.trans hRight)

private theorem reverse_fails : ¬ q.Contained p :=
  fun h => diagonal_has_no_answers zeroTuple (h db projection_returns_zero)

example : ¬ Nonempty (p.Hom q) :=
  fun h => reverse_fails ((CQ.contained_iff_nonempty_hom q p).2 h)
