# Public API Tags

API tags record supported properties of individual declarations. `kernel-reducible` is currently
DBLib's only custom tag. Write it in the declaration's Lean docstring, so it is available in
editor hovers and generated API documentation:

```lean
/--
Test whether a natural number is zero.

API tags: `kernel-reducible`.
-/
@[expose] public def isZero (n : Nat) : Bool :=
  decide (n = 0)
```

Use the exact tag name below. Put declaration-specific qualifications immediately after the tag
line. Declaration docstrings are the authoritative location for tags. Lean's `public` modifier
records visibility rather than a separate documentation tag.

Lean's declarations and modifiers determine visibility and exposure. The custom tag documents a
kernel-execution guarantee; use it where it adds information beyond ordinary generated interface
behavior.

## Ordinary Public Projections

Public structure and class fields retain Lean's standard projection behavior: an ordinary module
client can project a field from a constructor value. Projection preserves computation when the
supplied structure or class dictionary reduces; executing a retrieved procedure additionally
requires that procedure to reduce on its inputs. For example, `Domain.decEq` retrieves the
equality decision supplied by the domain dictionary.

This behavior is part of the supported public interface without repeating `kernel-reducible`
tags on each projection. Field docstrings describe their meaning. Document additional guarantees
on declarations that implement them, such as a derived equality instance or evaluator. This shared
convention carries the same compatibility obligations as explicit tags.

## `kernel-reducible`

The declaration supports execution by Lean's ordinary kernel reduction on supported concrete
inputs. Required computational inputs, class dictionaries, and supplied component procedures
must themselves support the reductions used by that execution. State any additional conditions
or restrictions in the declaration's docstring.

For a `Decidable` result, execution reaches `isTrue` or `isFalse`; the proof carried by the
constructor may stay opaque. For a Boolean test, execution computes `true` or `false`. For other
evaluators, the contract covers the computational output promised by their interface, including
the data fields a client must evaluate. Any intentionally opaque output component must be
identified in the local qualification.

The library maintains the computational path through its own definitions under those input
conditions. Proof-only dependencies on classical axioms are compatible with this tag when
execution does not need to reduce them. `#print axioms` alone does not establish or refute the
contract.

When transferring a decision through an equivalence, compute the source decision and map its
`isTrue` or `isFalse` constructor, keeping the resulting evidence in proof fields.
`decidable_of_iff` or an explicit constructor match supports this pattern. Do not put an opaque
proof-based transport around an entire `Decidable`, Boolean, or evaluator result on a promised
execution path. For dependent outputs, keep computational metadata with the value and prove
alignment separately when transport to hidden metadata would block reduction.

Validate each new decision path with ordinary `by decide` regressions through a module-system
client using ordinary imports. Include both positive and negative decisions and relevant boundary
cases. Inspect the implementation's computational dependencies as well: regression cases provide
evidence for the contract, not a universal proof of reducibility. Compiled execution alone does
not validate this tag.

## Maintenance

Tags document contracts; they are not custom Lean attributes or additional kernel rules. Removing
or weakening an existing tag or its supported cases requires the same compatibility review as
other public API changes. Add vocabulary when an actual declaration needs a distinct guarantee,
and define its meaning and validation expectations here before using it.
