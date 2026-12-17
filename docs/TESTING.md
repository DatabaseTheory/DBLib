# Building and testing DBLib

Use the [pinned Lean toolchain](../lean-toolchain) and the Mathlib revision in
[lakefile.toml](../lakefile.toml). Follow the [build instructions](../README.md#build)
for a fresh checkout.

The default `lake build` builds `DBLib`. To build the library and run the tests as in CI, use

```sh
lake build DBLib Tests
```

A single target builds its imports too. For example, when working on algebra syntax, try

```sh
lake build Tests.ModulesRelAlgSyntax Tests.ExecutableRelAlgSyntax
```

## Test map

Each name in the table is a module under [Tests](../Tests). Use the prefix `Tests.` in Lake
commands. Names beginning with `Executable` refer to examples of computations in `DBLib`.

| Modules | What they check |
| --- | --- |
| `ModulesBasic`, `ModulesVariables`, `ModulesInterpretation` | Domain instances, sorted variables, renaming and tagged values. |
| `ModulesCoreHeading`, `ModulesCoreRelations`, `ModulesCoreInstance` | Headings, dependent tuples, schemas, empty instances and nullary relations. |
| `ExecutableCoreInterpretation`, `ExecutableCoreHeading` | Equality of tagged values, heading lookup, rename and join. |
| `ModulesCoreVariableContext` | Named outputs, aliasing and the correspondence between tuples and assignments. |
| `ModulesTranslationEnumeration`, `ExecutableCoreEnumeration` | Ordered enumeration and output headings. |
| `ModulesRelAlgSyntax`, `ExecutableRelAlgSyntax` | Typing, checking and conversion of algebra expressions, including malformed inputs. |
| `ModulesRelAlgSemantics` | Algebra operators and their composition. |
| `ModulesRelCalcSyntax`, `ModulesRelCalc` | Formula typing, satisfaction over arbitrary domains and active-domain answers. |
| `ModulesRelCalcRenaming`, `ModulesRelCalcQuantifiers` | Renaming, binding, quantifier blocks and empty domains. |
| `ModulesTranslationCorrespondence`, `ModulesTranslationNames`, `ModulesTranslationActiveDomain` | Denotations, naming and active domains shared by the translations. |
| `ModulesRelAlgToRelCalc`, `ModulesRelCalcToRelAlg` | Construction, heading preservation, correctness and existence in each direction. |
| `ExecutableRelAlgToRelCalc` | Translated calculus syntax, constants, headings and answers. |
| `ExecutableRelCalcToRelAlgNames`, `ExecutableRelCalcToRelAlgActiveDomain` | Fresh names, collisions and products of active domains. |
| `ExecutableRelCalcToRelAlgPadding`, `ExecutableRelCalcToRelAlgAtoms` | Range guards, repeated variables, relation atoms and equality. |
| `ExecutableRelCalcToRelAlg`, `ExecutableRelCalcToRelAlgCorrectness`, `ExecutableRelCalcToRelAlgEvaluation` | Translated algebra syntax, domains under binders, checked queries and their denotations. |
| `ModulesCodd` | Expressive equivalence at a fixed heading, visibility of declarations and selected axiom checks. |
| `ModulesPolymatroid` | Conditioning, step and modular functions, the two-variable case of normality, lattice ranks and selected axiom checks. |
| `ModulesShannonInequality` | The triangle inequality, a linear inequality that is not a Shannon inequality, Farkas' lemma over the rationals, witnesses with real and rational weights and selected axiom checks. |
| `ModulesShannonFlow` | A flow balanced by hand, the triangle inequality from Shearer's lemma, weights that are not an edge cover and selected axiom checks. |
| `ModulesIntegralFlow` | An integral inequality obtained by doubling a fractional witness and selected axiom checks. |
| `ModulesProofSequence` | A proof sequence run by the kernel, a rejected step, conversion to and from integral witnesses, the exception for the empty target, a single round, the size of a witness, the Reset Lemma and selected axiom checks. |
| `ModulesWeightedProofSequence` | The triangle inequality from steps of weight one half, a step with an arbitrary weight, rejected step weights and selected axiom checks. |
| `ModulesRoute` | Lists of source terms that are or are not routes, unit weight routed to a variable, missing capacity, the steps that follow a route and selected axiom checks. |
| `ModulesShortProofSequence` | The triangle inequality with an arbitrary real weight and a fixed number of steps, a source term with two variables in `X` and selected axiom checks. |
| `ModulesHeavyTerm` | Sets that can or cannot be reached by heavy source terms, a heavy target or submodularity term for a given witness and selected axiom checks. |
| `ModulesSourceSize` | A witness whose monotonicity is postponed until it goes down to the empty set, an inequality with many unneeded source terms and selected axiom checks. |
| `ModulesScalingProofSequence` | The triangle inequality repeated any number of times, with a number of steps that grows with the logarithm, and selected axiom checks. |
| `ModulesGeneralProofSequence` | The triangle inequality with irrational weights, an integral part of a solution of a linear system and selected axiom checks. |
| `ModulesWitnessSize` | A linear system without integral solutions, a bound on the common denominator and selected axiom checks. |

## Writing tests

Use the [public interface](REQUIREMENTS.md#builds-and-review) as a downstream client would.
For a definition with a hidden body, reason from its public laws. For a concrete calculation,
`by decide` can check one example. The result is specific to the inputs and instances in that test.

Consider cases where a small change of assumptions would change the result. For instance,
a relation with no rows and a relation containing one empty row have the same heading.
An unused existential quantifier can change the truth of a formula if its domain is empty.

Prefer private fixtures and local instances. Put shared helpers in [Tests/Support](../Tests/Support).
[Freshness](../Tests/Support/Freshness.lean) provides a fresh natural number and its freshness
proof. [Heading](../Tests/Support/Heading.lean) hides a stored heading so a test can detect a
translation that depends on unfolding it.

## Checking axioms

To inspect the transitive axiom dependencies of a declaration, use an ordinary Lean client.

```lean
import DBLib.Equiv.Codd

#print axioms RelAlgRelCalc.codd
```

Compare the output with the [allowed axioms](REQUIREMENTS.md#proofs-and-axioms). The same
check applies to definitions, which can contain proofs. Only declarations marked `unsafe`
are exempt. A check of a function's axioms says nothing about the correctness of an
`unsafe` implementation substituted at runtime.

[ModulesCodd](../Tests/ModulesCodd.lean) checks this bound for Codd's theorem, both translation
correctness theorems and both existence theorems.
[ModulesPolymatroid](../Tests/ModulesPolymatroid.lean),
[ModulesShannonInequality](../Tests/ModulesShannonInequality.lean),
[ModulesShannonFlow](../Tests/ModulesShannonFlow.lean),
[ModulesIntegralFlow](../Tests/ModulesIntegralFlow.lean),
[ModulesProofSequence](../Tests/ModulesProofSequence.lean),
[ModulesWeightedProofSequence](../Tests/ModulesWeightedProofSequence.lean),
[ModulesRoute](../Tests/ModulesRoute.lean),
[ModulesShortProofSequence](../Tests/ModulesShortProofSequence.lean),
[ModulesHeavyTerm](../Tests/ModulesHeavyTerm.lean),
[ModulesSourceSize](../Tests/ModulesSourceSize.lean),
[ModulesScalingProofSequence](../Tests/ModulesScalingProofSequence.lean),
[ModulesGeneralProofSequence](../Tests/ModulesGeneralProofSequence.lean) and
[ModulesWitnessSize](../Tests/ModulesWitnessSize.lean) check it for selected results on
polymatroids. A passing build establishes this check only for the results listed in those fourteen
files.

## Workflows

- [Lean CI](../.github/workflows/lean_action_ci.yml) builds both targets on pushes, pull
  requests and manual runs.
- [API documentation](../.github/workflows/docs.yml) runs manually and uploads an `api-docs`
  artifact for `DBLib.Core.Instance` and its imports. The [documentation guide](docbuild/README.md)
  describes the separate Lake project and how to preview its output.
- [Dependency updates](../.github/workflows/update.yml) run manually and propose updates
  through a pull request or report a failure in an issue.
