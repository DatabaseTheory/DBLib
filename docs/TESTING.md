# Builds, Tests, and Workflows

Use the Lean toolchain pinned by [lean-toolchain](../lean-toolchain) and the Mathlib revision in
[lakefile.toml](../lakefile.toml). The maintained libraries have separate Lake targets:

```sh
lake build Theory
lake build Executable
lake build Tests
```

The default `lake build` selects only Theory. Each target also builds its imported dependencies.
During iteration, select affected modules and relevant tests from the map below. At an integration
boundary, run:

```sh
lake build Theory Executable Tests
```

If compile time increases, investigate import dependencies before changing definitions.

## What the Evidence Establishes

Tests live under `Tests/` as downstream clients; production modules must never import them.
Keep file-local fixtures and helpers private, shared support under `Tests/Support/`, and test-only
instances local. Public-interface clients start with `module` and ordinary imports, without
`import all`. Theory clients remain independent of Executable. Synthesize generic instances before
concrete fixtures so ambient dictionaries do not hide missing public projections. Retain the local
`linter.privateModule` exception for test modules exporting no API; do not disable the flexible-simp
linter.

Use public laws to test public mathematical operations with hidden bodies. For a promised kernel
computation, exercise exposed algorithms with ordinary `by decide`, including both positive and negative
decisions and relevant boundary cases. `#eval` and `native_decide` cannot substitute for those
checks. A fixture establishes reduction for its supplied inputs, dictionaries, and demanded
carrier casts, not all possible inputs. Inspect computational dependencies as well.
Compilation, kernel reduction, and theorem axiom dependencies are distinct evidence.
See [API tags](API_TAGS.md) for contract definitions and individual declaration docstrings for
runtime representations and their input conditions.

## Test Map

Each name below denotes a Lake module under `Tests` and a corresponding `.lean` file. For example,
`lake build Tests.ModulesCoreHeading Tests.ExecutableCoreHeading` builds those two clients and
their dependencies.

| Modules | Main coverage |
| --- | --- |
| `ModulesBasic`, `ModulesVariables`, `ModulesInterpretation` | Generic dictionaries, sorted identities, freshness laws, renaming, and tagged values. |
| `ModulesCoreHeading`, `ModulesCoreRelations`, `ModulesCoreInstance` | Heading laws, dependent tuples and relations, local schema sorts, empty and nullary cases. |
| `ModulesCoreVariableContext` | Named-output matching, realization and uniqueness, heterogeneous carriers, aliases, unlisted assignment values, and first-match lookup. |
| `ExecutableCoreInterpretation`, `ExecutableCoreHeading` | Local tagged equality, heading operations, and correctness laws. |
| `ModulesTranslationEnumeration`, `ExecutableCoreEnumeration` | Complete ordered listings, subtype enumeration, membership/recovery laws, and computed output headings. |
| `ModulesRelAlgSyntax`, `ModulesRelAlgSemantics` | Independent typing judgments, checked constructors, public semantic laws, composed algebra queries. |
| `ModulesRelCalcSyntax` | Formula typing checks through Theory, generic decidability, malformed arguments, and uninspected constant payloads. |
| `ModulesRelCalc`, `ModulesRelCalcRenaming`, `ModulesRelCalcQuantifiers` | Sorted formulas, arbitrary quantifier domains, guarded satisfaction, named-output answer criteria, active-domain answers, and binding laws. |
| `ExecutableRelAlgSyntax`, `ExecutableRelAlgSemantics` | Validation branches, graph evaluation, semantic bridges, downstream kernel computation. |
| `ExecutableRelAlgDecoding`, `ExecutableRelAlgEvaluation` | Decoding roundtrips, complete typed results at computed headings, instance reuse. |
| `ExecutableRelCalc`, `ExecutableRelCalcEvaluation` | Finite-domain evaluation, active-domain search, typed answers, correctness certificates. |
| `ModulesTranslationCorrespondence` | Core-only generic denotation packages, ordinary equality, headings, and packaged results. |
| `ModulesTranslationNames`, `ModulesTranslationActiveDomain` | Sorted identity, named-output typing and realization, and fixed whole-query active domains. |
| `ModulesRelAlgToRelCalc`, `ModulesRelCalcToRelAlg` | Public existence and correspondence theorems, reference APIs, complete translation/heading computation through Theory. |
| `ModulesCodd` | Fixed-heading expressive equivalence, endpoint/computational API and private-type checks, selected theorem axiom checks. |
| `ExecutableRelAlgToRelCalc` | Raw forward translation, typing, constant retention, complete calculus answers. |
| `ExecutableRelCalcToRelAlgNames`, `ExecutableRelCalcToRelAlgActiveDomain` | Fresh allocation, finite-map collisions, syntax listings, and active-domain expressions/products. |
| `ExecutableRelCalcToRelAlgPadding`, `ExecutableRelCalcToRelAlgAtoms` | Public raw padding and atom computation, with semantic checks through whole-query translations. |
| `ExecutableRelCalcToRelAlg`, `ExecutableRelCalcToRelAlgCorrectness`, `ExecutableRelCalcToRelAlgEvaluation` | Raw reverse construction and typing, generic checked-query correctness, and complete target evaluation. |

Test names do not prescribe production module placement. Tagged equality, heading, enumeration,
algebra syntax, and translation clients import their procedures directly from Theory. Tests of
computed query answers also import the corresponding Executable evaluators.

[Support/Freshness.lean](../Tests/Support/Freshness.lean) supplies the test-only natural-number
attribute allocator `Tests.Freshness.fresh` and its freshness law for reverse translation clients.
It is shared test support, not a production API or a replacement for Theory's hidden freshness
operations. Keep the translation computation checks that use it.

[Support/Heading.lean](../Tests/Support/Heading.lean) hides stored headings behind an ordinary
module boundary. Evaluator and translation tests use its equality law only in typing proofs,
so exposing normal heading operations does not weaken the hidden-metadata regressions.

## Coverage to Preserve

### Foundations and Checkers

- Test generic carrier instances, dependent schema alignment, heterogeneous tuples, freshness,
  and public heading laws. Preserve empty/nonempty headings and schemas, both nullary truth
  values, and distinct syntactic sorts sharing one carrier.
- Tagged equality tests opt in locally. Include equal finite-set payloads and tags constructed
  in different orders, unequal payloads, genuinely distinct tags, and different carrier types.
  Primitive equality checks alone do not establish the carrier-cast condition.
- Heading tests cover positive and negative lookup/comparison cases, every checking branch,
  rename and join outputs, and equal headings with different finite-set construction orders.
- Algebra syntax tests distinguish independent mathematical judgments from checking algorithms.
  Cover every constructor, success/failure branches, absent relations, missing attributes,
  incompatible sorts, projection and rename errors, mismatched union/difference headings,
  conversion success, and preservation of raw syntax.
- Calculus formula checks cover each connective and quantifier, equality-sort mismatches,
  missing relations, duplicate or incomplete argument names, relation-local sorts, and nullary
  relations. Preserve empty vocabularies and sorts, generic decidability without an interpretation
  or order, and ordinary kernel checks with opaque constant payloads lacking decidable equality.

### Semantics and Evaluators

- Preserve composed algebra operators, direct sorted constants, empty/nonempty contexts, and the
  distinction between no rows (`empty H`) and one empty row (`top`), including empty vocabularies.
- Calculus tests include arbitrary and empty quantifier domains, both truth values, sorted
  shadowing, named argument and output coverage, repeated outputs, and the outer free-variable
  guard. Whole-instance/whole-query active domains remain fixed throughout recursion. Do not
  discard an unused binder when its domain can be empty.
- Check public correctness bridges separately from concrete kernel computation and downstream
  composition. Decode complete heterogeneous tuples through validity certificates; observing
  cardinality alone does not establish that every field reduces. Include fixed-heading
  encoding/decoding roundtrips and empty/nullary results.
- Typed results must compute with hidden stored output headings and reducing input schema
  metadata. Preserve instance reuse where provided and transfer concrete field or answer
  observations to Theory through `evaluate_eq`.

### Translations and Codd's Theorem

- Core matching and named-output clients cover arbitrary output lists, aliases, tuple/assignment
  matching, sorted identity, malformed output typing, and empty contexts independently of a compiler.
  Enumeration clients inspect complete ordered lists and computed headings, including the
  first-entry behavior for repeated raw attribute names.
- The generic denotation client imports only `Core/Query` plus Lean test tools. Check
  pointwise equality at one heading, heading equality, and equality of Sigma heading/result
  packages without importing either query language. Translation clients preserve the
  algebra denotation = calculus denotation orientation.
- Both directional Theory clients use public existence theorems and exposed reference algorithms.
  Preserve complete syntax and computed-heading observations by `by decide` alongside semantic
  correspondence checks. A test-local classical witness carries no computational contract.
- Forward translation coverage includes every constructor, allocation across branches, overlapping
  joins, malformed fallbacks, direct constant retention, and generic typing without
  `Interpretation δ`. Inspect full mixed-carrier target answers, including opaque stored source
  headings, empty sorts and domains, and transfer a computed answer to the source denotation.
- Naming/context regressions use the retained exposed context operations or translator behavior.
  Preserve injectivity only on listed variables and separate attribute avoidance where needed.
  Retain the finite attribute type with an unlisted variable colliding with a listed one, and
  the allocator's unlisted-variable fallback through the retained FreshNames API.
- Reverse construction tests inspect names, lists, raw expressions, heading lookups, and decoded values.
  Cover reserved-name collisions, full sorted identities and `allVars` including unused binders,
  malformed outputs, padding range guards, empty products, repeated atom variables, output aliases,
  sorted shadowing, and nullary results. Preserve whole-instance values from unreferenced relations
  and whole-query constants from sibling, negative, or projected contexts. Retain every connective
  and quantifier, interpretation-free typing, complete heterogeneous answers, opaque stored source
  headings, and transfer to `Query.answer` through the public certificate.
- Keep tests for the [required computational exports](ARCHITECTURE.md#query-specifications-and-translations).
  Their complete raw syntax, computed headings, and decoded values remain observable by
  ordinary `by decide`. Construction and generic formula correctness proofs remain checked
  internally; external semantic clients use the checked whole-query correctness theorem.
  Tests must not access private helper APIs or use `import all` to recover them.
- Retarget tests of private recipes to public translations or retained specifications before
  removing assertions. Preserve the original cases, including explicit constants in sibling,
  negative, projected, or unused contexts, by retaining those constants in complete queries.
  Public `activeDomain_eq_adom` clients import `RelCalc/ToRelAlg`. Successful builds or size-only
  observations do not replace complete syntax, heading, or decoded-value checks.
- `ModulesCodd` uses a fixed heading and relation-valued function, with the witness chosen before
  `∀ I` and an explicit freshness operation and law. Preserve checks for the ten principal
  translation endpoints, their 19 required computational exports, and private names in public
  types. Plain-name probes check hidden proof helpers and the absent language-specific equivalence
  API; renamed helpers can evade these probes.
- Retain transitive axiom checks for `codd`, both existence theorems, and both checked correctness
  theorems, allowing only `propext`, `Classical.choice`, and `Quot.sound`. These selected checks are
  not a whole-library trust audit.

## Focused Build Examples

Select relevant commands rather than rerunning all targets after every small edit. Test targets
also build their imported production modules.

```sh
lake build Theory.Core.Instance Theory.Core.Variables
lake build Theory.Core.AssignmentsAndTuples Tests.ModulesCoreVariableContext
lake build Tests.ModulesBasic Tests.ModulesVariables Tests.ModulesInterpretation
lake build Tests.ModulesCoreHeading Tests.ModulesCoreRelations Tests.ModulesCoreInstance
lake build Theory.Core.Interpretation Tests.ExecutableCoreInterpretation
lake build Theory.Core.Heading Tests.ExecutableCoreHeading
lake build Tests.ModulesTranslationEnumeration Tests.ExecutableCoreEnumeration
```

```sh
lake build Theory.RelAlg.Properties Tests.ModulesRelAlgSyntax Tests.ModulesRelAlgSemantics
lake build Theory.RelAlg.Syntax Tests.ExecutableRelAlgSyntax
lake build Executable.RelAlg.Semantics Tests.ExecutableRelAlgSemantics
lake build Executable.RelAlg.Decoding Tests.ExecutableRelAlgDecoding
lake build Executable.RelAlg.Evaluation Tests.ExecutableRelAlgEvaluation
lake build Theory.RelCalc.Syntax Tests.ModulesRelCalcSyntax
lake build Theory.RelCalc.AdomSemantics Tests.ModulesRelCalc
lake build Tests.ModulesRelCalcRenaming Tests.ModulesRelCalcQuantifiers
lake build Executable.RelCalc.Satisfaction Executable.RelCalc.AdomSemantics
lake build Tests.ExecutableRelCalc
lake build Executable.RelCalc.Evaluation Tests.ExecutableRelCalcEvaluation
```

```sh
lake build Theory.Core.Query Tests.ModulesTranslationCorrespondence
lake build Tests.ModulesTranslationNames
lake build Tests.ModulesTranslationActiveDomain
lake build Theory.RelAlg.ToRelCalc Tests.ModulesRelAlgToRelCalc
lake build Theory.RelAlg.ToRelCalc Tests.ExecutableRelAlgToRelCalc
lake build Theory.Core.FreshNames Tests.ExecutableRelCalcToRelAlgNames
lake build Theory.RelAlg.ActiveDomain Theory.RelCalc.ToRelAlg
lake build Tests.ExecutableRelCalcToRelAlgActiveDomain
lake build Theory.RelCalc.ToRelAlg Tests.ExecutableRelCalcToRelAlgPadding
lake build Theory.RelCalc.ToRelAlg Tests.ExecutableRelCalcToRelAlgAtoms
lake build Theory.RelCalc.ToRelAlg Tests.ExecutableRelCalcToRelAlgCorrectness
lake build Theory.RelCalc.ToRelAlg Tests.ModulesRelCalcToRelAlg
lake build Theory.RelCalc.ToRelAlg Tests.ExecutableRelCalcToRelAlg
lake build Tests.ExecutableRelCalcToRelAlgEvaluation
lake build Theory.Equiv.Codd Tests.ModulesCodd
```

## Repository Workflows

| Workflow | Purpose |
| --- | --- |
| [lean_action_ci.yml](../.github/workflows/lean_action_ci.yml) | Lean project validation on pushes, pull requests, and manual runs. |
| [docs.yml](../.github/workflows/docs.yml) | Manually triggered, isolated API documentation generation and an `api-docs` review artifact. |
| [update.yml](../.github/workflows/update.yml) | Manually triggered dependency updates, proposing a pull request on success or an issue on failure. |

Library validation and documentation generation remain separate. The documentation workflow uses
the nested `docs/docbuild` project, read-only repository access, and a review artifact; it does
not publish a website. Website publication requires separate explicit authorization. Keep
documentation dependencies out of production Lean builds, and preserve the independent update
workflow when editing documentation configuration.

The current docs workflow builds `+Theory.Core.Instance:docs` with
`MATHLIB_NO_CACHE_ON_UPDATE=1` and uploads the `api-docs` artifact. It does not establish
full-library documentation coverage. The main Lean workflow delegates to `leanprover/lean-action`
and passes it the three maintained build targets, matching the integration command above.

When workflow files change, validate their syntax and run their build commands locally where
possible. Toolchain and documentation-generator pins must remain compatible with their manifests.
See [documentation generation](docbuild/README.md) for the isolated build, clean step, local preview,
and dependency-update procedure.
