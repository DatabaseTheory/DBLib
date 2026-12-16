# Building and testing DBLib

Use the [pinned Lean toolchain](../lean-toolchain) and the Mathlib revision in
[lakefile.toml](../lakefile.toml). Follow the [build instructions](../README.md#build)
for a fresh checkout.

The default `lake build` builds `DBLib`. To build the library and tests during development, run

```sh
lake build DBLib Tests
```

A single target builds its imports too. For example, when working on algebra syntax, try

```sh
lake build Tests.ModulesRelAlgSyntax Tests.ExecutableRelAlgSyntax
```

## Contribution checks

Run the following from the repository root with Git and Python 3.11 or later.

```sh
python3 .github/scripts/check.py
```

The [script](../.github/scripts/check.py) checks the header and first command of each
Lean source, then runs `lake --wfail build DBLib Tests`. Warnings fail this build.
Ordinary local builds still allow warnings. For example, a closing `simp` is fine, but
Mathlib's flexible tactic linter can warn when a subsequent rewrite depends on its result.

The script then runs [CheckLibrary](../Tests/CheckLibrary.lean) on every module under
`DBLib/`, including modules that no other file imports. It checks the transitive imports
for `Mathlib.Init` and rejects any dependency on `Tests`, even if unused. It also checks
[axiom dependencies](#checking-axioms), module overviews and public docstrings. Lean's
source ranges distinguish hand-written declarations from generated ones. Reviewers should
check the content of the documentation and declarations produced by custom macros that
omit source ranges.

On pull requests, each new `import all` in a Lean source file gets a warning annotation.
Explain why the module needs access to private declarations, as discussed in the
[import conventions](CONVENTIONS.md#organization-and-imports). The check compares parsed
imports with the PR base. Moving an existing import within a file leaves it unflagged.
To check your working tree against a local base revision, including new files, run

```sh
python3 .github/scripts/check.py --import-all HEAD
```

Use the base commit in place of `HEAD` to include changes already committed on your branch.
To reproduce the separate import suggestions after building, run

```sh
python3 .github/scripts/check.py --shake
```

On pull requests, `lake shake` suggestions appear as warning annotations. The check preserves
public imports and imports implied by other imports, and prefers parent modules to their
submodules. Check whether removing an import would affect downstream users. Both import checks
are advisory. A warning or a failure to run either analysis leaves the required build unaffected.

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
| `CheckLibrary` | Library-wide checks run by the contribution script after compilation. |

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
correctness theorems and both existence theorems during an ordinary test build.
The [contribution checks](#contribution-checks) inspect every library declaration that Lean
does not mark `unsafe`, including private helpers and `partial` definitions. Each violation
identifies the declaration and the forbidden axiom.

## Workflows

- [Lean CI](../.github/workflows/lean_action_ci.yml) runs the contribution checks on pushes,
  pull requests and manual runs. For pull requests changing the toolchain, Lake configuration,
  manifest or documentation build, the required `build` check also verifies the pins and builds
  the complete API documentation. Manual runs include these checks too.
- [API Documentation](../.github/workflows/docs.yml) runs manually and uploads the generated
  site as an `api-docs` artifact. The [documentation guide](docbuild/README.md) explains how
  to build and preview the site and how the script checks module pages and search results.
- [Update Dependencies](#dependency-updates) tests new releases daily and reports the
  results to project owners in a GitHub issue.

## Owner review

Every pull request to `main` requires approval from at least one member of
`@DatabaseTheory/dblib-approvers` other than the author.
Keep this team limited to human reviewers. Granting someone write access to DBLib
does not automatically add them to the team.

Changes to `MANIFESTO.md` or `docs/REQUIREMENTS.md` also require approval from a member
of `@DatabaseTheory/dblib-owners`, even if the pull request changes other files.
[CODEOWNERS](../.github/CODEOWNERS) requests review from the owners. The `Protect main`
ruleset enforces both [team approval requirements](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-rulesets/available-rules-for-rulesets#require-a-pull-request-before-merging).

The [manifesto](../MANIFESTO.md#governance) also requires public discussion and owner
approval for substantial changes to shared definitions or interfaces. Reviewers must
identify those changes.

When delegating an area, preserve both rules. Run
`gh api repos/DatabaseTheory/DBLib/rules/branches/main` and check `required_reviewers`.
Look up each team ID with `gh api orgs/DatabaseTheory/teams/<team> --jq .id` and verify
that `minimum_approvals` is one for each team. Check that `dblib-approvers` covers `**/*`
and that `dblib-owners` covers both protected files. Test each protected file alone and
alongside an area file. In all four cases, approval by a reviewer outside the owners
team must leave the owner requirement outstanding.

## Dependency updates

[Update Dependencies](../.github/workflows/update.yml) checks the default branch daily for
the newest release tag shared by Lean, Mathlib and doc-gen4, including release candidates.
If the latest Lean release is ahead of Mathlib or doc-gen4, the run summary lists the
missing tags. The workflow compares the newest shared tag with [lean-toolchain](../lean-toolchain).

For a newer shared release, the workflow updates the pins and both Lake manifests in a
temporary checkout. It runs the CI script tests, the [contribution checks](#contribution-checks)
and the full [documentation build](docbuild/README.md). The trial stops at the first failed
stage. A separate job opens an issue mentioning the project owners whether the trial
succeeds or fails. The issue links to the run and includes a short excerpt of any
available diagnostics. Only the reporting job has permission to write issues.
Once both manifests pass verification, the workflow also saves the five proposed files
in the `pins` artifact for seven days, even if a later check fails.

The [issue reporter](../.github/scripts/update_issue.py) identifies each release by a
hidden marker in the issue body. Keep the marker when editing an issue. An open or closed
report for a version prevents another scheduled trial or notification for that version.
To retry a trial without notifying anyone, run the workflow manually on the default branch
with `open_issue` unchecked.

To take an upgrade, create a branch from `main`, use the tag from the issue in the
[local checks](#local-checks) below, and fix any compatibility errors. Open a pull request
linking the issue for [review](#owner-review). The workflow never pushes a branch, opens a
pull request or edits proofs.

### Local checks

Run the [update script](../.github/scripts/toolchain.py) from the root with Python 3.11 or
later. `discover` prints a newer common tag or a blank line and reports missing tags on
standard error. `verify` checks the current pins and manifests against the upstream tags.
Neither changes the checkout.
The test suite runs under `lake env` so it can compile temporary examples with Mathlib.

```sh
python3 .github/scripts/toolchain.py discover
python3 .github/scripts/toolchain.py verify
lake env python3 -B -m unittest discover -s .github/scripts
```

On a clean branch, set `tag` to the version in the issue or use `discover` as below for
the newest shared release. The `prepare` command updates both Lake projects. Review the
diff and run the remaining checks.

```sh
tag=$(python3 .github/scripts/toolchain.py discover)
python3 .github/scripts/toolchain.py prepare "${tag:?No newer release found}"
python3 .github/scripts/toolchain.py cache
lake env python3 -B -m unittest discover -s .github/scripts
python3 .github/scripts/check.py
python3 docs/docbuild/build.py
```
