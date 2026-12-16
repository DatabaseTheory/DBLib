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

## Owner review

The `Protect main` ruleset normally requires one approval from a reviewer with write access
or higher, other than the author. Members of `@DatabaseTheory/dblib-owners` and
`@DatabaseTheory/dblib-advisory` qualify. Granting write access to another contributor
also makes their approval count.

If a pull request changes `MANIFESTO.md` or `docs/REQUIREMENTS.md`, at least one approval
must come from `@DatabaseTheory/dblib-owners`. That approval also counts toward the
ordinary review requirement. [CODEOWNERS](../.github/CODEOWNERS) routes those changes
to the owners. The [required team rule](https://docs.github.com/en/repositories/configuring-branches-and-merges-in-your-repository/managing-rulesets/available-rules-for-rulesets#require-a-pull-request-before-merging)
enforces the approval even when the same pull request changes library code. The
[manifesto](../MANIFESTO.md#governance) also requires owner approval for substantial
changes to shared definitions or interfaces. Reviewers must identify those changes.

When delegating an area, keep an independent requirement of at least one owner approval
for both `/MANIFESTO.md` and `/docs/REQUIREMENTS.md`. Check the effective rules with
`gh api repos/DatabaseTheory/DBLib/rules/branches/main`. Under `required_reviewers`, verify
the team ID against `gh api orgs/DatabaseTheory/teams/dblib-owners --jq .id`, the paths
and `minimum_approvals`. Check each file alone and alongside an area file. In all four
cases, approval by an area maintainer outside the owners team must leave the owner
requirement outstanding.

## Dependency updates

[Update Dependencies](../.github/workflows/update.yml) checks the default branch daily for
the newest release tag shared by Lean, Mathlib and doc-gen4, including release candidates.
If the latest Lean release is ahead of Mathlib or doc-gen4, the run summary lists the
missing tags. The workflow compares the newest shared tag with [lean-toolchain](../lean-toolchain).
If there is an upgrade and no open or closed pull request for that version, the workflow
updates the pins and both Lake manifests.
The scheduled run proposes the changes for review on `automation/lean-<tag>`.

To preview an update, run the workflow on the default branch with `open_pr` unchecked.
When an update is available, the `pins` artifact contains the five proposed files. Check the
run summary and failed step's log if discovery, resolution or pull request creation fails.
Fix compatibility errors on the update branch before merging.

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

To try a newer release on a clean branch, set `tag` to the version printed by `discover`.
The `prepare` command updates both Lake projects. Review the diff and run the remaining checks.

```sh
tag=$(python3 .github/scripts/toolchain.py discover)
python3 .github/scripts/toolchain.py prepare "${tag:?No newer release found}"
python3 .github/scripts/toolchain.py cache
python3 .github/scripts/check.py
python3 docs/docbuild/build.py
```

### Enabling pull requests

Maintainers can configure either of the following options.

- Set the Actions secret `DBLIB_UPDATE_TOKEN` to a fine-grained token limited to this repository
  with write access to Contents and Pull requests.
- Allow GitHub Actions to create pull requests in the repository's Actions settings and set
  the Actions variable `DBLIB_USE_GITHUB_TOKEN` to `true`. A maintainer with write access may
  need to [approve the workflow runs](https://docs.github.com/en/actions/concepts/security/github_token#when-github_token-triggers-workflow-runs)
  on a pull request opened with the built-in token.

Without either option, a run that attempts to open a pull request stops before pushing a branch.
