# Building and testing DBLib

Use the [pinned Lean toolchain](../lean-toolchain) and the Mathlib revision in
[lakefile.toml](../lakefile.toml). Follow the [build instructions](../README.md#build)
for a fresh checkout.

The default `lake build` builds `DBLib`. To build the library and tests during development, run

```sh
lake build DBLib Tests
```

To run specific tests, use their module names. For example, to check relational algebra syntax
and its examples, run

```sh
lake build Tests.RelAlg.Syntax Tests.RelAlg.SyntaxExamples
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
source ranges distinguish hand-written declarations from generated ones.

## Import checks

Both import checks are advisory. To find new uses of `import all` in your working tree,
including new files, run

```sh
python3 .github/scripts/check.py --import-all HEAD
```

Use the base commit in place of `HEAD` to include changes already committed on your branch.
Moving an existing import within a file leaves it unflagged. Explain why the module needs
access to private declarations, as discussed in the
[import conventions](CONVENTIONS.md#organization-and-imports).

To look for unnecessary imports after building, run

```sh
python3 .github/scripts/check.py --shake
```

`lake shake` preserves public imports and imports implied by other imports, and prefers
parent modules to their submodules. Check whether removing an import would affect
downstream users.

## Writing tests

Use the [public interface](REQUIREMENTS.md#tests-and-builds) as a downstream client would.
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

The [contribution checks](#contribution-checks) inspect every library declaration that Lean
does not mark `unsafe`, including private helpers and `partial` definitions. Each violation
identifies the declaration and the forbidden axiom.

Ordinary imports can omit proof bodies. Keep client tests on ordinary imports.
After building, the contribution checks read the private data for each module.
Lean can merge declarations with the same name and type. To prevent a theorem from
hiding an axiom, the checker follows every version of a dependency in the referring
module and its transitive imports. This can flag a hidden axiom even when the client
can see only a theorem of that name. If the result differs from `#print axioms`,
check for the same name in private imports.

To include a private proof defined in a test, add its `Module:proof` entry after
`--test-proofs` in [check.py](../.github/scripts/check.py).
