# Contribution requirements

Contributions must satisfy the following rules before they are merged into `main`.
See [Conventions](CONVENTIONS.md) for guidelines on style, formatting, and documentation.

## Proofs and axioms

- Every library declaration, public or private, except those marked `unsafe`, may depend
  directly or indirectly only on the axioms `propext`, `Classical.choice` and `Quot.sound`
  (collectively `std3`).
- Classical reasoning, `noncomputable` definitions and `partial` definitions are permitted.
  Unsafe implementations are permitted for runtime execution.
- Keep Mathlib's flexible tactic linter (`linter.flexible`) enabled. A proof may close
  with `simp` or `simpa`.

## Modules, names and documentation

- Begin every Lean file with a copyright and authorship header, immediately followed by
  `module` as the first command.

  ```lean
  /-
  Copyright (c) <year> <original authors>. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: <author>, <author>, ...
  -/
  module
  ```

  The copyright line records the year the file was created and its original author or authors.
  Leave it unchanged when editing the file. Add anyone who makes a significant contribution
  to the writing or design of the file to the `Authors` line.

- Put declarations in a namespace appropriate to their subject. Reserve top-level names for
  concepts shared across the library. For example, use `RelCalc.Formula` for a formula of
  relational calculus. Other query languages need the name `Formula` too.
- Import `Mathlib.Init` directly or transitively in every library module. For example,
  a module that imports `DBLib.Core.Basic` gets the linters through its public import of
  `Mathlib.Init`. A private import would enable them only in `DBLib.Core.Basic`.
- Immediately after the imports, give each library module a `/-! ... -/` overview. Write
  one or more paragraphs explaining its mathematical purpose and main results. Follow these
  with `Key declarations:` on a line of its own and at least one list item beginning with
  `* `. See [Codd's theorem](../DBLib/Equiv/Codd.lean) for an example.
- Give every hand-written public library declaration its own `/-- ... -/` docstring. This
  includes lemmas, theorems, instances, explicit constructors and structure fields. Explain
  their meaning and any assumptions a reader needs to interpret them. Keep the documentation
  current when changing the declarations. Generated declarations and private helpers are exempt.

## Tests and builds

- Keep library code in `DBLib/` independent of tests and documentation tooling. Library modules
  must never import tests, even indirectly. Test the public interface through ordinary imports,
  without `import all`.
- Place tests in the corresponding subject directory under `Tests/`, mirroring the
  directory structure of `DBLib/`. Test filenames need not match library filenames. For example,
  `Tests/RelAlg/SyntaxExamples.lean` tests `DBLib/RelAlg/Syntax.lean`. Put shared fixtures
  in `Tests/Support/`.
- The library and tests must build without warnings with the pinned toolchain. See the
  [testing guide](TESTING.md#contribution-checks) to check your changes locally.

## Pull requests

- Identify changes to public definitions, theorem statements and assumptions in the pull request.
- All mandatory checks must pass. Each affected area needs approval from a relevant
  maintainer other than the author, as described in the [manifesto](../MANIFESTO.md#governance).
- Changes to the root `README.md`, `MANIFESTO.md` or `docs/REQUIREMENTS.md` require project
  owner approval. Substantial changes to shared definitions or interfaces require both
  public discussion and project owner approval, regardless of the files involved.
