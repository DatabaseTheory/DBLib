# Contribution requirements

Contributions must satisfy the following rules before they are merged into `main`.
See [Conventions](CONVENTIONS.md) for guidelines on style, formatting, and documentation.
The [manifesto](../MANIFESTO.md#governance) describes the review and approval process.

## Proofs and axioms

- Every library declaration, public or private, except those marked `unsafe`, may depend
  directly or indirectly only on the axioms `propext`, `Classical.choice` and `Quot.sound`
  (collectively `std3`).
- Classical reasoning, `noncomputable` definitions and `partial` definitions are permitted.
  Unsafe implementations are permitted for runtime execution.
- Use the `only` forms of the simplification tactics (`simp only` and `simpa only`).
  Keep the flexible-simp linter enabled.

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
- Give each library file a `/-! ... -/` overview explaining its mathematical purpose and main
  results.
- Document public declarations and structure fields with `/-- ... -/` docstrings. Explain
  their meaning and any assumptions a reader needs to interpret them. Keep this documentation
  current when changing the declarations.

## Builds and review

- Keep library code in `DBLib/` independent of tests and documentation tooling. Put tests in
  `Tests/`. Test the public interface through ordinary imports, without `import all`.
- The library and tests must build with the pinned toolchain. Run `lake build DBLib Tests`
  from the repository root. The [testing guide](TESTING.md) lists individual targets and the
  checks performed in CI.
- Identify changes to public definitions, theorem statements and assumptions in the pull request.
  Substantial changes to shared definitions or interfaces require public discussion and owner
  approval under the [review policy](../MANIFESTO.md#governance).
