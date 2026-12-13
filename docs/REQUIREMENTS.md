# Contribution requirements

These rules are binding. See [Conventions](CONVENTIONS.md) for recommendations and the
[manifesto](../MANIFESTO.md#governance) for the review and approval process.

## Mathematical statements

- State the setting of each result precisely. For a query equivalence, specify the languages,
  the semantics, any restrictions on the queries or databases, and what counts as equivalence.
  Distinguish, for example, evaluation over the active domain from domain independence.
- Keep assumptions local to the results that need them. For example, if an algorithm uses
  a linear order to enumerate the attributes of a relation, require the order on the
  algorithm and leave it out of the definition of a relation.
- Give each algorithm a mathematical specification and prove that it meets that specification.
  State any necessary representation invariants in the types or hypotheses.

DBLib makes no general guarantees about kernel reduction, compiled execution or performance.
Complexity bounds can be stated and proved as mathematical results in a specified cost model.

## Proofs and axioms

Every library declaration must be safe and checked by Lean's kernel. Its dependencies, including
indirect ones, may use only the axioms `propext`, `Classical.choice` and `Quot.sound`
(collectively `std3`). Classical reasoning and `noncomputable` definitions are allowed.

Do not use `sorry`, `admit`, additional axioms or proofs that rely on `native_decide`.
The same restriction applies to terms produced by tactics and elaborators. To check a result and
its dependencies, run `#print axioms` on its fully qualified name.

Use the `only` forms of the simplification tactics (`simp only` and `simpa only`).
Keep the flexible-simp linter enabled.

## Names and documentation

- Put declarations in a namespace appropriate to their subject. Reserve top-level names for
  concepts shared across the library. For example, use `RelCalc.Formula` for a formula of
  relational calculus. Other query languages need the name `Formula` too.
- Give each library file a `/-! ... -/` overview explaining its mathematical purpose and main
  results. This is a documentation requirement, independent of Lean's `module` command.
- Document public declarations and structure fields with `/-- ... -/` docstrings. Explain
  their meaning and any assumptions a reader needs to interpret them. Keep this documentation
  current when changing the declarations.

## Builds and review

Keep library code in `Theory/` independent of tests and documentation tooling. Put tests in
`Tests/`. Test the public interface through ordinary imports, without `import all`.

The library and tests must build with the pinned toolchain. Run `lake build Theory Tests`
from the repository root. The [testing guide](TESTING.md) lists individual targets and the
checks performed in CI.

Identify changes to public definitions, theorem statements and assumptions in the pull request.
Substantial changes to shared definitions or interfaces require public discussion and owner
approval under the [review policy](../MANIFESTO.md#governance).
