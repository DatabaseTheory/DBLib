# Documentation

Start with the [manifesto](../MANIFESTO.md) for DBLib's scope, design principles and governance.

## Contributing

- [Contribution requirements](REQUIREMENTS.md)
- [Conventions for Lean code and documentation](CONVENTIONS.md)
- [Building the library, running tests and checking axioms](TESTING.md)

## Reading the library

Each module introduces its subject and main results. Declaration docstrings describe individual
definitions and theorems. For an example that brings several subjects together, start with
[Codd's theorem](../DBLib/Equiv/Codd.lean) and follow its imports to the two translations.

- Conjunctive queries: [definitions and semantics](../DBLib/CQ/Basic.lean),
  [the homomorphism theorem](../DBLib/CQ/Homomorphism.lean) and
  [body hypergraphs](../DBLib/CQ/Hypergraph.lean).
- [Audit order](AUDIT.md) gives a reading order for the existing modules and records past approvals.
- [Documentation generation](docbuild/README.md) explains how to build searchable HTML locally.
