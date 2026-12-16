# Documentation

Start with the [manifesto](../MANIFESTO.md) for DBLib's scope, design principles and governance.

## Contributing

- [Contribution requirements](REQUIREMENTS.md)
- [Conventions for Lean code and documentation](CONVENTIONS.md)
- [Building the library and running tests](TESTING.md)
- [Checking axioms, documentation and imports](TESTING.md#contribution-checks)
- [Owner review of the manifesto and requirements](TESTING.md#owner-review)
- [Updating Lean, Mathlib and doc-gen4](TESTING.md#dependency-updates)

## Reading the library

Each module introduces its subject and main results. Declaration docstrings describe individual
definitions and theorems. For an example that brings several subjects together, start with
[Codd's theorem](../DBLib/Equiv/Codd.lean) and follow its imports to the two translations.

- [Audit order](AUDIT.md) gives a reading order for the existing modules and records past approvals.
- [Documentation generation](docbuild/README.md) explains how to build searchable HTML locally.
