# DBLib

**Formalizing the foundations of data management in Lean.**

DBLib is an evolving library of the concepts, definitions, theorems, and proofs of database
theory, formalized in the [Lean](https://lean-lang.org) proof assistant. It aims to be an
ever-growing, formally verified textbook of the field, and a foundation on which researchers
can formalize new results.

### [Website](https://databasetheory.github.io/DBLib/) · [Manifesto](MANIFESTO.md)

The manifesto explains why we are building DBLib, what it will cover, how it is governed, and how
the database theory community can take part.

## Directory layout

| Directory | Contents |
| --- | --- |
| [`DBLib/`](DBLib) | The mathematical library. |
| [`Tests/`](Tests) | Tests of the public interfaces and examples. |
| [`docs/`](docs/) | Contributor guides, testing and API documentation. |

## Reading the library

Each module introduces its subject and main results. Declaration docstrings describe individual
definitions and theorems. For an example that brings several subjects together, start with
[Codd's theorem](DBLib/Equiv/Codd.lean) and follow its imports to the two translations.

The [documentation build guide](docs/docbuild/README.md) explains how to generate searchable
HTML documentation locally.

## Build

With [Lean installed](https://lean-lang.org/install/), download the prebuilt Mathlib files and
build the library:

```sh
lake exe cache get
lake build DBLib Tests
```

The default `lake build` selects only `DBLib`.

## Logical trust

DBLib requires every theorem to depend only on Lean's three standard axioms, directly or
indirectly. See the [requirements](docs/REQUIREMENTS.md#proofs-and-axioms) for the full rule
and the [testing guide](docs/TESTING.md#checking-axioms) for how to check a declaration.

## Contributing

Contributions are welcome. Use [Issues](https://github.com/DatabaseTheory/DBLib/issues) for bugs and
unclear definitions, and [Discussions](https://github.com/DatabaseTheory/DBLib/discussions) for
questions and ideas. Read the [requirements](docs/REQUIREMENTS.md) before opening a pull request.
Contributors are expected to follow the [conventions](docs/CONVENTIONS.md) for writing and
organizing Lean code.

The [testing guide](docs/TESTING.md) explains how to write tests and run the
[contribution checks](docs/TESTING.md#contribution-checks) locally.
The [maintenance guide](docs/MAINTENANCE.md) covers repository access, pull request
review, continuous integration, dependency updates and website deployment.

## License

DBLib is released under the [Apache License 2.0](LICENSE).
