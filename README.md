# DBLib

**Formalizing the foundations of data management in Lean.**

DBLib is a library of the concepts, definitions, theorems, and proofs of database theory, formalized
in the [Lean](https://lean-lang.org) proof assistant. It aims to be an ever-growing, formally
verified textbook of the field, and a foundation on which researchers can formalize new results.

### 📖 [Read the DBLib Manifesto](MANIFESTO.md)

The manifesto explains why we are building DBLib, what it will cover, how it is governed, and how
the database theory community can take part.

## Status

DBLib is under active development. Its first milestone is a proof of
[Codd's theorem](Theory/Equiv/Codd.lean): relational algebra and active-domain relational calculus
define the same functions on named, sorted finite relations. The next targets are conjunctive
queries and Datalog.

| Directory | Contents |
| --- | --- |
| [`Theory/`](Theory) | The mathematical library. |
| [`Executable/`](Executable) | Implementations for applications, with their correctness proofs. |
| [`Tests/`](Tests) | Checks of the public APIs and supported computations. |
| [`docs/`](docs/README.md) | Architecture, conventions, testing, and API documentation guides. |

## Build

With [Lean installed](https://lean-lang.org/install/), download the prebuilt Mathlib files and
build the library:

```sh
lake exe cache get
lake build Theory Executable Tests
```

The default `lake build` selects only `Theory`.

## Contributing

Contributions are welcome. Use [Issues](https://github.com/DatabaseTheory/DBLib/issues) for bugs and
unclear definitions, and [Discussions](https://github.com/DatabaseTheory/DBLib/discussions) for
questions and ideas. Read the [conventions](docs/CONVENTIONS.md) and
[architecture](docs/ARCHITECTURE.md) before opening a pull request.

## License

DBLib is released under the [Apache License 2.0](LICENSE).
