# Documentation

Each subject has one authoritative guide. Lean module overviews and declaration
docstrings explain the corresponding mathematics and API contracts; editor hovers
and generated API pages make those comments available to library users.

- [Manifesto](../MANIFESTO.md): the project's motivation, goals, intended scope, and community aims.
- [Architecture](ARCHITECTURE.md): scope, layer placement, dependencies, logical
  trust, and correctness bridges.
- [Testing](TESTING.md): build targets, regression coverage, and CI maintenance.
- [Conventions](CONVENTIONS.md): source style, names, public interfaces, and where
  documentation belongs.
- [API tags](API_TAGS.md): the supported vocabulary for declaration guarantees.
- [Audit order](AUDIT.md): the manual source-review checklist and recorded approvals.
- [Documentation generation](docbuild/README.md): the searchable HTML API build.

For the mathematical development, follow the [source audit order](AUDIT.md).
[Codd.lean](../Theory/Equiv/Codd.lean) states the expressive-equivalence result;
its imported translators document their constructions and input requirements.
Shared specifications live in Core and the language modules;
[query denotations](../Theory/Core/Query.lean) compare heading/function packages using
only Core. Compiler construction support lives in the two directional translator files, following
the [specification boundary](ARCHITECTURE.md#query-specifications-and-translations).
Evaluator representations and execution contracts live in their Lean docstrings.
