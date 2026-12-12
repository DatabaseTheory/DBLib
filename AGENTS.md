# Agents (DBLib)

DBLib formalizes database theory and verified database algorithms in Lean.
This file is the entry point for repository instructions; the linked documents
are authoritative for their subjects.

## Before Editing

Read [Conventions](docs/CONVENTIONS.md) before changing maintained source or
its documentation. Then select the guidance relevant to the work:

| Work | Required guidance |
| --- | --- |
| Placement, dependencies, assumptions, or logical trust | [Architecture](docs/ARCHITECTURE.md) |
| Foundations, query syntax, or semantics | [Architecture](docs/ARCHITECTURE.md) and affected declaration docstrings |
| Translations or Codd's theorem | [Codd](Theory/Equiv/Codd.lean) and the relevant translator's module overview and docstrings |
| Evaluators, concrete representations, or kernel execution | [API tags](docs/API_TAGS.md), [Testing](docs/TESTING.md), and affected declaration docstrings |
| Tests, builds, or CI | [Testing](docs/TESTING.md) |
| Generated API documentation | [Documentation build](docs/docbuild/README.md) |

Consult declaration docstrings for the API contracts affected by a change.
Preserve the recorded approvals in [the audit checklist](docs/AUDIT.md).
Required constraints belong in tracked documentation, not only in local notes.

## Documentation Maintenance

Use the [documentation index](docs/README.md) to find each topic's home.
Maintain shared rules there and declaration-specific guarantees in Lean docstrings.
Do not duplicate this guide or add routine per-directory agent guides.
