# Agents (DBLib)

Read the [requirements](docs/REQUIREMENTS.md) before editing Lean source or its documentation.
Follow the [conventions](docs/CONVENTIONS.md) when writing and organizing Lean code. Consult
the affected modules and declaration docstrings for mathematical assumptions and interfaces.

Report any departures from the requirements or conventions to the developer. Identify the
rule and where the departure occurs. Flag unmet requirements as merge blockers. For departures
from conventions, explain the rationale if known so the reviewer can assess it.

| Work | Relevant guidance |
| --- | --- |
| Scope, design decisions or review | [Manifesto](MANIFESTO.md) |
| Translations or Codd's theorem | [Codd](DBLib/Equiv/Codd.lean) and the relevant translator's module overview and docstrings |
| Tests, builds or CI | [Testing](docs/TESTING.md) |
| Generated API documentation | [Documentation build](docs/docbuild/README.md) |

Keep the [documentation index](docs/README.md) current. Maintain shared rules in the tracked
guides and descriptions of the mathematics in the Lean files. Preserve recorded approvals in
the [audit checklist](docs/AUDIT.md). Do not add routine per-directory agent guides.

## Checking axiom dependencies

Before proposing a merge, run `python3 .github/scripts/check.py` from the repository root.
The [contribution checks](docs/TESTING.md#contribution-checks) enforce the
[`std3` requirement](docs/REQUIREMENTS.md#proofs-and-axioms) for every library declaration
except those Lean marks `unsafe`. This includes private declarations and `partial` definitions.

To investigate a failure, run `#print axioms` on the fully qualified name to inspect its dependencies,
including those introduced by tactics and elaborators. For private declarations, run the
check in the defining module.

- Replace any remaining `sorry` or `admit` with proofs. Both introduce `sorryAx`.
- Avoid `native_decide` and `decide +native`. They introduce additional axioms that trust
  the result of native computation.
- Check for custom axioms, including those used by imported results.

See the [testing guide](docs/TESTING.md#checking-axioms) for an example and current CI coverage.
