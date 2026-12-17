# Agents (DBLib)

Read the [requirements](docs/REQUIREMENTS.md) before editing Lean source or its documentation.
Follow the [conventions](docs/CONVENTIONS.md) when writing and organizing Lean code. Start
with the relevant module overviews and declaration docstrings. Read further as needed to
understand the assumptions, interfaces and proofs involved.

Report any departures from the requirements or conventions to the developer. Identify the
rule and where the departure occurs. Flag unmet requirements as merge blockers. For departures
from conventions, explain the rationale if known so the reviewer can assess it.

Use the table to find the sections relevant to the task.

| Work | Relevant guidance |
| --- | --- |
| Scope, design decisions or review | [Manifesto](MANIFESTO.md) |
| Translations or Codd's theorem | [Codd](DBLib/Equiv/Codd.lean) and the relevant translator's module overview and docstrings |
| Tests and local builds | [Test placement](docs/REQUIREMENTS.md#tests-and-builds) and [testing guide](docs/TESTING.md) |
| Repository access, review procedures, CI, upgrades or deployment | [Maintenance](docs/MAINTENANCE.md) |
| Generated API documentation | [Documentation build](docs/docbuild/README.md) |

Start with the test module overviews. To find tests across subjects, search for the
affected declaration or import. For example,
`git grep --untracked -l -F 'import DBLib.RelAlg.Syntax' -- Tests` includes new test files.

## Documentation edits

Edit `README.md`, `docs/REQUIREMENTS.md` or `docs/CONVENTIONS.md` only when the developer
explicitly requests it. Flag any needed corrections to the developer.

Document mathematical developments and tests in their Lean files. Update `docs/TESTING.md`
or `docs/MAINTENANCE.md` only when a procedure it describes changes. Do not maintain separate
inventories of modules, declarations or tests. Do not add routine per-directory agent guides.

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

See the [testing guide](docs/TESTING.md#checking-axioms) for an example.
