# Conventions

This is the canonical guide to DBLib contributing style, public parameter naming, and source
documentation. The [documentation index](README.md) identifies the guides for architecture,
execution contracts, and validation; Lean docstrings explain the mathematics.

## Lean Sources

- Use focused namespaces such as `Schema`, `Instance`, and `RelAlg`. Scope `variable` declarations
  to the namespace or section where they are needed, and include only the required assumptions.
- Follow ordinary Lean formatting and the configured linters. Use approximately 100 characters
  as the line-length baseline, matching Mathlib's `longLine` linter, and wrap at logical boundaries
  where that improves readability.
- Do not use `sorry` or `admit`.
- Use `simp only` and `simpa only` in new and migrated proofs instead of flexible simplification.
  Keep the flexible-simp linter enabled.
- Follow the [architecture's placement and logical trust policy](ARCHITECTURE.md). It governs
  mathematical assumptions, classical definitions, and the proofs produced by tactics or elaborators.

## File Headers

Begin every Lean file with a copyright and authorship header, immediately followed by `module`:

```lean
/-
Copyright (c) <year> <original authors>. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: <author>, <author>, ...
-/
module
```

The copyright line records the year the file was created and its original author or authors, and
does not change when the file is later edited. The `Authors` line lists everyone who made
significant contributions to the writing or design of the file; add a contributor's name there when
their changes meet that standard.

## Module Interfaces

After the file header, start module-system files with `module`. Mark public declarations
explicitly and keep implementation helpers private by default. Use `/-! ... -/` for a module
overview explaining its mathematical purpose and specification, and `/-- ... -/` docstrings for
public declarations and fields.
Document their role, meaningful assumptions, and supported guarantees. Explain non-obvious helper
constructions and proof arguments where that helps readers understand the implementation.

For example, a module overview may identify its main denotation and correctness theorem. A complete
list of declarations is available in generated API documentation; an overview need not duplicate
that inventory. Complex constructions should have an explicit specification and a theorem proving
that the construction meets it. Explain the main construction idea when it is not apparent from the
interface.

Preserve public signatures, mathematical meaning, and documented representation and execution
guarantees. Decide visibility and exposure deliberately: public operations with hidden bodies
need public laws for client reasoning, while an exposed definition makes its definitional behavior
available to clients. Private implementation lemmas can establish a public endpoint contract
without becoming a separate API. Follow the
[translation boundary](ARCHITECTURE.md#query-specifications-and-translations) for compiler support.
Public abbreviations and data-valued instances may expose bodies automatically. New global
instances, coercions, notation, and automation registrations can affect existing clients even when
they only add declarations.

In `Theory/RelAlg/`, keep lemma additions purposeful. In that directory and in the shared
enumeration, matching, and denotation APIs (`Core/Enumeration`, `Core/AssignmentsAndTuples`, and
`Core/Query`), avoid new global simplification registrations such as `@[simp]`.
This registration restriction is separate from the proof-tactic convention above.

Record implementation guarantees and qualifications in declaration docstrings using
[API tags](API_TAGS.md). Those docstrings are the authoritative location for per-declaration
contracts and appear in editor hovers and generated API pages. Ordinary public projections follow
the shared convention there; they do not need repeated execution tags.

## Documentation Homes

Give each rule, invariant, or explanation one authoritative home and link to it when another
context needs it:

- The root `README.md` is a brief human-facing introduction, build quick start, and documentation
  pointer. The root `MANIFESTO.md` holds the project's motivation, goals, scope, and governance.
  The root `AGENTS.md` directs agents to the relevant authoritative guides.
- Shared architecture, contributor rules, and validation guidance belong in
  the corresponding tracked document under `docs/`; the [index](README.md) maps their subjects.
- Module overviews and declaration docstrings describe the local mathematics, assumptions, and API
  guarantees. Keep them current alongside the declarations they document.
- Tooling documentation under `docs/`, such as the API build and report guides, explains that
  tool's operation and artifact contracts.

Maintained source directories do not need their own `README.md` or `AGENTS.md`. Preserve useful
local guidance in its appropriate shared guide or source comment before removing a redundant
file. Keep required constraints in tracked documentation rather than only in ignored local notes.
Do not duplicate personal workflow preferences as contributor requirements.

Use repository-relative paths in saved documentation and check links after moving files.
Preserve recorded approvals when maintaining the audit checklist. Generated documentation belongs
in ignored build output; its configuration and reproduction instructions belong in
[`docs/docbuild/`](docbuild/README.md).

## Public Parameter Conventions

Use these conventional roles consistently in public signatures and explanatory documentation.
They distinguish mathematical objects that Lean may represent by similar dependent function types.
Local proof names should serve the argument being written.

Use “sort” for a syntactic attribute-level sort, not a heading, attribute set, or Lean type.
Surface literals must specify their sort when the expected Lean type does not determine it.

| Parameter | Mathematical role |
| --- | --- |
| `ι`, `s` | Syntactic database sorts and an individual sort, with `[Sorts ι]` where required. |
| `δ` | A sort-to-carrier map `ι → Type`, with `[Interpretation δ]` where semantic values occur. |
| `D` | An individual value type equipped with `[Domain D]`. |
| `Rel`, `α` | Relation-name and attribute-name types, with their respective identifier classes. |
| `H`, `K` | Relation headings of type `Heading α ι`. |
| `A`, `B` | Finite attribute sets. |
| `τ` | A local attribute-to-carrier map, normally `A → Type`. |
| `sort` | A local attribute-to-sort map, normally `A → ι`. |
| `κ`, `F` | A generic index type and carrier family `F : κ → Type`. |
| `Γ`, `Δ`, `Θ` | Schemas. |
| `X`, `Y`, `Z` | Relation names, often as schema members. |
| `t`, `u`, `v` | Tuples. |
| `R`, `S`, `T` | Finite relations. |
| `Q` | A sort-indexed family of quantifier domains or active domains. |
| `I`, `J` | Database instances. |
| `e`, `q` | Relational-algebra expressions and relational-calculus queries. |
| `φ`, `ψ`, `χ` | Calculus formulas or algebra selection conditions, as determined by context. |
| `σ` | Variable assignments. |
