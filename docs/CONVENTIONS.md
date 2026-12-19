# Conventions

Contributors are expected to follow the conventions below unless there is a compelling reason
to depart from them. Project owners and reviewers may require revisions to enforce these
conventions. The [requirements](REQUIREMENTS.md) specify the rules that all contributions
must satisfy before merging.

Some conventions are easy to check, such as the length of a line.
Others, such as whether a proof needs an introductory comment, require judgment.

## Organization and imports

- Group definitions and results by subject.
- For larger test suites, group related tests in a subdirectory such as
  `Tests/RelCalc/ToRelAlg/`.
- Prefer the narrowest imports that provide the declarations you need.
- Avoid `import all`. When a result is needed outside its defining module, consider making
  it part of the public API. Use `import all` only when closely related modules need to share
  implementation details that should remain private to the library.

## Lean interfaces and proofs

- Mark declarations intended for use outside the module `public` and keep
  implementation details `private`.
- Use `@[expose]` when the implementation closely reflects the mathematical definition.
  Keep incidental representation choices private and provide public theorems characterizing
  the behavior of the definition.
- Enclose `variable` declarations in the smallest practical `namespace` or `section`. Check
  that the resulting declaration signatures contain only the intended assumptions.
- Register instances globally when they represent a canonical choice for the underlying type.
  Use local or scoped instances, notation, and simplification rules when their intended use is
  confined to a particular development.
- Prefer `simp only` or `simpa only` when later steps rely on a particular simplified form.
- When modifying an existing file, follow its established formatting.
- Aim for lines of about 100 characters, breaking long lines at natural boundaries.

## Writing for readers

- Keep the list of key declarations short. Choose the definitions and results a reader
  would need to start using the module.
- When the main idea of a proof is not apparent from its statement and structure, briefly
  explain it in a preceding comment.
- For a change that spans files, give the rationale in the issue or pull request and link
  to the relevant definitions.

## Names and notation

Use the following notation wherever practical.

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
