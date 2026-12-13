# Conventions

These recommendations describe how we write and organize DBLib. Use judgment when a different
choice makes the mathematics clearer. The [requirements](REQUIREMENTS.md) list the binding rules.

## Organizing a development

Start with the mathematical definition a reader would expect to find in a database theory
textbook. If a different formulation is easier to use in a proof, prove the equivalence and
use the convenient formulation there.

Place definitions and results together by subject. A construction that supplies the witness
for a theorem often belongs next to that theorem. For example, the
[translation from algebra to calculus](../Theory/RelAlg/ToRelCalc.lean) supplies a witness for
one direction of [Codd's theorem](../Theory/Equiv/Codd.lean).

Keep imports small. A reader working with the syntax and semantics of one language should be
able to import them without importing a translation to another language. Put shared concepts
in `Theory/Core/` once their common meaning is clear.

## Lean interfaces and proofs

- Prefer Lean's `module` system. Mark the declarations intended for clients `public` and keep
  implementation details private. Give clients useful equations or characterizations for
  definitions with hidden bodies.
- Use `@[expose]` when clients benefit from unfolding a definition. For a relation defined
  by a query, a theorem characterizing membership often suffices. For instance,
  [`RelCalc.Query.mem_answer`](../Theory/RelCalc/AdomSemantics.lean) lets clients reason
  directly about satisfying assignments.
- Keep `variable` declarations close to their uses. Check the resulting signature for
  unintended assumptions, especially after adding a typeclass instance.
- Prefer local instances, notation and simplification rules when they serve only one development.
  Consider how a global instance, coercion or `@[simp]` lemma affects unrelated proofs.
- Follow the formatting of the surrounding file. Aim for lines of about 100 characters,
  breaking long statements and calculations at natural boundaries.

## Writing for readers

Write the module overview for someone familiar with database theory who may be new to Lean.
Explain what the file establishes and how the main results fit together. A short list of key
declarations can help readers find their way around a long file.

Use declaration docstrings for local definitions and results. Explain a subtle invariant or
the key idea of a long proof where it occurs. For a change that spans files, give the rationale
in the issue or pull request and link to the relevant definitions.

## Names and notation

Use the following names consistently where practical, particularly in public signatures.
Choose names for local hypotheses that suggest what they establish.

A *sort* is a syntactic label. Its *carrier* is the Lean type assigned to it by an
interpretation. Two distinct sorts can have the same carrier. In the table, `ι` indexes
sorts and `δ s` is the carrier of `s`.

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
