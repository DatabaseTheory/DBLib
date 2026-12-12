# Architecture and Mathematical Scope

DBLib develops a mathematical library for database theory and verified implementations for
applications. This guide defines their purposes, dependency boundary, and logical trust policy.
Lean module overviews and declaration docstrings document the mathematical interfaces and
execution contracts.

## Mathematical Scope

The development connects database foundations, relational algebra, relational calculus, their
semantics-preserving translations, and a precise expressive-equivalence theorem. Shared
foundations support both languages; translation correctness relates their denotations; Codd's
theorem states the resulting equivalence for the selected setting. Keep foundational definitions
small and general enough to support this development and later database metatheory.

A theorem called Codd's theorem must identify its calculus fragment, algebra operators, database
and domain assumptions, query semantics, admissibility conditions, and notion of equivalence.
Active-domain and unrestricted-domain semantics, domain independence, syntactic safety, and range
restriction are distinct notions. [Codd.lean](../Theory/Equiv/Codd.lean) states the result DBLib proves.

Put genuinely shared concepts in language-neutral Core modules; avoid speculative foundations
for future languages. Introducing general-purpose FOL or finite-structure layers requires an
explicit project-level design decision. Core imports only Lean, Mathlib, and earlier Core
modules. Assignments, named-output matching, finite enumeration, and name allocation live there.
Base language syntax, semantics, and binding support remain independent of translations.
Reusable topic modules must not import directional compilers or endpoints. Surface notation and
elaboration belong downstream of raw syntax; `Theory/RelCalc/`, including its descendants, must
not import notation or pretty-printer modules.

Schemas assign sorts locally in each relation heading; an attribute name has no global sort.
Keep the carrier interpretation `δ` outside `Schema`, and preserve distinct syntactic sorts even
when their interpreted Lean types coincide. A schema-wide sort assignment would require an
explicit design change. Foundational typeclass assumptions, including `Domain`'s inhabitedness
and decidable equality, remain intentional mathematical interface choices.

## Query Specifications and Translations

[Core/AssignmentsAndTuples](../Theory/Core/AssignmentsAndTuples.lean) describes arbitrary named
outputs independently of either language. Its ten public declarations, in `VariableContext`, are
`outputVariable`, `outputVariable_mem`, `outputHeading`, `outputHeading_sort`, `outputHeading_eq`,
`OutputMatches`, `outputMatches_iff`, `exists_assignment`, `existsUnique_tuple`, and
`OutputMatches.range_iff`. They specify lookup, headings, assignment/tuple matching, realization,
uniqueness, and value ranges. Ordered context construction and compiler-specific assignment
witnesses belong in the directional translators.

[RelAlg/ActiveDomain](../Theory/RelAlg/ActiveDomain.lean) contains only `activeDomain` and
`mem_activeDomain`, defining the fixed family of all instance values and supplied constants.
Calculus `allVars` and `freeVars_subset_allVars` belong to
[RelCalc/Syntax](../Theory/RelCalc/Syntax.lean), where binding theory can use them without a
compiler dependency. Ordered variable listings and their traversal laws belong to the reverse
translator. The public semantic bridge `RelCalc.Query.activeDomain_eq_adom` also lives in that
translator and equates the fixed-domain specification with calculus query active domains.

[Core/Query](../Theory/Core/Query.lean) imports only Core and defines
`QueryDenotation Γ δ := Σ H, Instance Γ δ → SortedRelation H δ`. Ordinary equality compares these
packages; `QueryDenotation.of_eval_eq`, `.heading_eq`, and `.eval_eq` introduce equality at a
common heading, recover heading equality, and recover equality of heading/result packages.
There is no separate language-specific equivalence predicate. Both translation correctness and
existence statements use algebra denotation = calculus denotation equality.
[Codd](../Theory/Equiv/Codd.lean) imports both translators and states expressive equivalence for
relation-valued functions at a fixed heading, with witnesses chosen before the input instance.

[RelAlg/ToRelCalc](../Theory/RelAlg/ToRelCalc.lean) and
[RelCalc/ToRelAlg](../Theory/RelCalc/ToRelAlg.lean) each provide five principal endpoints: raw
translation, heading preservation, checked translation, correctness, and existence. Neither
translator imports the other. Forward alignment, projection, and merge witnesses stay private
in ToRelCalc. Algebra construction, context, domain-product, padding, atom, formatting, and
formula correctness support stays in ToRelAlg, with proofs and auxiliary recipes private.
A construction law does not become a public specification merely because it is a theorem.

Exposed translators require the following 19 computational dependencies to remain public and
exposed under the pinned module system. They live in the translator files; their docstrings
retain the precise reduction contracts. Other implementation helpers remain private, and public
types must not mention them. The translators use no privacy compatibility options.

| File | Namespace | Computational declarations |
| --- | --- | --- |
| `RelAlg/ToRelCalc` | `RelAlg.ToRelCalc` | `allocate`, `condition`, `equalColumns`, `compileFrom` |
| `RelCalc/ToRelAlg` | `VariableContext` | `output`, `heading` |
| `RelCalc/ToRelAlg` | `RelCalc.RawFormula`, `RelCalc.RawQuery` | `variablesList` in each namespace |
| `RelCalc/ToRelAlg` | `RelAlg` | `unaryDomainRaw`, `productColumnsRaw`, `domainProductRaw`, `padRaw`, `outputConditions`, `formatOutputRaw` |
| `RelCalc/ToRelAlg` | `RelCalc.AlgebraicAtoms` | `equalityRaw`, `argumentConditions`, `relationRaw` |
| `RelCalc/ToRelAlg` | `RelCalc.ToRelAlg` | `reservedAttributes`, `compileFormula` |

## Two-Layer Architecture

`Theory/` and `Executable/` have different purposes and a strict dependency direction:
Executable may import Theory; Theory must never import Executable, including its representation
and correctness bridges. Within this boundary, placement depends on the role a construction plays
in the library.

### Theory: the mathematical library

Theory plays the role of a mathematical library, analogous to Mathlib for database theory. Its
primary goal is a clean, intuitive, natural, elegant, and reusable formalization. It supplies the
semantic source of truth: database objects, query languages, their semantics, and theorems about
them. Interfaces should express the mathematics as generally as practical.

Constructive mathematics belongs in this library too. Canonical or useful reference algorithms,
decision procedures, evaluators, and translators may live in Theory when they naturally support
its mathematics or prevent needless duplication. Consider the construction's mathematical role,
API clarity, canonicality, and the cost of keeping separate developments. Computability by itself
does not determine placement. A reference algorithm can serve both as a mathematical construction
and as an executable implementation without requiring a second copy in Executable.

Keep assumptions specific to an algorithm on that algorithm. For example, finite enumeration may
require an order even when an existence theorem does not. Do not strengthen a specification with
`DecidableEq`, `Fintype`, `LinearOrder`, `Hashable`, concrete carriers, or representation assumptions
solely to ease execution. Classical reasoning, choice, and `noncomputable` definitions are
appropriate whenever they give the natural mathematics.

The reference syntax translators illustrate this judgment. Their constructions and correctness
proofs support the public existence results and Codd's theorem directly. Their placement in Theory
avoids maintaining a separate witness construction with the same mathematical purpose. This does
not prescribe the location of every existing reference evaluator or require unrelated APIs to move.

### Executable: implementations for applications

Executable develops specialized or optimized representations, execution strategies, database
integration, and other application-oriented implementations. Examples include arrays and indexes,
hashing, or a particular evaluation strategy. Such implementations may require additional
structure, including finite carriers or ordering, while their correctness theorems connect them
to the unchanged mathematical specification.

An application may use ordinary kernel evaluation, replay a computation in the kernel, or check a
certificate with a proved checker. These designs can remain within Theory's axiom bound. Other
implementations may use justified compiler or runtime facilities under the policy below.
Expanded trust is neither required by Executable nor the criterion for placing a module there.

## Logical Trust

Theory declarations must be safe declarations checked by Lean's kernel. Their transitive axiom
dependencies must be a subset of `{propext, Classical.choice, Quot.sound}`, called `std3` in this
project. This is an upper bound, not a requirement to use all three axioms. It permits ordinary
classical mathematics, including excluded middle, choice-based selection, and noncomputable
definitions. It excludes `sorry`, custom axioms, native proof axioms, and logical reliance on
`unsafe` or `partial` execution.

Apply this requirement transitively: a locally ordinary proof is unsuitable for Theory if one of
its dependencies introduces an extra axiom. Review and audit the resulting declarations and their
dependencies, using `#print axioms` where appropriate. A source-level absence of `native_decide`
or `sorry` alone does not establish the bound. This is a policy and audit requirement; it does not
assert that a dedicated CI check already enforces it.

Executable should prefer ordinary kernel-checked correctness proofs and may satisfy the same
`std3` bound. A particular use of expanded logical trust, such as `native_decide`, needs a specific
justification and a clearly documented, localized dependency. Record what is being trusted and
which guarantees depend on it. This allowance does not authorize arbitrary axioms or silently
weaken an existing correctness or execution contract. No such dependency may flow into Theory.

Compiled execution and logical trust are separate matters. Compiling and running a safe algorithm
does not itself add an axiom to its mathematical definition or correctness proof. Trust can expand
when a native result is accepted as evidence for a theorem without an ordinary kernel-checked
derivation of that result. By contrast, a kernel-checked proof or a certificate accepted by a
proved checker can justify the result within `std3`. Tactics and elaborators must produce proof
terms meeting the policy of the layer in which their declarations live.

## Exposure and Execution Contracts

A declaration's axiom bound, visibility, and execution behavior are separate properties. Being
within `std3` does not imply constructivity, public exposure, or kernel reducibility. Conversely,
classical axioms in proof-only dependencies need not obstruct a computational path that never
reduces those proofs.

Choose exposure and execution guarantees per declaration. A hidden mathematical operation may
offer public equations and theorems for reasoning; a reference procedure may additionally promise
ordinary kernel reduction under specified input conditions. There is no blanket exposure or
kernel-reduction requirement for evaluators. Existing guarantees remain in force until an explicit
API change authorizes their revision, including commitments in unmigrated modules.

[Conventions](CONVENTIONS.md#module-interfaces) defines interface maintenance;
[API tags](API_TAGS.md) defines the per-declaration execution contract and implementation pitfalls;
[testing](TESTING.md) records validation. Logical validity, executable performance, and kernel
reduction need different evidence.

## Connecting Execution to Theory

Efficient representations and operations should come with explicit representation and correctness
bridges. For a concrete representation, define:

- a well-formedness condition recording its representation invariants;
- a denotation into the corresponding theoretical object, together with a representation theorem
  showing that it is well-defined for every well-formed representation; and
- theorems showing that important constructors and operations preserve well-formedness.

For example, a raw array together with an index-to-attribute map might represent a theoretical
tuple `Tuple A τ`, whose values have the form `(a : A) → τ a`. Its invariant would account for
bounds, attribute coverage and uniqueness, and agreement between stored values and the local type
map `τ`. For a syntactic heading `H` interpreted by `δ`, this map is `H.carrier δ`. The
denotation may be partial, may take a well-formedness proof, or may be defined only for values
carrying the invariant; this guide does not prescribe one API in advance.

A correctness theorem should say that execution agrees with the theoretical operation, usually
after denotation. A typical shape is:

```lean
denote (fastJoin R S) = Theory.join (denote R) (denote S)
```

Include the actual well-formedness hypotheses or extensional equality where needed. Computing
with the optimized representation and then denoting the result must agree with denoting the
inputs and applying the mathematical operation. Bridges for Executable's representations and
operations stay in Executable. Correctness proofs for mathematical reference constructions in
Theory may accompany those constructions there.

Apply the logical trust policy above to each bridge. Its statement should expose the actual
correspondence and required invariants; implementation convenience must not weaken the
mathematical specification.
