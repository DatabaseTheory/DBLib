# DBLib: Formalizing the Foundations of Data Management in Lean

*A Manifesto*

December 12, 2026

**Authors:**

- Paris Koutris (University of Wisconsin-Madison)
- Pierre Senellart (École normale supérieure, PSL University)
- Jesse Comer (University of Pennsylvania)
- Val Tannen (University of Pennsylvania)
- Hung Q. Ngo (RelationalAI)
- Dan Suciu (University of Washington)
- Shaleen Deep (Microsoft)
- Dan Olteanu (University of Zurich)
- Kuldeep S. Meel (University of Toronto)

## Abstract

Database theory is the collection of abstractions, theorems, and techniques that form the
foundations of data management. We propose DBLib, a library of the concepts, definitions, theorems,
and proofs of database theory, formalized in the Lean proof assistant. DBLib aims to formalize the
field's fundamental concepts, to build a body of machine-checked proofs of its classical results,
and to let researchers formalize and verify new results on top of these foundations. In effect,
DBLib is an ever-growing, formally verified textbook of the field. We put elegance first:
definitions, abstractions, and proofs should be clear enough to communicate the mathematics and
modular enough to absorb new theory as the field evolves. We invite the database theory community
to join this effort, by formalizing results, reviewing definitions, and using DBLib in research and
teaching.

## What Is Database Theory?

Database theory is the collection of abstractions, theorems, and techniques that underlie the
storage, querying, and management of data. It is based primarily on first-order logic: a database
can be viewed as a finite logical structure, and a query as a formula evaluated over it. This
logical view goes back to Codd's definition of the relational model [[11](#ref-11),
[12](#ref-12)], and it still shapes how the field defines its objects and proves its results.

Database theory is also closely tied to other areas of mathematics and theoretical computer
science. Containment of conjunctive queries reduces to homomorphisms between finite structures
[[9](#ref-9)], linking the field to graph theory and constraint satisfaction. Finite model theory
and descriptive complexity explain the limits of query languages, and recursive queries connect to
fixpoint logics and logic programming. Abstract algebra describes annotated data, provenance, and
aggregation [[15](#ref-15)]. Combinatorics and information theory govern the size of query answers
[[3](#ref-3)], and algorithm design supplies the techniques for computing them efficiently, such as
join algorithms and tree decompositions [[19](#ref-19), [20](#ref-20)]. This combination of a
logical core with connections across mathematics and computer science makes the field well suited
to formalization.

## Why a Library, and Why Now?

Database theory is full of definitions that look interchangeable but are not: domain independence,
syntactic safety, and range restriction; active-domain and unrestricted-domain semantics; set, bag,
and annotated semantics. Experts handle these distinctions easily on paper, but the distinctions
make precise reuse of results hard and leave room for subtle errors.

There is a substantial history of mechanized database results, mostly in Rocq. It
includes a verified relational DBMS prototype [[17](#ref-17)], formalizations of the relational
data model [[6](#ref-6)] and of realistic SQL [[7](#ref-7)], a verified query compiler
[[4](#ref-4)], and machine-checked proofs of query rewrites [[10](#ref-10)]. These efforts were
influential, but each built its own foundations, and none produced a shared library that the next
project could build on. Since then, Lean has become the proof assistant of choice for much of the
mathematics community, and increasingly for computer science, largely because of Mathlib, a single
unified library that every project builds on. Recent progress in mathematics and theoretical computer
science also increasingly comes with Lean proofs of correctness.

Two recent developments make such a library feasible now. First, Mathlib and CSLib already supply
much of the surrounding mathematics (finite sets, order theory, semirings, polynomials, logic), so
DBLib can concentrate on data-management content. Second, AI systems that write Lean proofs, from
general-purpose large language models and coding agents to dedicated provers such as AlphaProof,
are improving rapidly, but they are limited by the abstractions available in the proof assistant; a
library of database theory gives them the vocabulary they need to work in this field (see
[The Role of AI](#the-role-of-ai)).

## What Is DBLib?

DBLib is a collection of concepts, definitions, theorems, and proofs of database theory, formalized
in Lean. It builds on Mathlib for general mathematics and develops the field's own objects
(schemas, instances, query languages, dependencies, annotated relations) as one coherent library
rather than a set of isolated developments.

One way to think of DBLib is as an *ever-growing, formally verified textbook* of database theory.
It organizes the field's concepts in a deliberate order, from foundations to advanced results, and
states each definition and theorem precisely. It differs from a printed textbook in two ways.
First, it is *ever-growing*: a printed textbook is frozen at publication, whereas DBLib keeps
growing as researchers add new results. Second, it is *formally verified*: every proof is checked
by Lean's kernel, and every new addition is checked against everything already there.

### What Are the Goals of DBLib?

- **G1. Formalize the fundamental concepts of database theory** in Lean: data models, query
  languages and their semantics, dependencies, and the notions of equivalence, containment, and
  expressiveness that relate them.
- **G2. Build a collection of proofs of classical results**, such as Codd's theorem, the
  homomorphism theorem for conjunctive queries, and soundness and completeness of the chase, so
  that the field's canon exists in machine-checked form.
- **G3. Enable researchers to formalize and verify new results**, with foundations general enough
  that a new paper's definitions and theorems can be stated directly on top of DBLib instead of
  rebuilt from scratch.
- **G4. Emphasize elegance** in definitions, abstractions, and proofs. Well-chosen abstractions
  make the library easy for researchers to read, check, and reuse. Beyond being correct,
  formalizations in DBLib should be clear enough to communicate the mathematics.
- **G5. Grow with the field.** Database theory keeps evolving, with new data models, query
  languages, and algorithmic techniques. DBLib should take in such new theory as it appears,
  without rewriting what is already there. Foundations are kept modular, so that a new development
  plugs into existing interfaces and inherits existing results wherever they apply.

### What DBLib Is Not

- **DBLib is not a verification tool for database system implementations.** DBLib can still serve
  systems work, for example by proving the soundness of complex query rewrite rules used by a query
  optimizer. However, it does not aim to verify the low-level implementation of a data management
  system, such as its buffer manager, storage layer, or concurrency-control code.
- **DBLib does not aim to cover all of computer science.** Its scope is restricted to topics
  related to data management. General computer-science material (models of computation, generic
  algorithms and data structures, programming-language semantics) belongs in Mathlib or CSLib
  [[5](#ref-5)]. DBLib is a domain library: it builds on Mathlib's mathematics, will build on
  CSLib's models of computation, logics, and complexity framework, and will cover data management in
  a depth that a general library does not aim for.

## Scope and Design

### What DBLib Will Formalize

Our working scope will change as the community grows. It currently includes:

- **Foundations.** Domains and sorts, attributes and headings, named and unnamed tuples, finite
  relations, schemas, and database instances.
- **Query languages.** Relational algebra and calculus, conjunctive queries and unions of them,
  Datalog and its extensions.
- **Graph data.** Regular path queries and conjunctive regular path queries, their evaluation and
  containment [[8](#ref-8)], and graph query languages.
- **Expressiveness and metatheory.** Codd's theorem; domain independence versus safety; locality
  and 0–1 laws; connections to descriptive complexity.
- **Static analysis.** Query containment and equivalence, the homomorphism theorem [[9](#ref-9)],
  minimization and cores.
- **Query evaluation.** Acyclicity and Yannakakis' algorithm [[20](#ref-20)]; hypertree, fractional
  hypertree, and submodular widths [[18](#ref-18)]; the AGM bound [[3](#ref-3)] and worst-case
  optimal joins [[19](#ref-19)]; polymatroid bounds and the PANDA algorithm [[1](#ref-1)].
- **Query optimization.** Algebraic equivalences and the soundness of rewrite rules, logical and
  physical query plans, join ordering, cost models and cardinality estimation, demand transformation,
  magic-set transforms, naive and semi-naive optimization.
- **Dependencies and design.** Functional, multivalued, and inclusion dependencies; Armstrong's
  axioms; the chase; normal forms.
- **Data exchange, integration, and views.** Schema mappings and tuple-generating dependencies,
  universal solutions [[14](#ref-14)], answering queries using views, and determinacy.
- **Annotated data.** Provenance semirings [[15](#ref-15)], *K*-relations, and containment and
  equivalence of queries over semirings.
- **Probabilistic databases.** Tuple-independent databases, lineage, the dichotomy for unions of
  conjunctive queries [[13](#ref-13)], and knowledge compilation.
- **Incomplete and inconsistent data.** Null values and certain answers [[16](#ref-16)], repairs,
  and consistent query answering [[2](#ref-2)].

### Design Principles

**Explicit settings.** Every theorem states its setting explicitly. This includes, among other
things, the query fragment, the semantics (set, bag, or annotated; active or unrestricted domain),
the admissibility condition, and the notion of equivalence. Distinct notions from the literature
are never used interchangeably without a theorem relating them.

**Shared, minimal foundations.** Concepts shared across the field are defined once. Relational
calculus, relational algebra, Datalog, and later languages all build on the same notions of schema,
tuple, instance, and variable, so results about different languages can be related directly.
Definitions also assume no more than the mathematics requires: a domain of values need not be
finite, ordered, or enumerable unless a result actually depends on it.

**Elegance and readability.** Among equivalent definitions, we choose the one that best reflects
the concept as researchers understand it, not the one that shortens a particular proof; convenient
variants are derived as lemmas. Documentation is part of the library: each module explains its
scope and main results for a reader who knows database theory but not Lean.

**Theory first, computation second.** Definitions in DBLib say what things mean, not how to compute
them. The meaning of a query, a dependency, or a join is given by its mathematical definition, even
when that definition is not constructive. Algorithms, such as evaluation strategies, the chase,
containment tests, and join algorithms, are developed separately and proved correct against these
definitions, at the level of abstraction at which they appear in papers and textbooks.

### Status and Roadmap

At the time of writing, DBLib is under active development and has reached its first milestone: a
formal proof of Codd's theorem. The library now contains the shared foundations (domains and sorts,
headings, tuples, finite relations, schemas, and database instances); the syntax and semantics of
relational algebra and relational calculus; semantics-preserving translations between the two; and
a proof that the two languages are equally expressive under precisely stated assumptions. Our next
targets are conjunctive queries (the homomorphism theorem, containment, and minimization) and the
syntax and semantics of Datalog.

DBLib is developed on GitHub at <https://github.com/DatabaseTheory/DBLib>.

## The Role of AI

AI tools for autoformalization and theorem proving are progressing quickly, and we expect them to
speed up DBLib's development considerably. In turn, DBLib will provide high-quality training and
evaluation data in a domain where definitions are notoriously subtle. A formal semantics of query
languages also makes it possible to state precisely, and check mechanically, whether an
AI-generated query or rewrite has the intended meaning. As with CSLib, every definition, theorem,
and proof merged into DBLib is subject to human review.

## Building a Community

A library is only as valuable as the community that maintains and uses it. We want DBLib to be used
by researchers in database theory to check and share results, by instructors to teach the
foundations of data management, and by researchers in neighboring areas (logic, finite model
theory, systems) who need a precise account of its concepts. To this end we commit to:

- **Readable documentation** at every level, written for researchers in the field rather than only
  for Lean experts.
- **Explicit design records**, so that architectural decisions are open to review and deliberately
  deferred choices are revisited.
- **Rigorous review** of all contributions, with conventions that keep assumptions narrow and
  statements faithful to the literature.
- **Outreach** through tutorials and workshops at data-management venues (PODS/SIGMOD, ICDT/EDBT)
  and at formal-methods venues.

### Governance

DBLib is governed by three project owners—Jesse Comer, Paris Koutris, and Pierre Senellart—and a
team of area maintainers, with contributions open to everyone.

**Project owners.** The owners steward the library's overall direction, appoint maintainers, and
resolve disagreements that cannot be settled within an area. Substantial changes to the project's
scope or shared foundations require owner approval. Owners seek consensus; when needed, decisions
require agreement from at least two owners. Vacant owner positions are filled by agreement of the
remaining owners after consultation with maintainers.

**Area maintainers.** Each established subject area has one or more maintainers responsible for
its mathematical interfaces and contribution review, coordinating with maintainers of related
areas. Appointments recognize sustained contributions, subject expertise, and review judgment,
including work on definitions, proofs, and documentation. An owner may maintain an area until a
dedicated maintainer is appointed. Departing maintainers coordinate a handover with the owners.

**Reporting issues.** Bugs, unclear definitions, missing results, and documentation problems can be
reported through the repository's issue tracker. Reports should include a minimal example when
applicable. Maintainers categorize issues by subject area and type, such as bugs, documentation, or
proposed extensions, and keep their status current. Priorities reflect mathematical correctness,
impact on existing developments, and the project's roadmap, with correctness problems taking
precedence over new features.

**Pull requests and review.** Contributions are proposed through pull requests. Merging requires
all mandatory automated checks to pass and approval from a relevant maintainer other than the author.
Changes affecting multiple areas require approval from maintainers of those areas; substantial
changes to shared definitions or interfaces also require a public design discussion and owner
approval. Review considers mathematical fidelity, clarity, and suitability for the library as
well as correctness. Technical discussions and significant decisions, including their rationale,
are recorded in public issues and pull requests; unresolved disagreements go to the owners.

### A Call for Contributions

The success of DBLib depends on the participation of the database theory community, and we invite
researchers at all levels to contribute. Contributions may take several forms: formalizing
classical results; formalizing the results of one's own research on top of DBLib, and thereby
informing the design of its definitions; reviewing definitions and theorem statements for fidelity
to the literature; and adopting DBLib in teaching, developing tutorials, and identifying gaps in
its coverage. Through such collective effort, the foundations of data management can become a body
of knowledge that is precise, verified, and shared.

## References

1. <a id="ref-1"></a>M. Abo Khamis, H. Q. Ngo, and D. Suciu. What do Shannon-type inequalities,
   submodular width, and disjunctive Datalog have to do with one another? In *PODS*, 2017.
2. <a id="ref-2"></a>M. Arenas, L. Bertossi, and J. Chomicki. Consistent query answers in
   inconsistent databases. In *PODS*, 1999.
3. <a id="ref-3"></a>A. Atserias, M. Grohe, and D. Marx. Size bounds and query plans for relational
   joins. In *FOCS*, 2008.
4. <a id="ref-4"></a>J. Auerbach, M. Hirzel, L. Mandel, A. Shinnar, and J. Siméon. Handling
   environments in a nested relational algebra with combinators and an implementation in a verified
   query compiler. In *SIGMOD*, 2017.
5. <a id="ref-5"></a>C. Barrett, S. Chaudhuri, F. Montesi, J. Grundy, P. Kohli, L. de Moura,
   A. Rademaker, and S. Yingchareonthawornchai. CSLib: The Lean computer science library.
   arXiv:2602.04846, 2026.
6. <a id="ref-6"></a>V. Benzaken, É. Contejean, and S. Dumbrava. A Coq formalization of the
   relational data model. In *ESOP*, 2014.
7. <a id="ref-7"></a>V. Benzaken and É. Contejean. A Coq mechanised formal semantics for realistic
   SQL queries. In *CPP*, 2019.
8. <a id="ref-8"></a>D. Calvanese, G. De Giacomo, M. Lenzerini, and M. Y. Vardi. Containment of
   conjunctive regular path queries with inverse. In *KR*, 2000.
9. <a id="ref-9"></a>A. K. Chandra and P. M. Merlin. Optimal implementation of conjunctive queries
   in relational data bases. In *STOC*, 1977.
10. <a id="ref-10"></a>S. Chu, K. Weitz, A. Cheung, and D. Suciu. HoTTSQL: Proving query rewrites
    with univalent SQL semantics. In *PLDI*, 2017.
11. <a id="ref-11"></a>E. F. Codd. A relational model of data for large shared data banks.
    *Communications of the ACM*, 13(6), 1970.
12. <a id="ref-12"></a>E. F. Codd. Relational completeness of data base sublanguages. In *Database
    Systems*, Prentice-Hall, 1972.
13. <a id="ref-13"></a>N. Dalvi and D. Suciu. The dichotomy of probabilistic inference for unions
    of conjunctive queries. *Journal of the ACM*, 59(6), 2012.
14. <a id="ref-14"></a>R. Fagin, P. G. Kolaitis, R. J. Miller, and L. Popa. Data exchange: Semantics
    and query answering. *Theoretical Computer Science*, 336(1), 2005.
15. <a id="ref-15"></a>T. J. Green, G. Karvounarakis, and V. Tannen. Provenance semirings. In
    *PODS*, 2007.
16. <a id="ref-16"></a>T. Imieliński and W. Lipski. Incomplete information in relational databases.
    *Journal of the ACM*, 31(4), 1984.
17. <a id="ref-17"></a>G. Malecha, G. Morrisett, A. Shinnar, and R. Wisnesky. Toward a verified
    relational database management system. In *POPL*, 2010.
18. <a id="ref-18"></a>D. Marx. Tractable hypergraph properties for constraint satisfaction and
    conjunctive queries. *Journal of the ACM*, 60(6), 2013.
19. <a id="ref-19"></a>H. Q. Ngo, E. Porat, C. Ré, and A. Rudra. Worst-case optimal join
    algorithms. In *PODS*, 2012.
20. <a id="ref-20"></a>M. Yannakakis. Algorithms for acyclic database schemes. In *VLDB*, 1981.
