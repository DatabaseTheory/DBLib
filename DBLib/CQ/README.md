# Conjunctive queries

Conjunctive queries are the select-project-join queries of relational algebra. This directory
defines them and their answers, proves the homomorphism theorem of Chandra and Merlin, and defines
the hypergraph of a query body.

The Lean files are authoritative. This page is a summary in conventional notation. Names such as
[`answers`](Basic.lean#L194) are short for [`CQ.answers`](Basic.lean#L194). The main results are set off
as theorems, with their Lean names linked to the declarations. Numbers in brackets point to the
[references](#references) that a result is based on.

## Definition and examples

### Terms and atoms

Each attribute of a relation has a *sort*, which is the type of its values, such as integer or
string. Each sort has a *domain*, the set of its values. A *term* is a variable or a constant
([`Term`](../Core/Term.lean#L44)). Every variable has a sort, and every constant belongs to the domain of
its sort.

An *atom* is a relation name applied to a tuple of terms of the right sorts, such as $R(x, 5)$
([`Atom`](../Core/Atom.lean#L104)). A *fact* is an atom without variables, such as $R(3, 5)$. A fact
$R(t)$ *holds* in a database instance $I$ if the tuple $t$ belongs to the relation $R$ of $I$
([`Atom.Holds`](../Core/Atom.lean#L165)).

### Conjunctive queries

A *conjunctive query* $q$ has the form

$$q(u) \text{ :- } R_1(u_1), \dots, R_n(u_n)$$

where $u, u_1, \dots, u_n$ are tuples of terms ([`CQ`](Basic.lean#L55)). The tuple $u$ is the *head* of
$q$, and the atoms $R_i(u_i)$ form its *body*.

- The head may contain constants, and it may repeat a variable.
- The body may be empty. It is a multiset, so the same atom may occur more than once.

### Examples

Here $R$ is a binary relation and $S$ is a unary relation.

| Query | Answers |
| --- | --- |
| `p(x) :- R(x, x)` | The values $a$ with $R(a, a)$ |
| `q(x) :- R(x, y)` | The values in the first column of $R$ |
| `r(x, 5) :- R(x, y), S(y)` | The pairs $(a, 5)$ such that $R(a, b)$ and $S(b)$ for some $b$ |
| `s(x) :- S(y)` | Every value in the domain of $x$ if $S$ is nonempty, otherwise none |

We use $p$ and $q$ from this table as a running example.

## Answers

### Definition

A *valuation* $\sigma$ assigns to each variable a value from the domain of its sort
([`Term.Valuation`](../Core/Term.lean#L97)). It extends to terms by $\sigma(c) = c$ for every
constant $c$, and to tuples and atoms entry by entry. The valuation *satisfies* $q$ on an instance
$I$ if the fact $R_i(\sigma(u_i))$ holds in $I$ for every body atom $R_i(u_i)$
([`Sat`](Basic.lean#L150)). The *answers* to $q$ on $I$ are the tuples obtained from the head by the
satisfying valuations ([`answers`](Basic.lean#L194)):

$$q(I) = \lbrace \sigma(u) \mid \sigma \text{ satisfies } q \text{ on } I \rbrace$$

The answers form a set, so repeating a body atom does not change them. The multiplicities are kept
because annotated semantics, such as bag semantics, distinguish them.

> **Theorem 1** ([`answers_mono`](Basic.lean#L208)).
> Conjunctive queries are monotone: if $I \subseteq J$, then $q(I) \subseteq q(J)$.

### Safety

A query is *safe* if every variable in its head also occurs in its body
([`IsSafe`](Basic.lean#L230)). In the table above, only $s$ is unsafe.

> **Theorem 2** ([`IsSafe.finite_answers`](Basic.lean#L257)).
> If $q$ is safe, then $q(I)$ is finite for every instance $I$.

The answers to a safe query therefore form a relation ([`eval`](Basic.lean#L272)). The answers to an
unsafe query may be infinite when the domains are. The other results on this page do not assume
safety.

### Containment and equivalence

Let $p$ and $q$ be queries with the same output attributes and sorts. They may use different
variables.

- $p$ is *contained* in $q$, written $p \subseteq q$, if $p(I) \subseteq q(I)$ for every instance
  $I$ ([`Contained`](Basic.lean#L302)).
- $p$ and $q$ are *equivalent* if $p(I) = q(I)$ for every instance $I$
  ([`Equivalent`](Basic.lean#L317)).

Two queries are equivalent exactly when each is contained in the other
([`equivalent_iff_contained`](Basic.lean#L322)). In the running example,
$p \subseteq q$. If the domain has at least two values, then $q$ is not contained in $p$. On the
instance whose only fact is $R(0, 1)$, the value $0$ is an answer to $q$, but $p$ has no answers.

## Homomorphisms

### Definition

Let $q$ and $p$ be queries with the same output attributes and sorts. A *homomorphism* from $q$ to
$p$ is a function $\theta$ from the variables of $q$ to the terms of $p$ that preserves sorts
([`Hom`](Homomorphism.lean#L69)). It extends to terms by $\theta(c) = c$ for every constant $c$, and to
tuples and atoms entry by entry. It must satisfy two conditions:

- $\theta(A)$ is in the body of $p$ for every atom $A$ in the body of $q$, and
- $\theta$ maps the head of $q$ to the head of $p$.

In the running example, mapping both $x$ and $y$ to $x$ gives a homomorphism from $q$ to $p$. There
is none from $p$ to $q$, because the body of $q$ has no atom of the form $R(z, z)$.

Homomorphisms compose ([`Hom.comp`](Homomorphism.lean#L114)), and every query has an identity
homomorphism to itself ([`Hom.id`](Homomorphism.lean#L89)).

### Canonical instances

The *canonical instance* $I_p$ of a query $p$ is its body, read as a database
([`canonical`](Homomorphism.lean#L174)). Each variable is treated as a value of its own, and constants
stay as they are. For example, the body of `q(x) :- R(x, y), R(y, 5)` gives the instance in which
$R$ contains exactly the tuples $(x, y)$ and $(y, 5)$.

> **Theorem 3** ([`nonempty_hom_iff_isAnswer`](Homomorphism.lean#L187)).
> There is a homomorphism from $q$ to $p$ if and only if the head of $p$ is an answer to $q$ on
> $I_p$.

Indeed, a homomorphism from $q$ to $p$ is the same thing as a valuation that satisfies $q$ on $I_p$
and maps the head of $q$ to the head of $p$. This holds over any domains.

### The homomorphism theorem

> **Theorem 4** (Chandra and Merlin [[1](#ref-1)]).
> Suppose that the domain of every sort is infinite. The following are equivalent:
>
> - $p \subseteq q$.
> - There is a homomorphism from $q$ to $p$
>   ([`contained_iff_nonempty_hom`](Homomorphism.lean#L323)).
> - The head of $p$ is an answer to $q$ on $I_p$
>   ([`contained_iff_isAnswer_canonical`](Homomorphism.lean#L337)).

Consequently, $p$ and $q$ are equivalent if and only if there are homomorphisms in both directions
([`equivalent_iff_nonempty_hom`](Homomorphism.lean#L345)).

*Proof idea.* Let $\theta$ be a homomorphism from $q$ to $p$. If a valuation $\sigma$ satisfies $p$,
then $\sigma \circ \theta$ satisfies $q$ and gives the same answer, so $p \subseteq q$
([`Hom.contained`](Homomorphism.lean#L148)).

Conversely, suppose that $p \subseteq q$. *Freeze* the variables of $p$, replacing them by distinct
values that differ from every constant of $p$ and $q$. The frozen body is an instance, and the
frozen head is an answer to $p$ on it. By containment it is also an answer to $q$, so some valuation
satisfies $q$ and produces it. Turning the frozen values back into variables of $p$ makes this
valuation a homomorphism from $q$ to $p$ ([`exists_frozen`](Homomorphism.lean#L249)).

#### Why the domains must be infinite

Only the direction from containment to a homomorphism needs infinite domains. A finite domain may
have too few values to freeze the variables. Suppose that the domain has a single value $a$. Then
$R(a, a)$ is the only possible fact, so $q$ is contained in $p$ in the running example, although
there is no homomorphism from $p$ to $q$.

## The body hypergraph

The *body hypergraph* of a query $q$ is defined from the variables of its atoms.

- Each atom $A$ gives the set of variables that occur in it
  ([`Atom.varSet`](Hypergraph.lean#L38)).
- The *edges* are the distinct sets obtained from the body atoms
  ([`hyperedges`](Hypergraph.lean#L63)).
- The *vertices* are the variables that occur in some edge ([`vertices`](Hypergraph.lean#L67)).

There are finitely many edges ([`finite_hyperedges`](Hypergraph.lean#L80)) and vertices
([`finite_vertices`](Hypergraph.lean#L84)). The edges form a set, so atoms with the same
variables give the same edge. An atom without variables gives the empty edge. For example, the body
$R(x, y), R(y, x), R(z, 5)$ has two edges, one containing $x$ and $y$ and the other containing only
$z$.

A variable that occurs only in the head is not a vertex, which gives another description of safety.

> **Theorem 5** ([`isSafe_iff_mem_vertices`](Hypergraph.lean#L113)).
> A query is safe if and only if all its variables are vertices of its body hypergraph.

## Files

- [Term.lean](../Core/Term.lean): terms, valuations and substitutions.
- [Atom.lean](../Core/Atom.lean): atoms, and the instance formed by a multiset of atoms.
- [Basic.lean](Basic.lean): conjunctive queries, answers, safety and containment.
- [Homomorphism.lean](Homomorphism.lean): homomorphisms, canonical instances and the homomorphism
  theorem.
- [Hypergraph.lean](Hypergraph.lean): the body hypergraph and its relation to safety.

## References

1. <a id="ref-1"></a>A. K. Chandra and P. M. Merlin. Optimal implementation of conjunctive queries in
   relational data bases. In *STOC*, 1977.
