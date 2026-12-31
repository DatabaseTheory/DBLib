# Least fixed points

A *fixed point* of a function $f : L \to L$ is a value $a$ such that $f(a) = a$
(`Function.IsFixedPt`).
A partially ordered set $(L, \leq)$ is a *complete lattice*
if every subset of $L$ has both a least upper bound and a greatest lower bound (`CompleteLattice`).
A function $f$ is *monotone* if $a \leq b$ implies $f(a) \leq f(b)$ (`Monotone`).
If $L$ is a complete lattice and $f$ is monotone,
then by the Knaster–Tarski theorem [[2](#ref-2)] the fixed points of $f$ form a complete lattice
(`fixedPoints.completeLattice`).
In particular, $f$ has a unique least fixed point (`OrderHom.lfp`, `OrderHom.isLeast_lfp`).

One way to find a fixed point is *fixed point iteration*,
which applies $f$ repeatedly to an initial element $x_0$.
Suppose that $x_0 \leq f(x_0)$, so that the iterates $f^n(x_0)$ form an increasing sequence
(`Monotone.monotone_iterate_of_le_map`).
The function $f$ is *$\omega$-continuous*
if it preserves the supremum of every increasing sequence
(`OmegaCompletePartialOrder.ωScottContinuous`).
Every $\omega$-continuous function is monotone
(`OmegaCompletePartialOrder.ωScottContinuous.monotone`).
If $f$ is $\omega$-continuous, then the limit $\bigsqcup_n f^n(x_0)$ is a fixed point
(`OmegaCompletePartialOrder.fixedPoints.ωSup_iterate_mem_fixedPoint`).
The bottom element $x_0 = \bot$ satisfies the condition,
and from it the limit is the least fixed point
(`fixedPoints.lfp_eq_sSup_iterate`).
If $L$ has no infinite ascending chain, as when it is finite, then monotonicity is enough:
the sequence reaches its limit after finitely many steps
(`WellFoundedGT.monotone_chain_condition`).

The lattice $L$ is arbitrary, and can itself be a set of functions $I \to A$.
If $A$ is a complete lattice, then so is $I \to A$ under the pointwise order
(`Pi.instCompleteLattice`).
A function $f : (I \to A) \to (I \to A)$ is monotone if and only if
each of its components $f_i : (I \to A) \to A$, given by $f_i(R) = f(R)(i)$, is monotone
(`monotone_iff_apply₂`).

The index set $I$ is also arbitrary, and for clarity can be split as $I = V \times K$,
where $V$ is a set of *relation variables* and $K$ is the set of *points* within a relation.
Grouping the components of $f$ by variable gives a system of equations, one for each variable.
The point of the distinction is that operations may act on points, but not on relation variables,
so the dependencies between variables can be read from the syntax of the equations.
Where the distinction does not matter, the split loses no generality:
the same system can be viewed as having a single variable, $V' = \mathrm{Unit}$,
with points $K' = V \times K$.

This structure supports a theory of recursive queries, which are solved by least fixed points.
Some natural queries need recursion:
relational algebra cannot express the transitive closure of a graph.

This directory defines systems of recursive equations over relations valued in an ordered type.
A monotone system over a complete lattice has a least fixed point.
If there are also finitely many variables and points, and no infinite ascending chain of values,
iteration from the bottom reaches that fixed point in finitely many steps.
The same definitions describe Datalog, and a large part of Datalog°.

The Lean files are authoritative.
This page is a summary in conventional notation.
Names such as `ico` are short for `LFPL.System.ico`.
The main results are set off as theorems, with their Lean names.
Numbers in brackets point to the [references](#references).

## Definitions

### Relations and operators

Fix a set $K$ of *points* and a set $A$ of *values*.
A *relation* is a function $R : K \to A$ (`Relation`).
An $N$-ary *operator* transforms $N$ input relations to one output relation (`Operator`).
An operator may represent not only joins, projections, and filters,
but also more complex operations such as negation and aggregation.

In Datalog and relational algebra, a point stands for a tuple,
and the value of a relation at a tuple says whether the tuple belongs to it.
So $A$ is the Booleans, and $R$ is the set of tuples $t$ with $R(t)$ true.
In [Datalog°](#datalog-1), a point is still a tuple, but $A$ can be another ordered set of values.
The value $R(t)$ is then an annotation on the tuple,
such as the length of the shortest path between a pair of vertices.

### Formulas and systems of equations

Fix a set of *relation variables*, which name the relations in a system of equations.
An *environment* assigns a relation to each variable (`Environment`).
A *formula* either reads the relation assigned to a relation variable,
or applies an operator to other formulas (`Formula`).
The *value* of a formula $\varphi$ in an environment $\rho$ is a relation,
written $[\![ \varphi ]\!] \rho$.
The brackets $[\![ \cdot ]\!]$ come from denotational semantics [[4](#ref-4)],
where they separate a piece of syntax from the mathematical object that it denotes.
The value is defined by

$$[\![ X ]\!] \rho = \rho(X)$$

$$[\![ f(\varphi_1, \dots, \varphi_N) ]\!] \rho =
f([\![ \varphi_1 ]\!] \rho, \dots, [\![ \varphi_N ]\!] \rho)$$

A *system of equations* $\Phi$ assigns one formula $\Phi_X$ to each variable $X$ (`System`).
It stands for the equations $X = \Phi_X$, one for each variable.
Its *immediate consequence operator* evaluates all of them at once (`ico`):

$$\mathrm{ico}_\Phi(\rho)(X) = [\![ \Phi_X ]\!] \rho$$

A *solution* of the system of equations is a fixed point of $\mathrm{ico}_\Phi$.

A system of equations is analogous to a Datalog program.
Each relation variable plays the role of an IDB predicate,
and its equation plays the role of the rules with that predicate in the head.
The [Datalog](#datalog) section gives the full correspondence.

## Least fixed points

Suppose that $A$ is ordered, and order relations and environments pointwise.
An operator, formula or system of equations is *monotone*
if enlarging its input never shrinks its output.
Variables and constants are monotone,
and a monotone operator applied to monotone formulas is monotone.
Lean finds these proofs automatically, once each operator is shown to be monotone.

> **Theorem** (`fixedPointCompleteLattice`).
> If $A$ is a complete lattice and $\Phi$ is monotone,
> then the solutions of $\Phi$ form a complete lattice.
> In particular, there is a least one (`lfp`).

This is the Knaster–Tarski theorem [[2](#ref-2)].
Every iterate $\mathrm{ico}_\Phi^n(\bot)$ lies below the least solution (`iterate_ico_le_lfp`).

> **Theorem** (`exists_iterate_ico_eq_lfp`).
> Suppose that there are finitely many variables and points,
> that $A$ is a complete lattice with no infinite ascending chain
> and that $\Phi$ is monotone.
> Then there is an $n$ with $\mathrm{ico}_\Phi^m(\bot) = \mathrm{lfp}(\Phi)$ for every $m \ge n$.

The function `iterateLfp` computes this limit:
it applies $\mathrm{ico}_\Phi$ to $\bot$ until nothing changes.
It agrees with `lfp` (`iterateLfp_eq_lfp`).
This is *naive evaluation*.

There is no infinite ascending chain when there is no sequence $a_0 < a_1 < a_2 < \cdots$
(`WellFoundedGT`).
A finite set of values has none, and some infinite sets have none either.

## Datalog

Every positive Datalog program [[1](#ref-1)] can be represented
as a monotone system of equations with Boolean values.

| Datalog | Here |
| --- | --- |
| IDB predicate | relation variable |
| ground tuple | point |
| instance of the predicates | environment with values in `Bool` |
| EDB predicate | constant formula (`Formula.const`) |
| body of a rule | operator that joins and projects its arguments |
| rules with the same head | union of their bodies |
| immediate consequence operator | `ico` |
| minimal model | `lfp` |

All variables of a system of equations share one set of points $K$.
For predicates of different arities, $K$ can be taken to contain the tuples of all of them.

For example, take the program

```
path(x, y) :- edge(x, y).
path(x, y) :- edge(x, z), path(z, y).
```

Here $K$ is the set of pairs of vertices, `path` is the only variable and `edge` is a constant.
The system of equations is

$$\mathsf{path} = \mathsf{union}(\mathsf{edge}, \mathsf{join}(\mathsf{edge}, \mathsf{path}))$$

where $\mathsf{union}(R, S)(x, y) = R(x, y) \lor S(x, y)$ and
$\mathsf{join}(R, S)(x, y) = \exists z\, (R(x, z) \land S(z, y))$.
Both operators are monotone.
[TransitiveClosure.lean](../../Tests/LFPL/TransitiveClosure.lean) builds this system of equations
and checks its least fixed point on a small graph.

## Datalog°

Datalog° [[3](#ref-3)] replaces the Booleans by a *POPS*, a partially ordered pre-semiring.
This is a set with an addition $\oplus$,
a multiplication $\otimes$ and an order with a least element $\bot$,
in which both operations are monotone.
A rule has the form

$$T(x, y) \mathrel{:-} E(x, y) \oplus \bigoplus_z T(x, z) \otimes E(z, y)$$

Rule bodies are built from $\oplus$ and $\otimes$, so each body is a monotone operator,
and a program is a monotone system of equations with values in the POPS.
The semantics of [[3](#ref-3)] is the limit of naive evaluation, when it is reached.
A limit reached from $\bot$ is the least fixed point.

### Which value spaces are covered

The definition of a formula and of `ico` put no condition on $A$.
The results on least fixed points do, and a POPS need not satisfy it.
The finite convergence theorem also needs finitely many variables and points.

| Value space | Order | `lfp` exists | Finite convergence theorem applies |
| --- | --- | --- | --- |
| Booleans | false below true | yes | yes |
| finite complete lattice | the lattice order | yes | yes |
| tropical semiring $(\min, +)$ on $\mathbb{N} \cup \{\infty\}$ | reverse of the usual order | yes | yes |
| tropical semiring $(\min, +)$ on $[0, \infty]$ | reverse of the usual order | yes | no, there are infinite ascending chains |
| lifted reals $\mathbb{R}_\bot$ | $\bot$ below every number | no, not a complete lattice | no |

For shortest paths, take $\oplus = \min$ and $\otimes = +$.
The least element is then $\infty$, and iteration from it lowers distances until they are shortest.
In Lean, this order is an order dual, `ℕ∞ᵒᵈ` or `ℝ≥0∞ᵒᵈ`.

Ascending in this order means getting shorter.
With natural numbers as lengths, a distance can only get shorter finitely many times,
so the finite convergence theorem applies although there are infinitely many values.
With real numbers, a distance can get shorter forever, as in $1, \tfrac12, \tfrac14, \dots$
Naive evaluation still converges for this semiring [[3](#ref-3)],
but that does not follow from the theorems here.

## Not yet covered

- **Syntax.** There is no syntax for Datalog or Datalog° programs,
  and no translation of programs into systems of equations.
  Operators are arbitrary functions.
- **Semi-naive evaluation.** Each round of naive evaluation derives the old facts again.
  Semi-naive evaluation works from the facts that are new.
  For Datalog°,
  it is proved correct in [[3](#ref-3)] when the values form a *complete, distributive dioid*:
  $\oplus$ is idempotent, the order is the one that makes $\oplus$ the join,
  and this order is a complete distributive lattice.
  The key property is that rule bodies distribute over $\oplus$ in each occurrence of a predicate.
  Here, that means giving each occurrence its own argument of an operator.
- **Convergence.** For which value spaces with infinite ascending chains naive evaluation
  terminates, and how many rounds it takes in general.
- **Stratification.** Solving a system of equations one group of variables at a time.

## Files

- [Basic.lean](Basic.lean): relations, operators, formulas, systems of equations
  and their least fixed points.

## References

1. <a id="ref-1"></a>S. Abiteboul, R. Hull, and V. Vianu. *Foundations of Databases*.
   Addison-Wesley, 1995.
2. <a id="ref-2"></a>A. Tarski. A lattice-theoretical fixpoint theorem and its applications.
   *Pacific Journal of Mathematics*, 5(2), 1955.
3. <a id="ref-3"></a>M. Abo Khamis, H. Q. Ngo, R. Pichler, D. Suciu, and Y. R. Wang. Convergence of
   Datalog over (pre-)semirings. [arXiv:2105.14435](https://arxiv.org/abs/2105.14435).
4. <a id="ref-4"></a>D. Scott and C. Strachey. Toward a mathematical semantics for computer
   languages. Technical Monograph PRG-6, Oxford University Computing Laboratory, 1971.
   [PDF](https://www.cs.ox.ac.uk/files/3228/PRG06.pdf).
