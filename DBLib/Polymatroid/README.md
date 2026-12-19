# Polymatroids

Polymatroids underlie the output size bounds used in query optimization. This directory defines
them, gives standard examples, and relates the main classes. Nothing here mentions databases.

The Lean files are authoritative. This page is a summary in conventional notation. Names such as
`cond` are short for `Polymatroid.cond`. The main results are set off as theorems, lemmas and
corollaries, with their Lean names. Numbers in brackets point to the [references](#references) that
a result is based on.

## Definition and examples

### Definition

Let $V$ be a set, whose members we call *variables*. A *polymatroid* on $V$ is a function $h$ from
the finite subsets of $V$ to $\mathbb{R}$ such that, for all finite $X, Y \subseteq V$,

$$h(\emptyset) = 0$$

$$h(X) \le h(Y) \quad \text{if } X \subseteq Y \qquad \text{(monotone)}$$

$$h(X \cup Y) + h(X \cap Y) \le h(X) + h(Y) \qquad \text{(submodular)}$$

It follows that $h$ is nonnegative and subadditive: $h(X \cup Y) \le h(X) + h(Y)$.

### Conditional values

For any finite $X$ and $Y$, which may overlap, define

$$h(Y \mid X) = h(X \cup Y) - h(X)$$

| Property | Lean name |
| --- | --- |
| $h(Y \mid \emptyset) = h(Y)$ | `cond_empty` |
| $h(Y \mid X) \ge 0$ | `cond_nonneg` |
| $h(X) + h(Y \mid X) = h(X \cup Y)$ | `composition` |
| $h(Y \mid Z) \le h(Y \mid X)$ if $X \subseteq Z$ | `cond_anti_mono` |
| $h(Y \mid X) \le h(Y)$ | `cond_le` |

### Examples

Each of these is a polymatroid. Here $W$ is a finite subset of $V$, $i \in V$ is a variable,
and the weights $w_i$ are nonnegative.

| Name | Value at $X$ | Lean name |
| --- | --- | --- |
| Zero | $0$ | `0` |
| Step function $s_W$ | $0$ if $X \subseteq W$, otherwise $1$ | `step W` |
| Hitting function $t_W$ | $1$ if $X \cap W \ne \emptyset$, otherwise $0$ | `hitting W` |
| Dirac $\delta_i$ | $1$ if $i \in X$, otherwise $0$ | `dirac i` |
| Modular | $\sum_{i \in X} w_i$ | `modular w hw` |
| Uniform | $\min(\lvert X \rvert, k)$ | `uniform k` |

When $V$ is finite, $t_W = s_{V \setminus W}$. The Dirac polymatroid $\delta_i$ is the hitting
function of the set containing only $i$.

A *conic combination* is a finite sum $\sum_j c_j h_j$ with coefficients $c_j \ge 0$. A conic
combination of polymatroids is a polymatroid (`conic`).

### Normal and modular polymatroids

A polymatroid is *normal* if it is a conic combination of step functions, and *modular* if it has
the form $h(X) = \sum_{i \in X} w_i$ with every $w_i \ge 0$. Step functions and normal polymatroids
are studied in [[1](#ref-1)].

> **Theorem.** Let $V$ be finite.
>
> - The modular polymatroids are the conic combinations of Dirac polymatroids (`isModular_iff`).
> - The normal polymatroids are the conic combinations of hitting functions
>   (`isNormal_iff_hitting`).
> - Every modular polymatroid is normal (`IsModular.isNormal`).
> - If $\lvert V \rvert \ge 2$, some normal polymatroid is not modular, for example $s_\emptyset$
>   (`exists_isNormal_not_isModular`).
> - If $\lvert V \rvert \ge 3$, some polymatroid is not normal, for example
>   $\min(\lvert X \rvert, 2)$ (`exists_not_isNormal`).

> **Theorem** (`IsNormal.union_add_union_add_union_le`). Every normal polymatroid satisfies the
> following inequality for all finite $A$, $B$ and $C$:
>
> $$h(A \cup B) + h(A \cup C) + h(B \cup C) \le h(A) + h(B) + h(C) + h(A \cup B \cup C)$$

General polymatroids need not satisfy it.

### Polymatroids from lattices

Let $L$ be a lattice with least element $\bot$, and let $f : V \to L$ be a function. It extends to
finite sets $X \subseteq V$ by

$$F(X) = \bigvee_{i \in X} f(i)$$

Let $r : L \to \mathbb{R}$ be a function such that, for all $a, b \in L$,

$$r(\bot) = 0$$

$$r(a) \le r(b) \quad \text{if } a \le b \qquad \text{(monotone)}$$

$$r(a \vee b) + r(a \wedge b) \le r(a) + r(b) \qquad \text{(submodular)}$$

> **Theorem** (`ofLattice`). The composition $r \circ F$, which maps $X$ to $r(F(X))$, is a
> polymatroid on $V$.

#### Semimodular lattices

The lattice $L$ is *(upper) semimodular* if, whenever $a$ covers $a \wedge b$, the join
$a \vee b$ covers $b$. Here $x$ covers $y$ if $y \lt x$ with nothing strictly between them.
Modular, distributive and geometric lattices are all semimodular.

> **Theorem** (`latticeRank`). If $L$ is semimodular and $r$ is its rank function, with values in
> $\mathbb{N}$, then $r \circ F$ is a polymatroid on $V$.

This is a special case of the previous theorem, because the rank function of a semimodular lattice
is submodular [[6](#ref-6)] (`grade_sup_add_grade_inf_le`).

#### Distributive lattices

> **Theorem** (`isNormal_latticeRank`). If $L$ is distributive, $r$ is its rank function and $V$ is
> finite, then $r \circ F$ is a normal polymatroid.

For example, if each $f(i)$ is a finite set, then the polymatroid that maps $X$ to
$\lvert \bigcup_{i \in X} f(i) \rvert$ is normal. Normal polymatroids on lattices, including
distributive ones, are studied in [[1](#ref-1)].

## Shannon inequalities

Let $V$ be finite. A linear inequality $\sum_{X \subseteq V} a_X h(X) \ge 0$ is a *Shannon
inequality* if it holds for every polymatroid $h$ on $V$ (`IsShannonInequality`). The basic ones are

- *monotonicity*: $h(Y) \ge h(X)$ for $X \subsetneq Y$, and
- *submodularity*: $h(X) + h(Y) \ge h(X \cup Y) + h(X \cap Y)$ for $X \perp Y$, which means that
  neither set contains the other.

Every conic combination of Shannon inequalities is a Shannon inequality
(`IsShannonInequality.conic`).

> **Theorem** (`isShannonInequality_iff_exists_witness`). An inequality is a Shannon inequality if
> and only if it is a conic combination of monotonicity and submodularity inequalities.

The weights are called a *witness*. This characterization is from [[3](#ref-3)]. It follows from
Farkas' lemma [[5](#ref-5)] (`farkas`), which is proved here over any ordered field.

### Shannon-flow inequalities

A *Shannon-flow inequality* is a Shannon inequality of the form

$$\sum_{Z} \lambda_Z h(Z) \le \sum_{X, Y} w_{Y \mid X} h(Y \mid X)$$

with weights $\lambda, w \ge 0$ and $\lVert \lambda \rVert_1 = \sum_Z \lambda_Z = 1$
(`IsShannonFlowInequality`). These inequalities, and the view of their witnesses as flows, are from
[[2](#ref-2)]. Each term moves weight between subsets of $V$:

| Term | Weight | Takes from | Gives to |
| --- | --- | --- | --- |
| conditional term $h(Y \mid X)$ | $w_{Y \mid X}$ | $X$ | $X \cup Y$ |
| monotonicity $h(Y) \ge h(X)$, for $X \subsetneq Y$ | $\mu_{X,Y}$ | $Y$ | $X$ |
| submodularity of $X$ and $Y$, for $X \perp Y$ | $\sigma_{X,Y}$ | $X$ and $Y$ | $X \cup Y$ and $X \cap Y$ |

There are weights $\mu_{X,Y}$ only for $X \subsetneq Y$, and weights $\sigma_{X,Y}$ only for
$X \perp Y$ (`IsWitnessWeights`). Let $\mathrm{excess}(Z)$ be the weight that $Z$ receives minus the
weight that it gives away (`ShannonFlow.excess`).

> **Theorem** (`isShannonFlowInequality_iff_excess_eq`). Let $\lambda, w \ge 0$ with
> $\lVert \lambda \rVert_1 = 1$. They give a Shannon-flow inequality if and only if there are
> $\mu, \sigma \ge 0$ with
>
> $$\mathrm{excess}(Z) = \lambda_Z \quad \text{for every } Z \ne \emptyset$$

Such a pair $(\mu, \sigma)$ is called a *witness* of the inequality, because it certifies that the
inequality holds.

In the balance equations, asking only for $\mathrm{excess}(Z) \ge \lambda_Z$ is equivalent
(`isShannonFlowInequality_iff_le_excess`).

> **Corollary** (`isShannonFlowInequality_single_iff_le_excess`). Let $V \ne \emptyset$ be the only
> target, so that $\lambda_V = 1$ and every other $\lambda_Z$ is zero. Then the inequality holds for
> every polymatroid if and only if there are $\mu, \sigma \ge 0$ with $\mathrm{excess}(V) \ge 1$ and
> $\mathrm{excess}(Z) \ge 0$ for every other nonempty $Z$.

The empty set is left out because the excesses of all sets add up to zero
(`ShannonFlow.sum_excess`).

### Shearer's lemma

Shearer's lemma [[4](#ref-4)] is a special case of the excess characterization above: $V$ is the
only target, with unit weight, and every term on the right is unconditional. The weights $w \ge 0$
are a *fractional edge cover* if $\sum_{F \ni v} w_F \ge 1$ for every $v \in V$.

> **Theorem** (`shearer`). Let $w \ge 0$. The inequality
>
> $$h(V) \le \sum_F w_F h(F)$$
>
> holds for every polymatroid if and only if $w$ is a fractional edge cover.

The proof shows that weights $\mu, \sigma \ge 0$ with $\mathrm{excess}(V) \ge 1$ and
$\mathrm{excess}(Z) \ge 0$ for every other nonempty $Z$ exist if and only if $w$ is a fractional
edge cover.

> **Corollary** (`shearer_of_le_card`). If every variable lies in at least $k$ of the sets
> $F_1, \dots, F_n$, then $k \cdot h(V) \le \sum_i h(F_i)$ for every polymatroid $h$.

This is the classical form.

## Files

- [Basic.lean](Basic.lean): the definition, conditional values and conic combinations.
- [Instances.lean](Instances.lean): well-known polymatroids, including normal and modular ones.
- [Lattice.lean](Lattice.lean): rank functions of semimodular and distributive lattices.
- [ShannonInequality.lean](ShannonInequality.lean): Shannon inequalities.
- [Farkas.lean](Farkas.lean): Farkas' lemma and witnesses of Shannon inequalities.
- [ShannonFlow.lean](ShannonFlow.lean): Shannon-flow inequalities and flow balance.
- [Shearer.lean](Shearer.lean): Shearer's lemma.

Degree constraints and the polymatroid bound are in
[QueryOptimization/CardinalityEstimation](../QueryOptimization/CardinalityEstimation).

## References

1. <a id="ref-1"></a>M. Abo Khamis, H. Q. Ngo, and D. Suciu. Computing join queries with functional
   dependencies. In *PODS*, 2016. [arXiv:1604.00111](https://arxiv.org/abs/1604.00111).
2. <a id="ref-2"></a>M. Abo Khamis, H. Q. Ngo, and D. Suciu. What do Shannon-type inequalities,
   submodular width, and disjunctive Datalog have to do with one another? In *PODS*, 2017.
   [arXiv:1612.02503](https://arxiv.org/abs/1612.02503).
3. <a id="ref-3"></a>M. Abo Khamis, H. Q. Ngo, and D. Suciu. PANDA: Query evaluation in submodular
   width. *TheoretiCS*, 4, 2025. [arXiv:2402.02001](https://arxiv.org/abs/2402.02001).
4. <a id="ref-4"></a>F. R. K. Chung, R. L. Graham, P. Frankl, and J. B. Shearer. Some intersection
   theorems for ordered sets and graphs. *Journal of Combinatorial Theory, Series A*, 43(1), 1986.
5. <a id="ref-5"></a>A. Schrijver. *Theory of Linear and Integer Programming*. Wiley, 1986.
6. <a id="ref-6"></a>R. P. Stanley. *Enumerative Combinatorics*, volume 1, second edition. Cambridge
   University Press, 2012.
