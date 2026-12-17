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
Farkas' lemma [[5](#ref-5)] (`farkas`), which is proved here over any ordered field. If the
coefficients $a_X$ are rational, then the weights can be chosen rational
(`isShannonInequality_iff_exists_rat_witness`).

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

These equations compare the coefficients of each $h(Z)$ in the following identity, which is called
the *identity form* of the inequality:

$$\sum_{Z} \lambda_Z h(Z) = \sum_{X, Y} w_{Y \mid X} h(Y \mid X) -
\sum_{X \subsetneq Y} \mu_{X,Y} \bigl( h(Y) - h(X) \bigr) -
\sum_{X \perp Y} \sigma_{X,Y} \bigl( h(X) + h(Y) - h(X \cup Y) - h(X \cap Y) \bigr)$$

> **Theorem** (`isShannonFlowInequality_iff_exists_identity`). Let $\lambda, w \ge 0$ with
> $\lVert \lambda \rVert_1 = 1$. They give a Shannon-flow inequality if and only if, for some
> $\mu, \sigma \ge 0$, the identity holds for *every* set function $h$ with $h(\emptyset) = 0$, not
> only for polymatroids.

The weights $\mu$ and $\sigma$ for which the identity holds are exactly the witnesses
(`ShannonFlow.excess_eq_iff`). The identity form is from [[3](#ref-3)].

One direction is easy to see: for a polymatroid, the last two sums are nonnegative, and dropping
them gives the inequality. The proofs below work with this identity: they evaluate it at suitable
functions $h$, or rewrite it term by term.

In the balance equations, asking only for $\mathrm{excess}(Z) \ge \lambda_Z$ is equivalent
(`isShannonFlowInequality_iff_le_excess`).

> **Corollary** (`isShannonFlowInequality_single_iff_le_excess`). Let $V \ne \emptyset$ be the only
> target, so that $\lambda_V = 1$ and every other $\lambda_Z$ is zero. Then the inequality holds for
> every polymatroid if and only if there are $\mu, \sigma \ge 0$ with $\mathrm{excess}(V) \ge 1$ and
> $\mathrm{excess}(Z) \ge 0$ for every other nonempty $Z$.

The empty set is left out because the excesses of all sets add up to zero
(`ShannonFlow.sum_excess`).

> **Theorem** (`isShannonFlowInequality_iff_exists_rat_excess_eq`). If $\lambda$ and $w$ are
> rational, then $\mu$ and $\sigma$ can be chosen rational.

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

### Integral Shannon-flow inequalities

In the integral form, all weights $\lambda, w, \mu, \sigma$ are natural numbers with
$\mathrm{excess}(Z) = \lambda_Z$ for every nonempty $Z$, and there is at least one target
(`IsIntegralShannonFlow`). This form is from [[3](#ref-3), [7](#ref-7)]. The weight of a term says
how often it occurs. The weights therefore describe four bags, in which a term can occur more than
once:

| Bag | Members | Occurrences |
| --- | --- | --- |
| $\mathcal{Z}$ | targets $h(Z)$ | $\lambda_Z$ |
| $\mathcal{D}$ | source terms $h(Y \mid X)$ | $w_{Y \mid X}$ |
| $\mathcal{M}$ | monotonicity terms, with $X \subsetneq Y$ | $\mu_{X,Y}$ |
| $\mathcal{S}$ | submodularity terms, with $X \perp Y$ | $\sigma_{X,Y}$ |

We write $\lvert \mathcal{Z} \rvert$ for the number of members of $\mathcal{Z}$, counted with
repetition, and similarly for the other bags.

With bags, the identity form reads

$$\sum_{Z \in \mathcal{Z}} h(Z) = \sum_{(Y \mid X) \in \mathcal{D}} h(Y \mid X) -
\sum_{(X, Y) \in \mathcal{M}} \bigl( h(Y) - h(X) \bigr) -
\sum_{(X, Y) \in \mathcal{S}} \bigl( h(X) + h(Y) - h(X \cup Y) - h(X \cap Y) \bigr)$$

for every set function $h$ with $h(\emptyset) = 0$ (`Balanced`).

The witness of the inequality is now the pair of bags $(\mathcal{M}, \mathcal{S})$. One inequality
can have several witnesses, so an integral inequality is always given together with a specific one.
The size of the witness matters below, where it bounds the length of a proof sequence.

> **Theorem** (`isShannonFlowInequality_iff_exists_integral`). Let $\lambda, w \ge 0$ be rational
> with $\lVert \lambda \rVert_1 = 1$. They give a Shannon-flow inequality if and only if, for some
> integer $N \ge 1$, the weights $N\lambda$ and $Nw$ have an integral form.

Here $N$ is a common denominator of $\lambda$, $w$ and a rational witness $(\mu, \sigma)$ together.
It equals $\sum_Z N\lambda_Z$, which is the size $\lvert \mathcal{Z} \rvert$ of the bag of targets
in the integral form (`sum_targets_eq`).

### The size of a witness

Let $n = \lvert V \rvert$.

> **Theorem** (`ShannonFlow.sum_witness_le`). Every witness $(\mu, \sigma)$ of a Shannon-flow
> inequality satisfies
>
> $$\lVert \mu \rVert_1 + \lVert \sigma \rVert_1 \le \binom{n+1}{2} \lVert w \rVert_1$$

> **Theorem** (`IsIntegralShannonFlow.sum_witness_le`). Every witness $(\mathcal{M}, \mathcal{S})$
> of an integral Shannon-flow inequality satisfies
>
> $$\lvert \mathcal{M} \rvert + \lvert \mathcal{S} \rvert
> \le \binom{n+1}{2} \lvert \mathcal{D} \rvert$$

The proof evaluates the identity form at one set function that is quadratic in $\lvert X \rvert$.
This is inspired by [[2](#ref-2)], which uses $\lvert X \rvert^2$ to bound the witness in terms of
$\lVert \lambda \rVert_1$, after changing the inequality.

It remains to bound the integer $N$ that turns a rational inequality into an integral one.

> **Theorem** (`IsShannonFlowInequality.exists_small_integral`). Let $N_0$ be a common denominator
> of the rational weights $\lambda$ and $w$ of a Shannon-flow inequality. Then there is an integral
> form with
>
> $$N \le N_0 \cdot (2^n - 1)!$$
>
> whose witness has at most $2^n - 1$ nonzero weights and satisfies the bound above.

In particular, $\log_2 N \le \log_2 N_0 + n 2^n$. A similar bound, with the same argument, is in
[[2](#ref-2)]. The theorem follows from a lemma about linear systems.

> **Lemma** (`exists_nat_solution`). Let $A$ be a matrix with $m$ rows and entries $-1$, $0$ or $1$,
> and let $b$ be an integral vector. If $Ax = b$ has a solution $x \ge 0$, then for some integer $d$
> with $1 \le d \le m!$, the system $Ay = d b$ has a solution $y$ in natural numbers with at most
> $m$ nonzero entries.

The proof has three steps.

1. There is a solution $z \ge 0$ of $Az = b$ for which the columns of $A$ with nonzero weight are
   linearly independent (`exists_basic_solution`). This is Carathéodory's theorem for cones.
2. Such a solution has at most $m$ nonzero entries (`card_support_le_of_linearIndepOn`).
3. By Cramer's rule, $d z$ is integral for some integer $d$ with $1 \le d \le m!$
   (`exists_integral_multiple`). Take $y = d z$.

The factor $d$ is needed. For example, $3 x_1 + 2 x_2 = 1$ has a solution $x \ge 0$, but none in
natural numbers. Here $m! = 1$, so the bound on $d$ also needs the assumption on the entries of $A$.

To bound $N$, apply the lemma to the balance equations multiplied by $N_0$. There is one equation
for each nonempty subset of $V$, so $m = 2^n - 1$, and the unknowns are the weights of the witness.

## Proof sequences

### Proof steps

A *proof sequence* (`IsProofSequence`) rewrites a bag of terms $h(Y \mid X)$ by the following
steps (`ProofStep`). No step increases the total value. Proof sequences with these steps are from
[[2](#ref-2)].

| Step | Replaces | By |
| --- | --- | --- |
| decomposition | $h(X \cup Y)$ | $h(X) + h(Y \mid X)$ |
| composition | $h(X) + h(Y \mid X)$ | $h(X \cup Y)$ |
| monotonicity | $h(X \cup Y)$ | $h(X)$ |
| submodularity | $h(Y \mid X)$ | $h(Y \mid X \cup Z)$ |

It proves a Shannon-flow inequality when it turns the bag of source terms into a bag that contains
every target (`Proves`). The inequality then holds for every polymatroid (`Proves.sum_le`).

### Existence

> **Theorem** (`exists_isIntegralShannonFlow_iff_exists_proves`). Let $\mathcal{D}$ be a bag of
> source terms and $\mathcal{Z}$ a nonempty bag of nonempty targets. There is a proof sequence
> converting $\mathcal{D}$ to a bag that contains $\mathcal{Z}$ if and only if $\mathcal{D}$ and
> $\mathcal{Z}$ form an integral Shannon-flow inequality for some witness
> $(\mathcal{M}, \mathcal{S})$.

> **Theorem** (`IsIntegralShannonFlow.exists_proves`). Every integral Shannon-flow inequality with
> source terms $\mathcal{D}$ and witness $(\mathcal{M}, \mathcal{S})$, in which $\emptyset$ is not a
> target, has a proof sequence with at most
>
> $$\lvert \mathcal{D} \rvert + \lvert \mathcal{M} \rvert + 3 \lvert \mathcal{S} \rvert$$
>
> steps.

The theorems and their proof follow [[7](#ref-7)]. An earlier version is in [[2](#ref-2)]. The steps
are found in rounds.

> **Lemma** (`IsIntegralShannonFlow.exists_round`). Let $\mathcal{D}$ and $\mathcal{Z}$ form an
> integral Shannon-flow inequality with witness $(\mathcal{M}, \mathcal{S})$, where $\emptyset$ is
> not a target. If $\mathcal{D}$ does not yet contain every target, then there are $k$ steps, where
> $1 \le k \le 2$, that turn $\mathcal{D}$ into a new bag $\mathcal{D}'$. The bags $\mathcal{D}'$
> and $\mathcal{Z}$ again form an integral Shannon-flow inequality, with a new witness
> $(\mathcal{M}', \mathcal{S}')$ such that
>
> $$\lvert \mathcal{D}' \rvert + \lvert \mathcal{M}' \rvert + 3 \lvert \mathcal{S}' \rvert
> \le \lvert \mathcal{D} \rvert + \lvert \mathcal{M} \rvert + 3 \lvert \mathcal{S} \rvert - k$$

The next round starts from $\mathcal{D}'$. Adding up all rounds gives the bound on the total number
of steps.

A round first sets aside the targets that are already in $\mathcal{D}$, together with their copies
in $\mathcal{D}$. The remaining source terms and targets still form an integral Shannon-flow
inequality, and at least one target remains. Then there is an unconditional source term $h(W)$ with
$W \ne \emptyset$ (`Balanced.exists_unconditional`).

The round picks such a source term $h(W)$. It is not a target, since it would have been set aside.
So some other term of the identity must cancel $h(W)$ (`Balanced.cancel`), and that term determines
the steps:

| Cancelling term | Steps |
| --- | --- |
| source term $h(Y \mid W)$ | compose it with $h(W)$ to get $h(W \cup Y)$ |
| monotonicity from $W$ down to $X$ | replace $h(W)$ by $h(X)$ |
| submodularity of $W$ and $J$ | decompose $h(W)$ into $h(W \cap J) + h(W \mid W \cap J)$, then turn the second term into $h(W \mid J)$ |

> **Corollary** (`isShannonFlowInequality_iff_exists_proves`). Let $\lambda, w \ge 0$ be rational
> with $\lVert \lambda \rVert_1 = 1$ and $\lambda_\emptyset = 0$. They give a Shannon-flow
> inequality if and only if some positive integer multiple of it has a proof sequence.

### Weighted proof sequences

A weighted proof sequence (`IsWeightedProofSequence`) works with the weights $w_{Y \mid X}$
directly, instead of with bags. A weighted step is one of the four proof steps together with a real
number $c \ge 0$. It takes weight $c$ from each term that it replaces, and gives weight $c$ to each
new term. The terms that it replaces must have enough weight, so no weight becomes negative. This is
how proof sequences are defined in [[2](#ref-2)].

The steps prove a Shannon-flow inequality when they turn $w$ into weights that give at least
$\lambda_Z$ to every target $h(Z)$ (`WeightedProves`). The inequality then holds for every
polymatroid (`WeightedProves.sum_le`).

- Multiplying the weight of every step by $c \ge 0$ proves $c$ times the inequality
  (`WeightedProves.scale`).
- Running the steps for two inequalities one after the other proves their sum
  (`WeightedProves.add`).
- A proof sequence on bags is a weighted one in which every step has unit weight
  (`Proves.weightedProves`).

> **Corollary** (`isShannonFlowInequality_iff_exists_weightedProves`). Let $\lambda, w \ge 0$ be
> rational with $\lVert \lambda \rVert_1 = 1$ and $\lambda_\emptyset = 0$. They give a Shannon-flow
> inequality if and only if it has a weighted proof sequence.

### The Reset Lemma

> **Reset Lemma** (`IsIntegralShannonFlow.reset`). Take an integral Shannon-flow inequality with
> source terms $\mathcal{D}$, targets $\mathcal{Z}$ and witness $(\mathcal{M}, \mathcal{S})$, and
> drop an unconditional source term $h(W)$. Then there are source terms
> $\mathcal{D}' \subseteq \mathcal{D} - \lbrace W \rbrace$ and targets
> $\mathcal{Z}' \subseteq \mathcal{Z}$ with
> $\lvert \mathcal{Z}' \rvert \ge \lvert \mathcal{Z} \rvert - 1$ that again form an integral
> Shannon-flow inequality, unless no target is left. The quantity
>
> $$\lvert \mathcal{D} \rvert + \lvert \mathcal{M} \rvert + 2 \lvert \mathcal{S} \rvert$$
>
> goes down by at least one, and $\lvert \mathcal{S} \rvert$ does not grow.

So the bound on the number of proof steps, which has the factor 3 instead of 2, also goes down.

The Reset Lemma is from [[3](#ref-3)]. The form given here, which also bounds the size of the new
witness, follows [[7](#ref-7)].

## Lengths of proof sequences

This section bounds the number of steps that are enough to prove a Shannon-flow inequality. Let
$n = \lvert V \rvert$.

| Inequality | Steps that are enough |
| --- | --- |
| integral, with witness $(\mathcal{M}, \mathcal{S})$ | $\lvert \mathcal{D} \rvert + \lvert \mathcal{M} \rvert + 3 \lvert \mathcal{S} \rvert$ |
| integral, in terms of $\mathcal{D}$ only | $\bigl(1 + 3 \binom{n+1}{2}\bigr) \lvert \mathcal{D} \rvert$ |
| one target $B$, with $\lvert X \rvert \le 1$ for every source term | $14 \lvert B \rvert k (n + 1)$ |
| integral, with weighted steps | $72 n^4 8^n (1 + \log_2 \lvert \mathcal{Z} \rvert)$ |
| general case: any inequality, with weighted steps | $576 n^5 64^n$ |

In the first two rows, the number of steps grows with the weights, since a source term occurs as
often as its weight says. In the other rows, the steps are weighted. In the third row,
$k = \lVert w \rVert_0$ is the number of source terms with nonzero weight. In the fourth row, the
number of steps grows only with the logarithm of the number of targets. In the last row, it does not
depend on the weights at all.

The rows are based on these papers:

- The first row follows [[7](#ref-7)]. An earlier version is in [[2](#ref-2)].
- The second row combines the first one with a bound on the size of a witness, which is inspired by
  [[2](#ref-2)].
- The third row is based on [[8](#ref-8)], which shows that $O(k^2 n^2 + k n^3)$ steps are enough
  when $V$ is the only target.
- The fourth row is based on the scaling algorithm in [[2](#ref-2)], which takes
  $O(n^3 2^{6n} 3^n \log N)$ steps for a common denominator $N$ of all weights.
- The last row is based on [[2](#ref-2)], which shows that $O(n^4 2^{7n} 3^n)$ steps are enough for
  one suitable inequality, chosen by an optimization problem.

### Integral inequalities

> **Theorem** (`IsIntegralShannonFlow.exists_short_proof`). Every integral Shannon-flow inequality
> in which $\emptyset$ is not a target has a proof sequence with at most
>
> $$\left(1 + 3 \binom{n+1}{2}\right) \lvert \mathcal{D} \rvert$$
>
> steps.

This combines two results stated above: the number of steps for a given witness, under
[Existence](#existence), and the bound on $\lvert \mathcal{M} \rvert + \lvert \mathcal{S} \rvert$,
under [The size of a witness](#the-size-of-a-witness).

### Routes

A *route* from a starting set $T$ of variables to a set $Z$ of variables is a list of source terms

$$h(Y_1 \mid X_1), \quad h(Y_2 \mid X_2), \quad \dots, \quad h(Y_q \mid X_q)$$

such that (`IsRoute`)

$$X_1 \subseteq T, \qquad X_{i+1} \subseteq T \cup X_i \cup Y_i \quad \text{for } 1 \le i \lt q,
\qquad Z \subseteq T \cup X_q \cup Y_q$$

One can visualize a route as a path from $T$ to $Z$, going up and down the Boolean algebra lattice,
where every up edge corresponds to a source term. So each source term can be used once its $X_i$ has
been reached, and the variables in $T$ stay available all along. The empty list, with $q = 0$, is a
route if $Z \subseteq T$.

For example, $h(AB), h(C \mid A)$ is a route from $\emptyset$ to $C$.

We say that unit weight can be *routed* from $T$ to $Z$ (`IsUnitRoutable`) if there are routes
$r_1, \dots, r_\ell$ from $T$ to $Z$ with weights $f_1, \dots, f_\ell \ge 0$ such that:

- The weights add up to one: $\sum_i f_i = 1$.
- No source term is used for more than its weight: for all $X$ and $Y$, the weights $f_i$ of the
  routes that use $h(Y \mid X)$ add up to at most $w_{Y \mid X}$.

If a route uses a source term several times, then its weight counts that many times.

> **Theorem** (`isUnitRoutable_of_card_le_one`). Let $w \ge 0$. Suppose that $\lvert X \rvert \le 1$
> for every source term with nonzero weight, and that
>
> $$h(B) \le \sum_{X, Y} w_{Y \mid X} h(Y \mid X)$$
>
> holds for every polymatroid. Then unit weight can be routed from any $T$ to every variable of $B$.

Let $k = \lVert w \rVert_0$ and
$p = \lvert \lbrace X \mid w_{Y \mid X} \ne 0 \text{ for some } Y \rbrace \rvert$.

> **Theorem** (`IsUnitRoutable.exists_few_routes`). If unit weight can be routed from $T$ to $Z$,
> then at most $k + 1$ routes are needed, and each of them uses at most $p$ source terms.

The number of routes comes from Carathéodory's theorem for cones (`exists_basic_solution`), applied
to the total weight and the use of each of the $k$ source terms. The routes are short because we can
skip the part between two source terms with the same $X$.

Routing weight to each variable separately is based on the network flows in [[8](#ref-8)].

### Following a route

For a set $S$, the $S$-lift of a term $h(Y \mid X)$ is $h(Y \mid S \cup X)$ (`CondTerm.lift`). For a
list $r$ of source terms, the bag $\mathcal{D}(r, S)$ of $S$-lifted terms consists of $h(S)$ and the
$S$-lifts of all source terms in $r$.

> **Lemma** (`IsRoute.exists_pass`). If $r$ is a route from $T$ to $Z$ that uses $q$ source terms,
> then there is a proof sequence of $5q$ steps converting $\mathcal{D}(r, T)$ to
> $\mathcal{D}(r, T \cup Z)$.

The proof sequence first follows the route from $T$ to $Z$, which uses up the $T$-lifts of the source
terms in $r$. It then goes through $r$ in reverse order and gets each source term back as a
$(T \cup Z)$-lift. The details are in the proof, in [RoutePass.lean](RoutePass.lean).

We start with $T = \emptyset$, where the $T$-lifts are the source terms themselves. After following a
route to $Z$, we have $h(T \cup Z)$ and the $(T \cup Z)$-lifts, so we can follow the next route from
$T \cup Z$.

In this way we can move from the inequality

$$h(B) \le h(T) + \sum_{X, Y} w_{Y \mid X} h(Y \mid T \cup X)$$

to the same inequality with $T \cup Z$ in place of $T$.

> **Lemma** (`le_add_sum_cond_union`). If the inequality with $T = \emptyset$ holds for every
> polymatroid, then so does the one for every other $T$.

The function $Z \mapsto h(Z \mid T)$ is again a polymatroid, the *contraction* of $h$ by $T$
(`contract`). Applying the inequality with $T = \emptyset$ to the contraction gives

$$h(B \mid T) \le \sum_{X, Y} w_{Y \mid X} h(Y \mid T \cup X)$$

Adding $h(T)$ to both sides proves the lemma, since $h(B) \le h(T \cup B) = h(T) + h(B \mid T)$.

Going forward along a route and then backward is the idea of the construction in [[8](#ref-8)].

### One target

Let $B \ne \emptyset$ be the only target, let $w \ge 0$ be real weights, and let $k$ and $p$ be as
above. Suppose that unit weight can be routed from $T$ to $Z$. Then one *round* moves from the
inequality for $T$ to the one for $T \cup Z$ (`IsUnitRoutable.exists_round`). It starts with $h(T)$
and the $T$-lifts of the source terms. It ends with $h(T \cup Z)$ and the $(T \cup Z)$-lifts, with
the same weights (`liftedWeights`). Each route is followed with its own weight, and submodularity
lifts the weight that no route uses.

Starting from $T = \emptyset$, we reach $B$ one variable at a time.

> **Theorem** (`exists_weightedProves_of_isUnitRoutable`). Let $t_1, \dots, t_m$ be a list that
> contains every variable of $B$, such that unit weight can be routed from
> $\lbrace t_1, \dots, t_{i-1} \rbrace$ to $t_i$ for every $i$. Then the inequality
>
> $$h(B) \le \sum_{X, Y} w_{Y \mid X} h(Y \mid X)$$
>
> has a weighted proof sequence with at most $14 m k p$ steps.

The list may contain variables outside $B$.

> **Corollary** (`exists_weightedProves_of_card_le_one`). Let $B \ne \emptyset$ and $w \ge 0$.
> Suppose that $\lvert X \rvert \le 1$ for every source term with nonzero weight, and that
>
> $$h(B) \le \sum_{X, Y} w_{Y \mid X} h(Y \mid X)$$
>
> holds for every polymatroid. Then this inequality has a weighted proof sequence with at most
>
> $$14 \lvert B \rvert k (n + 1)$$
>
> steps, where $k = \lVert w \rVert_0$ and $n = \lvert V \rvert$.

This is $O(k n^2)$, whatever the weights are. It follows from the theorem because every order of $B$
works, and $p \le n + 1$.

The proof reaches one variable at a time, as in [[8](#ref-8)]. It needs fewer steps because the
routes are fewer and shorter.

### Heavy terms

This section and the next two lead to the fourth row of the table, for integral Shannon-flow
inequalities. Let $(\mu, \sigma)$ be a witness of the inequality given by $\lambda$ and $w$, and fix
a threshold $\theta \ge 0$. A term is *heavy* if its weight is at least $\theta$. Let
$\mathcal{K}(\theta)$ be the collection of all sets $Z$ with a route from $\emptyset$ to $Z$ that
uses only heavy source terms (`IsHeavilyReachable`).

> **Lemma** (`exists_heavy_target_or_submodularity`). If
> $3 \cdot 4^n \cdot \theta \lt \lVert \lambda \rVert_1$, then at least one of these holds:
>
> - Some target $B \in \mathcal{K}(\theta)$ is heavy: $\lambda_B \ge \theta$.
> - Some $I, J \in \mathcal{K}(\theta)$ with $I \cup J \notin \mathcal{K}(\theta)$ have a heavy
>   submodularity term: $\sigma_{I,J} \ge \theta$.

For the proof, let $g(Z) = 0$ if $Z \in \mathcal{K}(\theta)$, and $g(Z) = 1$ otherwise. Recall
that the identity form holds for every set function that is $0$ at $\emptyset$, so we can replace
$h$ by $g$ in it. Only two kinds of terms then make the right-hand side larger:

- source terms $h(Y \mid X)$ with $X \in \mathcal{K}(\theta)$ and
  $X \cup Y \notin \mathcal{K}(\theta)$, which are never heavy, and
- submodularity terms of $I, J \in \mathcal{K}(\theta)$ with
  $I \cup J \notin \mathcal{K}(\theta)$.

If none of these submodularity terms is heavy, then the right-hand side is small. The left-hand side
is the total weight of the targets outside $\mathcal{K}(\theta)$, so this weight is small too. Since
$\lVert \lambda \rVert_1$ is large, some target in $\mathcal{K}(\theta)$ must be heavy.

The collection of reachable sets and the two cases of the lemma are from [[2](#ref-2)]. There, every
term with positive weight counts. The threshold is added here.

### The number of source terms

An integral Shannon-flow inequality may have many more source terms than its targets need.

> **Theorem** (`Balanced.exists_few_source_terms`). Take an integral Shannon-flow inequality with
> targets $\mathcal{Z}$ and source terms $\mathcal{D}$. Then some
> $\mathcal{D}' \subseteq \mathcal{D}$ with
>
> $$\lvert \mathcal{D}' \rvert \le n^2 \lvert \mathcal{Z} \rvert$$
>
> and the same targets $\mathcal{Z}$ also form an integral Shannon-flow inequality, with a new
> witness.

The proof first changes the identity form in two ways:

- *Conditioning on a variable.* If more than $\lvert \mathcal{Z} \rvert$ source terms $h(Y)$ contain
  a variable $v$, keep $\lvert \mathcal{Z} \rvert$ of them and condition the other source terms on
  $v$. So few source terms are unconditional.
- *Postponing monotonicity.* A monotonicity term that goes down from $Y$ to $X \ne \emptyset$ gives
  up $Y \setminus X$ early. Some other term uses $h(X)$, and it can use $h(Y)$ instead. Then
  $Y \setminus X$ is given up later. Repeating this, every monotonicity term goes down to
  $\emptyset$ (`Balanced.exists_postponed`).

Evaluating the new identity at $h(X) = \lvert X \rvert - n$ for $X \ne \emptyset$ gives the bound.
Both changes only condition source terms on larger sets and make targets larger, so the original
ones can be put back at the end.

Conditioning on a variable and postponing monotonicity are both from [[2](#ref-2)]. There, the weight
of the source terms after these changes is at most $n^3 \lVert \lambda \rVert_1$.

### Integral inequalities with weighted steps

> **Theorem** (`IsIntegralShannonFlow.exists_weightedProves`). Take an integral Shannon-flow
> inequality with source terms $\mathcal{D}$ and targets $\mathcal{Z}$, where $\emptyset$ is not a
> target. It has a weighted proof sequence with at most
>
> $$72 n^4 8^n \bigl( 1 + \log_2 \lvert \mathcal{Z} \rvert \bigr)$$
>
> steps, where the logarithm is rounded down.

The sequence repeats *pushes*. Fix a threshold $\theta$. A push follows a route of heavy source
terms, and every step has weight $\theta$:

| Part of the push | Steps |
| --- | --- |
| use $h(Y \mid X)$, when we hold $h(S)$ with $X \subseteq S$ | decompose $h(S)$ into $h(X) + h(S \mid X)$, then compose $h(X)$ with $h(Y \mid X)$ |
| reach a heavy target $B$ | decompose to get $h(B)$, and set it aside |
| reach $I$ with a heavy submodularity term of $I$ and $J$ | decompose $h(I)$ into $h(I \cap J) + h(I \mid I \cap J)$, then turn the second term into $h(I \mid J)$ |

Following a route loses nothing, so the witness stays the same (`IsRoute.exists_walk`). A push takes
at most $2 \cdot 2^n + 2$ steps and uses up $\theta$ targets or $\theta$ submodularity terms.

Pushes are grouped into phases. A phase first sets aside the source terms that are not needed, so
that the witness is small. It then pushes with

$$\theta = \left\lfloor \frac{\lvert \mathcal{Z} \rvert}{6 \cdot 4^n} \right\rfloor$$

until at most half of the targets are left. Once fewer than $6 \cdot 4^n$ targets are left, the
proof sequence from "Integral inequalities" above finishes the proof.

This is based on [[2](#ref-2)], which also pushes weight to targets and submodularity terms with a
threshold that is halved. There, maximum flows find the paths, and the number of steps is
$O(n^3 2^{6n} 3^n \log N)$ for a common denominator $N$ of all weights.

### The general case

> **Theorem** (`IsShannonFlowInequality.exists_short_weightedProves`). Every Shannon-flow inequality
> with $\lambda_\emptyset = 0$ has a weighted proof sequence with at most
>
> $$576 n^5 64^n$$
>
> steps.

The weights $\lambda$ and $w$ can be any nonnegative real numbers, not only rational ones.

> **Corollary** (`isShannonFlowInequality_iff_exists_short_weightedProves`). Let $\lambda, w \ge 0$
> be real with $\lVert \lambda \rVert_1 = 1$ and $\lambda_\emptyset = 0$. They give a Shannon-flow
> inequality if and only if it has a weighted proof sequence of this length.

Apart from source terms that are not needed, the proof writes the inequality as a combination of at
most $4 \cdot 4^n$ integral ones, each with at most $(2^n)!$ targets. The weights
$(\lambda, w, \mu, \sigma)$ solve a linear system with one equation for each subset of $V$. By
Cramer's rule, a multiple of a small integral solution can be subtracted from them until one more
weight is zero (`exists_nat_part`). This is repeated until no target is left. Each integral
inequality has a proof sequence from the section above, where
$\log_2 ((2^n)!) \le n 2^n$.

This is based on [[2](#ref-2)], which also bounds the common denominator by $(2^n)!$ with Cramer's
rule. The result there is a proof sequence of length $O(n^4 2^{7n} 3^n)$ for one suitable
inequality, chosen by an optimization problem. Here the bound holds for every inequality, because
the weights are first split into integral parts. Repeatedly subtracting a small solution is how
Carathéodory's theorem for cones is proved.

## Files

- [Basic.lean](Basic.lean): the definition, conditional values and conic combinations.
- [Instances.lean](Instances.lean): well-known polymatroids, including normal and modular ones.
- [Lattice.lean](Lattice.lean): rank functions of semimodular and distributive lattices.
- [ShannonInequality.lean](ShannonInequality.lean): Shannon inequalities.
- [Farkas.lean](Farkas.lean): Farkas' lemma and witnesses of Shannon inequalities.
- [ShannonFlow.lean](ShannonFlow.lean): Shannon-flow inequalities and flow balance.
- [RationalWitness.lean](RationalWitness.lean): rational weights for rational inequalities.
- [IntegralFlow.lean](IntegralFlow.lean): integral Shannon-flow inequalities.
- [ProofSequence.lean](ProofSequence.lean): proof steps and proof sequences.
- [IdentityForm.lean](IdentityForm.lean): integral inequalities as identities between bags.
- [ProofSequenceExistence.lean](ProofSequenceExistence.lean): integral Shannon-flow inequalities
  are the ones with a proof sequence.
- [WeightedProofSequence.lean](WeightedProofSequence.lean): proof sequences with weighted steps.
- [Route.lean](Route.lean): routes through source terms, and why few short routes exist.
- [RoutePass.lean](RoutePass.lean): the proof sequence that follows a route.
- [ShortProofSequence.lean](ShortProofSequence.lean): short proof sequences for one target.
- [HeavyTerm.lean](HeavyTerm.lean): heavy targets and submodularity terms that can be reached.
- [SourceSize.lean](SourceSize.lean): how many source terms are needed.
- [ScalingProofSequence.lean](ScalingProofSequence.lean): short proof sequences for integral
  inequalities.
- [GeneralProofSequence.lean](GeneralProofSequence.lean): short proof sequences for all Shannon-flow
  inequalities.
- [IntegralSolution.lean](IntegralSolution.lean): small integral solutions of linear systems.
- [WitnessSize.lean](WitnessSize.lean): the size of a witness and the common denominator.
- [Reset.lean](Reset.lean): the Reset Lemma.
- [Shearer.lean](Shearer.lean): Shearer's lemma.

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
7. <a id="ref-7"></a>M. Abo Khamis, H. Q. Ngo, and D. Suciu. PANDAExpress: A simpler and faster
   PANDA algorithm. 2025. [arXiv:2512.10217](https://arxiv.org/abs/2512.10217).
8. <a id="ref-8"></a>S. Im, B. Moseley, H. Q. Ngo, and K. Pruhs. Efficient algorithms for
   cardinality estimation and conjunctive query evaluation with simple degree constraints.
   *Proceedings of the ACM on Management of Data*, 3(2), 2025.
   [arXiv:2504.02770](https://arxiv.org/abs/2504.02770).
