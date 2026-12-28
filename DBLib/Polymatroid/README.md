# Polymatroids

Polymatroids underlie the output size bounds used in query optimization. This directory defines
them, gives standard examples, and relates the main classes. Nothing here mentions databases.

The Lean files are authoritative. This page is a summary in conventional notation. Names such as
[`cond`](Basic.lean#L106) are short for [`Polymatroid.cond`](Basic.lean#L106). The main results are
set off as theorems, lemmas and
corollaries, with their Lean names linked to the declarations. Numbers in brackets point to the
[references](#references) that a result is based on.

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
| $h(Y \mid \emptyset) = h(Y)$ | [`cond_empty`](Basic.lean#L109) |
| $h(Y \mid X) \ge 0$ | [`cond_nonneg`](Basic.lean#L113) |
| $h(X) + h(Y \mid X) = h(X \cup Y)$ | [`composition`](Basic.lean#L117) |
| $h(Y \mid Z) \le h(Y \mid X)$ if $X \subseteq Z$ | [`cond_anti_mono`](Basic.lean#L124) |
| $h(Y \mid X) \le h(Y)$ | [`cond_le`](Basic.lean#L136) |

### Examples

Each of these is a polymatroid. Here $W$ is a finite subset of $V$, $i \in V$ is a variable,
and the weights $w_i$ are nonnegative.

| Name | Value at $X$ | Lean name |
| --- | --- | --- |
| Zero | $0$ | [`0`](Basic.lean#L85) |
| Step function $s_W$ | $0$ if $X \subseteq W$, otherwise $1$ | [`step W`](Instances.lean#L63) |
| Hitting function $t_W$ | $1$ if $X \cap W \ne \emptyset$, otherwise $0$ | [`hitting W`](Instances.lean#L229) |
| Dirac $\delta_i$ | $1$ if $i \in X$, otherwise $0$ | [`dirac i`](Instances.lean#L152) |
| Modular | $\sum_{i \in X} w_i$ | [`modular w hw`](Instances.lean#L134) |
| Uniform | $\min(\lvert X \rvert, k)$ | [`uniform k`](Instances.lean#L332) |

When $V$ is finite, $t_W = s_{V \setminus W}$. The Dirac polymatroid $\delta_i$ is the hitting
function of the set containing only $i$.

A *conic combination* is a finite sum $\sum_j c_j h_j$ with coefficients $c_j \ge 0$. A conic
combination of polymatroids is a polymatroid ([`conic`](Basic.lean#L170)).

### Normal and modular polymatroids

A polymatroid is *normal* if it is a conic combination of step functions, and *modular* if it has
the form $h(X) = \sum_{i \in X} w_i$ with every $w_i \ge 0$. Step functions and normal polymatroids
are studied in [[1](#ref-1)].

> **Theorem 1.** Let $V$ be finite.
>
> - The modular polymatroids are the conic combinations of Dirac polymatroids
>    ([`isModular_iff`](Instances.lean#L183)).
> - The normal polymatroids are the conic combinations of hitting functions
>   ([`isNormal_iff_hitting`](Instances.lean#L313)).
> - Every modular polymatroid is normal ([`IsModular.isNormal`](Instances.lean#L209)).
> - If $\lvert V \rvert \ge 2$, some normal polymatroid is not modular, for example $s_\emptyset$
>   ([`exists_isNormal_not_isModular`](Instances.lean#L385)).
> - If $\lvert V \rvert \ge 3$, some polymatroid is not normal, for example
>   $\min(\lvert X \rvert, 2)$ ([`exists_not_isNormal`](Instances.lean#L368)).

> **Theorem 2** ([`IsNormal.union_add_union_add_union_le`](Instances.lean#L351)).
> Every normal polymatroid satisfies the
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

> **Theorem 3** ([`ofLattice`](Lattice.lean#L105)).
> The composition $r \circ F$, which maps $X$ to $r(F(X))$, is a
> polymatroid on $V$.

#### Semimodular lattices

The lattice $L$ is *(upper) semimodular* if, whenever $a$ covers $a \wedge b$, the join
$a \vee b$ covers $b$. Here $x$ covers $y$ if $y \lt x$ with nothing strictly between them.
Modular, distributive and geometric lattices are all semimodular.

> **Theorem 4** ([`latticeRank`](Lattice.lean#L121)).
> If $L$ is semimodular and $r$ is its rank function, with values in
> $\mathbb{N}$, then $r \circ F$ is a polymatroid on $V$.

This is a special case of Theorem 3, because the rank function of a semimodular lattice
is submodular [[6](#ref-6)] ([`grade_sup_add_grade_inf_le`](Lattice.lean#L85)).

#### Distributive lattices

> **Theorem 5** ([`isNormal_latticeRank`](Lattice.lean#L204)).
> If $L$ is distributive, $r$ is its rank function and $V$ is
> finite, then $r \circ F$ is a normal polymatroid.

For example, if each $f(i)$ is a finite set, then the polymatroid that maps $X$ to
$\lvert \bigcup_{i \in X} f(i) \rvert$ is normal. Normal polymatroids on lattices, including
distributive ones, are studied in [[1](#ref-1)].

## Shannon inequalities

Let $V$ be finite. A linear inequality $\sum_{X \subseteq V} a_X h(X) \ge 0$ is a *Shannon
inequality* if it holds for every polymatroid $h$ on $V$
([`IsShannonInequality`](ShannonInequality.lean#L39)). The basic ones are

- *monotonicity*: $h(Y) \ge h(X)$ for $X \subsetneq Y$, and
- *submodularity*: $h(X) + h(Y) \ge h(X \cup Y) + h(X \cap Y)$ for $X \perp Y$, which means that
  neither set contains the other.

Every conic combination of Shannon inequalities is a Shannon inequality
([`IsShannonInequality.conic`](ShannonInequality.lean#L65)).

> **Theorem 6** ([`isShannonInequality_iff_exists_witness`](Farkas.lean#L265)).
> An inequality is a Shannon inequality if
> and only if it is a conic combination of monotonicity and submodularity inequalities.

The weights are called a *witness*. This characterization is from [[3](#ref-3)]. It follows from
Farkas' lemma [[5](#ref-5)] ([`farkas`](Farkas.lean#L60)), which is proved here over any ordered
field. If the
coefficients $a_X$ are rational, then the weights can be chosen rational
([`isShannonInequality_iff_exists_rat_witness`](RationalWitness.lean#L77)).

### Shannon-flow inequalities

A *Shannon-flow inequality* is a Shannon inequality of the form

$$\sum_{Z} \lambda_Z h(Z) \le \sum_{X, Y} w_{Y \mid X} h(Y \mid X)$$

with weights $\lambda, w \ge 0$ and $\lVert \lambda \rVert_1 = \sum_Z \lambda_Z = 1$
([`IsShannonFlowInequality`](ShannonFlow.lean#L56)). We call the terms $h(Y \mid X)$ on the right
*source terms*
and the terms $h(Z)$ on the left *target terms*, or simply *targets*.

These inequalities, and the view of their witnesses as flows, are from [[2](#ref-2)].
Each term moves weight between subsets of $V$:

| Term | Weight | Takes from | Gives to |
| --- | --- | --- | --- |
| conditional term $h(Y \mid X)$ | $w_{Y \mid X}$ | $X$ | $X \cup Y$ |
| monotonicity $h(Y) \ge h(X)$, for $X \subsetneq Y$ | $\mu_{X,Y}$ | $Y$ | $X$ |
| submodularity of $X$ and $Y$, for $X \perp Y$ | $\sigma_{X,Y}$ | $X$ and $Y$ | $X \cup Y$ and $X \cap Y$ |

There are weights $\mu_{X,Y}$ only for $X \subsetneq Y$, and weights $\sigma_{X,Y}$ only for
$X \perp Y$ ([`IsWitnessWeights`](Farkas.lean#L159)). Let $\mathrm{excess}(Z)$ be the weight that
$Z$ receives minus the
weight that it gives away ([`ShannonFlow.excess`](ShannonFlow.lean#L82)).

> **Theorem 7** ([`isShannonFlowInequality_iff_excess_eq`](ShannonFlow.lean#L247)).
> Let $\lambda, w \ge 0$ with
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

> **Theorem 8** ([`isShannonFlowInequality_iff_exists_identity`](ShannonFlow.lean#L265)).
> Let $\lambda, w \ge 0$ with
> $\lVert \lambda \rVert_1 = 1$. They give a Shannon-flow inequality if and only if, for some
> $\mu, \sigma \ge 0$, the identity holds for *every* set function $h$ with $h(\emptyset) = 0$, not
> only for polymatroids.

The weights $\mu$ and $\sigma$ for which the identity holds are exactly the witnesses
([`ShannonFlow.excess_eq_iff`](ShannonFlow.lean#L185)). The identity form is from [[3](#ref-3)].

One direction is easy to see: for a polymatroid, the last two sums are nonnegative, and dropping
them gives the inequality. The proofs below work with this identity: they evaluate it at suitable
functions $h$, or rewrite it term by term.

In the balance equations, asking only for $\mathrm{excess}(Z) \ge \lambda_Z$ is equivalent
([`isShannonFlowInequality_iff_le_excess`](ShannonFlow.lean#L282)).

> **Corollary** ([`isShannonFlowInequality_single_iff_le_excess`](ShannonFlow.lean#L302)).
> Let $V \ne \emptyset$ be the only
> target, so that $\lambda_V = 1$ and every other $\lambda_Z$ is zero. Then the inequality holds for
> every polymatroid if and only if there are $\mu, \sigma \ge 0$ with $\mathrm{excess}(V) \ge 1$ and
> $\mathrm{excess}(Z) \ge 0$ for every other nonempty $Z$.

The empty set is left out because the excesses of all sets add up to zero
([`ShannonFlow.sum_excess`](ShannonFlow.lean#L132)).

> **Theorem 9** ([`isShannonFlowInequality_iff_exists_rat_excess_eq`](RationalWitness.lean#L104)).
> If $\lambda$ and $w$ are
> rational, then $\mu$ and $\sigma$ can be chosen rational.

### Shearer's lemma

Shearer's lemma [[4](#ref-4)] is a special case of the excess characterization above: $V$ is the
only target, with unit weight, and every term on the right is unconditional. The weights $w \ge 0$
are a *fractional edge cover* if $\sum_{F \ni v} w_F \ge 1$ for every $v \in V$.

> **Theorem 10** ([`shearer`](Shearer.lean#L191)).
> Let $w \ge 0$. The inequality
>
> $$h(V) \le \sum_F w_F h(F)$$
>
> holds for every polymatroid if and only if $w$ is a fractional edge cover.

The proof shows that weights $\mu, \sigma \ge 0$ with $\mathrm{excess}(V) \ge 1$ and
$\mathrm{excess}(Z) \ge 0$ for every other nonempty $Z$ exist if and only if $w$ is a fractional
edge cover.

> **Corollary** ([`shearer_of_le_card`](Shearer.lean#L213)).
> If every variable lies in at least $k$ of the sets
> $F_1, \dots, F_n$, then $k \cdot h(V) \le \sum_i h(F_i)$ for every polymatroid $h$.

This is the classical form.

### Integral Shannon-flow inequalities

In the integral form, all weights $\lambda, w, \mu, \sigma$ are natural numbers with
$\mathrm{excess}(Z) = \lambda_Z$ for every nonempty $Z$, and there is at least one target
([`IsIntegralShannonFlow`](IntegralFlow.lean#L53)). This form is from [[3](#ref-3), [7](#ref-7)].
The weight of a term says
how often it occurs. The weights therefore describe four bags, in which a term can occur more than
once:

| Bag | Members | Occurrences |
| --- | --- | --- |
| $\mathcal{Z}$ | target terms $h(Z)$ | $\lambda_Z$ |
| $\mathcal{D}$ | source terms $h(Y \mid X)$ | $w_{Y \mid X}$ |
| $\mathcal{M}$ | monotonicity terms, with $X \subsetneq Y$ | $\mu_{X,Y}$ |
| $\mathcal{S}$ | submodularity terms, with $X \perp Y$ | $\sigma_{X,Y}$ |

We write $\lvert \mathcal{Z} \rvert$ for the number of members of $\mathcal{Z}$, counted with
repetition, and similarly for the other bags.

With bags, the identity form reads

$$\sum_{Z \in \mathcal{Z}} h(Z) = \sum_{(Y \mid X) \in \mathcal{D}} h(Y \mid X) -
\sum_{(X, Y) \in \mathcal{M}} \bigl( h(Y) - h(X) \bigr) -
\sum_{(X, Y) \in \mathcal{S}} \bigl( h(X) + h(Y) - h(X \cup Y) - h(X \cap Y) \bigr)$$

for every set function $h$ with $h(\emptyset) = 0$ ([`Balanced`](IdentityForm.lean#L76)).

The witness of the inequality is now the pair of bags $(\mathcal{M}, \mathcal{S})$. One inequality
can have several witnesses, so an integral inequality is always given together with a specific one.
The size of the witness matters below, where it bounds the length of a proof sequence.

> **Theorem 11** ([`isShannonFlowInequality_iff_exists_integral`](IntegralFlow.lean#L131)).
> Let $\lambda, w \ge 0$ be rational
> with $\lVert \lambda \rVert_1 = 1$. They give a Shannon-flow inequality if and only if, for some
> integer $N \ge 1$, the weights $N\lambda$ and $Nw$ have an integral form.

Here $N$ is a common denominator of $\lambda$, $w$ and a rational witness $(\mu, \sigma)$ together.
It equals $\sum_Z N\lambda_Z$, which is the size $\lvert \mathcal{Z} \rvert$ of the bag of targets
in the integral form ([`sum_targets_eq`](IntegralFlow.lean#L119)).

### The size of a witness

Let $n = \lvert V \rvert$.

> **Theorem 12** ([`ShannonFlow.sum_witness_le`](WitnessSize.lean#L119)).
> Every witness $(\mu, \sigma)$ of a Shannon-flow
> inequality satisfies
>
> $$\lVert \mu \rVert_1 + \lVert \sigma \rVert_1 \le \binom{n+1}{2} \lVert w \rVert_1$$

> **Theorem 13** ([`IsIntegralShannonFlow.sum_witness_le`](WitnessSize.lean#L157)).
> Every witness $(\mathcal{M}, \mathcal{S})$
> of an integral Shannon-flow inequality satisfies
>
> $$\lvert \mathcal{M} \rvert + \lvert \mathcal{S} \rvert
> \le \binom{n+1}{2} \lvert \mathcal{D} \rvert$$

The proof evaluates the identity form at one set function that is quadratic in $\lvert X \rvert$.
This is inspired by [[2](#ref-2)], which uses $\lvert X \rvert^2$ to bound the witness in terms of
$\lVert \lambda \rVert_1$, after changing the inequality.

It remains to bound the integer $N$ that turns a rational inequality into an integral one.

> **Theorem 14** ([`IsShannonFlowInequality.exists_small_integral`](WitnessSize.lean#L225)).
> Let $N_0$ be a common denominator
> of the rational weights $\lambda$ and $w$ of a Shannon-flow inequality. Then there is an integral
> form with
>
> $$N \le N_0 \cdot (2^n - 1)!$$
>
> whose witness has at most $2^n - 1$ nonzero weights and satisfies the bound above.

In particular, $\log_2 N \le \log_2 N_0 + n 2^n$. A similar bound, with the same argument, is in
[[2](#ref-2)]. The theorem follows from a lemma about linear systems.

> **Lemma** ([`exists_nat_solution`](IntegralSolution.lean#L304)).
> Let $A$ be a matrix with $m$ rows and entries $-1$, $0$ or $1$,
> and let $b$ be an integral vector. If $Ax = b$ has a solution $x \ge 0$, then for some integer $d$
> with $1 \le d \le m!$, the system $Ay = d b$ has a solution $y$ in natural numbers with at most
> $m$ nonzero entries.

The proof has three steps.

1. There is a solution $z \ge 0$ of $Az = b$ for which the columns of $A$ with nonzero weight are
   linearly independent ([`exists_basic_solution`](IntegralSolution.lean#L61)). This is
   Carathéodory's theorem for cones.
2. Such a solution has at most $m$ nonzero entries
   ([`card_support_le_of_linearIndepOn`](IntegralSolution.lean#L122)).
3. By Cramer's rule, $d z$ is integral for some integer $d$ with $1 \le d \le m!$
   ([`exists_integral_multiple`](IntegralSolution.lean#L252)). Take $y = d z$.

The factor $d$ is needed. For example, $3 x_1 + 2 x_2 = 1$ has a solution $x \ge 0$, but none in
natural numbers. Here $m! = 1$, so the bound on $d$ also needs the assumption on the entries of $A$.

To bound $N$, apply the lemma to the balance equations multiplied by $N_0$. There is one equation
for each nonempty subset of $V$, so $m = 2^n - 1$, and the unknowns are the weights of the witness.

## Proof sequences

### Proof steps

A *proof sequence* ([`IsProofSequence`](ProofSequence.lean#L116)) rewrites a bag of terms
$h(Y \mid X)$ by the following
steps ([`ProofStep`](ProofSequence.lean#L61)). No step increases the total value. Proof sequences
with these steps are from
[[2](#ref-2)].

| Step | Replaces | By |
| --- | --- | --- |
| decomposition | $h(X \cup Y)$ | $h(X) + h(Y \mid X)$ |
| composition | $h(X) + h(Y \mid X)$ | $h(X \cup Y)$ |
| monotonicity | $h(X \cup Y)$ | $h(X)$ |
| submodularity | $h(Y \mid X)$ | $h(Y \mid X \cup Z)$ |

It proves a Shannon-flow inequality when it turns the bag of source terms into a bag that contains
every target ([`Proves`](ProofSequence.lean#L127)). The inequality then holds for every polymatroid
([`Proves.sum_le`](ProofSequence.lean#L149)).

### Existence

> **Theorem 15**
> ([`exists_isIntegralShannonFlow_iff_exists_proves`](ProofSequenceExistence.lean#L350)).
> Let $\mathcal{D}$ be a bag of
> source terms and $\mathcal{Z}$ a nonempty bag of nonempty targets. There is a proof sequence
> converting $\mathcal{D}$ to a bag that contains $\mathcal{Z}$ if and only if $\mathcal{D}$ and
> $\mathcal{Z}$ form an integral Shannon-flow inequality for some witness
> $(\mathcal{M}, \mathcal{S})$.

> **Theorem 16** ([`IsIntegralShannonFlow.exists_proves`](ProofSequenceExistence.lean#L324)).
> Every integral Shannon-flow inequality with
> source terms $\mathcal{D}$ and witness $(\mathcal{M}, \mathcal{S})$, in which $\emptyset$ is not a
> target, has a proof sequence with at most
>
> $$\lvert \mathcal{D} \rvert + \lvert \mathcal{M} \rvert + 3 \lvert \mathcal{S} \rvert$$
>
> steps.

The theorems and their proof follow [[7](#ref-7)]. An earlier version is in [[2](#ref-2)]. The steps
are found in rounds.

> **Lemma** ([`IsIntegralShannonFlow.exists_round`](ProofSequenceExistence.lean#L298)).
> Let $\mathcal{D}$ and $\mathcal{Z}$ form an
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
$W \ne \emptyset$ ([`Balanced.exists_unconditional`](IdentityForm.lean#L97)).

The round picks such a source term $h(W)$. It is not a target, since it would have been set aside.
So some other term of the identity must cancel $h(W)$ ([`Balanced.cancel`](IdentityForm.lean#L150)),
and that term determines
the steps:

| Cancelling term | Steps |
| --- | --- |
| source term $h(Y \mid W)$ | compose it with $h(W)$ to get $h(W \cup Y)$ |
| monotonicity from $W$ down to $X$ | replace $h(W)$ by $h(X)$ |
| submodularity of $W$ and $J$ | decompose $h(W)$ into $h(W \cap J) + h(W \mid W \cap J)$, then turn the second term into $h(W \mid J)$ |

> **Corollary** ([`isShannonFlowInequality_iff_exists_proves`](ProofSequenceExistence.lean#L368)).
> Let $\lambda, w \ge 0$ be rational
> with $\lVert \lambda \rVert_1 = 1$ and $\lambda_\emptyset = 0$. They give a Shannon-flow
> inequality if and only if some positive integer multiple of it has a proof sequence.

### Weighted proof sequences

A weighted proof sequence ([`IsWeightedProofSequence`](WeightedProofSequence.lean#L77)) works with
the weights $w_{Y \mid X}$
directly, instead of with bags. A weighted step is one of the four proof steps together with a real
number $c \ge 0$. It takes weight $c$ from each term that it replaces, and gives weight $c$ to each
new term. The terms that it replaces must have enough weight, so no weight becomes negative. This is
how proof sequences are defined in [[2](#ref-2)].

The steps prove a Shannon-flow inequality when they turn $w$ into weights that give at least
$\lambda_Z$ to every target $h(Z)$ ([`WeightedProves`](WeightedProofSequence.lean#L89)). The
inequality then holds for every
polymatroid ([`WeightedProves.sum_le`](WeightedProofSequence.lean#L140)).

- Multiplying the weight of every step by $c \ge 0$ proves $c$ times the inequality
  ([`WeightedProves.scale`](WeightedProofSequence.lean#L222)).
- Running the steps for two inequalities one after the other proves their sum
  ([`WeightedProves.add`](WeightedProofSequence.lean#L231)).
- A proof sequence on bags is a weighted one in which every step has unit weight
  ([`Proves.weightedProves`](WeightedProofSequence.lean#L266)).

> **Corollary**
> ([`isShannonFlowInequality_iff_exists_weightedProves`](WeightedProofSequence.lean#L282)).
> Let $\lambda, w \ge 0$ be
> rational with $\lVert \lambda \rVert_1 = 1$ and $\lambda_\emptyset = 0$. They give a Shannon-flow
> inequality if and only if it has a weighted proof sequence.

### The Reset Lemma

> **Reset Lemma** ([`IsIntegralShannonFlow.reset`](Reset.lean#L131)).
> Take an integral Shannon-flow inequality with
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

Let $n = \lvert V \rvert$ and $k = \lVert w \rVert_0$. All targets are nonempty.
We show three upper bounds summarized in the table below.
The first row counts ordinary steps on bags. The other rows count weighted steps.

| Inequality | Upper bound on proof sequence length |
| --- | --- |
| integral, with witness $(\mathcal{M}, \mathcal{S})$ | $\lvert \mathcal{D} \rvert + \lvert \mathcal{M} \rvert + 3 \lvert \mathcal{S} \rvert$ |
| one target $B$, with $\lvert X \rvert \le 1$ for every source term | $13 \lvert B \rvert k$ |
| general | $O(n^2 4^n)$ |

The first row follows from [`IsIntegralShannonFlow.exists_proves`](ProofSequenceExistence.lean#L324)
in the [Existence](#existence) section.
The second row improves on an argument in [[2](#ref-2)]. The third bound is new.
We also give a [lower bound](#a-lower-bound) of $\Omega(3^n)$ for the general case.

### One target and simple source terms

Source terms $h(Y \mid X)$ with $\lvert X \rvert \le 1$ are called *simple source terms*.

> **Theorem 17**
> ([`exists_weightedProves_of_single_target_simple_source_terms`](ShortProofSequence.lean#L462)).
> Suppose $w \ge 0$, $B \ne \emptyset$,
> and $\lvert X \rvert \le 1$ whenever $w_{Y \mid X} > 0$. If
>
> $$h(B) \le \sum_{X,Y} w_{Y \mid X} h(Y \mid X)$$
>
> holds for every polymatroid, it has a weighted proof sequence of length at most
> $13 \lvert B \rvert k = O(kn)$.

For each $T \subseteq V$, define the weighted sum ([`liftedWeights`](ShortProofSequence.lean#L99))

$$\mathcal{D}_T = h(T) + \sum_{X,Y} w_{Y \mid X}\,h(Y \mid T \cup X).$$

Since $h(\emptyset)=0$, the right-hand side of the input inequality equals
$\mathcal{D}_\emptyset$.

As in [[8](#ref-8)], we add one variable at a time. For any $t\in B\setminus T$,
the inductive step is to give a weighted proof sequence of at most $11k$ steps proving

$$\mathcal{D}_T \ge \mathcal{D}_{T'}, \qquad T'=T\cup\{t\}.$$

Each round produces $h(T')$ with unit weight and lifts each source term
$h(Y \mid T \cup X)$ to $h(Y \mid T \cup \{t\} \cup X)$ without changing its weight.
Thus the output of one round is exactly the input to the next.

Intuitively, each inductive step pushes one unit of flow from $h(T)$ to $h(T\cup\{t\})$
along edges $h(Y\mid T\cup X)$ with capacities $w_{Y\mid X}$. After the push, the lifted
edges $h(Y\mid T\cup\{t\}\cup X)$ have the same capacities.

Choose any ordering $t_1,\ldots,t_m$ of $B$ and let $T_i=\{t_1,\ldots,t_i\}$.
Then $T_0=\emptyset$ and $T_m=B$. Concatenating the $m=\lvert B\rvert$ rounds gives

$$\mathcal{D}_\emptyset \ge \mathcal{D}_{T_1} \ge \cdots \ge
\mathcal{D}_B \ge h(B).$$

#### Routes

A *route* from $T$ to $Z$ is a list of source terms ([`IsRoute`](Route.lean#L60))

$$h(Y_1 \mid X_1),\quad \dots,\quad h(Y_q \mid X_q)$$

such that

$$X_1 \subseteq T,\qquad X_{i+1} \subseteq T \cup X_i \cup Y_i
\quad (1 \le i < q),\qquad Z \subseteq T \cup X_q \cup Y_q.$$

The first term needs only variables in $T$. After using term $i$, we can use any
next term whose condition lies in $T \cup X_i \cup Y_i$. The empty list is a route
exactly when $Z \subseteq T$.

For example, $h(AB), h(C \mid A)$ is a route from $\emptyset$ to $C$.
The first term gives $AB$, which contains the $A$ needed by the second term.
The second term then gives $AC$, which contains $C$.

The route lists the original source terms. In the round starting at $T$, each occurrence
of $h(Y\mid X)$ uses the **lifted edge** $h(Y\mid T\cup X)$ in $\mathcal{D}_T$.
We keep these edges indexed by $(X,Y)$ so that each retains its capacity $w_{Y\mid X}$
even when two lifts coincide.

We say that we can route *one unit* from $T$ to $Z$ ([`IsUnitRoutable`](Route.lean#L70)) if we can
assign nonnegative
weights to finitely many such routes so that their weights sum to one and the total flow
on each lifted edge is at most its capacity. If a route of weight $f$ uses an edge $m$
times, it counts $mf$ toward that edge's capacity.

> **Lemma 1. Routing** ([`isUnitRoutable_of_card_le_one`](Route.lean#L274)).
> Assume the hypotheses of Theorem 17.
> Let $T\subsetneq B$ and suppose, by induction, that we have a weighted proof sequence
> transforming $\mathcal{D}_\emptyset$ into $\mathcal{D}_T$ in at most $11k\lvert T\rvert$
> steps. Then for any $t\in B\setminus T$, we can route one unit from $T$ to $\{t\}$
> using the lifted edges $h(Y\mid T\cup X)$ of $\mathcal{D}_T$, each with capacity
> $w_{Y\mid X}$.

#### Sharing steps among routes

Fix $T$ and $t\in B\setminus T$, and let $T'=T\cup\{t\}$. Lemma 1 gives us routes
of total weight one. Each route of length $q$ gives a proof sequence of $5q$ steps
([`IsRoute.exists_pass`](RoutePass.lean#L70)). But Lemma 1 tells us neither how many routes we need
nor how
long they are. So running a separate proof sequence for each route gives us no bound
yet on the total number of steps.

Lemma 2 lets us bound the number of distinct transition edges used by all the routes
together. We can then perform the proof steps for each such edge just once, with
weight equal to the total flow through it.

> **Lemma 2. Sparse flow** ([`IsUnitRoutable.exists_sparse_flow`](SparseRoute.lean#L347)).
> We can route one unit
> of flow from $T$ to $T'$ using at most $2k$ distinct transition edges in total.
> These edges form an acyclic directed graph. The total flow using each lifted edge
> $h(Y\mid T\cup X)$ is at most its capacity $w_{Y\mid X}$.

Here a *transition edge* records which lifted edge a route uses and where it sends
the flow next. If the route uses $h(Y\mid A)$ with $A=T\cup X$, the transition is

$$A \xrightarrow{h(Y\mid A)} D, \qquad T\subseteq D\subseteq A\cup Y,$$

where $D$ is the conditioning set of the next lifted edge, or $T'$ at the end of the
route. All transitions using the same lifted edge share its capacity.

To see why $2k$ suffices, first add up the flow on each transition, counting repeated
uses. Write $x_{X,Y,D}$ for the resulting flow from $T\cup X$ to $D$ using the lifted
edge indexed by $(X,Y)$. Set $x_{X,Y,D}=0$ for every triple $(X,Y,D)$ that no route uses.

We seek new nonnegative flows $y_{X,Y,D}$ satisfying two families of linear equations.
We keep every zero entry of $x$ at zero, so only transitions with positive flow in $x$
need to be considered.

- **Use of each lifted edge.** For each of the $k$ pairs $(X,Y)$ with $w_{Y\mid X}>0$,
  require $\sum_D y_{X,Y,D}=\sum_D x_{X,Y,D}$. The right-hand side is at most
  $w_{Y\mid X}$.
- **Flow balance.** The outgoing flow minus the incoming flow must be $1$ at $T$,
  $-1$ at $T'$ and zero elsewhere. Every positive transition starts at some $T\cup X$,
  and only $T'$ can receive flow without sending any on. We therefore need equations
  only for the at most $k$ distinct sets $T\cup X$ other than $T'$. The balance at
  $T'$ follows because all balances sum to zero.

The original flow $y=x$ is a solution. By **Carathéodory’s theorem for cones**
([`exists_basic_solution`](IntegralSolution.lean#L61)), we can choose a solution whose positive
entries correspond
to linearly independent columns. With at most $2k$ rows, there are at most $2k$ such
entries. Finally, cancelling cycles preserves the balances and can only decrease the
use of each lifted edge.

> **Lemma 3. One round** ([`IsUnitRoutable.exists_round`](ShortProofSequence.lean#L276)).
> At most $11k$ weighted steps
> transform $\mathcal{D}_T$ into $\mathcal{D}_{T'}$.

Pushing one unit of flow from $T$ to $T'$ gives us $h(T')$. But we also need every
term $h(Y\mid T'\cup X)$ with its full weight $w_{Y\mid X}$, even if the flow used
up all of $h(Y\mid T\cup X)$. The key is to save the residual term from each
decomposition and use it on the way back.

**Forward pass.** Run the transitions in topological order, so all the flow entering
$A$ has arrived before we send any of it on. Consider a transition from $A=T\cup X$
to $D$ carrying flow $c$. Perform both steps below with weight $c$.

$$h(A)+h(Y\mid A) \longrightarrow h(A\cup Y) \longrightarrow h(D)+h(A\cup Y\mid D)$$

We pass $h(D)$ on to the next transitions and set aside the residual $h(A\cup Y\mid D)$.
At the end of the forward pass we have one unit of $h(T')$ and all the residuals.

**Backward pass.** Write $U'=U\cup\{t\}$. Visit the transitions in reverse order.
Wherever we sent $h(D)$ forward, we now get $h(D')$ back. This starts at the
destination $D=T'$, where $D'=D$. Condition the saved residual on $t$, compose it
with $h(D')$, and decompose the result at $A'$. All three steps have weight $c$.

$$h(D')+h(A\cup Y\mid D) \longrightarrow h(D')+h(A\cup Y\mid D')
\longrightarrow h(A'\cup Y) \longrightarrow h(A')+h(Y\mid A')$$

Thus $h(A')$ carries weight $c$ back to the preceding transitions, while we keep
weight $c$ of the new lifted term $h(Y\mid A')=h(Y\mid T'\cup X)$.
The backward pass retraces the flow to its starting set $T$, but keeps $t$ at every
step, so the unit that returns to $T$ is $h(T\cup\{t\})=h(T')$.

We used five steps per transition and at most one submodularity step per lifted edge
for any unused weight, for a total of at most $5(2k)+k=11k$ steps.

After $\lvert B\rvert$ rounds, $\mathcal{D}_B$ contains $h(B)$ with unit weight.
The rounds take at most $11\lvert B\rvert k$ steps in total. The Lean proof uses at most
$2\lvert B\rvert k$ additional steps to make $h(\emptyset)$ explicit in the base case,
giving the stated bound of $13\lvert B\rvert k$.

### General inequalities

In the general case, we first write the given Shannon-flow inequality as a finite
conic combination of [integral Shannon-flow inequalities](#integral-shannon-flow-inequalities).
For each integral inequality in this combination, we construct a proof in at most
$R=O(n^2 2^n)$ *rounds*. As in the proof above, each round transforms one weighted
sum of terms $\mathcal{D}^i$ into the next, $\mathcal{D}^{i+1}$. These intermediate
sums play the same role as $\mathcal{D}_T$ did for a single target.

We then superimpose the proofs. We pad the shorter proofs with empty rounds, scale
each proof by its coefficient in the conic combination, and add the corresponding
rounds. The resulting proof of the original inequality has **as many rounds as the
longest individual proof** of an integral inequality from the collection. Consequently,
we need no bound on the number of integral inequalities in the combination, as long as
it is finite.

We now know how many rounds suffice, but a single round may contain many weighted
proof steps. Finally, we sparsify the entire sequence of rounds to bound the total
number of weighted proof steps by $O(n^2 4^n)$.

#### Integral inequalities

> **Lemma 4. Conic decomposition**
> ([`IsShannonFlowInequality.exists_conic_decomposition`](ConicDecomposition.lean#L214)).
> Every Shannon-flow inequality with real weights $(\lambda,w)$ is a finite conic
> combination of integral Shannon-flow inequalities.
> That is, there are integral inequalities $(\lambda^j,w^j)$ and coefficients
> $c_j>0$ such that
>
> $$\lambda=\sum_j c_j\lambda^j,\qquad w=\sum_j c_j w^j.$$

The *inputs* of a weighted proof step are the terms it replaces.

A *round* starting from $\mathcal{D}$ is a finite batch of weighted proof steps
such that, for each term $h(Y\mid X)$, the **total weight** that all the steps
take from that term is at most its weight in $\mathcal{D}$. Thus no step needs
to wait for another step to produce any of its inputs. We can perform the steps
in any order and obtain the same weighted sum $\mathcal{D}'$. The round proves

$$\mathcal{D} = \sum_{X,Y} w_{Y\mid X} h(Y\mid X)
\;\ge\; \sum_{X,Y} w'_{Y\mid X} h(Y\mid X) = \mathcal{D}'.$$

#### Superimposing the integral proofs

> **Lemma 5. Superposition** ([`ProofRounds.conic_combination`](ProofRounds.lean#L162)).
> Let $(\lambda^j,w^j)$ be a finite family of integral Shannon-flow inequalities,
> each with a proof in at most $R$ rounds. For any $c_j\ge 0$, the conic combination
> $\bigl(\sum_j c_j\lambda^j,\sum_j c_j w^j\bigr)$ also has a proof in at most $R$ rounds.

The proof is straightforward.

#### Number of rounds

> **Lemma 6. Number of rounds**
> ([`IsIntegralShannonFlow.exists_proofRounds`](IntegralRounds.lean#L585)).
> Every integral Shannon-flow inequality $(\lambda,w)$ with $\lambda_\emptyset=0$
> has a proof in $R=18n^2 2^n+2=O(n^2 2^n)$ rounds.
> That is, there are weighted sums $\mathcal{D}^0,\ldots,\mathcal{D}^R$ such that
> $\mathcal{D}^0=\sum_{X,Y}w_{Y\mid X}h(Y\mid X)$, one round transforms
> $\mathcal{D}^i$ into $\mathcal{D}^{i+1}$ for each $0\le i<R$, and
> $\mathcal{D}^R$ contains each target $h(Z)$ with weight at least $\lambda_Z$.

We prove Lemma 6 through the following five claims. The first two reduce
the problem to an integral inequality with few source terms and no
monotonicity terms. The remaining three show how to satisfy at least half
of the outstanding targets in $6n^2$ rounds.

> **Claim 1. Bounded integral decomposition**
> ([`IsIntegralShannonFlow.exists_bounded_decomposition`](ConicDecomposition.lean#L303)).
> We can write the inequality as a finite conic combination of integral
> Shannon-flow inequalities, each with at most $5^{2^n}$ source terms counted
> with repetition, plus possibly some unused source weight.

We prove the claim by adding a constraint on the total weight to the balance
equations and using Carathéodory’s theorem for cones to split off one basic
solution at a time.
Each term appears in at most five of the $2^n$ equations, so Cramer’s rule
gives the bound $5^{2^n}$. By Lemma 5, it suffices to consider one such
integral inequality.

> **Claim 2. Eliminating monotonicity**
> ([`Balanced.exists_without_monotonicity`](IntegralRounds.lean#L513)).
> Given an integral inequality with source terms $\mathcal D$, nonempty targets
> $\mathcal Z$ and witness $(\mathcal M,\mathcal S)$, there is one with source
> terms $\mathcal D'$, nonempty targets $\mathcal Z'$ and witness
> $(\emptyset,\mathcal S')$ such that
>
> - One round transforms $\mathcal D$ into $\mathcal D'$ with
>   $\lvert\mathcal D'\rvert=\lvert\mathcal D\rvert$.
> - One round transforms $\mathcal Z'$ into a bag containing $\mathcal Z$.

We prove Claim 2 by postponing all monotonicity steps to the last round
([`Balanced.exists_postponed`](PostponeMonotonicity.lean#L53)). In the first
round, we use submodularity to replace each source term $h(Y\mid X)$ by
$h(Y\mid X')$ for some $X'\supseteq X$. We then prove the inequality with
these new source terms and an enlarged target $Z'\supseteq Z$ for each
original target $Z$. Any remaining monotonicity term $h(W)-h(\emptyset)$
with $W\ne\emptyset$ becomes an additional target $h(W)$. In the last round,
we use monotonicity to turn each $h(Z')$ back into $h(Z)$.

For the rest of the proof, write $\mathcal D,\mathcal Z,\mathcal S$ for
the bags in the resulting inequality. By the
[identity form](IdentityForm.lean#L360) of Proposition 2.2 in [[7](#ref-7)],
for every set function $g$ with $g(\emptyset)=0$ we have

$$\sum_{(Y\mid X)\in\mathcal D} \bigl(g(X\cup Y)-g(X)\bigr)
= \sum_{Z\in\mathcal Z} g(Z) + \sum_{(X,Y)\in\mathcal S}
\bigl(g(X)+g(Y)-g(X\cup Y)-g(X\cap Y)\bigr).$$

> **Claim 3. Two counting inequalities**
> ([`Balanced.counting_bounds`](IntegralRounds.lean#L282)).
> Drop terms that vanish identically. Partition $\mathcal D$ into the bag
> $\mathcal D_0$ of unconditional terms and the bag $\mathcal D_1$ of
> conditional terms. Then
>
> $$P:=\lvert\mathcal D\rvert+2\lvert\mathcal S\rvert
> \le n^2\lvert\mathcal Z\rvert,\qquad
> \lvert\mathcal D_0\rvert\ge\lvert\mathcal Z\rvert.$$

The claim is proved by setting $g(X)=\lvert X\rvert^2$ for the first
inequality and $g(X)=\mathbf 1[X\ne\emptyset]$ for the second. In the first
case, each source contributes at least $1$, each target at most $n^2$, and
each submodularity term at most $-2$. In the second case, the left-hand side
counts the unconditional terms, and the right-hand side counts all targets
plus a nonnegative contribution from $\mathcal S$.

> **Claim 4. Progress in three rounds**
> ([`Balanced.exists_three_rounds`](IntegralRounds.lean#L354)).
> In three rounds we can set aside the targets we have met and obtain
> a residual identity with bags $\mathcal D',\mathcal Z',\mathcal S'$
> and no monotonicity terms, such that
>
> $$P'=\lvert\mathcal D'\rvert+2\lvert\mathcal S'\rvert
> \le P-\lvert\mathcal Z\rvert.$$

We apply the [cancellation argument from the Existence section](#existence)
to **every occurrence** of $h(W)$ in $\mathcal D_0$. Since Claim 2 eliminated
monotonicity, we either set $h(W)$ aside as a target, compose it with a
conditional term, or use a submodularity term. The first two cases remove
one source. The third adds one source but removes one submodularity term.
Thus each occurrence decreases $P$ by one.

We reserve newly produced unconditional terms for the next pass. This lets
us perform all decompositions in the first round, all submodularity steps
in the second, and all compositions in the third, when the new conditional
terms are available. By Claim 3, the decrease in $P$ is at least
$\lvert\mathcal D_0\rvert\ge\lvert\mathcal Z\rvert$.

> **Claim 5. Halving the target count**
> ([`Balanced.exists_half_targets`](IntegralRounds.lean#L418)).
> Starting with $m$ targets, at most $6n^2$ rounds suffice to leave at
> most $\lfloor m/2\rfloor$ targets in the residual identity.

Initially $P\le n^2m$ by Claim 3. While more than $m/2$ targets remain,
each three-round pass decreases $P$ by more than $m/2$ by Claim 4.
Since $P\ge 0$, at most $2n^2$ passes suffice.

Finally, even counting the extra targets from Claim 2, the initial bags satisfy
$\lvert\mathcal Z\rvert\le\lvert\mathcal D_0\rvert\le\lvert\mathcal D\rvert
\le 5^{2^n}<2^{3\cdot 2^n}$. Thus $3\cdot 2^n$ halvings suffice. Including
the first and last rounds from Claim 2 gives $6n^2(3\cdot 2^n)+2=18n^2 2^n+2$.

#### A quick by-product

We derive a quick bound on the proof sequence length.

> **Lemma 7. One round** ([`ProofRound.exists_short_sequence`](SparseRounds.lean#L96)).
> If one round transforms $\mathcal{D}$ into $\mathcal{D}'$, then a sequence of
> at most $2\cdot 4^n$ weighted proof steps transforms $\mathcal{D}$ into $\mathcal{D}'$.

Give each step in the round a variable for its weight. For each of the $4^n$
possible terms $h(Y\mid X)$, write two linear equations preserving the total
weight consumed and the total weight produced by the round. The original weights
give a nonnegative solution. By Carathéodory’s theorem for cones
([`exists_basic_solution`](IntegralSolution.lean#L61)), there is one with at most $2\cdot 4^n$
nonzero weights.
Since the total weight consumed and produced for each term is unchanged, the
reweighted steps form a round that transforms $\mathcal{D}$ into exactly the
same $\mathcal{D}'$.

> **Corollary**
> ([`IsShannonFlowInequality.exists_weightedProves_by_round`](SparseRounds.lean#L167)).
> Every Shannon-flow inequality with $\lambda_\emptyset=0$ has a weighted proof
> sequence of length at most $36n^2 8^n+4\cdot 4^n=O(n^2 8^n)$.

#### Sparsifying the proof sequence

When we apply Lemma 7 to each round separately, we replace the round from
$\mathcal{D}^i$ to $\mathcal{D}^{i+1}$ by a short proof sequence that produces
exactly the same $\mathcal{D}^{i+1}$. But to prove the original inequality,
we can change the intermediate sums $\mathcal{D}^1,\ldots,\mathcal{D}^{R-1}$
as long as we still get from $\mathcal{D}^0$ to $\mathcal{D}^R$.

> **Lemma 8. Sparsifying all rounds together**
> ([`ProofRounds.exists_jointly_sparse_sequence`](JointSparsification.lean#L611)).
> If $R$ rounds transform $\mathcal{D}^0$ into $\mathcal{D}^R$, then a weighted
> proof sequence of length at most $6(4^n+R2^n)$ transforms $\mathcal{D}^0$
> into $\mathcal{D}^R$.

**Following conditional terms.** Suppose a decomposition produces $h(Y\mid X)$.
As long as this term stays conditional, the only steps that can use it are
submodularity and composition. Submodularity can only enlarge its conditioning
set. For example, when $X\subseteq X'$, we can follow the term from a
decomposition to a composition in three steps.

$$\begin{aligned}
h(X\cup Y)&\longrightarrow h(X)+h(Y\mid X),\\
h(Y\mid X)&\longrightarrow h(Y\mid X'),\\
h(X')+h(Y\mid X')&\longrightarrow h(X'\cup Y).
\end{aligned}$$

If several submodularity steps enlarge the conditioning set from
$X=X_0\subseteq X_1\subseteq\cdots\subseteq X_m=X'$, we can combine them
into a single submodularity step from $X$ to $X'$. If different steps use
different shares of the term's weight, we follow each share separately.

In Lemma 7 we counted steps one round at a time. Here we follow each share
across all rounds and charge it **at most three steps** in total, one each
for decomposition, submodularity and composition. We call these steps a
*piece* of the proof. Each step involving only unconditional terms
(such as $h(X\cup Y)\longrightarrow h(X)$) forms a piece of its own.

**Keeping the pieces in balance.** We form a proof sequence by interleaving
the steps of the pieces in round order. Initially, each piece $p$ has the
weight $c_p$ of the share we followed. We have bounded the number of steps
per piece, but we may still have far too many pieces.

As in Lemma 7, we want to change the weights so that few are positive.
This time we give each *piece* a variable $x_p\ge 0$ and change the weight
of every step in it from $c_p$ to $x_pc_p$. Each piece keeps its own
conditional terms, so we only need
to coordinate how pieces exchange unconditional terms. In the example above,
the decomposition makes weight $c_p$ of $h(X)$ available to other pieces,
and the composition later needs weight $c_p$ of $h(X')$ from them.

We allow one exchange just before and one just after each round. For each
exchange $e$ and each $h(W)$, let $a_{p,e,W}$ be the weight of $h(W)$ that
piece $p$ receives minus the weight it gives away, before rescaling. To ensure
that the pieces supply exactly what the others need at that time, we impose

$$\sum_p x_p\,a_{p,e,W}=0.$$

This gives $2R\cdot 2^n$ balance equations. We add $2\cdot 4^n$ equations
to preserve the weight of each term in $\mathcal{D}^0$ and $\mathcal{D}^R$.
The original pieces give a solution with every $x_p=1$. By Carathéodory’s
theorem for cones, there is a solution with at most $2R\cdot 2^n+2\cdot 4^n$
positive weights. Keeping only those pieces and charging at most three steps
to each gives the bound $6(4^n+R2^n)$.

> **Theorem 18**
> ([`IsShannonFlowInequality.exists_short_weightedProves`](JointSparsification.lean#L623)).
> Every Shannon-flow inequality with $\lambda_\emptyset=0$ has a weighted proof
> sequence of length at most $(108n^2+6)4^n+12\cdot 2^n=O(n^2 4^n)$.

Apply Lemma 8 with $R=18n^2 2^n+2$ from Lemmas 4–6.

The pieces perform at most one step each between exchanges, giving at most
$2R+1$ rounds. We can also limit each round to $2^n$ steps. Whenever a round
contains more than $2^n$ steps, perform the first $2^n$ in a separate round
and repeat with the rest.
This works because all the steps were feasible together at the start of the original
round. Each extra round accounts for $2^n$ steps, so we add at most $L/2^n$ rounds
and still have $O(n^2 2^n)$ rounds in total, where $L$ is the total number of steps.

### A lower bound

We identify $h(Y \mid X)$ with $h(Y \setminus X \mid X)$, so we count only
ordered pairs $(X,Y)$ with $X \cap Y = \emptyset$.

> **Theorem 19** ([`exists_shannonFlow_with_length_lower_bound`](ProofSequenceLowerBound.lean#L194)).
> Let $n = \lvert V \rvert \ge 1$. The Shannon-flow inequality
>
> $$h(V) \le \frac{1}{3^n} \sum_{X,Y \subseteq V,\ X \cap Y = \emptyset}
> \bigl(h(X) + h(Y \mid X) + h(V \setminus (X \cup Y) \mid X \cup Y)\bigr)$$
>
> requires a weighted proof sequence of length at least
> $3^n - 2^{n+1} + 1 = \Omega(3^n)$.

Each element of $V$ belongs to $X$, to $Y$, or to neither. Of the $3^n$
pairs, $3^n - 2^{n+1} + 1$ have both sets nonempty. For the cardinality
polymatroid, the inequality is tight and each such $h(Y \mid X)$ is positive.
Thus every one of these terms must be consumed, and each step consumes at
most one of them.

## The polymatroid bound

We will use the polymatroid bound for pessimistic cardinality estimation of
disjunctive Datalog rules and conjunctive queries. This section characterizes
the bound and its computational complexity.

### Definition

Let $V$ be a set of $n$ variables and let $\Gamma_n$ be the set of all
polymatroids on $V$. A [*degree constraint*](Bound.lean#L27) is an inequality
$h(Y \mid X) \le c$, where $X,Y \subseteq V$ and $c \ge 0$. For example,
$X=\emptyset$ gives $h(Y)\le c$, and $c=0$ gives $h(X\cup Y)=h(X)$.

Let $\mathrm{DC}$ be a finite list of degree constraints
$h(Y_i\mid X_i)\le c_i$, and let $\mathcal B$ be a nonempty list of targets
$B\subseteq V$. Write $h\models\mathrm{DC}$ if $h$ satisfies all the degree
constraints in $\mathrm{DC}$, and $h\models\mathrm{DC}\wedge\Gamma_n$ if,
in addition, $h\in\Gamma_n$. The *polymatroid bound* is defined to be:

$$\mathrm{PB}(\mathrm{DC},\mathcal B)
=\max_{h\models\mathrm{DC}\wedge\Gamma_n}\ \min_{B\in\mathcal B} h(B).$$

### Characterizations

We take an unbounded maximum to be $+\infty$.

**When is the bound finite?** To test finiteness, associate with each degree
constraint $h(Y_i\mid X_i)\le c_i$ a *functional dependency* (FD) $X_i\to Y_i$.
Denote the [*FD-closure of the empty set*](Bound.lean#L68) under these FDs by $C$. To compute
$C$, start with $S=\emptyset$. Whenever $X_i\subseteq S$, replace $S$ by
$S\cup Y_i$. Stop when no FD can enlarge $S$.

The following theorem is straightforward.

> **Theorem 20** ([`hasFiniteBound_iff`](Bound.lean#L111)).
> The polymatroid bound is finite if and only if $B\subseteq C$ for some target
> $B\in\mathcal B$. In particular, verifying whether the bound is finite can be
> done in polynomial time.

**The dual formulation.** The following theorem uses LP duality to show that
computing the polymatroid bound is equivalent to solving a linear program
whose numbers of variables and constraints grow exponentially with $n$.
When finite, the polymatroid bound is the minimum cost $\sum_i w_i c_i$
of a [Shannon-flow inequality](#shannon-flow-inequalities) with source
terms from $\mathrm{DC}$ and targets from $\mathcal B$.

> **Theorem 21** (Lemma 6.2 of [[7](#ref-7)],
> [`bound_duality`](BoundDuality.lean#L294)).
> Assume the polymatroid bound is finite. Then it equals the optimal value
> of the following linear program, and both optima are attained.
>
> $$\begin{aligned}
> \text{minimize}\quad & \sum_i w_i c_i \\
> \text{subject to}\quad & \lambda,w \ge 0, \\
> & \lVert\lambda\rVert_1 = 1, \\
> & \sum_{B\in\mathcal B}\lambda_B h(B)\le \sum_i w_i h(Y_i\mid X_i)
> \quad \text{for every } h\in\Gamma_n.
> \end{aligned}$$
>
> If the polymatroid bound is infinite, the linear program is infeasible
> ([`dualValues_eq_empty_iff`](BoundDuality.lean#L308)).

Indeed, for every $h\models\mathrm{DC}\wedge\Gamma_n$ and every feasible $(\lambda,w)$,

$$\min_{B\in\mathcal B}h(B)
\le\sum_{B\in\mathcal B}\lambda_B h(B)
\le\sum_i w_i h(Y_i\mid X_i)
\le\sum_i w_i c_i.$$

Thus any feasible dual solution gives a finite upper bound.

To see why the best upper bound is exact, let $t$ be a variable such that
$t\le h(B)$ for every $B\in\mathcal B$. For fixed $h$, the largest such $t$
is $\min_{B\in\mathcal B}h(B)$. Thus the polymatroid bound is the optimal
value of the following primal LP.

$$\begin{aligned}
\text{maximize}\quad & t \\
\text{subject to}\quad & h\in\Gamma_n,\quad t\in\mathbb R, \\
& t\le h(B) && \text{for every } B\in\mathcal B, \\
& h(Y_i\mid X_i)\le c_i && \text{for every } i.
\end{aligned}$$

To derive the dual of this LP, assign Lagrange multipliers $\lambda_B\ge 0$
to the constraints $t\le h(B)$ and $w_i\ge 0$ to the degree constraints.
We maximize the following Lagrangian over $t\in\mathbb R$ and $h\in\Gamma_n$
before minimizing over $\lambda$ and $w$.

$$\sum_i w_i c_i + \left(1-\sum_B\lambda_B\right)t +
\sum_B\lambda_B h(B) - \sum_i w_i h(Y_i\mid X_i).$$

The coefficient of $t$ must vanish. The last two sums together must be
nonpositive for every polymatroid, since otherwise we could scale $h$ to
make the expression arbitrarily large. These are exactly the two conditions
on the weights. The maximum then equals $\sum_i w_i c_i$, attained at $h=0$.
When the bound is finite, strong LP duality shows that the primal maximum
and the dual minimum are attained and equal.

The [flow balance equations](#shannon-flow-inequalities) turn the requirement
that the inequality hold for every polymatroid into linear constraints.

> **Corollary** ([`exists_optimal_target_weights`](BoundDuality.lean#L320)).
> Assume the polymatroid bound is finite. Then, by solving the LP stated in
> Theorem 21, we can compute coefficients $\lambda \ge 0$ with
> $\lVert\lambda\rVert_1=1$ such that
>
> $$\mathrm{PB}(\mathrm{DC},\mathcal B)
> =\max_{h\models\mathrm{DC}\wedge\Gamma_n}\ \sum_{B\in\mathcal B}\lambda_B h(B).$$
>
> If the polymatroid bound is infinite, the weighted sum is unbounded for
> every $\lambda\ge 0$ with $\lVert\lambda\rVert_1=1$
> ([`weightedValues_unbounded`](BoundDuality.lean#L281)).

In the finite case, take $\lambda$ from an optimal dual solution.
At a primal optimum, both ends of the
chain of inequalities above equal the polymatroid bound, so the weighted
average attains that value too. In the infinite case, the weighted average
is always at least the minimum target value.

<a id="symmetrization"></a>

The corollary expresses the polymatroid bound as a maximum weighted average.
In the other direction, we can express the maximum **uniform average** as
the polymatroid bound of a larger instance.

> **Lemma 9. Symmetrization** ([`Symmetrization.average`](Symmetrization.lean#L189)).
> Given degree constraints $\mathrm{DC}$ on $n$ variables and $k\ge 1$ targets
> $B_0,\ldots,B_{k-1}$, we can construct degree constraints $\mathrm{DC}'$ on
> $kn$ variables and $k$ targets $B'_0,\ldots,B'_{k-1}$ such that
>
> $$\max_{h'\models\mathrm{DC}'\wedge\Gamma_{kn}}\ \min_{0\le i<k}h'(B'_i)
> =\max_{h\models\mathrm{DC}\wedge\Gamma_n}\ \frac{1}{k}\sum_{i=0}^{k-1}h(B_i).$$

Make $k$ [disjoint copies](Symmetrization.lean#L48) of the instance and divide
every degree bound by $k$. Write $B_i^{(j)}$ for target $B_i$ in copy $j$.
In each successive copy, [shift the targets](Symmetrization.lean#L67) by one
position, taking indices modulo $k$.

$$B'_i=\bigcup_{j=0}^{k-1} B_{i+j}^{(j)}.$$

Each new target contains one copy of every original target. Thus for any
feasible $h$, the direct sum of $k$ copies of $h/k$ gives **every** new
target the same value, namely the original average.

Conversely, suppose a feasible $h'$ gives every new target value at least $t$.
By subadditivity and the cyclic shifts,

$$kt\le\sum_i h'(B'_i)\le\sum_j\sum_i h'(B_i^{(j)}).$$

Hence in some copy $j$ the sum of the target values is at least $t$.
Restricting $h'$ to that copy and multiplying by $k$ gives a feasible
polymatroid for $\mathrm{DC}$ whose average target value is at least $t$.

If we leave the degree bounds unchanged, the same construction gives the
[maximum sum](Symmetrization.lean#L196) instead of the maximum average.
In either case, [the size of each conditioning set](Symmetrization.lean#L57)
stays the same.

<a id="fractional-edge-cover"></a>

> **Corollary** ([`bound_eq_min_fractionalCover`](BoundDuality.lean#L468)).
> Suppose $V$ is the only target and $X_i=\emptyset$ for every $i$.
> If the edges $Y_i$ cover $V$, the polymatroid bound equals the minimum
> cost of a fractional edge cover of the hypergraph with vertices $V$ and edges $Y_i$.
>
> $$\begin{aligned}
> \mathrm{PB}(\mathrm{DC},\lbrace V\rbrace)
> &= \max_{h\models\mathrm{DC}\wedge\Gamma_n} h(V) \\
> &= \min_{w\ge 0}\left\lbrace \sum_i w_i c_i \mid
>     \sum_{i: v\in Y_i} w_i \ge 1 \quad \text{for every } v\in V\right\rbrace.
> \end{aligned}$$
>
> If some variable belongs to no edge, the bound is infinite
> ([`unbounded_of_uncovered`](BoundDuality.lean#L476)).
> In particular, for rational $c_i$, we can compute the bound in polynomial time.

In Theorem 21, $\lambda_V=1$ and the dual inequality reduces to
$h(V)\le\sum_i w_i h(Y_i)$. By [Shearer's lemma](#shearers-lemma), this
inequality holds for every polymatroid exactly when $w$ is a
[fractional edge cover](BoundDuality.lean#L461). The resulting LP has one
variable per edge and one covering constraint per vertex.

### Complexity

Assume the sets are listed explicitly and the bounds $c_i$ are rational.

We can test finiteness in polynomial time by computing the closure of the
empty set. At most $n$ applications of the FDs can strictly enlarge the set.

**Hardness.** The primal LP has one variable $h(S)$ for each of
the $2^n$ subsets of $V$, in addition to $t$.

> **Theorem 22** ([`IndependentSet.reduction`](Hardness.lean#L535)).
> Computing the polymatroid bound is NP-hard, even with a single target
> equal to the whole ground set $U$ and integer bounds
> $c_i\le 4|U|$. In fact, deciding whether the bound is **at most** a
> given rational threshold is NP-hard.

We reduce from Independent Set. Given a simple graph $G=(V,E)$ with $n$
vertices, $m$ edges and independence number $\alpha(G)$, take
$U=V\sqcup E\sqcup\lbrace a,b,z\rbrace$. We [construct](Hardness.lean#L135)
$4n+m+4$ [degree constraints](Hardness.lean#L146) using only the degrees
and incidences of $G$, so the construction takes polynomial time.
The [integer bounds](Hardness.lean#L152) are linear in $|U|$, and the
[exact optimum](Hardness.lean#L518) is

$$\mathrm{PB}(\mathrm{DC}_G,\lbrace U\rbrace)=3n+7m-\frac{\alpha(G)}{2}.$$

Thus $G$ has an independent set of size at least $k$ if and only if
$\mathrm{PB}(\mathrm{DC}_G,\lbrace U\rbrace)\le 3n+7m-k/2$.

We call a degree constraint $h(Y_i\mid X_i)\le c_i$ *simple* if $|X_i|\le 1$.
With simple degree constraints, we can compute the bound in polynomial time
for one target (Theorem 24). Two targets already suffice for NP-hardness.

> **Theorem 23** ([`SimpleHardness.reduction`](SimpleHardness.lean#L574)).
> Deciding whether the polymatroid bound is at most a given integer is NP-hard
> even when all degree constraints are [simple](SimpleHardness.lean#L527),
> all bounds are [integers](SimpleHardness.lean#L537), and
> [two disjoint targets partition the ground set](SimpleHardness.lean#L512).

We again reduce from Independent Set. Given a graph $G$ and an integer $k$,
we want to decide whether $G$ has an independent set of size at least $k$.
Since we can add every isolated vertex to any independent set, we may remove
all isolated vertices and decrease $k$ by their number.
Let $n$ and $m$ be the numbers of vertices and edges in the remaining graph.

Our goal is to construct simple degree constraints and two targets $B'_1,B'_2$
such that every polymatroid $h$ satisfying the constraints obeys

$$\min\bigl(h(B'_1),h(B'_2)\bigr)\le 18m-n-\alpha(G),$$

and to construct a feasible $h$ attaining equality. We do this in two steps.
First, we give constraints and two targets $B_1,B_2$ for which every feasible
$h$ satisfies $h(B_1)+h(B_2)\le 18m-n-\alpha(G)$ and some feasible $h$
attains equality.

Even when the sum is as large as possible, one target value may be much
smaller than the other. We therefore apply [Lemma 9](#symmetrization) with
two copies, leaving the degree bounds unchanged. If the original optimal
polymatroid gives the targets values $x$ and $y$, the two new targets
receive $x+y$ and $y+x$.

We first bound the **sum** of the two target values. Replace each edge by
two oppositely directed arcs. The first target $B_1$ consists of the vertices,
and the second target $B_2$ consists of the arcs and two auxiliary variables
$a,b$. For each vertex $v$,
let $d_v$ be its degree and let $O(v),I(v)$ be its outgoing and incoming arcs.
Our [constraints](SimpleHardness.lean#L120) are $h(a),h(b)\le 4m$, $h(e)\le 1$
for every arc $e$, and, for every vertex $v$,

$$h(v)\le 4d_v-1,\quad
h(vO(v)\mid a)\le 3d_v-1,\quad
h(vI(v)\mid b)\le 3d_v-1.$$

For any independent set $S$, the outgoing arcs $O(S)$ and incoming arcs
$I(S)$ are disjoint. Apply submodularity to $aSO(S)$ and $bSI(S)$.
Their intersection is $S$, and their union contains $a,b$ and every arc
incident to $S$. Adding the missing vertices to the intersection and the
missing arcs to the union gives $h(B_1)+h(B_2)\le 18m-n-|S|$. A matching
polymatroid gives the [exact maximum](SimpleHardness.lean#L491).

$$\max_{h\models\mathrm{DC}\wedge\Gamma_{n+2m+2}}
\bigl(h(B_1)+h(B_2)\bigr)=18m-n-\alpha(G).$$

In the [two disjoint copies](SimpleHardness.lean#L506), the
[new targets](SimpleHardness.lean#L509) are $B'_1=B_1^{(1)}\cup B_2^{(2)}$
and $B'_2=B_2^{(1)}\cup B_1^{(2)}$. By [Lemma 9](#symmetrization), the
[polymatroid bound](SimpleHardness.lean#L565) equals $18m-n-\alpha(G)$. Thus it
is at most $18m-n-k$ if and only if $G$ has an independent set of size at least $k$.
The construction uses [linearly many constraints](SimpleHardness.lean#L554)
and takes polynomial time.

#### Polynomial-time cases for a single target

For the single target $V$, three cases illustrate how to avoid the
exponential-size linear program. The unconditional and simple cases also
work for any single target $B\subseteq V$.

| Degree constraints | How to compute the bound |
| --- | --- |
| Unconditional, $X_i=\emptyset$ | Find a minimum-cost fractional edge cover by [Shearer's lemma](#shearers-lemma). |
| Simple, $\lvert X_i\rvert\le 1$ | Express the dual using a polynomial-size flow formulation [[8](#ref-8)]. |
| Acyclic, with an ordering in which $X_i$ precedes $Y_i\setminus X_i$ for every $i$ | Use Lovász modularization to reduce the primal to one weight per variable [[9](#ref-9)]. |

**Unconditional degree constraints.** The [fractional edge cover corollary](#fractional-edge-cover)
extends to an arbitrary target $B$. Only the variables in $B$ need to be covered.

> **Corollary** ([`bound_eq_min_fractionalCoverOn`](BoundDuality.lean#L424)).
> Suppose $B$ is the only target and $X_i=\emptyset$ for every $i$.
> If the sets $Y_i$ cover $B$, then
>
> $$\mathrm{PB}(\mathrm{DC},\lbrace B\rbrace)
> =\min_{w\ge 0}\left\lbrace \sum_i w_i c_i \mid
>   \sum_{i: v\in Y_i}w_i\ge 1\quad\text{for every }v\in B\right\rbrace.$$
>
> If some $v\in B$ belongs to no $Y_i$, the bound is infinite
> ([`unbounded_of_uncovered_mem`](BoundDuality.lean#L445)).
> In either case, we can compute the bound in polynomial time.

Apply [Shearer's lemma](#shearers-lemma) on $B$ to the edges $Y_i\cap B$.
For every fractional cover of $B$, monotonicity gives

$$h(B)\le\sum_i w_i h(Y_i\cap B)\le\sum_i w_i h(Y_i).$$

Conversely, for each $v\in B$, substituting $h(S)=\mathbf 1_{v\in S}$ in
the dual inequality gives $\sum_{i: v\in Y_i}w_i\ge 1$. Thus the
[dual in Theorem 21](BoundDuality.lean#L404) has one weight per constraint
and $|B|$ covering inequalities.

**Simple degree constraints.** Recall the routing argument in the
[proof of Theorem 17](#one-target-and-simple-source-terms). There we were
given capacities $w_i$ and routed one unit of flow to each $t\in B$.
Here we choose the capacities of minimum cost that allow all these flows.

> **Theorem 24** ([[8](#ref-8)], [`simple_bound_duality`](SimpleBound.lean#L233)).
> Suppose $B$ is the only target and $|X_i|\le 1$ for every $i$. Then we can
> compute the polymatroid bound in polynomial time by solving the following
> [flow LP](SimpleBound.lean#L212). If the LP is infeasible, the bound is infinite.

Add a source $s$ to $V$. Let $u_i=s$ if $X_i=\emptyset$, and $u_i=x$ if
$X_i=\lbrace x\rbrace$. For each $v\in Y_i$, draw an arc $u_i\to v$ labelled $i$.
All arcs with label $i$ share capacity $w_i$. Let $m$ be the number of
degree constraints.

For each $t\in B$, let $f^t_{i,v}$ be the flow on arc $u_i\to v$ in a
[unit flow](SimpleBound.lean#L47) from $s$ to $t$. We solve

$$\begin{aligned}
\text{minimize}\quad & \sum_i w_i c_i \\
\text{subject to}\quad & w,f\ge 0, \\
& \sum_{v\in Y_i} f^t_{i,v}\le w_i && (1\le i\le m,\ t\in B), \\
& \sum_{i: x\in Y_i} f^t_{i,x} - \sum_{i: u_i=x}\sum_{v\in Y_i}f^t_{i,v}
= \mathbf 1_{x=t} && (x\in V,\ t\in B).
\end{aligned}$$

Each flow can use the full capacity $w_i$. We pay for it only once because
each round of Theorem 17 restores the capacity on the lifted term.
The LP has $m+|B|\sum_i|Y_i|$ variables and
$|B|(m+|V|)$ capacity and balance constraints.

To see why this works, fix $w\ge 0$. The [key equivalence](SimpleBound.lean#L191)
is that the flows exist if and only if
$h(B)\le\sum_i w_i h(Y_i\mid X_i)$ holds for every polymatroid.

For the forward direction, add the variables of $B$ one at a time as in
Theorem 17. The flow to $t$ gives $\mathcal D_T\ge\mathcal D_{T\cup\lbrace t\rbrace}$.
For the converse, apply the routing argument of Lemma 1 with $T=\emptyset$.
Each route to $t$ gives a walk from $s$ to $t$ by starting at the last
unconditional term and skipping steps that stay at the same variable.
This can only decrease the use of each capacity. Thus the flow LP has
[exactly the same feasible costs](SimpleBound.lean#L218) as the dual in
Theorem 21.

**Acyclic degree constraints.** We say that $\mathrm{DC}$ is
[*acyclic*](AcyclicBound.lean#L35) if there is an ordering of $V$ in which
every variable in $X_i$ precedes every variable in $Y_i\setminus X_i$,
for every $i$.

> **Theorem 25** (Proposition 4.4 of [[9](#ref-9)],
> [`IsAcyclicDC.exists_modular_optimum`](AcyclicBound.lean#L84)).
> Suppose $V$ is the only target and $\mathrm{DC}$ is acyclic. If the
> polymatroid bound is finite, there is an optimal modular polymatroid.
> In particular, we can compute the bound in polynomial time.

We use Lovász modularization as in [Eq. (46) of the paper](https://arxiv.org/pdf/1803.09930#page=12).
Fix an ordering as above and let $P_v$ be the set of variables preceding
$v$. Given any feasible $h$, define

$$w_v=h(v\mid P_v),\qquad g(S)=\sum_{v\in S}w_v.$$

By monotonicity, $w_v\ge 0$, so $g$ is modular. By the chain rule,
$g(V)=h(V)$. We show that $g$ is [feasible](AcyclicBound.lean#L63).
Fix a constraint $h(Y\mid X)\le c$ and write $S=Y\setminus X$.
For every $v\in S$, acyclicity gives $X\subseteq P_v$. Hence by
submodularity and the chain rule in the chosen order,

$$\begin{aligned}
g(Y\mid X)
&=\sum_{v\in S}h(v\mid P_v)\\
&\le\sum_{v\in S}h\bigl(v\mid X\cup(S\cap P_v)\bigr)\\
&=h(Y\mid X)\le c.
\end{aligned}$$

Applying this construction to an optimal $h$ gives a modular optimum.
In fact, the following [LP](AcyclicBound.lean#L95) has
[exactly the same attainable objective values](AcyclicBound.lean#L101)
as the original problem, even when the bound is infinite.

$$\begin{aligned}
\text{maximize}\quad & \sum_{v\in V}w_v\\
\text{subject to}\quad & w\ge 0,\\
& \sum_{v\in Y_i\setminus X_i} w_v\le c_i \qquad \text{for every }i.
\end{aligned}$$

This LP has $|V|$ variables and one inequality per degree constraint in
addition to nonnegativity, so we can solve it in polynomial time.

## Files

- [Basic.lean](Basic.lean): the definition, conditional values and conic combinations.
- [Instances.lean](Instances.lean): well-known polymatroids, including normal and modular ones.
- [Lattice.lean](Lattice.lean): rank functions of semimodular and distributive lattices.
- [ShannonInequality.lean](ShannonInequality.lean): Shannon inequalities.
- [Farkas.lean](Farkas.lean): Farkas' lemma and witnesses of Shannon inequalities.
- [ShannonFlow.lean](ShannonFlow.lean): Shannon-flow inequalities and flow balance.
- [RationalWitness.lean](RationalWitness.lean): rational weights for rational inequalities.
- [IntegralFlow.lean](IntegralFlow.lean): integral Shannon-flow inequalities.
- [ConicDecomposition.lean](ConicDecomposition.lean): decomposing real Shannon-flow inequalities
  into integral ones.
- [ProofSequence.lean](ProofSequence.lean): proof steps and proof sequences.
- [IdentityForm.lean](IdentityForm.lean): integral inequalities as identities between bags.
- [ProofSequenceExistence.lean](ProofSequenceExistence.lean): integral Shannon-flow inequalities
  are the ones with a proof sequence.
- [WeightedProofSequence.lean](WeightedProofSequence.lean): proof sequences with weighted steps.
- [ProofRounds.lean](ProofRounds.lean): parallel rounds of weighted proof steps.
- [IntegralRounds.lean](IntegralRounds.lean): bounding the number of rounds for integral inequalities.
- [SparseRounds.lean](SparseRounds.lean): sparsifying each round separately.
- [JointSparsification.lean](JointSparsification.lean): sparsifying all rounds together.
- [ProofSequenceLowerBound.lean](ProofSequenceLowerBound.lean): a lower bound for one target.
- [Route.lean](Route.lean): routes through source terms, and why few short routes exist.
- [RoutePass.lean](RoutePass.lean): the proof sequence that follows a route.
- [SparseRoute.lean](SparseRoute.lean): acyclic flows with few transitions.
- [ShortProofSequence.lean](ShortProofSequence.lean): short proof sequences for one target.
- [PostponeMonotonicity.lean](PostponeMonotonicity.lean): postponing monotonicity in an integral identity.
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
9. <a id="ref-9"></a>H. Q. Ngo. Worst-Case Optimal Join Algorithms: Techniques, Results,
   and Open Problems. In *PODS*, 2018. [arXiv:1803.09930](https://arxiv.org/abs/1803.09930).
