# One zero-sum change for a modular test and a long polynomial

On the same 113,578,080-bit SAT catalogue, a modular count and a polynomial of degree eleven can require **all thirty prescribed changes at once**. Even finding as many disjoint zero sums as possible does not give enough independent switches to prove that any change works. An integral identity does. It also lets us charge a polynomial degree **linear in the number of graph blocks**, without dividing the previous lower bound on the information needed to choose supported signals by this degree.

## The joint test

Let $`g_1,\ldots,g_L`$ be any sequence in a finite abelian group $G$ of exponent dividing $`h\ge2`$. Repetitions are allowed. Suppose one can choose complex $h$-th roots of unity $`\zeta_i`$ so that each character $\chi$ of $G$ satisfies
```math
\#\{i:\chi(g_i)=\zeta_i\}\gt d.
```
This holds if **either** of the following inequalities holds.
```math
|G|\Pr[\mathrm{Bin}(L,1/h)\le d]\lt1,
\qquad L\ge 2h(1+\ln |G|+d).
```
The first follows from independent uniform choices and a union bound. For the second, weight each character by $`2^{-m}`$ where $m$ is its number of matches so far. At each step choose a root matched by at least $`1/h`$ of the current weight. The final weight is at most
```math
|G|\left(1-\frac1{2h}\right)^L\le e^{-1-d}\lt2^{-d}.
```
Enumerating characters to do this may take exponential time in the description of the group. Only existence will be needed.

There are **integers** $`b_S`$ on zero sums, including $`b_\varnothing=1`$, such that
```math
\sum_{S\supseteq T,\ \sum_{i\in S}g_i=0} b_S=0
\quad\text{for every } T\subseteq [L],\quad |T|\le d.
```
Consequently every polynomial $p$ of degree at most $d$ over any commutative ring with identity satisfies
```math
p(0)=-\sum_{S\ne\varnothing,\ \sum_{i\in S}g_i=0} b_S p(1_S).
```
In particular if $`p(0)\ne 0`$, some nonempty zero sum retains a nonzero value. This assertion allows the characteristic to divide the group order. The weights are chosen before the polynomial or the ring.

Use first the weights
```math
c_S=\left[\sum_{i\in S}g_i=0\right]\prod_{i\in S}(-\overline{\zeta_i}).
```
By character orthogonality, $`|G|c_S=\sum_\chi\prod_{i\in S}(-\overline{\zeta_i}\chi(g_i))`$. Indeed on each cyclic factor the sum of powers of a primitive root vanishes except at residue zero. Fix $T$ and one character. Some matching position outside $T$ supplies a factor $`{-1}`$. Toggling it pairs up all supersets of $T$ with opposite contributions. Sum over characters and cancel $`|G|`$ **over the complex numbers**. We have the required incidence equations for $c$.

Now fix a primitive $h$-th root $\omega$. Every weight is in $`\mathbb Z[\omega]`$. Express it in the power basis beginning with $`1,\omega,\ldots`$ up to degree less than that of the minimal polynomial. The coordinates are integers by reduction modulo that monic integral polynomial. Take the first coordinate. This additive map sends $1$ to $1$ and gives the required $b$. On the Boolean cube a monomial of degree at most $d$ evaluates to the indicator of containing some set $T$ of size at most $d$. Linearity gives the polynomial assertion, with no division in the target ring.

This cost cannot be sublinear in $`h(d+1)`$ in general. Repeat a generator of the cyclic group of order $h$ fewer than $`h(d+1)`$ times. Over the rationals take $`\prod_{i=1}^d(\sum_j z_j-ih)`$. At the origin the value is nonzero, and every nonempty zero sum makes it zero.

### Prior comparison

The [group algebra argument summarized by Smertnig, Theorem A](https://math.smertnig.at/paper/davenport_const.pdf#page=2) already covers the case of a single match per character. We use **the same** phases after deleting any $d$ positions. The output is an integral incidence identity in the sense of [Pop, Rad and Ţurcaş, version one, equation (1.3) and Lemma 2.1](https://arxiv.org/pdf/2611.20197v1#page=3), negating the nonempty coefficients. Their transfer to polynomial evaluations and their sharp results for special rank-three problems are granted. Here the elementary multiple-match bound works for arbitrary rank and exponent. It need not give optimal lengths. No independent priority finding is required for the circuit argument.

## What this buys on an arbitrary signed circuit

Use the [same graph sample and the same monotone test](when-a-modular-count-and-a-polynomial-use-different-arithmetic.md#the-test-and-the-resulting-bound). There are $`n=8\binom v3`$ SAT permissions and
```math
t=\lceil(\ln v)^8\rceil,\quad q=\lfloor t^{1/4}\rfloor-1,\quad
B=8\left\lfloor\frac{v-6}{16tq}\right\rfloor.
```
In each block take the complete multipartite graph from independent uniform labels in $q$ colours. Each permission in $X$ is constant or the complement of an edge. Take one aggregate equality $A$ in any finite abelian group of exponent dividing $h$, allowing arbitrarily many simultaneous equations. At each point of $`H\subseteq A`$ require a polynomial nonzero there and zero on $`A\setminus H`$, of degree at most $d$ over any field. The field and polynomial may depend on the point.

Let $M$ be polynomial-size monotone in the raw permissions. Suppose there are no satisfiable $x$ and unsatisfiable $y$ in $H$ with $`y\le x`$ and $`M(y)=1`$. For all sufficiently large $v$ at the fixed size bound,
```math
1+d\le\frac{B}{256 h}
\quad\Longrightarrow\quad
\Pr[X\in H,\ M(X)=1]\le
\exp\left(-\frac{B}{10240 h\ln(2h)q}\right).
```
For fixed $h$ this keeps the full exponent up to a constant even when the certificate degree grows linearly in $B$.

Take a maximal dissociated list of edge coefficients from distinct blocks, of length $r$. Thus no nontrivial signed sum with coefficients in $`\{0,1,-1\}`$ vanishes. At $`r\ge B/(256h\ln(2h))`$ the [four-entry calculation](when-a-modular-count-and-a-polynomial-use-different-arithmetic.md#large-selection) bounds the aggregate probability by $`\exp(-r/(40q))`$, enough. Otherwise expose these $r$ blocks. By maximality all remaining coefficients lie in a subgroup $G$ of order at most $`h^r`$. Therefore, even allowing $h$ to vary,
```math
L=\left\lceil 2h(1+\ln|G|+d)\right\rceil\le B/64+1\le B/16.
```

Starting in $H$, take any $L$ changes affecting distinct remaining blocks, with one Boolean switch per change. The modular changes give elements of $G$. Substitution in the local polynomial preserves its degree since each permission uses at most one switch. The integral identity supplies a nonempty set of changes preserving both the equation and the nonzero evaluation. Thus the new point is in $H$.

Apply this first to emptying blocks. For any sample in $H$, some set $J$ of fewer than $L$ additional blocks suffices to keep the point in $H$ after emptying the rest, by taking a smallest such set and excluding any further deletion. For each fixed $J$ expose its labels and test this condition with all remaining blocks empty. If satisfied, use the identity again on any $L$ empty blocks with an arbitrary pure $`q+1`$ clique in each. Some nonempty subcollection preserves membership. This smaller permission vector is unsatisfiable, hence has $M$ zero. By monotonicity the full insertion also has $M$ zero.

With $`s=B-r-|J|\ge7B/8`$, apply the [simultaneous clique estimate](why-a-polynomial-test-can-require-several-cliques-at-once.md#a-product-bound-allowing-simultaneous-cliques) to the dual of $M$ on the remaining edge bits. It bounds acceptance by $M$ on a fresh sample of those $s$ blocks by $`4^{-(s-L+1)}`$. The union over all $J$ costs at most $`2^B`$, giving at most $`2^{-5B/8}`$. No choice of $J$ or correcting changes was conditioned on in the independent sample.

There are two direct uses.

* For any signed shared cover of SAT with **no** supported accepting proof at any positive, use [the reduced circuit](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#statement-for-a-shared-circuit) $`M_H`$. It holds a gate true when its pruned value is true throughout $H$, zeroes remaining negative literals and retains other operations. Ordered transfer would turn the excluded pair into such a proof. Therefore choosing a successful $H$ always, with $`X\in H`$ and $`M_H(X)=1`$, needs $`\Omega(v/(h\ln(2h)(\ln v)^{12}))`$ bits of mutual information. Indeed under independent marginals the success probability is at most the displayed exponential, so relative entropy to the product is at least its negative binary logarithm.
* For the [other distribution with independent edge deletions and many accepted residues](supporting-sat-proofs-when-each-modular-test-accepts-many-residues.md#model-and-result), keep all its hypotheses except that $`\lceil 2h(1+j\ln h+d)\rceil\le B/16`$ can replace the old product condition $`h(d+1)(1+j\ln h)\le B/16`$. At the equality extraction step the whole residual equality fibre satisfies the original tests and $`|G|\le h^j`$. The two uses of the identity above now apply verbatim. Use the product estimate with deletions and the same payment for the probability of that fibre.

Neither use constructs a sufficiently cheap rule for choosing signals in general.

## Thirty changes on the signed catalogue

Use ten positions per group, in $`C_2^3\oplus C_3`$. Take the seven nonzero binary vectors and three copies of the ternary generator on their respective factors. On the first seven positions prescribe phase one. On the last three prescribe the three cube roots once each. Each binary character matches at least three of its positions, each ternary character exactly one. No four disjoint nonempty zero sums exist. Each using binary positions needs at least three of them. The ternary positions have to be taken all together or not at all.

Repeat this in $a$ independent groups, so the identity works up to degree $`4a-1`$ and disjoint packing gives at most $`3a`$ nonempty zero sums. The allowed binary weights are $`w=0,3,4,7`$ since neither a singleton nor a pair sums to zero, and complementation preserves the sum. Write $b$ for the first ternary position. On the zero sums of one group the polynomials
```math
U=-(w-3)(w-4)(w-7)(1-b),\qquad V=w(w-3)(w-4)b
```
are 84 times the indicators of empty and full respectively. Their degree-four parts agree. Thus $`\prod_i U_i-\prod_i V_i`$ has degree at most $`4a-1`$ and keeps only the two extreme choices over the field of five elements. The next degree already permits $`\prod_i U_i`$, which isolates the empty choice. This proves sharpness on this sequence.

The [literal experiment](../experiments/one_integer_identity_for_all_low_degree_permission_tests.py) uses $`a=3`$ and the [previous permission layout](../experiments/meeting_a_modular_condition_and_a_polynomial_test_at_once.py). Each switch is read as the complement of an actual permission for one edge in its block. The empty graphs and the thirty stars are satisfiable. Inserting a four-clique in even one block makes the input unsatisfiable. For insertions from the empty graphs or deletions from the stars the only accepted endpoints among 32,768 modular possibilities are exactly the two extreme masks. The simultaneous move is necessary **within this list of changes**.

The same replay checks the cyclotomic coordinates separately on twelve positions over $`C_3^2`$, with both coordinates occurring. On 680 positions over $`C_6^4`$ at degree 64, all 1,296 characters match between 113 and 142 times. The previous sufficient length of 65 times the Davenport constant is at least 1,365 because five copies of each of four independent generators avoid zero.

[Lean 4.19](../lean/OneRootAssignmentForEveryLowDegreeMonomial.lean) checks the toggling cancellation, incidence equations given orthogonality and matches, and transfer using an additive map and monomial expansion. A clean archive passed at trust zero with `propext`, `Classical.choice` and `Quot.sound`. Character choice, cyclotomic reduction and the SAT argument above are mathematical proofs outside that check. The unrestricted SIZE obligation remains open.
