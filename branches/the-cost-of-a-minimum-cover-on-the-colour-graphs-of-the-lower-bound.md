# What a minimum cover costs on the colour graphs of the lower bound

[Two minimum layouts](two-minimum-circuits-with-opposite-costs-for-choosing-supported-signals.md) gave different costs on a special SAT sample. That left a potential escape. The graph inputs used in the actual lower bound might always permit cheap choices on circuits admitting a supported proof. We show that **both of the original graph laws have the same obstruction**.

For either law there are two minimum binary circuits computing exactly the same cover. Every accepting proof has a genuine unsatisfiable input supporting the whole proof. Yet the second circuit uses zero information in the ordered test, while the first needs
```math
(1+o(1))N\quad\text{bits},\qquad
N=\Theta\left(\frac{v}{(\ln v)^4}\right),
```
for affine choices, even with unbounded preprocessing. Here $v$ counts SAT variables. This exceeds the cost we would need to reach to force a proof by the previous affine argument. For the more general modular conditions and relative polynomial certificates, we also reach the previous information lower bounds, with their stated parameters.

The example rules out one strategy for [SIZE](../OBLIGATIONS.md). A general **upper** bound on the information that suffices for the given layout cannot beat the previous thresholds merely because the circuit has polynomial size or even minimum size for its function. A theorem assuming **no supported proof** would not face this counterexample.

## The two laws and the original names

Use the [full permission catalogue and graph encoding](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#a-common-distribution-on-actual-sat-inputs) with
```math
n=8\binom v3,\quad t=\lceil(\ln v)^8\rceil,\quad
q=\lfloor t^{1/4}\rfloor-1,\quad B=8\left\lfloor\frac{v-6}{16tq}\right\rfloor.
```
There are $B$ independent graphs on $t$ vertices each. The map $\pi$ uses the static ternary clauses requiring a colour per vertex. For each edge it requires both paddings of every colour conflict precisely when the edge is present. Each raw bit is constant or the indicator of a missing edge. This map is defined even on graphs of probability zero.

In both laws label all vertices independently and uniformly in $q$ colours. Under $`b=1`$ join exactly the differently labelled pairs. Under $`b=2`$ use [independent deletions](supporting-sat-proofs-when-each-modular-test-accepts-many-residues.md#model-and-result) of each such edge with probability $`1/q`$. All samples $X$ are satisfiable. A specified edge is present with probability $`\rho=(1-1/q)^b`$. Put
```math
m=\left\lfloor\frac{\ln2}{-\ln\rho}\right\rfloor,\quad
p=\rho^m=\frac12+o(1),\quad
N=B\left\lfloor\frac{t}{2(q+1)+2m}\right\rfloor.
```
At large $v$ the denominator for $m$ is positive and small, and $`m=\Theta(q)`$. Choose the indicated number of disjoint patches of $`2(q+1)+2m`$ vertices per graph. Different patches have independent internal edges as vectors, although other edges of the same graph can depend on both.

In each patch use these three disjoint sets of raw permissions.

* $R$ is the OR of all permissions for the static clauses and every internal conflict clause on a specified set of $`q+1`$ vertices. $S$ is the same on another $`q+1`$ vertices. Each OR must be true at any satisfiable input, even outside the image of $\pi$, because its all-zero setting requires a clique with too few colours.
* On the remaining $`2m`$ vertices take a matching of size $m$. For each edge take **one** of the raw conflict permissions $`E_j`$. Thus $`E_j=0`$ on the graph inputs means the edge is present. Set $`D=\bigwedge_j\neg E_j`$ and $`L=\bigvee_j E_j`$. Now $D$ has probability $p$.

Take the AND of the outputs of all patches and of the OR $W$ of all remaining permissions. The two versions of a patch are
```math
C_i=(D\land R)\lor(L\land S),\qquad
C'_i=(L\lor R)\land(D\lor S).
```
Here the roles of AND and OR on the matching have changed from the previous block construction. The same [signed rail argument](two-minimum-circuits-with-opposite-costs-for-choosing-supported-signals.md#exactly-the-same-sat-inputs-and-gate-count) gives **minimum size** $`n+mN-1`$. For the two influences of any $`E_j`$, fix the other matching permissions to zero and choose opposite truth values for the two ORs. Every positive rail and both signs of the matching inputs are needed.

The OR $W$ includes all signs on two untouched triples. Any proof at a true name uses at most one permission in $W$, so zeroing an untouched triple other than its triple preserves the entire proof. The result is genuinely unsatisfiable. The pruned functions therefore agree with the original functions.

## Why a whole affine condition is at risk

Recall the [ordered test](how-much-an-affine-condition-must-reveal-to-support-a-sat-proof.md#statement-for-a-shared-circuit) $`M_H`$. Declare any signal whose pruned value is true throughout $H$ to be true. Set remaining negative inputs to zero. Keep other inputs and operations. A successful choice has $`X\in H`$ and $`M_H(X)=1`$. Under the primed layout choose the full cube every time. The positive ORs already work. Under the unprimed layout disclose the $N$ bits $D$ and choose the subcube fixing the matching permissions to zero in the patches with $`D=1`$. There each negative leaf can be held. Elsewhere $L$ and $S$ work directly. This costs at most $N$ bits.

For the lower bound fix $H$ arbitrarily. Say a patch is marked if
```math
H\ \subseteq\ \{D=1\}\cup\{S=1\}.
```
Every success of the first layout has $`D=0`$ at each unmarked patch. Indeed if $`D=1`$ at the sample, the other branch is false, and [the multiplexer inference](../lean/TheConditionForcedByASignedMultiplexer.lean) implies $`D\lor C_i`$ throughout $H$. This implies $`D\lor S`$ throughout $H$. We used only the negative-source property of $D$ and the conjunctions above the patch. No assertion that $R$ stays true everywhere is needed.

Suppose $H$ is affine. Its pullback to **all** binary missing-edge vectors is affine. Ignore an empty pullback. At each marked patch write $s$ for the missing-edge vector on the second clique and $e$ for that on the matching. Within this pullback $`s=0`$ forces $`e=0`$. Hence either

1. a linear form on $s$ has value one throughout the pullback, or
2. $s$ determines $e$ there.

Indeed if zero is missing from the projection onto $s$, a linear functional vanishing on its direction space and equal to one on a translating vector exists. Otherwise the projection onto $`(s,e)`$ contains the origin and is linear. Subtracting two points with equal $s$ proves uniqueness. [The Lean projection lemma](../lean/AZeroCliqueDeterminesTheMatchingOnAnAffineCondition.lean) allows arbitrary mixing with all the other coordinates.

Thus each unmarked patch imposes a local event of probability $`1-p`$. In case two the probability is at most $p$ since the most frequent matching vector is the all-zero vector, independently of $s$. In case one the following parity estimate gives at most $`1/2+o(1)`$ uniformly in the linear form. These are necessary conditions expressed on disjoint sets of vertices. Even if the original $H$ mixes every graph, the local events are independent. Consequently the success probability for each $H$ is at most $`(1/2+o(1))^N`$. Under independent marginals for $X$ and the alleged choice this bound persists. The joint law of an always successful choice is supported on the success event, so relative entropy in bits is at least $`(1-o(1))N`$. This matches disclosure of the patch bits to first order.

## Parity of missing edges in the two laws

For **any** simple graph $F$ on $`q+1`$ vertices, the probability that an odd number of edges in $F$ are missing is at most $`1/2+o(1)`$ as $q$ grows. The error is uniform. It suffices to take an arbitrary sequence of graphs with $a$ edges and pass to a subsequence on which $`a/q`$ has a limit in the extended nonnegative reals.

### Bounded intensity

If $`a/q\to\lambda\lt\infty`$, use [Bhattacharya, Diaconis and Mukherjee, version three, Theorem 1.1](https://arxiv.org/pdf/1310.2336v3#page=2). Their uniform-colouring result applied to the deterministic graph gives a Poisson limit of mean $\lambda$ for the monochromatic edges. In the second law toss all deletion coins, including on the monochromatic edges. The count of deletions has independently the same limit. Overlap has expectation $`a/q^2=o(1)`$. Thus the missing count tends in law to a Poisson variable of mean $`b\lambda`$. Its limiting odd probability is $`(1-e^{-2b\lambda})/2`$, by testing the bounded continuous function $`(1-\cos(\pi x))/2`$.

### Diverging intensity

When $`a/q\to\infty`$, Theorem 1.2 there is a central limit theorem and does not by itself control parity. First fix all deletion coins, if any. With probability tending to one at least half the edges survive this independent step by Markov applied to the number deleted. On the surviving graph of $f$ edges it suffices to get asymptotically fair parity of the monochromatic count, since the deleted edges contribute a fixed parity.

Pair up the labels, allowing one singleton. Reveal only the label group at each vertex. Keep in an auxiliary graph just the edges whose ends landed in the same **pair**. Conditional on this information the within-pair choices are independent fair bits. Each auxiliary edge is monochromatic with indicator one plus its endpoint bits modulo two. Singleton coincidences are fixed. Thus an odd degree anywhere in the auxiliary graph gives exactly fair parity.

Here is a second-moment check that covers concentrated degrees and triangles. Put $`u=2/q`$ and $`p_0=2\lfloor q/2\rfloor/q`$. At vertex $i$ of degree $`d_i\le q`$ in the surviving graph let $`J_i`$ indicate odd auxiliary degree. Conditioned on its own label falling in a pair the number of same-pair neighbours is binomial, hence for $`q\ge4`$
```math
\mathbb E J_i=p_0\frac{1-(1-2u)^{d_i}}{2}
\ \ge\ \frac{d_i}{3q}.
```
Use $`1-(1-4/q)^{d_i}\ge(1-e^{-4})d_i/q`$ and $`p_0\ge3/4`$. In particular the expectation of the sum is at least $`2f/(3q)`$.

For different vertices $i,j$ remove their connecting edge temporarily, if present. This changes their covariance by at most $`3u`$ since the edge reaches the auxiliary graph with probability at most $u$. Let $`c_{ij}`$ count common neighbours. With the connecting edge removed, condition on both endpoints landing in pairs. This multiplies the conditional covariance by $`p_0^2`$ to recover the unconditional one. Each conditional marginal is independent of the two actual pair labels, and either unpaired endpoint contributes zero to the product.

Use signs of the two degree parities instead of indicators. This multiplies covariance by four. With the pair labels fixed, all noncommon neighbours contribute independently. Each common neighbour contributes $`(1-2u)^2`$ to the product of expectations. Its factor in the joint expectation is $`1-4u`$ for distinct pair labels and one for equal pair labels. These differ from $`(1-2u)^2`$ by at most $`4u^2`$ and $`4u`$ respectively. The equal-label case has conditional probability $`1/\lfloor q/2\rfloor\le2u`$. Telescoping products of factors of absolute value at most one gives
```math
|\mathop{\mathrm{Cov}}(J_i,J_j)|\le
3u[i\sim j]+3u^2 c_{ij}.
```
Since $`\sum_{i\lt j} c_{ij}=\sum_i\binom{d_i}2\le q f`$ and $`\sum_i\mathbb E J_i\le 2uf`$, the variance of the sum is $`O(f/q)`$. By Chebyshev the chance of no odd vertex is $`O(q/f)=o(1)`$. This proves the uniform estimate under both laws.

## The same budgets with more general conditions

The next bounds apply to the first layout. They are sufficient obstructions, without a matching upper estimate. Take $`H\subseteq A`$ with a polynomial nonzero at each given member and zero on $`A\setminus H`$ of degree at most $d$. The polynomial and field may depend on the member. Use the original graph law for the corresponding test.

Designate just one patch per graph. If fewer than $`B/4`$ of these are marked, success has probability at most $`(1-p)^{3B/4}`$ by independence. Otherwise there are at least $`B/4`$ different marked graphs. In any such graph we can set the second clique complete and one matching edge absent, leaving other edges alone. On $\pi$ this gives $`S=D=0`$. **Any nonempty subset of these changes exits $H$.** We need no rejection assumption on the original output at the changed inputs.

* For one aggregate equality in a finite abelian group of exponent dividing $h$, use $`b=1`$ and $`d+1\le B/(256h)`$. The [dissociated selection and integer bound](one-zero-sum-change-for-a-modular-test-and-a-long-polynomial.md#what-this-buys-on-an-arbitrary-signed-circuit) give the same success bound $`\exp(-B/(10240h\ln(2h)q))`$. In detail, a maximal selection of size $`r\ge B/(256h\ln(2h))`$ from distinct graphs already bounds the aggregate mass. Otherwise expose its graphs. On the rest, any $`\lceil2h(1+r\ln h+d)\rceil\le B/16`$ changes on distinct marked graphs suffice for a nonempty joint change preserving the equality and certificate from any member of $H$ in the image. This is impossible.
* For arbitrary linear tests with accepted sets in a group of order $`2\le h\le q/4`$, use $`b=2`$. Keep the definitions of $`R,\delta`$ from [the accepted-set bound](supporting-sat-proofs-when-each-modular-test-accepts-many-residues.md#model-and-result), where $R$ there is the regularity parameter and the edge count is $`\binom t2`$. Take any positive integer $j$ with
```math
Rj\ln h\le B/8,\qquad
\lceil2h(1+j\ln h+d)\rceil\le B/16.
```
A success probability above $`\exp(-\delta j)`$ would give [an extracted equality system](supporting-sat-proofs-when-each-modular-test-accepts-many-residues.md#extracting-enough-equalities) after fixing at most $`B/8`$ graphs. Its residual fibre contains a success and implies every original test on the **whole** residual binary cube. Its group has order at most $`h^j`$. At least $`B/8`$ marked graphs are still free. The same integer argument supplies a forbidden nonempty change from that success, preserving the equality and its certificate. Thus the probability is at most $`\exp(-\delta j)`$.

In both cases the smaller number of marks already gives a stronger probability estimate for large $v$. As before, the negative binary logarithm bounds the information from below. These results charge signals on the actual graph inputs. They remain compatible with the existence of very easy accepting proofs on those same inputs.

## Checks

The [finite tests](../experiments/pricing_affine_choices_on_the_colour_graphs_of_a_minimum_cover.py) compute the largest probability of odd parity over every subset of the edges of one clique. They enumerate exact colouring weights, push them through each independent deletion and take the binary character transform. The asymptotic error really is needed.

| Colours | No deletions | Independent deletions |
| ---: | ---: | ---: |
| 3 | 7/9 | 143/243 |
| 4 | 3/4 | 37/64 |
| 5 | 88/125 | 1733/3125 |

At four colours both maxima exceed the matching probability 9/16 for lengths two and one respectively. On one 14-vertex graph with four colours and six reserve variables the replay checks both signed implementations on **562,400** raw permissions. With one matching edge each uses 562,400 binary gates and with two each uses 562,401. The run verifies the two negative clique tests, all sampled positive controls and the genuine negative supporters after both untouched-triple deletions. It checks every name in an active proof of at least 562,313 visited names. This finite example tests the wiring and probability calculation only.

A clean archive at `690c88c77` reproduces these checks. [Lean 4.19](../lean/AZeroCliqueDeterminesTheMatchingOnAnAffineCondition.lean) verifies the projection alternative at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The [earlier guard lemmas](../lean/TheConditionForcedByASignedMultiplexer.lean) cover the inference about a marked patch. The probability calculation and assembly are mathematical arguments outside Lean. The comparison with uniform colouring uses Theorem 1.1 for bounded intensity. The search for local limit and parity estimates left the growing-intensity step to the pair argument here. No novelty verdict is needed.
