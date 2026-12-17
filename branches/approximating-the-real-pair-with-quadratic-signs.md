# Approximating the real pair with quadratic signs

December 17, 2026. BIAS, family 947, r1880. I tried to implement the [exact Walsh argument](when-four-parity-answers-force-the-real-pair-only-at-exact-consistency.md#an-exact-program-on-the-actual-words) without its exponential table. There are two results.

* A small residual in **counting** norm gives a bounded score on a genuine measurement. A polynomial list of quadratic signs implementing the residual would even permit deterministic prefix search, with no unknown bit supplied. One can optimize every real coefficient on a given menu in polynomial time.
* Some true-pair inputs require exponential coefficient mass in this implementation, even with no bound on the number of signs. The example allows every printed position. It also limits proving a signed gain by adding squares. The bound on the squares is weaker and given below. The obstruction survives dense polar matrices whose linear Fourier cost is exponential.

This does not separate the classes. The actual words on the simplest adverse inputs are easy to find from the activation. The comparison concerns an implementation and a way of proving a score.

## From the Walsh equations to an address score

Let $H$ be the proper unique old formula of [the power construction](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source), $c=1$, $`m=2^k`$, $`n=\lfloor m/k^3\rfloor`$, with solution $x$. Let $`V_i`$ be the indicator of violating clause $i$. A multiplier $`h_i`$ may be any real function of the input word $y$. Set

```math
 f=1-\sum_i V_i h_i,\qquad
 S(P)=\sum_y f(y)(-1)^{P\cdot y},\qquad B=\sum_y f(y)^2 .
```

The old-word constraints in the exact program say that signed expectations of each $`V_i`$ times any character vanish. Consider optimizing a convex loss on these equations using normalized inner product $`2^{-n}\sum_P`$ on mask vectors. If $w$ is the vector of character means of the point $x$ and $e$ the corresponding vector for the uniform distribution, then $e$ is the spike at zero. Every gradient $G$ pulled back through the homogeneous violation equations satisfies $`\langle G,w\rangle=0`$. This applies also to a subgradient chosen by the same chain rule. Thus the loss difference from $e$ to $w$ is at most $`G(0)2^{-n}`$ by convexity. Bounded gradients give exponentially small contrast there.

Instead retain the spike analytically. At nonzero masks $S$ is the negative of the unnormalized transform of the sum of masked violations. If $B$ has known polynomial upper bound $`B_0`$ and $S$ is computable in polynomial time, use the first uniform aggregate row $`(p_0,P)`$ and the first proposed bit $`z_1`$. The score is

```math
 (-1)^{z_1+p_0}\frac{\max(-T,\min(S(P),T))}{T},
 \qquad T=4B_0 .
```

We can give zero at $`P=0`$. An independent proposed address has mean zero. At the real one the correlation before clipping or scaling is $`f(x)=1`$, by orthogonality. Parseval gives $`\mathbb E S^2=B`$. The loss from clipping is at most $`B/T`$, and dropping the zero mask costs at most $`\sqrt{B/2^n}`$. This is an inverse-polynomial signed gain for all sufficiently large sizes. Computing to error $`1/(8T)`$ on the scaled score suffices. The [one-row recovery argument](../metrics/2026-12-17-rp-gap.md#a-direct-test-for-progress) would apply, with input-independent time caps. The construction of the multipliers must succeed uniformly. Existence alone does not provide them.

For the proposed implementation use real linear combinations of signs $`\sigma_q(y)=(-1)^{q(y)}`$ of arbitrary binary quadratics, including linear and constant terms. Multiplication by an affine flat indicator is allowed by the same cost measure, since its Walsh expansion has coefficient mass one for a nonempty flat. Keep the flat implicit for computation. Compute $S$ by solving affine systems, then summing each restricted sign by binary elimination. A mixed pair term $`ab+aL+bM`$ sums over $`a,b`$ to $`2(-1)^{LM}`$, leaving another quadratic. A final linear sign has zero sum unless constant. The same applies to each product of two terms and any additional prefix restriction.

On a fixed polynomial-size menu of these terms times violations, form the exact Gram matrix in counting measure, retain independent columns, and solve the normal equations against one. The entries are integers of $`O(n+1)`$ bits and minors have polynomial bit length by the determinant expansion. This attains the least possible $B$ on that menu. With rational coefficients of polynomial bit length one can compute squared energy in each prefix. Keep just prefixes of energy at least one. Each true word survives, and there are at most $`\lfloor B\rfloor`$ surviving prefixes at any length. Verify leaves. This works also on the **actual signed print** with its two solutions, or on pairs with the inequality gates. If a uniform algorithm found menus attaining polynomial energy on all such prints, stop at the promised polynomial limits even off promise, and output a differing position once the two words are verified.

[Labib and Russo, Theorem 1](https://arxiv.org/pdf/2612.22763v1#page=2) concerns approximation of tensor powers of the $T$ and CCZ states by stabilizers. A point indicator here is itself a stabilizer. Even the sum of two point indicators has a two-term description given the answers. Thus the direct approximate-rank comparison does not give the needed bound. I use the placement of the clause violations instead.

## Bounds for the implementation and the proof of a gain

Write $`A_2(g)`$ for the minimum sum of absolute coefficients of $g$ in quadratic signs. The dictionary is finite and spans by linear characters. Write $`\|g\|_2^2=\sum_y g(y)^2`$ on the relevant whole cube. Fix the correction cap $h$. At every sufficiently large size there are genuine prints with the following properties for some $`a\gt0`$ and $`C_h`$ independent of size.

1. On the old formula, on the full signed print or on the two copies with complete inequality gates, every choice of multipliers obeys

```math
 1\le e^{-an}\left(\|1-\sum_i V_i h_i\|_2+\sum_i A_2(h_i)\right). \qquad (1)
```

2. On the two copies with inequality, let $p$ be the mean separation indicator of **any** distribution of allowed cuts, fixed after seeing the print. Consider the identity on all assignments

```math
 p-\beta=\sum_i V_i h_i+\sum_j F_j^2+R .
```

Then

```math
 \beta\le \frac12+C_h\frac{\sqrt{k}}m
       +e^{-an}\left(\|R\|_2+\sum_i A_2(h_i)\right)
       +O\left(\frac{\log^2 n}{n^2}\right)\sum_j A_2(F_j)^2 . \qquad (2)
```

Here $`V_i`$ always ranges over the actual clauses of the chosen system. Arbitrary real coefficients, unbounded finite dictionaries and all cancellations are allowed. In particular a fixed increase in the constant above this bound with small residual and subexponential violation cost needs square cost $`\Omega(n^2\sqrt{k}/(m\log^2 n))`$. This grows nearly linearly in $n$. The sufficient transfer constant can be raised above $`C_h`$. These estimates do not identify the smallest sufficient constant.

3. On the old cube replace $p$ by the [averaged address gain](when-an-average-address-gain-is-hard-to-certify.md#the-statistic-and-the-charge) $D$ for **any** bounded public score, its negative or its square. Then the first two terms $`1/2+C_h\sqrt{k}/m`$ on the right of (2) can be replaced by $`e^{-an}`$. Indeed for $`t=26k`$ the address Walsh expansion has only nonconstant modes after subtraction. At each such mode $u$ the induced old mask is uniform since $`u^T Q`$ is uniform. Even conditional on that mask the score coefficient has magnitude at most one. Thus each normalized Walsh coefficient of $D$ is at most $`2^{t-n}`$ in magnitude. Consequently $`\|D\|_2\le 2^t`$, and $`\|D^2\|_2\le 2^{t+1}`$. Apply the norm bound in the proof below, decreasing $a$ if necessary.

The [linear-character cost comparison](when-an-average-address-gain-is-hard-to-certify.md) already gives exponential cost for both kinds of terms in its own norm. For a quadratic with polar rank $r$, the linear character cost is $`2^{r/2}`$ while $`A_2=1`$. The weaker charge on the squares here matters. The estimates do not preclude large signed coefficients of polynomial bit length.

## The lifted old formula

Use the [seven-place forbidden tuples and compatible laws](how-many-parity-tables-are-needed-to-find-the-real-pair.md#the-old-clauses-before-hiding-any-positions) on $N$ ternary variables. Use the unsatisfiable logical system directly. Encode the variables by indicators with domain checks, compute the forbidden tests by binary gates and forbid each violation. Reduce to proper ternaries as there. Split high occurrences by copies joined by a directed cycle of implications. Pad each short clause by all signs on fresh bits, which may be set to zero in the intended evaluation. There are at most $`C_0N`$ logical names, each a Boolean function of at most seven ternary variables. Incidence is bounded by a constant. On a local support the clause violations vanish. The same source proves positive semidefiniteness for a simultaneous list of functions, each on at most $`\rho N`$ ternary variables for some constant $`\rho\gt0`$, using the common random coefficients and the equivalence classes of characters with nonzero mutual mean.

We need one strengthening of the [majority construction](false-addresses-in-the-leading-space-of-a-signed-clause-walk.md#a-hard-old-branch-with-a-single-real-setting). Every **pair** of distinct positions before the occurrence split must have positive probability of turning into two independent private coins.

### One layer

Replace every input bit by a majority of nine, expressing each signed majority as the conjunction of the disjunctions of all five corresponding signed positions. Distributing one clause gives a constant number of clauses of length fifteen. Split each into a private path with $`d=13`$ ternary clauses. With $`p_0=1,p_d=0`$, write the clauses

```math
       \neg p_{j-1}\lor D_j\lor p_j,\qquad 1\le j\le d .
```

Here $`D_1,D_d`$ contain the first and last two original literals respectively, and the other $`D_j`$ contain one each. Omit the endpoint constants. Existence of path values is equivalent to satisfaction of the long clause. Call the nine-way positions and these private path positions **raw**. Split high occurrences and pad as above to get another bounded-incidence proper formula. Choose the same incidence cap at every layer, for instance by splitting all repeated names. The count increases by at most a fixed factor per layer.

For a random substitution choose in each nine-tuple four exceptional slots uniformly. Give each of the four, independently, a private coin or a fixed zero or one, each with positive constant probability. All five ordinary slots take the intended input bit. A private coin will later be averaged uniformly. The statuses and fixed bits are chosen now. No other position at this layer will read that coin before copying.

For each path pick one ordinary literal in each successive group of five. Their values $`A,B,C`$ are the three intended literal values. In the usual substitution the path bits are one until the first chosen clause, $`\neg A`$ starting there, $C$ starting at the middle one and zero starting at the last one. Only the middle selected clause can fail, precisely on the parent violation. This statement holds identically on the whole input cube.

Also allow up to two designated path bits to be independent private coins if each of the intervening intervals of clauses, including both exterior intervals, has a fixed true literal. To be precise, a split at $`p_j`$ divides the clauses after $j$. In an interval set path bits before a fixed true clause to one and those from that clause on to zero, respecting the two boundary values which may be arbitrary. Every clause then holds. Pick the usual option and every permitted coin option with probabilities bounded below by a positive constant, independently by path given the nine-tuples. Copy all occurrences identically and set padding to zero.

Any two distinct raw slots can be private coins together with probability bounded below. For two nine-way positions request both as exceptions. For two designated bits in one path, the three disjoint intervals offer three distinct literal positions to fix true. For a path bit and a nine-way slot, the two intervals each contain at least two positions, so can avoid that slot. For distinct paths the two pairs of intervals offer four sets of size at least two. The two from either path are disjoint, so every subfamily of at least three has union of size at least four. Choose distinct representatives by the marriage condition. Thus at most four exceptions in a nine-tuple are ever requested and no contradictory signs are requested on one slot. Each event uses independent choices in a neighborhood of bounded size. Each such choice occurs in a bounded number of neighborhoods by the incidence cap.

### Two consequences for any fixed questions

Take a binary quadratic on the raw positions and let $r$ be the rank of its alternating polar matrix. After substitution the rank on private coins alone is at least $`\gamma r`$ except with probability $`e^{-\Omega(r)}`$, with a fixed $`\gamma\gt0`$. Here and below ranks of zero need no test.

To see this, take an off-diagonal one of the current alternating matrix. Expose the two neighborhoods for its endpoints. With conditional probability at least a constant both positions become coins. On success use the invertible two-by-two principal pivot, taking the alternating Schur complement. On failure just delete the pair. In either case delete every remaining position sharing a choice with those exposed. Rank drops by at most a fixed constant per step. Until a fixed fraction of $r$ trials is reached the remaining alternating matrix therefore has another such pair. A binomial lower-tail bound applies by coupling each fresh trial to an independent coin of the lower success probability. **Only successful pivots are eliminated.** Their union gives a nonsingular principal matrix of the original polar, since restriction to later selected indices commutes with taking each earlier Schur complement. As coin positions are not read anywhere else on the raw layer, that matrix is a submatrix of the coin polar.

For a quadratic sign on coins of polar rank $b$, averaging has magnitude at most $`2^{-b/2}`$, even with all other variables fixed. Indeed squaring the bias and changing variables to the displacement leaves only displacements in the radical. The residual sum there is either full or zero, by character orthogonality. The same calculation with a linear twist shows that the nonzero Fourier masks form an affine space of dimension $b$, with coefficients of magnitude $`2^{-b/2}`$. A sequence of lower substitutions cannot undo the pointwise bias bound obtained by averaging the first coins.

The second consequence concerns a fixed affine space of linear masks of dimension $j$. Substitution followed by averaging coins kills every sign having a nonzero coin label. The surviving masks on the input bits are empty or in an affine space of dimension at most $`\theta j`$, for some fixed $`\theta\lt1`$, except with probability $`e^{-\Omega(j)}`$. Indeed take $j$ independent pivot coordinates for the direction space and greedily keep a fixed fraction with disjoint neighborhoods. The positions made private coins are independent tests of the masks. A positive fraction succeeds except for the stated tail. Setting other positions to constants or repeated bits cannot increase dimension. Separately a single raw mask of weight $w$ survives with probability at most $`e^{-\alpha w}`$ for an absolute $`\alpha\gt0`$, by the same disjointness argument. All estimates apply after first collapsing the occurrence copies and fixed padding.

## A signed test with small counting norm

Apply a constant number of these layers, specified below. Enable the final unsatisfiable formula with a new bit $g$. For a ternary clause with literal values $`A,B,C`$, print on a fresh $u$ the two clauses

```math
 (A\lor B\lor u),\qquad (\neg u\lor C\lor\neg g).
```

At $`g=0`$ pin every final variable to zero and every $u$ to one. Use a positive fraction of the old names as free fillers for $`g=1`$, all pinned zero otherwise. Pin by implications padded with both signs. Two extra bits may be forced to zero unconditionally by printing all paddings of their units on two other names per bit, then used as padding. All clauses are proper. A disjoint arbitrary unique old payload on up to a quarter of the positions is also possible. With $`N=\Theta(n)`$ sufficiently small compared with $n$ everything fits, since all layer counts are fixed. The only solution has $`g=0`$. All pins and copy constraints are real clauses.

For the signed test take $`g=1`$, $`u=C`$, make all copies identically, fix any payload at its solution and use the layer substitutions. The clauses disabling the pins now hold. Each final violation pulls back to zero or a single logical clause violation, independent of the private coins. This holds through all the layers by the path calculation.

For the full print, use the [affine lift on the old fillers](how-many-parity-tables-are-needed-to-find-the-real-pair.md#returning-to-the-physical-two-words). Choose the measurement matrix onto on these fillers. Clamp the outer guard and markers to zero. Give the old raw measurement rows fixed answers realizing a proposed address, solving the pivot fillers and leaving $`\Omega(n)`$ other fillers independent. Put the actual values at the rest of the gates for those inputs and address. For the pair take both array endpoints. Every gate now reads a constant or an affine form on the old inputs. This holds also for complete inequality gates on corresponding XORs followed by an OR chain, as the XORs are fixed and the two endpoints differ. All new clauses hold. Thus the only violations that survive are the ones just described. Retain the free fillers also in the old-only calculation.

Use a small constant $`\delta\gt0`$. On formal logical bits define a signed functional $`L_0`$ on linear characters of weight at most $`\delta N`$ by their intended local means. Give heavier masks mean zero. Extend linearly to functions on the whole logical Boolean cube. For $`14\delta\lt\rho`$ the local means are defined and agree on small supports. We have

```math
 |L_0(F)|\le U\|F\|_\infty,\qquad
 U=\sum_{j\le\delta N}\binom{\lceil C_0N\rceil}j
   \le \exp(O(\delta\log(1/\delta)N)).
```

This follows by bounding each Fourier coefficient by the supremum. Any function on at most $`\delta N`$ logical bits receives its genuine local expectation. A list of functions each on at most $`\delta N/3`$ logical bits therefore has a positive semidefinite product matrix under $`L_0`$, by the simultaneous positivity already cited.

At fixed substitution average over all private coins and free fillers, then apply $`L_0`$. For every function $F$ the resulting value has magnitude at most $`U2^{-\Omega(n)}\|F\|_2`$. Indeed for any fixed logical bits and private coins the free filler choices give distinct physical words. Use Cauchy–Schwarz with counting norm. The estimate passes to mixtures over the substitutions and over addresses.

## Choosing the constants and the mixture

Refer each question first to the last raw layer together with free fillers, before applying any random substitutions. Copies have already been collapsed. Count the free fillers as private coin positions with success probability one. All the rank estimates still apply. Below, the **distance** between two quadratics is the rank of the difference of their polar matrices on that layer. It is a pseudometric by rank subadditivity.

Choose $`\delta`$ small enough that the logarithm of $U$ is less than half the exponential rates in the first coin-rank test and in its bias bound for $`r\ge N`$. This choice is independent of the number of layers. Then choose $`\lambda\gt0`$ so small that $`2^{\lambda N}e^{-\alpha\delta N/100}`$ is exponentially small. Use enough layers for repeated multiplication by $`\theta`$ to bring $`4N`$ below $`\lambda N`$, and one last layer. All are independent. For a fixed affine space of masks of dimension at most $`4N`$, the following holds with failure probability $`e^{-\Omega(N)}`$.

* First its surviving projected dimension falls below $`\lambda N`$. Test contraction only while it is at least that large. Conditional on all earlier projections the next layer is fresh. Empty spaces stay empty.
* By a union bound every surviving mask before the final projection has raw weight at most $`\delta N/100`$ **if it survives that projection**. Collapse copies and padding before measuring this weight. Thereafter its logical weight can only decrease. The whole surviving space then touches at most $`\delta N/50`$ logical positions because each active coordinate occurs in at least half its masks.

These estimates do not assume that the original masks have small supports. In particular they apply to the full Fourier support of a quadratic sign of rank at most $`4N`$, and to sums of two affine supports of dimensions at most $N$ each.

Use the [one-print choice of late data](how-many-parity-tables-are-needed-to-find-the-real-pair.md#one-print-and-all-the-cuts). Here are the details needed for the new layers. Before the late data, test all sums of up to $`2h`$ early positions in the two words. Their linear parts are fixed on the last raw layer. There are only $`\exp(o(N))`$ of them. With probability tending to one, every such sum with zero coin label has logical support at most $`\delta N/100`$. For a fixed set of positions, the union of supports of the zero-label space has at most twice that size. Its moments under $`L_0`$ are genuine local means. All nonzero labels average to zero. Hence the answers on the set have a nonnegative probability law, by sampling this small logical support and taking a uniform extension along the independent coin directions. This is exactly the annihilator of the zero-label space.

Take the same uniform mixture of measured parameters with nonzero endpoints and distinct hits as in that calculation. For a given cut, the ordinary parity in the separation cancels on all common positions. The correction needs only the local distribution just constructed and the visible late positions. Before averaging over the late choices it gives a bounded conditional correction with value one on the sign scale when no visible position changes. The earlier [simultaneous estimate](when-four-parity-answers-force-the-real-pair-only-at-exact-consistency.md#the-simultaneous-cut-estimate) thus applies unchanged. Fix late data satisfying the genuine promise and the public checks with at least half the substitution probability passing the support tests and that simultaneous estimate. As before this follows from the common high-probability estimates and the genuine promise of probability bounded below. For a single word use the first endpoint of this mixture. In the old formula no late checks are needed.

Let $L$ be the resulting functional averaged over substitutions conditioned on this one good event and over the chosen parameters. No later certificate is used to define $L$. Conditioning increases any subsequent failure probability by at most two. We have

```math
 L(1)=1,\qquad |L(F)|\le e^{-\Omega(n)}\|F\|_2,\qquad
 L(p)\le 1/2+C_h\sqrt{k}/m .
```

The last assertion is for the actual two-copy cut problem. The norm bound uses the positive fraction of free fillers, with $N$ small enough compared with $n$.

## Testing a violation

At a fixed address take any sign $`\sigma_q`$, with rank $r$ after the affine pullback. A surviving violation $`V_i`$ becomes a logical violation of width three. For $`r\ge N`$ the coin test bounds the supremum of the coin-averaged sign by $`2^{-\gamma r/2}`$ except with exponentially small probability. The violation is independent of the coins, so applying $`L_0`$ and paying $U$ also on failure costs $`e^{-\Omega(N)}`$ in expectation.

For $`r\lt N`$ the surviving logical masks of the sign together involve at most $`\delta N/50`$ sites except with exponentially small probability. On success the local expectation with the violation is zero. There is a precision issue on failure. The final weight test alone need not beat $U$. Use the following split, which also applies with the violation omitted.

1. If at any contraction stage a dimension at least $`\lambda N`$ fails to contract, the exception probability may also be too large compared with $U$. To control **all** failure cases we choose an extra initial segment of layers, as detailed next.
2. For any projected sign with surviving Fourier dimension at most $`\lambda N`$, its coefficients after coin averaging are bounded by one. Multiplying by a clause violation costs at most one in Fourier mass. Thus its functional value is bounded by $`2^{\lambda N}`$, even if the weight test fails. Decrease $`\lambda`$ initially so that $`2^{2\lambda N}e^{-\alpha\delta N/100}`$ is exponentially small.

For the extra segment, allow $J$ consecutive trials of the dimension test while the dimension is at least $`\lambda N`$. The required number $b$ of successful contractions from $`4N`$ depends only on $`\lambda,\theta`$. If the dimension stays large until the end, at least $`J-b`$ trials have failed. Each such failure, conditionally on earlier trials, has probability at most $`e^{-\kappa\lambda N}`$ for a fixed $`\kappa\gt0`$. Use $`2^J e^{-\kappa\lambda N(J-b)}`$ as a bound. Choose the constant $J$ large enough to beat $`U^2`$ by an exponential factor. Use this many trials before the final weight test throughout. A dimension below threshold cannot return to it. The initial incidence cap and all contraction constants are uniform. This justifies integrating the exceptional cases even for a dictionary of unlimited size.

We obtain, uniformly over all quadratics and clauses,

```math
 |L(V_i\sigma_q)|\le e^{-\Omega(n)} .
```

This proves (1) by linearity and the counting-norm estimate. It applies to arbitrary sums of terms restricted to affine flats as well.

## Why nearby quadratic signs have a common positive matrix

Fix one address and a list of at most $`n^4`$ signs. Work first at one substitution. For every centre $`q_c`$ in the list and every two members $`q_i,q_j`$ at distance at most $N$ from it, test the affine sum of the Fourier supports of $`\sigma_{q_i+q_c}`$ and $`\sigma_{q_j+q_c}`$. Include self-pairs. Each dimension is at most $`2N`$ before projection. Use the same coin choices for the entire list. With probability $`1-e^{-\Omega(n)}`$ the surviving masks of every such sum have the stated small logical support.

On this event the conditional product matrix of the original signs in each ball is positive semidefinite. To check it, multiply every sign in the ball by its centre sign. This leaves every product unchanged. Expand each translated sign in linear characters on the raw positions. Separate all these characters by their labels on **all** the coins. Different labels have zero inner product. For one label choose a reference character in the class and multiply the class by it. Each resulting character depends on at most $`\delta N/100`$ logical positions, since its original mask is a surviving sum in the tests. Their Gram matrix under $`L_0`$ is positive semidefinite by the simultaneous argument. Recombining the classes and the real Fourier coefficients proves the assertion. This construction does not infer positivity on the full list from positivity in each ball.

Write $K$ for the product matrix after averaging substitutions at this address. Every ball submatrix has quadratic forms nonnegative up to $`e^{-\Omega(n)}`$ on coefficient vectors of unit absolute sum. Here too a bare probability estimate times $U$ would be insufficient. For all pair sums of rank at most $`4N`$ require the first $J$ contractions to succeed in bringing dimensions below $`\lambda N`$, and for larger ranks require the first coin test. Failure of this preliminary event costs $`e^{-\Omega(n)}`$ even times $U$, by the chosen constants and a polynomial union bound. Conditional on preliminary success every entry has magnitude at most $`2^{\lambda N}`$ before the final weight test, by the Fourier estimate or high-rank bias. The exceptional contribution for that test, including all centre triples, is exponentially small by the strengthened choice of $`\lambda`$. Bounds on coincident events here use the unconditioned probabilities multiplied by at most two.

In addition, for distance $`r_{ij}`$ one has fixed constants $`c,C\gt0`$ such that

```math
       |K_{ij}|\le C e^{-c r_{ij}} .
```

For $`r_{ij}\ge N`$ this follows from the coin-rank bound with $U$, since the initial raw size is at most a fixed multiple of $N$. Below $N$, on the successful support event the sign product averaged over coins involves small logical support. Its functional value is then bounded by the true supremum, at most one, and at most $`2^{-\gamma r_{ij}/2}`$ on the coin-rank success event. The coin-rank failure costs $`e^{-\Omega(r_{ij})}`$. Charge the support exceptions as before.

## Passing from balls to arbitrary squares

Use the preceding matrix at one address. For each list member $i$ put a unit vector $`w_i`$ on the index set of centres. Start with components $`e^{-b r_{ic}}`$, $`b=12\log(n)/N`$, zero the components at distance greater than $N$, and normalize in Euclidean norm. The untruncated norm is at least one and the deleted part has norm at most $`n^{-10}`$. Before truncating, the triangle inequality bounds each component ratio between $`e^{-b r_{ij}}`$ and $`e^{b r_{ij}}`$. Normalization costs at most one more such factor. Using this when $`b r_{ij}\le1`$ and the trivial distance bound otherwise gives

```math
  0\le 1-\langle w_i,w_j\rangle
   =\tfrac12\|w_i-w_j\|^2
   \le C'(b^2 r_{ij}^2+n^{-20}).
```

For real coefficients $`a_i`$ with $`\sum_i |a_i|=1`$, apply ball positivity to each vector $`(a_i w_i(c))_i`$ supported in the ball about $c$, and sum over all centres. This bounds the quadratic form with entries $`K_{ij}\langle w_i,w_j\rangle`$ below by $`{-e^{-\Omega(n)}}`$. Removing the new factor costs at most $`O(b^2+n^{-20})`$ since $`r^2 e^{-cr}`$ is bounded. The result is uniform in the address, so we may average.

Finally take a representation of any $F$ with coefficient mass one. Sample $`n^4`$ independent signed terms with those absolute weights and average. The expected square of the average as a function is $`n^{-4}+(1-n^{-4})F^2`$. Applying $L$ and the finite-list estimate gives

```math
 L(F^2)\ge -O(\log^2(n)/n^2).
```

Rescale and sum to obtain (2). This is the cost of using a local positive matrix in this argument. It leaves open a stronger estimate, large-coefficient cancellation and implementations that recover the real words without a residual or this proof of their advantage.
