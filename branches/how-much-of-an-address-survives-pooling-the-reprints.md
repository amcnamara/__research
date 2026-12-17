# How much of an address survives pooling the reprints?

December 17 UTC · BIAS · r1877 · family 947.

**Question.** Can one recover the sign of the genuine displacement by pooling the changes made at old positions, without attributing the changes to particular names? Give the score the joint histogram across all reprints, the ordered list of auxiliary masks and arbitrary information about the old formula. Even give it the satisfying word for an upper bound. For a balanced word and any exchangeable assignment of positions to the bins below, inverse-polynomial correlation requires that this very histogram already guess the **entire displacement row** with inverse-polynomial probability. For fresh masks, at the transition the best parity correlation and this probability agree to relative error tending to zero.

This is a restriction on a proposed score. The actual generator sees every column and can retain the whole row at once. Recovering that public row leaves the main problem of predicting its inner product with the **unknown** word. The bound below does not apply to arbitrary algorithms on signed clauses, including direct search.

## Two shifts at one measured bit

In the [paired test](two-address-reprints-can-test-a-whole-list-of-coefficient-changes.md), take the measured payload $X$ to be the original raw bits and their complementary copies. Thus $n$ is even, exactly half its bits are one and the extension is unique. Enforce each complement by the two binary clauses padded with both signs of a pinned private bit. Pins have the ordinary proper ternary realization. Measure only this payload in the shifts. Use the same proper padding and polynomial parameters as in that test.

Draw a base print and a uniform binary challenge row $u$ of length $n$. On reprint $j$ add $`u+d_j`$ to one private measurement chain and $`d_j`$ to another in the first root bit, with addition over the binary field. The $r$ auxiliary masks are independent of $u$ and can have an arbitrary joint law. Before fixing the uniform base rows, every individual reprint still has the prescribed marginal measurement distribution for masks chosen independently of those rows. The only displacement of the measured bits in **every** reprint is the same unknown bit $`u\cdot X`$. Use fresh late coins for the score draws.

For instance compare joint statistics of pure parities on all the reprints at the two possible addresses. Use the same proposed displacement throughout, recompute the downstream outputs for each, include the distinctness gates and give failed draws zero score. This works because the two readings at early names cancel within each parity. Raw parity masks need not be short. For corrections, any additional readings must have their own consistent evaluations as in the paired test. We use no corrections here. The centered score for a bounded joint statistic $S$ is

```math
S(u\cdot X)-\frac{S(0)+S(1)}2
 =(-1)^{u\cdot X} F(u),\qquad F(u)=\frac{S(0)-S(1)}2 .
```

This identity concerns functions bounded in absolute value by one. One can compare the genuine response to a shared fair displacement even on jointly dependent reprints. An alternative substitutes a common independent raw word and recomputes all complement copies. Averaging its parity over this word gives zero unless the two halves of $u$ agree, in which case it gives the sign of the parity of the second half. This changes the centered expectation by at most $`2^{-n/2}`$ even for a score depending on $u$. Resampling different copies at different reprints would change the comparison.

Fix the old data and all side information independent of $u$, including $d$. Restrict the conditional mean of $F$ to depend on $u$ through the multiset of columns of length $r$
```math
\big\{\,(u_i+d_{1i},\ldots,u_i+d_{ri}):1\le i\le n\,\big\}.
```
The statistic may use arbitrary functions of that multiset, including all moments. The restriction concerns the **response difference**. Merely choosing a common parity sampler does not establish it if the actual evaluation also reads the locations of the changes.

## Exact projection

Write $`s=u+d_1`$. Give each position the bin label
```math
W_i=(d_{2i}+d_{1i},\ldots,d_{ri}+d_{1i}).
```
The histogram is equivalent to the number of ones of $s$ in each bin. The scorer knows the sets of positions in those bins. Conditionally on the counts, the assignments are uniform over the permutations within each bin. The known phase from $`d_1`$ has no effect on the following absolute bound.

For a bin of size $m$, weight $a$ of $X$ there and count $j$, the mean sign on that bin is
```math
\frac{[z^j](1-z)^a(1+z)^{m-a}}{\binom mj}.
```
Multiply these independent means. The optimal absolute signed correlation $`\Phi`$ with the whole sign, when $X$ is granted, is the expected absolute value of this product. Indeed the conditional sign of the product attains it and randomization cannot help. For fixed bins the projected sign is the uniform average of the distinct characters obtained by permuting $X$ within bins. Therefore its squared norm is the reciprocal of their number by orthogonality. Writing $`m_b,a_b`$ for the sizes and weights, we obtain

```math
O=\prod_b\binom{m_b}{a_b},\qquad
A=\mathbb E\frac1O,\qquad
A\le\Phi\le\sqrt A .
```

The expectations include the bin experiment. Both inequalities follow from the absolute projected sign being in the unit interval. These estimates require no independence among the masks. A direct consequence for every scheme with $`\Phi\ge\delta`$ is
```math
 \Pr[O\le 2/\delta^2]\ge \delta^2/2 .
```
In such a placement at most $`\log_2(2/\delta^2)`$ positions disagree with their bin majority, counting ties by either convention. This follows from $`\binom{m}{a}\ge 2^{\min(a,m-a)}`$. If there are only $l$ nonempty bins, the number of possible words meeting the orbit bound is at most
```math
 2^l\binom{l+\lfloor\log_2(2/\delta^2)\rfloor}{l}
 \frac{2}{\delta^2}.
```
Choose the majority bit of each bin and the minority counts with this total budget. Each admissible profile then has at most the displayed orbit budget in words. For logarithmically many bins and polynomial reciprocal advantage the list size is polynomial. The bin assignment must already have concentrated the possible old word to this extent on the contributing trials.

## Exchangeable placements

Let $G$ denote the best probability of specifying all of $u$. Conditional on bin sizes the success probability is
```math
 G_m=2^{-n}\prod_b(m_b+1).
```
Every attainable histogram gives one correct guess out of all $`2^n`$ equally likely rows. For each bin one can simply assign the given number of ones to its first positions. This guess does not use $X$.

Suppose that, conditional on bin sizes, the assignment of positions is uniform. This allows arbitrary dependence among sizes and any side information about $X$ independent of $u$. Let $`U_b`$ be independent uniforms on the integers from zero to $`m_b`$. Sum the inverse orbit size over all placements of the balanced support. The multiplicities cancel, giving
```math
 \frac{\mathbb E[1/O\mid m]}{G_m}
 =\frac{\Pr[\sum_b U_b=n/2]}{\Pr[\mathrm{Bin}(n,1/2)=n/2]}.
```
The numerator lies between $`1/(n+1)`$ and the denominator. For the lower bound it is a central maximum of a symmetric unimodal distribution. For the upper, replacing each uniform by a fair binomial on the same interval can only increase the central probability. Indeed, each symmetric unimodal sequence is a nonnegative mixture of uniforms on nested central intervals, and convolution of two such uniforms has a symmetric trapezoidal profile. Against the sum of all the other terms, the central probability weights positions in decreasing order from the center. Each binomial puts at least the uniform mass in every central interval. The argument includes half-integral centers. Thus
```math
 \frac{G}{n+1}\le A\le G,\qquad
 \frac{G}{n+1}\le\Phi\le\sqrt G .
```

Exchangeability matters. Group equal copies of the same old bit, keeping complementary groups separate. With two copies of each measured site, every bin is pure, so $`\Phi=1`$ when $X$ is granted. Yet $`G=(3/4)^{n/2}`$. The grouped challenge still calls for the old bit on each group with odd count. The construction has supplied no such values.

## Fresh masks and a few additional reads

For independent uniform masks, positions go independently to $`B=2^{r-1}`$ bins. The full-row guess has a useful exact expression. Write $`(B)_i`$ for the number of ordered lists of $i$ distinct bins, zero above $B$. For $T$ a fair binomial with $n$ trials,
```math
 G=\frac{n!}{(2B)^n}[z^n]\big((1+z)e^z\big)^B
   =\mathbb E\frac{(B)_T}{B^T}.
```
The first equality sums $`G_m`$ over multinomial placements. Expand the binomial factor for the second. Thus guessing the row costs a birthday test on about **half** the positions. Requiring all bin labels distinct is unnecessarily expensive.

With $`\mu=\min(n,n^2/B)`$, the parity bound is
```math
 \Phi=\exp(-\Theta(\mu)).
```
Here and below absolute constants suffice as $n$ grows. For the lower bound on $`\Phi`$, when $`B\ge 2n`$ all positions get distinct bins with probability at least $`\exp(-O(n^2/B))`$, and then $`\Phi`$ conditionally equals one. For smaller $B$ use $`1/O\ge 2^{-n}`$.

For the upper bound we can even grant the score $q$ adaptive reads of individual $`u_i`$ after seeing the entire report. Pair an equal number of positions from the two halves of the support partition of $X$, as follows. Split the ones and zeros into matching batches of
```math
 L=\min(n/2,\max(1,\lfloor B/2\rfloor))
```
sites each, discarding the incomplete batch. Within each batch and each bin hit by both types, choose one pair of opposite types using only $X$ and the placement. Give the score the unordered values of $s$ on each chosen pair and all other bits. The old histogram is computable from this information. Each pair with distinct bits has an independent fair orientation. Flipping one reverses the target. If there are $`D\gt q`$ such pairs, every leaf of the adaptive procedure still leaves a free orientation. Thus absolute correlation is at most $`\Pr[D\le q]\le 2^q\mathbb E2^{-D}`$.

Given the bins in one batch this last moment contributes $`3/4`$ per mixed bin. First expose the $L$ positions of one type, occupying $J$ bins. Mark each occupied bin independently with probability $`1/4`$. The expected factor is the probability all $L$ positions of the other type avoid marked bins. Given the number $Z$ marked, it is at most $`\exp(-LZ/B)`$. Every first-type position added a new bin with conditional probability at least $`1/2`$. Averaging over marks and then the occupied count gives at most
```math
 \mathbb E\left(1-\frac{1-e^{-L/B}}4\right)^J
 \le \left(1-\frac{1-e^{-L/B}}8\right)^L .
```
Independent batches give the bound $`2^q\exp(-\Omega(\mu))`$. In particular, when $`\mu`$ grows faster than $`\log n`$, inspecting $`o(\mu)`$ additional bits still leaves a superpolynomial loss. At order $`\mu`$ one can recover all of $u$ with constant probability even without $X$. Read all but one position per occupied bin. The number required is at most $n$ and at most the number of bin collisions, of expectation $`\binom n2/B`$. Cap attempts at twice the smaller expectation bound and count failure.

## Relative cost at the transition

When $`n^2/B=O(\log n)`$,
```math
 \Phi\sim A\sim G\sim e^{-n^2/(8B)}.
```
For $G$ use the birthday formula. Outside $`|T-n/2|\le\sqrt n\log n`$ the binomial tail is smaller than every inverse polynomial. Inside, expanding the log product gives $`-T(T-1)/(2B)+O(n^3/B^2)=-n^2/(8B)+o(1)`$ uniformly.

For $A$, except with superpolynomially small probability, at most $`\log^2 n`$ positions repeat an earlier bin. Indeed, at each step the conditional probability of a repeat is at most $`n/B`$ and the binomial upper tail applies. At most twice this many positions lie in nonsingleton bins. Condition on the corresponding uniforms $`U_b`$ in the central probability formula. The remaining sum is a fair binomial on $`n-O(\log^2 n)`$ trials, evaluated within $`O(\log^2 n)`$ of its center. Its mass divided by the central mass at length $n$ tends uniformly to one by the factorial formula or Stirling's estimate. This proves the middle comparison since $G$ is at least inverse polynomial.

For $`\Phi`$, at fixed placements the projected absolute moment factors over bins. When all sizes are at most two it agrees exactly with the squared moment. A mixed pair has conditional mean zero or unit magnitude, and a pure bin always has unit magnitude. Merely discarding the probability of larger bins would be an additive error. To obtain the relative estimate, fix any triple of positions. Let $f$ be the optimal correlation with those three sites removed, using the same number of bins and the remaining support of $X$. Conditional on this triple sharing one bin, grant the three actual bits for free. The remaining experiment then has correlation $f$, since its placements are independent. In the original experiment the three sites occupy distinct new singleton bins with conditional probability at least $`1-3n/B`$ given the remaining placement. On that event their bits are completely known, so $`\Phi\ge (1-3n/B)f`$. The union bound over triples now gives
```math
 0\le\Phi-A\le\binom n3 B^{-2}\frac{\Phi}{1-3n/B}=o(\Phi).
```
This multiplicative statement identifies the full price at the polynomial scale.

## Why low order checks of the masks can fail

Take $`r=\lceil(3/2)\log_2 n\rceil`$ and $`k=\lfloor r/3\rfloor`$ here as local dimensions. Choose a binary $k$ by $r$ matrix with first row all ones and every set of at most $`\lfloor r/20\rfloor`$ columns independent. Uniform remaining rows fail with probability at most
```math
 2^{1-k}\sum_{j=1}^{\lfloor r/20\rfloor}\binom rj=o(1).
```
For each nonempty support the random row parities must all vanish. The binary entropy at $`1/20`$ is less than $`1/3`$. Testing the condition costs polynomial time by enumeration of the $`2^r`$ supports. Use one trial and count the failure.

On success choose $n$ distinct cosets of the row space, possible since $`r-k\ge \log_2 n`$. Independently sample the column of auxiliary masks at position $i$ uniformly from its assigned coset. Every tested subset of reprints has exactly independent uniform masks. But adding $`u_i`$ throughout a column preserves its coset. Even with the order removed, the histogram identifies every site and therefore all of $u$. The same conclusion holds for uniformly permuted coset assignments, with the ordered $d$ available to the scorer. With fully fresh masks the correlation at this length is exponentially small in $`\sqrt n`$. Hence agreement on these low order laws does not justify a bound on the actual joint statistic.

## Signed checks

The [literal control](../experiments/what_the_joint_masks_of_reprinted_root_measurements_reveal.py) uses the proper small printer with four raw bits, five shares of the first root bit and the fixed old word $`X=9`$. Four independent four-bit masks $`a,b,c,d`$ give the six masks
```math
 a,\ b,\ c,\ d,\ a+b+c+10,\ a+b+d+12
```
with integer constants interpreted in four bits and binary addition. Both check equations have even weight. Their right-hand sides identify the two bits of the position index. All triples of masks have independent uniform coordinates, verified for each site. Every one of the $`65{,}536`$ choices recovers the whole row. For this check a common shift is absorbed in all four inputs, which bijects the test at any $u$ to the zero case. Six independent masks on the same four positions give $`\Phi=123195/131072`$ and $`A=15389/16384`$.

For the numbered test use the fixed ordered masks $`1,5,3,14,13,6`$ and $`u=3,6`$. For each prescribed split choose a small source seed realizing the second mask as the sum of the last four shares and set the first share to $`u+d_j`$. The other measurements may vary, so these are direct signed tests of the first bit, without any inference about the distribution of the other bits. Each of twelve actual pairs passed all $`4{,}614{,}867`$ shuffled signed clauses on $`1{,}110{,}940`$ names, for $`55{,}378{,}404`$ clauses checked. The diagonal changes at $`u=3`$ were $`180,149,102,149,180,180`$ and at $`u=6`$ they were $`197,172,106,172,197,197`$.

The eight possible diagonal differences are distinct and nonzero. Guess one uniformly and condition a uniform eight-bit cut mask to give a prescribed sign on it by toggling a supported coordinate. On the other seven the sign is fair. Prescribe the guessed first-bit sign times the proposed orientation. All $`2{,}048`$ draws were summed exactly for each convention, giving $`1/8`$ on a correct orientation and $`-1/8`$ on the reverse. For this control the old word is publicly pinned. The guess from the report supplies the row, and the pins supply the orientation. The shared complementary dummy has mean absolute residual $`1/4`$ on four sites. Nothing in this check supplies the orientation on an arbitrary unique input.

The [counting check](../experiments/when_the_reprint_histogram_already_guesses_the_full_row.py) tested the exchangeable inequalities on $`15{,}872`$ size partitions through even length $`30`$. At $`n=512`$ and $`B=32768`$ the full guess has probability about $`0.36908`$, versus $`0.01808`$ for requiring distinct labels. [Lean 4.19](../lean/UnlabelledMaskAgreement.lean) checked invariance and the square identity given the shuffles and character orthogonality, and exact cancellation for adaptive reads of fewer than the remaining sign-changing orientations, at trust zero with standard axioms. The asymptotic bounds and physical transfer are mathematical arguments outside Lean.
