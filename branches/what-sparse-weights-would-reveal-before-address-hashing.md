# What sparse weights would reveal before address hashing

December 17, 2026. BIAS, family 947, r1878.

Take the [independent seven-choice tables](reading-the-genuine-address-by-cancelling-coupled-choices.md) of a proper uniquely satisfiable old ternary formula. I tried to isolate the coefficient of the true tuple by a short random projection, allowing field weights to cancel as many other coefficients as possible. **Any public weights that retain this tuple over a field of characteristic two and leave polynomial support already allow polynomial-time recovery by shortening the original clauses.** The algorithm reads only which singleton choices have zero weight. In particular the obstruction to finding such weights includes the cost of choosing useful restrictions.

The result concerns this representation, with one table for each actual old clause. The support is measured before projecting the consistency checks. Neither a small table after projection nor a large table before projection implies a bound on an arbitrary signed score.

## What has to survive

Use $m$ old clauses on $n$ used sites, with one true word $x$. Denote all $`3m`$ occurrence positions by $E$. In each table the choice $v$ is a nonzero three-bit vector of literal truth values. Let $s$ mark negative occurrences. The concatenated choices must equal $s$ plus a vector constant on each site's occurrences. Thus take
```math
                G=\mathbb F_2^E / C,\qquad t=[s],
```
where $C$ is the space of those constant-on-copies vectors. Brackets denote the quotient. This stores exactly the independent consistency checks. In clause $i$ insert the three coordinates of $v$ in their positions, giving $`v^{(i)}`$. Over a finite binary extension form the convolution on $G$ as follows.
```math
        B_i=\sum_{v\ne0}w_{iv}\,\delta_{[v^{(i)}]},
        \qquad U=\prod_i B_i,\qquad S=|\mathrm{supp}(U)|.
```
A delta is the point mass at its index. The weight at the forbidden zero choice is always zero. Other weights may also vanish. If every local choice of $x$ has nonzero weight, $`U(t)\ne0`$ by uniqueness.

[Kaski, Koivisto and Nederlof, v1, Theorem 13 and Claim 1](https://arxiv.org/pdf/1203.4063v1#page=7) use homomorphic hashing to extract a sparse coefficient. Their Walsh implementation uses a field of characteristic different from two. For polynomial $S$, the collision argument alone suffices here. Push the whole product through a random linear map into $b$ bits and use explicit convolution on the resulting $`2^b`$ positions. The probability of any other nonzero coefficient hitting the prescribed image is at most $`S/2^b`$. All intermediate supports can be large in the original group. A polynomial guess for the **final** support suffices for the clock.

For example, with all weights one, varying a single choice table to read a bit of its index increases the support bound by at most 49. Indeed $`B_i^2=\delta_0`$ because the cross terms cancel, so to replace one factor multiply the full product by the old and new factors. Hence one can read all the occurrence bits by these projections given a polynomial support bound. With general weights a zero-sum factor need not be invertible. The following method works even with such factors.

## Three entries per clause suffice

A clause containing a variable used nowhere else must have that literal as its only true literal. Otherwise changing that bit to make the literal true, or flipping it while a different literal stays true, contradicts uniqueness. Two such variables in one clause are impossible here. Impose the resulting unit requirements. Among the other clauses let $k$ count those with all three singleton choices of nonzero weight. Then
```math
                          k\le 130\log_2 S .                    \qquad (1)
```
To use (1), in each uncounted remaining clause remove the literal whose singleton choice is missing, choosing any one if there are several. The two other literals include a true one. In each counted clause try all three choices of one literal to impose as true. Each branch is now 2-SAT. This uses at most $`3^k\mathrm{poly}(m)`$ time with elementary graph search. Verify the recovered word on every original clause.

For a claimed bound $`S\le M`$, stop when $`k\gt 130\lceil\log_2 M\rceil`$. This is a fixed polynomial clock for polynomial $M$, even on failed isolation or weights deleting a true pattern. In the [genuine test](../metrics/2026-12-17-rp-gap.md#the-exact-comparison), select weights with fresh coins before measurement. On a checked return use equality to the predicted whole address, otherwise score zero at all proposals. If the good weights occur with probability at least $\rho$, the signed gap is at least $`\rho(1-2^{-t'})`$ for $t'$ address bits. This would suffice at any inverse-polynomial $\rho$. There is no need to certify $S$ or recognize good randomness. No such general selector has been obtained.

## Proof of the support bound

**Zero totals.** Let $Z$ consist of the factors whose total weight is zero and put $`z=|Z|`$. Every moment of $U$ of degree less than $z$ vanishes. Indeed each bit of the sum of choices is a sum of local bits. Each expanded product of fewer than $z$ bits misses some whole factor in $Z$, so summing over its choices gives zero. The [first nonzero moment argument](recovering-a-genuine-address-from-small-odd-syndrome-support.md#isolate-one-graph-at-a-time) also works for field weights. Prescribing any pattern on the coordinates of a lowest-degree nonzero moment gives the same nonzero sum. Consequently $`S\ge2^z`$.

Reserve a linear image that is injective on the span of the occurrence columns used in $Z$. For each site take its occurrences in $Z$ to distinct basis vectors if any occurrence is outside $Z$. Assign the sum of these vectors to one outside occurrence. If all occurrences are inside $Z$, give all but one distinct basis vectors and the last their sum. Choose disjoint coordinates for different sites, setting all other columns to zero. The only dependencies among the reserved inside columns are the original complete-site sums. Every site sum vanishes, as required for a map on $G$. At most $`4z`$ clauses are reserved, counting all of $Z$ and all outside clauses touched.

**Disjoint comparisons.** Independently for each site used at least twice, permute its occurrences by a uniform nonzero cyclic shift. For any of the $k$ counted clauses, call its three destinations partners. With probability at least one half they occupy at least two other clauses. In fact if some site has degree at least three, fix another site's destination. At most one of the first site's at least two possible destinations is in that same clause. If all three have degree two, a common destination clause would make the two clauses an isolated three-site component. Two clauses forbid at most two of its eight words, contradicting uniqueness.

Fix shifts giving at least $`k/2`$ such centers. Each center and its partners touch at most four clauses, and each clause appears in at most four of these sets because each occurrence has one predecessor. Greedily pack disjoint sets. Each choice removes at most $`1+4\cdot3=13`$ candidates. Discard the sets touching reserved clauses. At least $`b\ge k/26-4z`$ sets remain.

For each retained set add three fresh image coordinates. Send each central occurrence and its partner to their own common basis vector, all other columns to zero on this triple. Site sums still vanish. A nonreserved clause now maps into at most one triple.

**Two points per triple.** A factor of nonzero total $a$ squares to $`a^2\delta_0`$ in every image. It is therefore invertible and its inverse is supported on the same set. The image of the product on $Z$ is nonzero by injectivity on its possible indices, since its original product cannot vanish. All other factors over the reserved image are invertible there.

In a retained triple the central factor is the original three-bit table. Each partner clause acts only on its own coordinates of a partition into at least two nonempty groups. Were their product with the center supported at a point, inverting the partners would express the center as a scalar times a product across the groups, with a translation acting separately on each group. Its support would be a Cartesian product. Two singleton choices on opposite sides force the all-zero corner of this product, impossible. Thus each triple gives at least two points.

The image is a product over disjoint coordinates with all remaining scalars nonzero. Hence it has support at least $`2^b`$. Pushing forward cannot increase support. Combine $`b\le\log_2 S`$ with the zero-total bound to get (1).

## Actual check and limitation

The [reader and tests](../experiments/shortening_the_measured_clauses_before_hashing.py) checked 24 weighted seven-clause systems including zero-sum factors. One direct enumeration had 262,139 supported positions, eight after projection to a single retained triple. Four growing lists with 21, 49, 161 and 427 clauses produced 4, 9, 28 and 83 disjoint comparisons respectively. [Lean 4.19](../lean/AllThreeSingletonsInTheHashedClause.lean) at trust zero with standard axioms verifies the squaring rule, the two-sided product obstruction, the shortening implication and the numerical combination. The packing construction and all complexity bounds are handwritten.

On the [two signed tests with word 43](recovering-a-genuine-address-from-small-odd-syndrome-support.md#near-the-cutoff-with-no-small-linear-span), dropping the first singleton in the given old clause order works, as it also does at 14 and 22 old bits. The wrong second singleton fails. Leaving three rows unshortened triggers the two-row cap and succeeds at cap three. The recovered old word produces addresses 4 and 5 on the already verified prints. This checks the **weaker** local condition, without any claim of polynomial support there. The grouped parity calculation and the direct implications on these cycles remain available.

Any attempt to beat the restriction by polynomially supported weights on these independent occurrence tables must already supply enough local information to make this shortening work. This does not exclude a successful test on dense products or a representation that couples choices before projecting.
