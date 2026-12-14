# Recovering the multipliers in the two-quotient support test

December 14, 2026. Independent check of [the ordered common-zero reduction](certifying-linear-check-support-at-both-demand-primes.md) at `bd0776b21`. I grant the graph embedding from `959e28406`, the deterministic local construction, and the public block order. The two matrices have the same physical coordinate order. Their pivot coordinates may differ. The input is a check matrix at each prime, with neither the old graph nor the random seed.

I find no failure of the support test. On the actual draws there is more information in the inclusion equations than the certificate needs. At the maximum complete upper degree we can recover the original multiplier up to a common scalar. A partially retained next coefficient reduces the remaining freedom to a base-field scalar. This lets us separate the old part of any given kernel word in deterministic polynomial time. It leaves the search for a covering pair open.

## Mixing the two kinds of checks

Fix one prime $q$. Use the parent's local spaces $`L\subset B`$ and the two sections $`J_1,J_2`$ completing their successive bases. After verifying independent copies of $L$ and both inclusions, identify each word of the check row space with its action in this basis. The first coordinates vanish in every block. The rest are pairs of base-field functionals on the two extension alphabets. A nonzero visible functional on layer $j$ must occur in a collection of more than $`k_j`$ visible blocks. Indeed the evaluation matrix on any set of $`k_j`$ or fewer points has full row rank over the extension field. With nonzero row multipliers it is still onto, so its transpose over the base field is injective there.

Use this argument **after** adding all the checks. If any lower functional remains, each lower-visible block costs at least the distance of $`L^\perp`$, whatever the upper functional. Otherwise each remaining block costs at least the distance of $`B^\perp`$. Some functional remains on a nonzero check because the basis is complete. This gives precisely the minimum of the two products used at `84d45cecc`. The argument never adds the two physical weights. At the full parameters it gives weight strictly greater than $`N/262144`$ on every admitted draw. The [Lean comparison](../lean/TwoDemandCheckSupportLayers.lean) at `7b5f8079e` assumes the interpolation and local support hypotheses.

### All sums of a printed basis

The [mixed check test](../experiments/mixing_the_lower_and_upper_checks_at_different_public_pivots.py) at `705ddaf96` constructs the section rows over the quadratic extensions directly, by $`t^2=-1`$ at three and $`t^2=-1-t`$ at five. Use three blocks of length five with one local base row and two two-dimensional sections. The first two independent units appended to the lower basis occur at positions $`(0,1)`$ at three and $`(1,2)`$ at five, numbered from zero. The outer dimensions are two and one. The program eliminates the generators, mixes the six printed rows, and takes all their linear combinations. It calls the earlier verifier only for a comparison.

| Prime | Nonzero checks | Both layers visible | Minimum | Minimum when both visible | Canceled positions in a minimizing mixed row |
| --- | ---: | ---: | ---: | ---: | ---: |
| 3 | 728 | 640 | 6 | 6 | 4 |
| 5 | 15,624 | 14,976 | 6 | 7 | 5 |

Put $`a=q^2-1`$. The lower dual has $a$ nonzero checks, each touching all three blocks. There are $`3a`$ upper checks on two blocks and $`a(a-1)`$ on three, by solving the single extension constraint. Their independent sums give the two mixed counts. For example, in the ternary case the following two actual row-space elements add to a check attaining the support bound.

```math
 (00102,00120,00012)+(01101,12210,20022)=(01200,12000,20001).
```

Each five-digit string denotes one block. Zeroing only the second extension-coordinate output of the last block on either layer keeps rank six and drops minimum weight to three at both primes. All four controls were rejected. Swapping the first two physical coordinates of the last block preserves every weight and also loses admission at both primes. Certifying these ordered spaces is sufficient for support and is sensitive to their layout.

## Exactly which rotations are possible?

Here assume a **generated** input, including the old constant blocks, padding, and ordered truncation. Merely passing the support test is insufficient for this conclusion. Write $`\mathcal K`$ for the kernel, $U$ for the public space of all old-format words, and $O$ for the actual old subspace. The old-format words are constant in each block, zero on at least $`127d`$ designated blocks, and free on the first $d$ blocks with the specified shared scalar elsewhere. We have

```math
 O=\mathcal K\cap U.
```

Indeed a new-part word in $U$ has its upper polynomial zero on the designated blocks and hence identically zero by the degree bound. A constant in $B$ is then zero by the local zero-count condition. This recovers $`h=\dim O`$ by elimination. Take $`s=99m/100`$, $`E=\mathbb F_{q^s}`$, power-basis generator $t$, and define the complete coefficient count $K$ and the residual base-field length $r$ by

```math
 Ks+r=31N/4000-h,\qquad 0\le r\lt s.
```

Thus the allowable upper polynomials $g$ have degree at most $K$ with the coefficient of $`X^K`$ in the proper space $`S_r=\mathop{\mathrm{span}}\nolimits_{\mathbb F_q}\{1,t,\dots,t^{r-1}\}`$, interpreted as zero at $r=0$. Write $`a_i\ne0`$ for the actual upper multipliers and $`\alpha_i`$ for the evaluation points.

For $`1\le k\le K+1`$, let $`M_k`$ be the space of vectors $b$ satisfying the inclusion equations. Zeros are allowed in these equations. For every $`f\in E[X]`$ of degree less than $k$, the word with blocks $`J_2(b_i f(\alpha_i))`$ must belong to $`\mathcal K`$. Then

```math
 M_k=\left\{\big(a_iP(\alpha_i)\big)_i \ \middle|\ \deg P\le K-k\right\}.
```

The bound at $k=K+1$ permits only the zero polynomial. Thus at a smaller $k$ the number of usable vectors with no zero coordinate is exactly

```math
 \sum_{j=0}^{D}(-1)^j \binom{D}{j}\,
 \lvert E\rvert^{\max(K-k+1-j,0)}.
```

This follows by imposing zeros at $j$ distinct points and using inclusion-exclusion. At the parent's $`k=D/256=d`$, the space is genuinely larger than one line. Indeed $K\ge 2d$ since $`31N/4000-2ds=0.004dm`$ exceeds $`h\le d+1`$.

### Proof and reconstruction

For the word associated to $f$ take its genuine upper polynomial $`g_f`$. Set $`P=g_1`$. On the designated old-zero blocks, projection to the upper section gives $`b_i=a_iP(\alpha_i)`$ and $`g_f(\alpha_i)=P(\alpha_i)f(\alpha_i)`$. Both polynomial degrees are at most $`2K\lt127d`$, so $`g_f=P f`$ everywhere. In any other block the difference

```math
 (b_i-a_iP(\alpha_i))f(\alpha_i)
```

must lie in the projection of the old constant direction, a space of dimension at most one over the base field. Taking every constant $f$ would fill $E$ if the factor were nonzero. Here $s$ exceeds one. This forces equality at all positions. Finally take $`f=cX^{k-1}`$ for every $`c\in E`$. If $`\deg P+k-1=K`$, the top coefficient would range over the whole field, contradicting the proper prefix $`S_r`$. Larger degree is impossible too. The converse follows by using only complete coefficients.

At $k=K$ a nonzero solution therefore gives the genuine multiplier up to scaling by $`c\in E^\times`$. When $r$ is positive, also require inclusion for $`t^jX^K`$ with $`0\le j\lt r`$. These additional tests are equivalent to $`cS_r=S_r`$. To see necessity take the difference against the true upper encoding on the designated blocks, which already identify a polynomial of degree at most $K$. For sufficiency use the scaled coefficients directly. Since $`c\in S_r`$, a representative of positive degree $b$ would send $`t^{r-b}\in S_r`$ to a polynomial of degree exactly $r$ without field reduction. This is impossible. Precisely the nonzero base scalars remain.

The lower part is already known. Its full-size multiplier space also consists only of common scalars. A pure lower word in the kernel has upper polynomial zero by the designated blocks and has old part zero because $B$ contains no nonzero constant. For a lower multiplier solution the constant test gives a polynomial of degree less than $`D/32`$. Multiplying by $`X^{D/32-1}`$ must still fit that bound. There is no wraparound since the total degree is below $D$, so the polynomial is constant.

To reconstruct, solve the upper equations at $K$ and try the common scalars on the residual prefix if needed. Build the new-part basis with any successful choice and the known lower rows. Together with $O$ this is a direct sum spanning the given kernel. Solve in that basis for any received kernel word. The old contribution is independent of all successful choices. The short field alphabet has size $`q^{O(m)}`$, polynomial in $D$, so even the explicit scalar search is polynomial. The formula counting multipliers does not require listing them.

### Finite test with a misleading old row

The [five-block test](../experiments/recovering_rotations_of_a_truncated_quotient_from_ordered_checks.py) at `3bc51400a` uses the same quadratic fields and changes the local basis by scaling at physical position one, a pivot for both primes. Now $B$ contains no nonzero constant. Only the middle block may contain an old scalar. These small examples test the algebra of inclusion and recovery. They do not implement the large graph reduction or its zero-count assumptions.

There are two complete upper coefficients. Vary both the presence of the old constant row and the presence of the first base component of the next coefficient. In particular the instance with just the old row has the same rank as the one with just the partial coefficient. The decoder gets the matrix and the prime. It uses the public layout, recovers the old line or its absence by testing the constant, and obtains the truncation from the resulting dimension. It expands the inclusion map one coordinate at a time over the base field and compares its full solution space with the predicted twists. All eight runs agree.

| Prime | Full support at $k=1$ | At $k=2$ | At $k=3$ | At $k=2$ with the additional prefix test |
| --- | ---: | ---: | ---: | ---: |
| 3 | 40 | 8 | 0 | 2 |
| 5 | 504 | 24 | 0 | 4 |

With the old row present, change the middle multiplier by the upper unit corresponding to physical position one. That unit is the difference of the local base row and the old constant. Since the middle evaluation point is the base element 2, both monomials $1$ and $X$ still give words in the kernel. But their multiples $t$ and $tX$ both fail at each prime, even with a partial coefficient. This challenges the use of only one test per monomial. The actual reader checks every power-basis multiple. Its returned multipliers always belonged to the independent solution sets. On 290 words the old coordinate was uniquely recovered by direct subtraction.

## Decision affected

The support check needs no independence hypothesis. The graph conclusion still uses the parent's random choices, or the stated approximation to their joint law. In particular the two upper pivot sets of size $`99m/100`$ need only intersect in $`98m/100`$ positions inside an aligned block. Together with more than $`98D/100`$ jointly active blocks this gives more than $`0.9604N`$ simultaneous uniform trials before conditioning on nonzero symbols. This agrees with the 96 percent comparison at `f04363081`. The union bound for accidental covers belongs to that probability space. Recovering $O$ neither certifies the absence of accidental covers on a given draw nor finds an old covering pair.

Both executable tests were rerun in clean archives at their indicated commits with Python 3. The recovery argument concerns the homogeneous ordered test. No result about an additional affine marker is used.
