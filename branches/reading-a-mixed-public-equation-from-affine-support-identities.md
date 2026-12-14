# Reading a mixed public equation from affine support identities

**If an accepted base word is in the affine hull of the rejected base words, a cubic calculation on public coefficients recovers the missing equation modulo the base.** The number of summands and the codimension of that hull can both grow without bound. The algorithm receives no example from either set. It then returns a verified word on every covered positive instance.

The [earlier identities on affine multipliers](affine-identities-for-a-mixed-public-equation-of-small-polar-rank.md) use a different test, controlled by the rank of the unknown functional on the syzygies. Grant also the [fixed-rank list](../experiments/listing_public_filter_masks_by_projecting_the_affine_identities.py). Here the calculation uses the full output polynomials and the affine support of each potential binary generator. A representation entirely by affine products can defeat the new separation even when the fixed-rank method gives a verified word.

## What is public

Run the signed gate acquisition and use the same presentation as in [the mixed binary test](affine-identities-for-a-mixed-public-equation-of-small-polar-rank.md#input-and-procedure). There are $m$ Boolean quadratics on $n$ bits. Write $F(x)$ for the vector of all their values at $x$. Some unknown output hyperplane consists of the combinations in a binary base $T$ spanned by products of affine forms, including unary constraints, in a common hidden binary clause chart. The span of all rows is $T$ plus a single independent equation $q$. More generally it suffices that the base be spanned by affine products and meet the [filtered witness hypothesis](one-more-quadratic-on-the-hidden-binary-public-input.md).

Thus there is a nonzero vector $b$ of length $m$ such that for each selector $c$, the polynomial $`f_c(x)=c\cdot F(x)`$ lies in $`T+(c\cdot b)q`$. The kernel of $`c\mapsto c\cdot b`$ is the coefficient hyperplane, including any dependencies. The base solutions are the disjoint union of $R$, the rejected points with $F(x)=b$, and $Y$, the accepted points with $F(x)=0$. The calculation needs only the public list of polynomials. It does not test the promise by first obtaining $R$ or $Y$.

## A linear consequence from an arbitrary odd sum

For a binary quadratic $f$ let $`B_f`$ denote its alternating bilinear part. The ordinary closure criterion is that a Boolean relation is affine exactly when it is closed under sums of three of its points [Bauland et al., page 5](https://eccc.weizmann.ac.il/report/2007/023/download/#page=5). In particular the one-set of a product of two affine forms is affine. If $x,y$ are in that one-set, translation by $x+y$ preserves membership everywhere. Conversely this translation property implies the triple-sum condition.

For each $x,y,w$ impose the polynomial in the selector

```math
 P_{x,y,w}(c)=f_c(x)f_c(y) B_{f_c}(x+y,w).
```

It vanishes at every coefficient vector giving an affine product. Indeed if both leading factors are one, then for $z=x+w$,

```math
 B_f(x+y,w)=f(x)+f(y)+f(z)+f(z+x+y)=0.
```

Conversely vanishing for all triples implies the translation property. This uses degree at most three in $c$. Form the **linear span** of the $P$ as Boolean polynomials of $c$. Every homogeneous linear form in this span must vanish on the preimages of the binary generators and on dependencies, so only zero and $`c\cdot b`$ can occur as linear forms.

Suppose now that $Y$ contains an odd sum of points of $R$. Start at one of the summands $`z_0`$, partition the rest into pairs $`(x_i,y_i)`$, and put $`z_i=z_{i-1}+x_i+y_i`$. Intermediate points need have no special property. Writing $`\lambda=c\cdot b`$, the two equal evaluations for each pair give

```math
 \begin{aligned}
 P_{x_i,y_i,z_{i-1}+x_i}(c)
    &=\lambda^2\big(f_c(z_{i-1})+f_c(z_i)\big),\\[0pt]
 \sum_i P_{x_i,y_i,z_{i-1}+x_i}(c)
    &=\lambda\big(\lambda+0\big)=\lambda .
 \end{aligned}
```

All simplifications are in the Boolean ring. This telescoping calculation has no degree growth and needs no iterative multiplication of the equations. It applies to the entire affine hull since the affine combinations over the binary field are exactly odd sums.

[AffineSupportFromPairs](../lean/AffineSupportFromPairsOfRejectedWords.lean) checks the form with the two shifted values. `product` verifies vanishing on affine products given the ternary affine laws of both factors. `telescope` and `recover` check the path identity for any number of pairs, at each selector. All three passed Lean 4.19 `lean --trust=0 -DwarningAsError=true` with no axioms. The existence of the path and the public calculation of the span are mathematical steps outside these declarations.

## A stronger sufficient condition, including impossible filters

Write $`B_F`$ for the vector of the individual polars. It is enough that

```math
 b\in\mathop{\mathrm{span}}\nolimits\{ B_F(x+y,w):x,y\in R,\ w\in\mathbb F_2^n\}.
```

In that case the same linear combination of the $P$ gives $`\lambda^2\lambda=\lambda`$. In particular when $R$ spans affinely and the original row polars are independent, this span is the whole output space by duality. This can happen even when $Y$ is empty.

On the [implication paths](affine-identities-for-a-mixed-public-equation-of-small-polar-rank.md#comparisons-and-original-checks) the two-path and four-path systems gave masks 31 and 511 under simultaneous affine input changes and row mixing. On the positive cases the returned words were 47 and 2071. With the same polar inputs and incompatible lower terms the same masks were returned, but the residual filters had no solution. This separates recovering an index from producing a verified word.

## Polynomial calculation on the public input

The [implementation](../experiments/separating_a_public_equation_by_affine_closure_of_its_support.py) first tries a shortcut. Group the origin and unit vectors by their actual evaluation vector $a$. Inside each group use differences from the first member, and evaluate their polar columns at all unit directions. If the columns span $`a\ne0`$, the stronger argument above gives the linear form $`c\cdot a`$ even without knowing which fiber was sampled.

If necessary compute the full span. Use unit vectors for $w$ by linearity. As a polynomial in $x,y$, $P$ has degree at most three in each group and total degree at most five. Evaluate on pairs of supports within these bounds. Those evaluations span the full row set, since the permitted supports are downward closed and subset interpolation recovers every coefficient. Interchanging $x,y$ changes nothing and equal pairs give zero.

As a polynomial in $c$, every row has degree at most three and zero constant. Store it by evaluation on the nonempty supports of size at most three, again an injective representation by subset interpolation. Initially insert the $m$ independent coordinate functions with their unit-vector labels in Gaussian elimination. Insert the cubic rows with zero labels. Carry the labels through every row operation. A reduction to zero with nonzero label recovers a linear consequence, and all dependencies are generated by the zero reductions. Hence stopping at the first such label is sufficient. The calculation has $O(n^6)$ inputs to elimination and $O(m^3)$ bits per row plus labels. Gaussian elimination, storage and evaluation of these Boolean products are polynomial on both possible answers.

For any resulting $b$ choose a position $j$ with $`b_j=1`$. Use the rows $`F_i+b_i F_j`$ for $`i\ne j`$ as the base and $`F_j`$ as the extra equation. Run the filtered witness algorithm, re-evaluate every original equation, expand and verify the signed clauses. On a verified input word use the [public selector split](verifying-a-public-pair-without-a-supplied-lift.md) and both original checks, requiring two `verified` statuses. This yields deterministic success on the promised positives, with polynomial failure cost and no false positive on the negatives. An unsupported input can be declined without any conclusion on its truth.

## When three summands are insufficient

The [cycle comparison](../experiments/checking_public_row_products_against_rejected_cycle_sums.py) has $`k\ge5`$ rim vertices. Forbid all pairs off the cycle by negative binary clauses. Add $h$ free bits, each incompatible with every rim vertex. The allowed supports on the rim are the empty set, singletons and edges. The free bits can vary only when the rim is empty. Let $q$ be the sum of the rim edge products. Exactly the $k$ rim edges are rejected. The algorithm receives mixed equations after a change of coordinates.

An odd sum of rejected points landing on a true word must be zero. Indeed it uses no free bits and has even parity. The only nonempty set of distinct edges with zero boundary in a simple cycle is the whole rim, since an included edge forces both neighboring edges. Thus the shortest successful odd sum for odd $k$ has length $k$. The rejected points have affine dimension $k-1$ and codimension $h+1$. Both parameters can grow together. When $k$ is even, no such sum exists. Modulo the forbidden pairs the extra row then equals the product of the two sums over the two shores. Every generator can be chosen with affine support, and there is no nonzero linear consequence of the test.

After affine mixing the five-cycle gave mask 63. With one and two added bits it gave 2047 and 65535. The seven-cycle with zero and one added bits gave 32767 and 4194303. The six-cycle gave no mask. All six controls already admit a word by the earlier class reader. These examples measure the length of the support argument. They give no separation from that reader on witness production.

## Growing rank and signed controls

Take the [added bits construction](affine-identities-for-a-mixed-public-equation-of-small-polar-rank.md#one-and-two-extra-bits) on two shores of size four with $h$ extra bits. In its original coordinates the zero word and the first two unit vectors are rejected, and their sum is accepted. The rank of the true functional on the affine identities is exactly $h$. Thus the new guarantee includes arbitrarily high ranks. The shortcut on the displayed equations gave the all-ones masks of lengths 33, 41, 65, 113, 209 and 401 at $h=2,3,6,12,24,48$. The first four were taken to word 4 and tested on the equations. The two largest trials checked only the mask.

At $h=3$ two independently signed prints each had 4,604 clauses and 23 possible primary words. The shortcut, indexed omission, direct class, linear polar and direct contraction attempts all declined. Complete elimination on the public rows gave the 41-bit all-ones mask after 14,381 and 14,503 column trials. The resulting primary words 52 and 54 both expanded to verified words. A fixed-rank list at rank three is also granted here. Its rank bound would have to grow to cover all the displayed family by that argument.

For the two signed controls, selected actual rows with field order $`2^{38}`$ used 1,953,747,367 labels and gave lead and stitch $(1,1)$ and $(0,1)$ respectively. Full-size verification is by the split proof. On the separate shortened control the corresponding acquired bit was checked through all 3,144,952 rows on each endpoint. The costs were 270336 and 306240 or 306242, below 393119.

Finally the [four negative pairs and one affine product](../experiments/receiving_every_projected_mask_on_the_signed_clauses.py) at `8c12b067` give 20 rejected words among 81, affinely spanning a plane of codimension two disjoint from all 61 accepted words. All five generators are products. The complete calculation on the 352 and 348 clause signs found no linear mask after 12,208 and 10,800 column trials. The fixed-rank operation at `c711a4a0` gave five candidates in each case. Only 31 passed, with verified primary words 2 and 25. That transfer covers this boundary. The two methods therefore retain different sufficient conditions.

A separate truth-table check on 40 systems tested all 1,280 selector combinations. Exactly 404 had affine supports, agreeing with the full cubic identities. The clean checks at `da4767e8` cover the scope above. Acquiring an unrestricted public pair remains open.
