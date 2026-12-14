# Why three scalar tests give exactly four homogeneous lifts

The [two demand systems](one-affine-cover-or-four-homogeneous-covers.md) pass an independent count on their original equations. Each old cover has one affine lift and four homogeneous lifts. The **three** scalar columns in the homogeneous construction are also minimal within its template. The fourfold lower bound has a separate, more general hypothesis.

## Tests on one covered coordinate

Write $`(x,y)\in\mathbb F_3\times\mathbb F_5`$ for a coordinate of an old cover, so at least one entry is nonzero. Suppose earlier columns have already forced the message rows and private digits to zero and both global scalars $s,t$ to be nonzero. Of the eight choices require exactly four to survive for every one of the fourteen old pairs. Each new homogeneous column is

```math
 (ax+bs,cy+dt).
```

A column eliminates a choice precisely when both components vanish. At $`x=0`$ a useful column has $`b=0`$ and $`cd\ne0`$, removing both values of $s$ at one forbidden ratio $`t/y`$. A column eliminating every choice cannot participate. Two distinct forbidden ratios are necessary. Neither column costs anything at $`y=0`$. There a third column with $`d=0`$ and $`ab\ne0`$ must remove one value of $s$.

Normalize each arm independently by nonzero scaling. Up to reordering, any successful triple thus has the form

```math
 (a_1 x,t-\zeta_1 y),\qquad (a_2 x,t-\zeta_2 y),\qquad (s-\eta x,cy)
```

with distinct nonzero $`\zeta_i`$, nonzero $\eta$, and $`a_i,c\in\{0,1\}`$. When both entries are nonzero in their own fields, the last column alone eliminates either four choices or none. In the former case $`c=0`$ and both $`a_i=1`$ are necessary, since either forbidden ratio would also lose a survivor. In the latter case $`c=1`$ and both $`a_i=0`$ are necessary. Both patterns suffice for all fourteen pairs. This gives $`2\cdot 2\binom42=24`$ triples. The published columns use the second pattern. The argument requires columns confined to the four stated inputs after the preceding tests.

## Testing the reserve and the rank

Use $`B=Q(Q-1)/2`$ conjugate pairs per block, $m$ distinct row addresses and one additional tag address. The tag is uniform because at every nonzero norm value exactly $Q$ of the $`Q+1`$ preimages are outside the base field. Let $p$ be a tested sector's mass, $L$ an upper bound on the sum of its normalized Fourier magnitudes, and $D$ the order of the output group to be tested. For two active messages test the pair on the old sector. For just one active message test its own scalar sector, where the other offset vanishes. The [three indicator calculations](one-affine-cover-or-four-homogeneous-covers.md#every-active-message-loses-outside-the-reserve) give

```math
 (p,L,D)\in\{(2/3,4/3,15),(1/15,1,3),(1/5,3/2,5)\}.
```

Every nontrivial output frequency uses at least one original row. The two prime exponents cannot cancel each other modulo fifteen. At tag frequency zero the [conjugate-root estimate](conjugate-root-checks-on-the-two-demand-kernels.md) costs $`m/Q`$, since there is no extra root. The other frequencies cost at most $`(m+1)/Q`$. The zero-frequency coefficient of the indicator is $p$. Hence by character orthogonality every prescribed target occurs in its tested sector at least

```math
 \left\lceil \frac{B}{D}\left(p-(D-1)\frac{(m+1)L-p}{Q}\right)\right\rceil
```

times. At $`Q=2^{20}`$ and $`m=Q/32`$ the three counts are at least 3,053,869,830, 763,222,790 and 1,373,842,965. The fractions before rounding do not decrease with $Q$ at that ratio. At $`Q=256`$, $`m=7`$ they are at least 261, 51 and 102 before edits. Delete the last forty columns and move the 35 ternary zero columns into the reserve. Actual sector losses are 60, 3 and 8, leaving at least **201, 48 and 94** occurrences of each target. Thus an active message always hits the negative offset somewhere, defeating a cover.

In one field a nonzero message cannot be constant on its scalar sector because it attains every value there. The intact sectors therefore separate the messages, old data and scalar on each block. A single nonzero multiplier then reads each private digit. For old nullity $`h_q`$ at prime $q$, put $`W=B/100`$ and let $\lambda$ be one in the homogeneous case and zero in the affine case. On $d$ blocks the dimension of a consistent arm is

```math
 h_q+\lambda+dm+\sum_{j=0}^{d-1}(W-m-[j\lt h_q]-\lambda[j=0])=dW.
```

No equality of old nullities enters. The reserve fits since $`6W+3\le B/15`$ at production size. Once the corresponding scalar $r$ is nonzero and messages vanish, a nonzero digit $u$ loses exactly at multiplier $`-r/u`$. Omitting that multiplier and retaining the scalar doubles the choices when all others stay. With all multipliers present, only the zero digits survive. The affine scalars are fixed at one. In the homogeneous case the three columns use only the first block, so their four choices are global.

## Scope of the fourfold bound

For any separate linear projections of enlarged homogeneous spaces suppose the old pair with ternary all ones and quinary zero admits a lift. If the lifted quinary word is nonzero, four nonzero rescalings keep the projection and every covered position. If it is zero, the whole kernel of that projection works, giving at least five choices under positive quinary nullity. An identity projection without that nullity can have factor one. Even with positive quinary nullity one needs an appropriate old cover for this argument. Take a zero ternary space and one free old quinary symbol $y$. Keep the enlarged ternary word zero and use quinary words $`(y+iv)_{i=0}^4`$ projecting to $y$. Exactly $`v=0`$ works for each nonzero $y$. This example tests the projection hypothesis alone.

## Independent replay

Run `python3 -B experiments/checking_each_affine_and_homogeneous_pair_by_its_zero_columns.py`. The [check](../experiments/checking_each_affine_and_homogeneous_pair_by_its_zero_columns.py) builds its own words from conjugate roots, and uses the published implementation only to read the check equations. At 500 columns, elimination on all 22 single-field matrices gives rank 495. The independent five-dimensional images satisfy the original equations, including their right sides. The full Cartesian product of $`3^5`$ and $`5^5`$ words is tested by intersecting their zero positions. Free inputs, either old arm pinned to zero and both pinned to zero yield 14, 4, 2 and 0 covered fibers in each version. The affine test includes three more nonzero pin settings.

Across the eleven originals, 22 one-multiplier losses and three omitted scalar tests the check scores 27,337,500 pairs. Each private loss doubles every live fiber. Omitting either of the first two homogeneous tests gives twelve fibers of size six and two of size four. Omitting the third gives twelve of size four and two of size eight. Separately all subsets of size at most three among 35 normalized columns give the two families above. These are field-word counts. The multiplicity of physical SAT assignments requires a separate inverse.
