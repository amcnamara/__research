# Counting every cover of the same demand pair

**Equal extension counts are possible without reducing the support guarantee.** Start with two affine systems on $d$ common ordered coordinates over $`\mathbb F_3`$ and $`\mathbb F_5`$. A cover is a pair of solution words with no simultaneous zero. The [compiler](../experiments/regular_covers_on_three_demand_sectors.py) gives every old cover the same explicit number of new covers, and gives every noncover none. It projects, ranks and unranks in polynomial time. Homogeneous systems can stay homogeneous. The two old nullities may differ.

The [quadratic norm parameters](deterministic-common-zeros-with-polynomial-check-support.md#coordinates-and-generators) are unchanged. Both new nullities equal $`N/100`$, with every nonzero check of weight greater than $`N^{c/(4c+2)}/64`$ for any fixed positive integer $c$. This statement concerns the actual field words before any SAT printer.

## Why the former lift is biased

In the [original scaled block](deterministic-common-zeros-with-polynomial-check-support.md#reproducible-comparisons), take one free old coordinate at each prime. There are fifteen independent norm rows per prime and a zero-sum correction on the first 311 columns. With old values $`(u,v)`$, let the row messages be $a$ and $b$. If both messages are nonzero, each nontrivial frequency in the fifteen-term zero test is nonconstant. Translating by $`(u,v)`$ only multiplies those sums by unit phases. Thus at least 384 columns vanish together before dropping forty columns and correcting 311. No such pair covers. A single active message against an opposite zero constant also fails, by the corresponding single-field estimate.

The possible message counts for old symbols $`(0,1),(1,0),(1,1)`$ are therefore $`3^{15},5^{15},3^{15}+5^{15}-1`$, respectively. In each case the tail already covers and at least one constant component is nonzero. On the corrected prefix the final digits may be any nonzero residues modulo fifteen with the prescribed sum. That sum is nonzero because 311 is coprime to fifteen. For length $L$ the number at a specified nonzero sum is $`(14^L-(-1)^L)/15`$, by repeatedly subtracting the previous count at that sum from the total previous population. Hence multiply **each** of the three counts by $`(14^{311}+1)/15`$. This is a bias on one fixed matrix pair even when the full protected prefix is counted.

## Use an additional address for three sectors

Grant the [two character estimates](deterministic-common-zeros-with-polynomial-check-support.md#extension-field-counts-the-holes) and [the deleted-root refinement](conjugate-root-checks-on-the-two-demand-kernels.md). With $`Q,B,A,G`$ as there, take any $`x_*\notin A`$, chosen deterministically. Assign column $f$ the tag

```math
 T_f=\log_g f(x_*)\bmod3 .
```

Write $`m=|A|=Q/32`$. Any nonconstant character of the row values and this additional tag, meaning a nonzero exponent at some address, has absolute average at most $`\rho=(m+1)/Q`$. Indeed on the quadratic extension the number $r$ of active roots is at most $`m+1`$. The subfield omits $r$ roots in summing absolute values. The off-subfield bound is $`(r-1)Q+Q-r=r(Q-1)`$, and there are $`Q(Q-1)`$ elements to average. Pairing the conjugates leaves this average unchanged.

On a block with old pair $`(u,v)`$, begin with the following three offsets at the two primes.

| Tag | Three | Five |
| ---: | ---: | ---: |
| 0 | $u$ | $v$ |
| 1 | $s$ | 0 |
| 2 | 0 | $t$ |

Use $`s=t=1`$ in the affine construction. In the homogeneous version use one free scalar per prime, **shared across all blocks**. Add arbitrary independent row messages $`aG,bG`$ in each block. We will allow alterations of at most $`B/100`$ columns in that block afterwards.

### Why every active message loses

If both messages are nonzero, take a nonzero frequency $`(i,j)`$ of the fifteen-element output group. Before including the offsets its character has a nonzero exponent at an address of $A$. This follows by reducing the exponents $`5ia_x+3jb_x`$ separately modulo the primes. The offsets multiply the character by a function $p$ of the tag with three unit-modulus values. With $`\omega=\exp(2\pi i/3)`$ write

```math
 p(z)=\sum_{k=0}^2 c_k\omega^{kz},
 \qquad c_k=\frac13\sum_{r=0}^2p(r)\omega^{-kr}.
```

Orthogonality gives $`\sum_k|c_k|^2=1`$, so $`\sum_k|c_k|\le\sqrt3`$. Each term only adds an exponent at the new address. It cannot cancel the active exponent at an old address. The translated character thus has absolute average at most $`\sqrt3\rho`$. The simultaneous-zero fraction is at least

```math
 \frac{1-14\sqrt3\rho}{15}\gt\frac1{66}.
```

For the strict inequality use $`\sqrt3\le7/4`$ and $`Q\ge2^{20}`$.

If just one prime $q$ has a nonzero message, ask for its prescribed negative scalar in the sector where the other offset is zero, tag one at three or tag two at five. The pair consisting of its row sum and the tag has $`3q`$ frequencies. Each nontrivial one is active at the new address or an old one. Every prescribed combination of value and tag thus occurs on at least

```math
 \frac{1-(3q-1)\rho}{3q}\gt\frac1{66}
```

of the columns. This argument applies when either scalar is zero as well. It also excludes a nonzero row combination equal to any function of the tag off the altered set. For zero messages, every tag is present after alterations by the tag-only bound $`(1-2\rho)/3`$.

Consequently no altered cover has a nonzero message. Its old pair covers and both scalars are nonzero. Before free positions, these three conditions suffice. The sector tests also prove independence of the two indicator rows and all $m$ norm rows after removing any allowed set. One indicator is for the old values, the other for the scalar of that prime.

## Set the rate, then count the free positions

Let $`h_q`$ be the old nullity. Put $`W=B/100`$. Index blocks by $`0\le j\lt d`$ and use $`\lambda=1`$ for the free global scalars, zero for the affine version. At prime $q$ take this many independent unit directions in block $j$.

```math
 r_{q,j}=W-m-[j\lt h_q]-\lambda[j=0].
```

These counts are positive. Use both primes on the first $`\min_q r_{q,j}`$ positions. When they differ, there is just one extra position. Give the extra ternary unit a tag-two column outside the prefix, or the extra quinary unit a tag-one column. The untouched component there is nonzero on every cover. The total number of altered columns is the larger of the counts, at most $W$. Denote by $J$ the total number of paired positions and by $`U_q`$ the number of extra positions at $q$.

Recover old values, scalars and messages by pivoting the indicator and norm rows off the altered coordinates of each prime. Check the remaining predictions there, impose all old checks on the recovered old values, and enforce either the fixed value or equality of the scalars. These equations realize exactly the claimed affine systems. Transporting repeated old constants now uses the tag-zero indicator rather than repetition on all columns. In particular the [activation rows](one-uniform-pair-for-all-clause-activations.md#the-public-positions) keep the original right-side changes. The dimension is

```math
 h_q+\lambda+dm+\sum_j r_{q,j}=dW=N/100.
```

The independent local norm messages are still free in the full linear spaces. Thus every check annihilates the same rows blockwise, and the [public support test](deterministic-common-zeros-with-polynomial-check-support.md#recognition-hardness-and-cost) still applies.

Every old cover has exactly

```math
 8^\lambda\,14^J\,3^{U_3}5^{U_5}
```

extensions. There are two and four nonzero choices of the free global scalars. Each paired position has fourteen choices of a final nonzero combined digit. Each extra position permits its entire field. These choices are independent, exhaust all covers by the sector tests, and are recovered from the actual final words. This gives a bijection by ordinary mixed-radix indexing, with no linear representation multiplicity.

Uniform new covers therefore project to uniform old covers. Uniform old covers plus an independent uniform rank give uniform new covers. Both maps preserve a supplied total variation error bound by contraction. With fair bits, rejection from the next power of two samples an exact rank in fewer than two expected attempts. A fixed budget of $k$ attempts incurs at most $`2^{-k}`$ additional error. Indices use $`O(N)`$ bits. This does not find any old cover or establish equality of the numbers of token and charge completions.

## Tests

```sh
python3 -B experiments/check_regular_covers_on_three_demand_sectors.py
lean --trust=0 -DwarningAsError=true lean/ThreeSectorCovers.lean
```

The [checker](../experiments/check_regular_covers_on_three_demand_sectors.py) uses a two-address restriction at $`Q=256`$. On the first 600 columns with the earlier zero-sum reserve of four, direct counts in order 00, 01, 10, 11 are 0, 23,049, 64,025, 84,513. On the first 500 columns assign tags from address two after using addresses zero and one. The 50,625 choices of old pair, scalars and messages have at least fourteen holes whenever a message is nonzero. All fourteen old covers have exactly 196 affine or 112 homogeneous lifts. Each of 4,312 round trips recovered its actual rank and projection. The test uses full coverage of the small message set.

At the scaled length 32,600 use seven addresses, the eighth for tags. Here $`\rho=8/256`$ gives more than $`32640/66`$ holes before discarding forty columns, enough for both reserves. Move the 35 zero-column exceptions at either prime inside the paired prefix. The tested minimum support is two by the remaining nonzero columns and repeated columns with the same tag. This is a finite control of the count, separate from the growing support theorem. On two blocks with nullities one and two, then two and one, both amplified ranks are 64,548. There are 635 paired slots and one extra at the prime with smaller old nullity. The test scored all rows for the endpoint and middle ranks in each order.

On the three-variable affine masks 251 and 223, the test decoded 1,630,000 entries per field and checked all transported activation and query rows. Both covering fibers have size $`14^{15947}`$. The production count is proved by the inequalities above. The [six Lean checks](../lean/ThreeSectorCovers.lean) at trust zero cover integer margins, an unaltered position, the sector test after message elimination and the mixed-radix product size. They use at most propositional extensionality and quotient soundness. Character sums, linear independence and the bijection remain mathematical arguments.
