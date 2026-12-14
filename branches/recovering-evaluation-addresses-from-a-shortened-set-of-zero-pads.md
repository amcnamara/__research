# Recovering evaluation addresses from a shortened set of zero pads

December 14, 2026. The [full-block image reader](reading-the-old-zero-set-after-losing-the-order-in-each-demand-block.md) grants the public evaluation order. We can remove that order on **all graph blocks and all free padding blocks at once**, still allowing arbitrary invertible changes of coordinates inside each block.

The replacement information at one prime is a small set of known old-zero blocks. As few as seven of these need their individual evaluation addresses. Another $`K-3`$ need only be identified as old-zero. Here $K$ counts the complete upper coefficients of the actual draw, approximately $`D/128`$ for $D$ blocks. The [reader](../experiments/recovering_evaluation_positions_from_unordered_demand_pads.py) first recovers all addresses outside this second set and then all addresses inside it. The small named set must have the translation property below. At most twelve names always suffice.

## Input and count

Use the [generated family](certifying-linear-check-support-at-both-demand-primes.md) at either prime $q$. Give the received check matrix, its partition into blocks of length $m$, the public parameters including the evaluation rule and the set $A$ of **public** old-zero indices, and the following information about physical locations.

* A set $S$ of 7 through 12 physical blocks has its exact address map into $A$. After any one point is removed there must remain three different starting points for translation by 1 and one for translation by the power-basis generator $t$, with endpoints in the remaining set.
* A disjoint set $R$ of $`K-3`$ physical blocks has addresses in $A$. The actual addresses in $R$ are withheld. This count reveals $K$. Alternatively a pool containing $R$ can be supplied as described below.

The labelled property holds for a translate of two complete three-cycles and one extra point at three, for instance $`0,1,2,t,t+1,t+2,2t`$. At five use $`0,1,2,3,t,t+1,t+2`$. The translation in integer indexing uses the appropriate digit with wrap and no carry. For arbitrary placements inside the published set of at least $`127d`$ points among $`D=256d`$, take all complete low-digit squares, discarding at most 24 points. For either step the squares partition into cycles of length $q$. Removing every starting point of a surviving pair leaves at most $`\lfloor q/2\rfloor`$ points per cycle. Thus there are at least

```math
 127d-24-\frac{\lfloor q/2\rfloor}{q}\,256d
```

starts. Choose four disjoint pairs of step 1 and two disjoint pairs of step $t$. Greedily choosing a pair removes at most three starts for that step, so the bound suffices already at $`d=66`$. The two lists may overlap. Their union has at most twelve points and at least eight.

Let $`s_1,s_2`$ be the lower and upper field dimensions, $`k=D/32`$ the lower degree count, and $`\ell=\dim L`$ the local dimension. The upper list has $`Ks_2+r`$ base rows with $`0\le r\lt s_2`$. For a known old-zero set of size $a$ exceeding $K$, project the entire received kernel on those blocks. The rank is

```math
 \ell a+s_1\min(a,k)+Ks_2+r .
```

Indeed the sections are independent on old-zero blocks. The local part is unrestricted, the lower part interpolates, and the upper projection is injective since $`a\gt K`$. This computation recovers $r$ and checks the stated reservoir size. It also handles the public upper bound on $K$ in place of the exact size. Supply enough unaddressed old-zero blocks that their union with $S$ exceeds the bound, compute the rank once and keep any $`K-3`$ of those blocks. No claim is made that a correct rank alone verifies the old-zero promise.

## Lower the degree before guessing any point

Shorten at $R$, requiring the whole received word to be zero there. This operation needs only physical positions. In the true coordinates it forces the local rows there and both evaluation symbols there to vanish, since the old symbols already vanish. Each upper polynomial becomes

```math
 \left(\prod_{i\in R}(X-\alpha_i)\right)g(X),
 \qquad \deg g\le 3,\qquad [X^3]g\in S_r .
```

Here $`\alpha_i`$ is the unknown true evaluation point and $`S_r`$ is the original power-basis prefix. The factor is monic, so the prefix is unchanged. On every other block absorb its nonzero evaluation into the original unknown multiplier. In particular every polynomial of degree below three remains possible. No individual evaluation on $R$ has been calculated.

Choose any other physical block $i$ outside $S$. Puncture the shortened kernel to $S$ and $i$, retaining exactly the restrictions extendible in this linear space. Try each public point $y$ outside the labels of $S$, even a point which might belong to $R$. For each guess solve for all tuples of base-linear maps from the upper alphabet into the received blocks of the puncture. As in the [image calculation](reading-the-old-zero-set-after-losing-the-order-in-each-demand-block.md#span-all-block-maps), require the mapped evaluations of every degree-below-three polynomial to lie in the punctured space. Use $y$ as the point of $i$.

Take the rank of the span of **all** their outputs at the first labelled block. Pair each solution basis vector with a basis of the upper alphabet at that block. Constant polynomials suffice to compute this rank once the map equations have been solved.

### At the true point

The genuine upper lift with the changed multipliers is admissible. At the anchor it contributes $`s_2`$ dimensions. Every private local direction contributes too, by a map supported at the anchor alone. Thus the rank is at least $`s_2+\ell`$. In the full parameters it is $m$ because $`k\ge\lvert R\rvert+\lvert S\rvert+1`$. Lower polynomials can realize any prescribed lower outputs on the puncture while zero on $R$.

### At every other point

Undo the internal changes in the proof only. At a labelled block, project the output modulo the lower space $B$ and divide by the changed multiplier. The [translated-point lemma](calibrating-a-reversed-sign-at-every-ordered-demand-group.md#a-base-linear-map-on-the-evaluation-alphabet) applies with three complete degrees. Its proof uses just more than six points for polynomial identities and the stated surviving translations for Frobenius rigidity. It yields one scalar $z$ per tuple of maps. For every input $f$, the unique upper polynomial after division by the monic factor must therefore be $`zf`$. This conclusion holds for every extension of the punctured word.

Let $x$ be the true point of $i$. Take $f$ with $`f(y)=0`$. The measured output at $i$ is zero. In the upper quotient, $`zf(x)`$ must then lie on the one fixed line available to the old scalar, or in the zero space at an old-zero position. If $`x\ne y`$, linear polynomials vanishing at $y$ take arbitrary values at $x$. Since $`s_2\gt1`$, the line cannot absorb them for nonzero $z$. Every admitted tuple must have $`z=0`$. Its output at the anchor therefore lies in the received copy of $B$. The rank is at most $`m-s_2`$, strictly below $`s_2+\ell`$ in this family.

[Lean](../lean/SeparatingWrongDemandEvaluationPoints.lean) checks this exclusion from the proper-line condition and the size bounds used for the second pass. It takes the interpolation and the earlier rigidity argument as inputs to that condition.

## Name the last blocks

Choose $`K-3`$ already decoded old-zero positions outside $S$ and $R$. There are enough since $`2(K-3)+\lvert S\rvert\le127d`$. Shorten on these instead and use the identical test for every member of $R$. Check that the total assignment is a bijection. Reindex the checks and any supplied words. On the two ordered systems use the [joint old projection](reading-the-old-zero-set-after-losing-the-order-in-each-demand-block.md) directly.

Each puncture is an elimination on a matrix of polynomial size. There are at most $`D^2`$ position trials and at most $`13ms_2`$ scalar unknowns in any map solve. The public extension rule takes $`q^{O(m)}`$ time, polynomial in $D$. The block partition and the specified genuine zero information are assumptions. The proof does not discover them from the original clauses or produce a covering pair.

## What was run

The [signed controls](../experiments/check_reindexed_demand_positions_from_a_shortened_pad_set.py) at `5fddcef3d` independently reorder the blocks and mix, shear and sign the eight coordinates within each block. Each reduced graph has a triangle and a repeated scalar on opposite pad sets. Each arm has seven named zero pads. The table combines the two primes.

| Blocks | Upper rows | Unnamed shortened per arm | True trials of rank 8 | Wrong trials of rank 4 |
| ---: | ---: | ---: | ---: | ---: |
| 19 | 13 | 0 | 24 | 264 |
| 25 | 20 | 2 | 36 | 612 |
| 25 | 23 | 2 | 36 | 612 |

At 25 blocks both unnamed positions were reconstructed in the second pass. A count one too large or too small was rejected in every tested arm. All 48 pairs of supplied words reproduced the complete old zero sets. Fifteen covered all old positions.

With only two named anchors after shortening, their projection with one further block is full in these controls. All three complete degrees interpolate independently. All 126 candidate tests tie at rank eight. This is a failure of this puncture alone. The two clean archive runs checked the six reduced arms and the three Lean declarations at `4a2896491` using Lean 4.19.0, Mathlib `c44e0c8ee`, trust zero and warnings as errors.
