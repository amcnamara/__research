# Calibrating a reversed sign at every ordered demand group

December 14, 2026. The [anonymous acquisition](recovering-anonymous-charge-lines-without-a-global-satisfying-word.md) can return an independently complemented count $`T_i`$ for each group of 133 sites. The centered value $`T_i-59`$ then becomes its negative at both primes. Suppose we have the two homogeneous check matrices on these values in the **public block and coordinate order** of the [amplified graph construction](certifying-linear-check-support-at-both-demand-primes.md). Give the reader neither the group signs nor the graph, seed or marker-adjacent terms.

**On every generated draw the old pair can be separated from any given kernel pair, up to one common sign.** The [solver](../experiments/calibrating_independent_signs_in_two_ordered_demand_quotients.py) uses deterministic polynomial time. It recovers every relative sign except possibly at coordinates individually free in both local spaces. Those coordinates contribute only to the new subspace when flipped. The old pair therefore has a well-defined joint zero set. The computation also supplies the ordered signs needed by the [previous multiplier reader](recovering-the-multipliers-in-the-two-quotient-support-test.md), with the same harmless ambiguity.

The assertion requires generation, which is stronger than passing the support test. It leaves the coordinate order and the search for a covering pair unpaid. Accidental covers have precisely the same status as in the original reduction. The [Dense calibration](acquiring-both-demand-kernels-through-hidden-five-color-packets.md) instead uses the location of a marker within a packet.

## Why the small example gives the wrong prediction

Use the five-block example from `d460223d` with its old constant row in block two, numbering from zero. Write $p$ for that row and $l$ for the corresponding local base row. Their difference $`l-p`$ is the unit at physical coordinate 11. Hence changing only this sign leaves every check unchanged at both primes. The same reported word, originally $p$, now decodes as $`3p-2l`$. Its ternary old component vanishes.

In the actual graph every edge belongs to a triangle, by the join with the twelve-clique. Thus each old graph symbol is determined by two others. Each free padding symbol is determined by one other. No old single-block ambiguity survives. We will use the stronger short relation itself.

## What the reader can count

Work at a prime $q$, using the earlier notation. There are $`D=256d`$ blocks of length $m$, with $`d\ge66`$ and $`m=4000\lceil\log_2(D+1)\rceil`$. The local spaces $`L\subset B`$ have dimensions $`m/500`$ and $`m/100`$. The block basis consists of $L$, a lower section $`J_1`$ completing $B$, and an upper section $`J_2`$ of standard units completing the block. Write $`s_j`$ for the dimension of section $j$. No nonzero constant lies in $B$. A vector of the true kernel consists of independent local rows, a lower evaluation of degree below $`k=D/32`$, an upper evaluation with unknown nonzero block multipliers $`a_i`$, and an old blockwise constant vector. The upper evaluation has $K$ complete coefficients and a power-basis prefix of length $`0\le r\lt s_2`$ at degree $K$. In particular

```math
 3\le K\lt D/100,\qquad K+4\le k,\qquad 2k\lt127d.
```

Let $A$ denote the known old-zero blocks, at least $`127d`$ of them. Requiring the entire word to vanish there kills first the upper and then the lower polynomial, by interpolation in the successive quotients. This condition is visible in the signed coordinates. The dimension of the shortened space is

```math
 h+(D-\lvert A\rvert)\dim L,
```

where $h$ is the old dimension. Subtract the old, local and lower dimensions from the kernel dimension to recover $`Ks_2+r`$. No tensor of moment equations or supplied old basis enters this step.

## A base-linear map on the evaluation alphabet

Here is the step that permits unknown signs on the standard units. Consider one of the extension fields $`E=\mathbb F_{q^s}`$ with power-basis generator $t$. Its evaluation points $`\alpha_i`$ are the first $D$ field elements in base-$`q`$ order, low digit first. Take any subset of at least $`127d`$ of the points. At each retained point let $`R_i:E\to E`$ be **base-linear**. Suppose the map

```math
 f\longmapsto \big(R_i(f(\alpha_i))\big)_i
```

takes all polynomials of degree below $b$ to evaluations of degree at most $b$ with leading coefficient in a fixed proper base subspace. Assume $`b\ge3`$ and $`2b\lt127d`$. Then every $`R_i`$ is multiplication by the same extension scalar. The allowed leading space may be zero.

Indeed write $`R_i(y)=\sum_{u=0}^{s-1} c_{iu} y^{q^u}`$. These powers are independent over $E$ as functions by the polynomial root bound, and give all base-linear maps by dimension. For each $`0\le j\lt b`$, test $`f=yX^j`$ on all power-basis values of $y$. The matrix of the powers at those basis values is invertible by the same independence. Thus for each fixed $u$ there are polynomials of degree at most $b$ with

```math
 F_j(\alpha_i)=c_{iu}\,\alpha_i^{j q^u}.
```

This linear combination is over $E$. We use the leading-space constraint only after identifying the surviving power.

Skip a zero component. Otherwise $`F_0`$ is nonzero, and $`F_1/F_0`$ is nonconstant since at more than one point with nonzero coefficient it equals a Frobenius map. The identities $`F_0F_{j+1}=F_1F_j`$ hold as polynomials by the root bound. Writing $`F_1/F_0=U/V`$ in lowest terms gives

```math
 F_j=C V^{b-1-j}U^j.
```

Indeed $`V^{b-1}`$ divides $`F_0`$ by the identity for the last term. Both $U$ and $V$ have degree at most one since $`2(b-1)\gt b`$, and $C$ has degree at most one. At a retained point with $`F_0=0`$ all terms vanish, so coprimality forces $`C=0`$ there. Thus at most one retained point is lost. On the rest the fractional linear map $`U/V`$ agrees with $`x\mapsto x^{q^u}`$.

To exclude every nonidentity power even on an irregular subset, discard the incomplete final square of $`q^2`$ points in the low two digits. Translation by either 1 or $t$ partitions each full square into cycles of length $q$. If $n$ points remain and $w$ starts of a given step have both endpoints remaining, deleting those starts leaves an independent subset of the cycles. Hence

```math
 127d-26\le n,\qquad q(n-w)\le \lfloor q/2\rfloor D,
 \qquad w\ge3.
```

Write the fractional linear map as $`(ax+b')/(cx+e)`$. A step of length 1 has increment 1. Consequently

```math
 (cx+e)(c(x+1)+e)=ae-b'c
```

at three different starts, forcing $`c=0`$ and slope one. A step of length $t$ now yields $`t^{q^u}=t`$. The element $t$ generates the field, so the Frobenius power is the identity. The [Lean check](../lean/RigidityFromTranslatedEvaluationPairs.lean) verifies the translation identities, the three-start step and the arithmetic after the cycle bound.

The remaining $`R_i`$ multiply by $`F_0(\alpha_i)`$ with $`\deg F_0\le1`$, since the rational map is now $X$. A nonzero slope would give arbitrary degree-$`b`$ coefficient by testing $`yX^{b-1}`$ with all $y$. This contradicts the proper leading space. The multiplier is constant.

## The upper test

Write $`D_i`$ for the unknown sign matrix in block $i$. Solve for arbitrary base-linear maps $`H_i:E_2\to E_2`$ by imposing

```math
 \big(J_2 H_i(f(\alpha_i))\big)_i\in\mathcal K_{\mathrm{received}}
```

for each basis polynomial in the actual upper list, including the last prefix. One true solution acts by multiplication by $`a_i`$ followed by the signs at the upper standard units. Since these units are separate physical coordinates, undoing the signs in the proof keeps every tested block in the upper section.

On $A$, after undoing those signs and dividing by $`a_i`$, the maps satisfy the preceding result with $`b=K`$. Thus on the complete rows they give a single scalar $z$ times the original evaluation. The degree bound makes that polynomial unique on all positions. At any remaining block the difference in the upper quotient from the genuine scaled evaluation is an old symbol times the projected constant. This projection is nonzero. The discrepancy depends linearly on the **single** input symbol there. Set that symbol arbitrarily and vanish at the one or two blocks determining the old symbol. This is possible by degree-two interpolation. It forces the discrepancy to be zero as well.

Thus every solution is precisely the signed multiplication by $`a_i z`$. Including the last prefix imposes $`z S_r\subseteq S_r`$ on the prefix space $`S_r`$. As in the earlier multiplier argument a nonzero such scalar preserves that space. For positive $r$ it lies in the base field, since a polynomial representative of positive degree $`j\lt r`$ would send $`t^{r-j}`$ to degree $r$. For $`r=0`$ all extension scalars work. A nonzero solution therefore encodes the entire signed upper subspace.

In each block choose the first output sign positive temporarily. The first row then determines the field multiplier uniquely, since multiplication by a nonzero difference would be onto and could not have zero first coordinate functional. Compare the other rows with that multiplication matrix to recover their signs relative to the first. This leaves one scale per block.

## The lower test links the blocks

Solve for a diagonal $P$ taking all separate local generators and the unrotated lower generators into the received kernel. Require also the recovered upper-coordinate ratios within each block. Temporarily ignore the last normalization below. After undoing the true signs in the proof, write the resulting block diagonals as $`Q_i=D_iP_i`$. On all upper positions of block $i$ the entries of $`Q_i`$ are a common value $`v_i`$.

First $`Q_i L\subseteq L`$. A word on a single block kills both polynomial layers on the other old-zero blocks, then the short old relation precludes an old term. Next $`Q_i B\subseteq B`$. To see this for any prescribed lower input at $i$, use a polynomial vanishing on $`K+1`$ other old-zero blocks and, when needed, on the two blocks determining the old symbol. The inequality $`k\ge K+4`$ permits the interpolation. The output upper polynomial must vanish, and the old term at $i$ is zero by the chosen relation. This proves the inclusion. Consequently every lower test word, without restrictions on its zeros, has upper polynomial and old term zero by projection first on $A$ and then everywhere.

The induced maps on $`B/L`$ therefore preserve the full lower evaluation code. The base-linear result with $`b=k`$ and leading space zero gives multiplication by a common scalar $c$. This scalar belongs to the base field. The polynomial $`X^q-X`$ kills each diagonal and therefore its action on the quotient, so $`c^q=c`$. In particular

```math
 (Q_i-cI)B\subseteq L .
```

If $`v_i\ne c`$, the projection of $B$ onto the $`99m/100`$ upper positions would be contained in the projection of $L$. This is impossible. Put $`a=\lfloor m/2048\rfloor`$. Distinct subsets of $a$ such positions give distinct sums of columns of a generator of $B$, since its dual distance exceeds $`m/1024`$. As $`m\ge60000`$,

```math
 \binom{99m/100}{a}\ge\left(\frac{99m}{100a}\right)^a
 \gt 5^{(9/2)a}\gt q^{m/500}.
```

The base inside the parentheses exceeds 2,000 while $`5^{9/2}\lt1400`$, and $`a\ge m/2200`$. The projected dimension must exceed $`m/500`$. Thus $`v_i=c`$.

The remaining coordinates form an information set for $B$ because the upper section consists of the complementary standard units. At any such coordinate with a diagonal entry different from $c$, take a $B$ word equal to that unit on the information set. Applying $`Q_i-cI`$ gives a nonzero multiple of that physical unit in $L$. Conversely every such unit is genuinely invisible to the checks. Set those entries to zero in the linear solve. The remaining solution is now a single line. Normalize at any upper position in the first block shared by the two primes, and fill the free units by positive signs. The two upper sets share at least $`98m/100`$ positions, so the common normalization always exists. Where one prime determines a sign and the other has a free unit, use the determined sign for both.

## Reading the old word

In the corrected coordinates the only possible deviations from the true word are the common overall sign and additions in the private local spaces. Intersect the kernel with blockwise constants zero on $A$. This gives exactly the old space by the shortening count and the absence of nonzero constants in $B$. Subtract the span of the three recovered new parts by elimination. This separates every old coefficient with the stated common sign. The base-linear tests have $`Ds_2^2`$ unknowns, and the lower solve has $`Dm`$. Even the executable search over a field multiplier costs $`q^{O(m)}`$ per block, polynomial in $D$. No step enumerates all group signs.

## Checked cases

The [finite suite](../experiments/check_independent_group_signs_across_two_quotient_layers.py) at `17d4d02a4` checks the singleton failure at both primes for seeds 583 and 144 with either upper tail length in the five-block example. On these eight inputs the local diagonal test leaves dimension six and the lower list reduces it to two. The remaining bad flip has exactly the same signed checks and the same given word.

For the positive controls use nine blocks with the old scalar repeated twice, or twelve at five with an old triangle. A second version adds a private repeated pair and a local free unit to each block. Each repeated pair has an independent unresolved sign in the lower test. Its nullities are 19 and 25, respectively, including free units. The upper equations resolve all the repeated pairs. Across 30 runs the maps have dimension two or three for a complete top, and one after either nonempty prefix. Both signs were calibrated at the same anchor. All 1,648 tests of the old components of basis words and mixed words passed from the signed archive. These are reduced kernels testing the linear operations. They omit the full size and distance parameters and the earlier acquisition of the ordered checks.

Lean 4.19.0 with Mathlib `c44e0c8ee` checked the four stated lemmas at `09b719bc5` with trust zero and warnings as errors. The extension-field and graph arguments above are mathematical proofs outside that check.
