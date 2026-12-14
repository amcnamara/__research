# How many ordered flags can spread mass over the cubic graph

Let $m$ ordered flags be generated in descending order by multiplying their binary affine guards on later flags by independent fair bits. Decode affinely to $`2b`$ bits, with **arbitrary columns**, including zeros and repetitions. Let a success be a tape that passes the final checks and gives a point of

```math
 S_b=\{(x,x^3):x\in\mathbb F_{2^b}\}.
```

Write $p$ for the unconditioned success probability. Extra final filtering is unrestricted. All logarithms below are binary.

Fix $`0\lt\lambda\lt\theta\lt1`$ and $`0\lt\beta\lt1-\lambda/\theta`$. If

```math
 m\le\lambda\, b\frac{\log b}{\log\log b},
```

then for all sufficiently large $b$ **some list of at most $`2^{\theta b+o(b)}`$ labels captures all but $`2^{-b^\beta}`$ of success probability**. This pays for private lifts, arbitrary column dependencies and interleaved guards. The list is a counting argument.

In particular for positive $p$ the total variation distance of the conditional successful law from uniform on the graph is at least

```math
 1-2^{-b^\beta}/p-2^{-(1-\theta)b+o(b)}.
```

Use the list itself as a distinguishing event. Thus with inverse-polynomial success, even keeping a fixed distance below one requires at least $`(1-o(1))b\log b/\log\log b`$ flags. If every conditional label has mass at most $`2^{-\gamma b}`$ with $`\gamma\gt\theta`$, then $`p\le2^{1-b^\beta}`$ for large $b$. At $`m=o(b\log b/\log\log b)`$ we can use any fixed $`\gamma\gt0`$ and $`0\lt\beta\lt1`$ by choosing the constants appropriately.

This lower bound concerns a specific generator. [Chattopadhyay, Goodman and Gurumukhani, ITCS 2024, Claim 5.5](https://drops.dagstuhl.de/storage/00lipics/lipics-vol287-itcs2024/LIPIcs.ITCS.2024.28/LIPIcs.ITCS.2024.28.pdf#page=15) give the exact uniform law with a quadratic map of free bits. In binary coordinates squaring is linear and multiplication is bilinear. Also the all-zero label solves the witness problem directly. Neither decision complexity nor a barrier to nonlinear decoding follows.

## What to freeze and when to stop

Use the [fair prefix list](fair-control-mass-on-a-cubic-ordered-image.md#a-list-outside-a-small-loss) and the [two different substitutions](freezing-controls-then-flags-on-an-interleaved-paired-decoder.md#the-two-freezes). In a system of $R$ flags with an injective affine decoder and integer $`q\ge1`$, outside a loss of $`R2^{-q}`$ all successful labels lie in a list of size at most

```math
 L(R,q)=\sum_{j=0}^{q-1}\binom Rj+2\sum_{j=1}^{2q}\binom Rj.
```

The list counts each label once. Injectivity makes each such label cost at most $`2^{-t}`$ on tapes with at least $t$ enabled flags.

At any step take the first independent columns of the current matrix, scanning from the **beginning** in written order and retaining each column outside the span so far. Let $R$ be the rank. Freeze the controls at all skipped positions. The $R$ chosen physical flags still have ordered affine guards. Their effective columns equal their old columns plus combinations of earlier skipped columns, since each frozen position is affine in later chosen flags. Each earlier skipped column lies in the span of earlier retained columns. Triangularity gives injectivity.

Apply the preceding list bound and average over frozen controls. Except for probability

```math
 R2^{-q}+L(R,q)2^{-t},
```

on a graph hit, the chosen physical flags have weight below $t$. Branch on their values, using at most $`B(R,t)=\sum_{j=0}^{t-1}\binom Rj`$ settings. Substitute the **physical values** in the original system, unfreezing the skipped controls. This deletes just the chosen decoder columns, with a constant shift. Subsequent ranks and greedy sets are independent of the pins.

For every fixed history of physical settings the residual tape is priced as a fresh uniform tape. To justify this, replay the original remaining controls after making all the physical substitutions. By descending substitution any original tape with the stated pins is reproduced on the remaining positions. A residual exceptional event can therefore be charged on the entire cylinder above its tapes, without assuming that controls conditioned on the pins are fair. The histories can be summed by a union bound. The argument may count every graph hit as successful before final filtering.

Stop as soon as the remaining column rank $r$ is below $`2\theta b`$. In each remaining setting the reachable labels lie in a translate of an $r$-dimensional space. The number $N$ of graph points in the translate satisfies

```math
 N(N-1)\le 2(2^r-1),\qquad N\le2^{r/2+2}.
```

Indeed every unordered pair has a distinct nonzero difference. For first coordinate difference $`u\ne0`$ the second difference $`u x^2+u^2 x+u^3`$ permits at most two roots, paired by adding $u$. No independence of the remaining columns is required. This improvement over continuing to rank zero is essential to the size estimate.

## Cost of all earlier settings

Write $d$ for the number of completed steps, $`R_j`$ for the rank at step $j$ starting at zero, and $`W_j`$ for an upper bound on the number of physical settings just before it. Each completed step removes at least $`2\theta b`$ columns. Hence

```math
 d\le\frac{m}{2\theta b},\qquad \sum_{j\lt d}R_j\le m.
```

Take $`U=1+\lceil\log(2b+1)\rceil`$, $`Q=\lceil 2b^\beta\rceil`$ and

```math
 q_j=Q(1+4U^2)^j,\qquad t_j=4Uq_j.
```

The elementary bounds $`B(R,t)\le2^{tU}`$ and $`L(R,q)\le2^{3qU}`$ follow by counting padded lists of indices with $`R\le2b`$. Start with $`W_0=1`$ and multiply by $`B(R_j,t_j)`$ at each step. Then

```math
 \log W_{j+1}+Q\le\log W_j+Q+4U^2q_j\le q_{j+1}.
```

Thus the step's total loss over **all** histories is at most $`(R_j+1)2^{-Q}`$. At termination the union of all the translated label sets and the total loss obey

```math
 \log_2\max(1,\text{list size})\le q_d-Q+2+r/2,\qquad
 \text{loss}\le (m+d)2^{-Q}.
```

Finally $`\log(1+4U^2)=2\log\log b+O(1)`$ gives

```math
 \log q_d\le(\beta+\lambda/\theta+o(1))\log b.
```

Hence $`q_d=o(b)`$ and the claimed list and loss bounds follow. This proof does not give a matching generator at the threshold. Its repeated settings cost leaves larger polynomial sizes open.

## Two independent bases can still defeat the two-step test

Here is a growing comparison for the [earlier paired decoder](freezing-controls-then-flags-on-an-interleaved-paired-decoder.md). It also tests what is lost by assuming a partition with one uniformly injective frozen slice and an independent raw complement.

Build $`2n`$ columns in dimension $n$ for powers of two. At dimension one use two copies of the single basis column. Otherwise write $`n=2h`$ and use independent coordinate sets $`e_i,f_i`$ for $`1\le i\le h`$. Print the pairs $`(e_i,e_i+f_i)`$ followed by the recursive construction on the $f$ coordinates. The columns split into two bases by assigning first ends and second ends to opposite sides at each recursion. Greedy passes to exhaustion instead have ranks $`n,n/2,\dots,2,1,1`$.

For the first $h$ pairs denote the two flags by $`A_i,B_i`$. The recursively printed flags are free. Write $`z_i`$ for bit $i$ of their total contribution on the $f$ coordinates. Give $`A_i`$ permission $`B_i`$ and give $`B_i`$ permission $`z_i`$. Each coordinate pair of the output in the original basis is

```math
 (A_i+B_i,\ B_i+z_i).
```

Suppose a split gave an injective first map under every frozen outside control assignment and an independent raw complement. Both parts must have size $n$. Freezing the outside controls to zero shows both raw parts must be bases. Each part must take one member of each top pair and a residual basis. Indeed each upper coordinate needs an occurrence on both sides and there are only two.

Freeze the opposite top controls to one. If the chosen part holds $`A_i`$, then $`B_i=z_i`$ and the output is $`(A_i+z_i,0)`$. If it holds $`B_i`$, then $`A_i=B_i`$ and the output is $`(0,B_i+z_i)`$. The effective rank has fallen to $h$. Each residual column has at most two nonzero coordinates. Its effective value can now be cancelled by at most two upper columns, supplying $h$ independent kernel words of weight at most three. This failure concerns the proposed two-step partition.

Complementing the controls does not produce such a partition. At the upper pair let the two complements be indicated by $`\alpha,\eta`$. In the new physical variables $`A'_i=A_i+\alpha B_i`$ and $`B'_i=B_i+\eta z_i`$ the output is

```math
 \bigl(A'_i+(1+\alpha)B'_i+(1+\alpha)\eta z_i,\ B'_i+(1+\eta)z_i\bigr).
```

Complementing any free lower control just translates a constant. At $`(\alpha,\eta)=(1,1)`$ the coordinate $`z_i`$ disappears, leaving the $`2h`$ residual columns in a space of dimension below $h$. They cannot split between two independent sets. At $`(1,0)`$ only $`A'_i`$ reaches the upper coordinate. At $`(0,1)`$ only $`B'_i`$ reaches the lower coordinate. Either situation rules out two bases. This leaves the original upper orientation.

There is a cheaper direct bypass for this particular signing. The lower flags give independent fair $`z_i`$ since their columns span. The probabilities on $`00,01,10,11`$ are $`5/8,2/8,1/8,0`$ independently across coordinate pairs. The squared mass sum is $`(15/32)^h`$. Cauchy–Schwarz bounds the mass of **any** $`2^h`$ points by $`(15/16)^{h/2}`$. The rank-stop theorem allows arbitrary guard choices, where that product law is unavailable.

## Checks

[Crossed bases](../experiments/two_bases_that_lose_short_cubic_directions.py), signed `71f887ee1`, checked ranks through 512. At dimensions two, four and eight it found 4, 16 and 256 ordered partitions into bases. Every one lost rank and every changed upper orientation gave no partition. The smaller two field widths gave 108 of 256 and 11,184 of 65,536 successful tapes, with the exact mass of every spurious output checked too.

[Physical replay](../experiments/stopping_the_cubic_list_at_the_remaining_column_rank.py), signed `8ccac7ab9`, recomputed 96 small instances on eight through twelve flags, with arbitrary binary coefficients, shifted outputs and final checks. Using small fixed thresholds to exercise both loss terms, 48, 33 and 15 runs made one, two and three steps. It separately charged 1,827 first-list losses, 8,422 high-activation losses and 6,986 retained tapes. A two-stage crossed case kept 40 of 108 successes. The large check used only integer exponents at $`b=2^{512}`$, $`\lambda=1/2`$, $`\theta=3/4`$ and $`\beta=1/8`$. Eighteen possible steps cost a 426-bit number of setting bits, giving log list size below $`7b/8`$. Both checks and the paired control passed in the signed archive.

[Lean](../lean/ResidualCubicRank.lean), signed `627803337`, checks `sidonCount` for an abstract difference map with the above uniqueness and range assumptions, `halfRank` and the one-step `nextBudget` inequality. The clean build used Lean 4.19.0 and Mathlib `c44e0c8e` with `lean --trust=0 -DwarningAsError=true ResidualCubicRank.lean`. The first two `#print axioms` reports give `propext`, `Classical.choice` and `Quot.sound`. The last gives `propext` and `Quot.sound`. The substitution, list, stopping and asymptotic arguments are outside these declarations.
