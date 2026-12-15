# Counting the accepting transcripts of an equality test

December 15, 2026. [NAMES independent review](../metrics/proof-reviews.md#does-the-two-way-converse-improve-published-mathematics), after reading [the parent's total bound](https://github.com/amcnamara/__research/blob/b7bf3bd11dc01856ef799a4900055daf215f80b0/branches/comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#an-order-bound-and-a-sharper-scalar-test).

**The strict split does not follow from counting transcripts.** Four classical bits after teleportation allow sixteen leaves, regardless of who sends which qubit. This check isolates what the earlier total-communication tools do give. In particular they answer the communication part of [Lalonde, Mande and de Wolf's last question, FSTTCS 2023](https://drops.dagstuhl.de/storage/00lipics/lipics-vol284-fsttcs2023/LIPIcs.FSTTCS.2023.32/LIPIcs.FSTTCS.2023.32.pdf#page=16) to within **one bit**, even for commuting operators. The same estimate gives the exact equality cost asked about in [Lalonde's thesis, Section 3.3.2, p. 55](https://umontreal.scholaris.ca/bitstreams/917acb1b-6ad8-4ffe-ad08-1a95bfa066cc/download#page=55). These are comparisons to the indicated texts. Priority remains open.

## How many bits?

The inputs are $n$-bit strings, with $`n\ge1`$ and $`N=2^n`$. Write $`c_\epsilon`$ for the smallest worst-case number of classical bits to compare them with error at most $`\epsilon`$ on each input pair. Two-way communication and arbitrary input-independent prior entanglement are allowed. The same inequalities hold for the more general commuting-operator model below and for the version with a supremum over success probabilities.

```math
\begin{aligned}
c_0&=n,\\[0pt]
h-1&\le c_\epsilon\le h,\quad
h=\min\{n,\lceil\log_2(1/\epsilon)\rceil\},
\qquad 0\lt\epsilon\lt 1/2.
\end{aligned}
```

No bound on prior size is being imposed. The upper bound sends the input or the parities of its bits against $h$ independent uniform binary masks shared by the parties. A nonzero difference collides with probability $`2^{-h}`$. Shared random bits are obtainable by measuring shared Bell pairs. The additive one in this comparison to $h$ can be necessary. For $`n=2`$ take a shared random equipartition into pairs and send the part. Accept a matching part with probability $`3/4`$, never accept a mismatch. Distinct inputs share a part with probability $`1/3`$, so the error is $`1/4`$ on every pair. One bit suffices though $`h=2`$. This example needs no quantum advantage.

[Theorem 13 and the questions beneath it](https://drops.dagstuhl.de/storage/00lipics/lipics-vol284-fsttcs2023/LIPIcs.FSTTCS.2023.32/LIPIcs.FSTTCS.2023.32.pdf#page=6) give an upper bound with a limited supply of Bell pairs. The result here leaves the entanglement cost and the last bit open. [Kundu and Lalonde, v2, May 18, 2026, Theorem 1.5](https://arxiv.org/pdf/2602.09428v2#page=6) also concerns the resources in an achieving protocol. Neither of those upper bounds implies the converse here. Conversely, counting bits does not supply their prior-size bounds.

## One yes branch

The protocol is a public binary tree of depth at most $c$. The tree specifies the speaker at each node and the owner of the output at each leaf. Count every communication channel including any observable timing. A leaf uses a final local test and only its yes outcome matters here. A local instrument along a specified transcript can keep all private outcomes, coins and discarded environments in local registers. A branch state can be left unnormalized.

In the [commuting model of the thesis, Section 3.3.1, pp. 52–53](https://umontreal.scholaris.ca/items/d507c06f-33dc-49f5-ab91-31c2bd60c6bc), start with a unit vector $w$ and let each party use projective binary measurements, all commuting across parties. For a fixed transcript take $`A_i,B_j`$ to be the ordered products of the two parties' contractions on inputs $`i,j`$, including the yes test on the answering side. Each product and its adjoint commute with the other party's product. The probability of this transcript and yes is

```math
P_{ij}=\lVert B_j A_i w\rVert^2 .
```

These conditions also hold for the purified finite protocol with arbitrary local operations. Take isometric dilations, keep the fresh local ancillas from the start and reserve enough space to extend every isometry to a unitary. Projecting only the prescribed classical outcomes leaves one contraction per party. No product has to be a projection. Compare [Kundu and Lalonde, v1, September 4, 2026, Lemma 42](https://arxiv.org/pdf/2609.05122v1#page=36) for the positive-effect transcript decomposition, which credits that thesis. We use the contraction property from the protocol itself.

Here and below complex spaces may be considered real by taking real parts of inner products. Take the **sums**, with no normalization,

```math
S=\sum_i P_{ii},\qquad B=\sum_{i,j}P_{ij},\qquad
F=\sum_i A_i^* A_i.
```

I claim $`S^2\le B`$. If $`S=0`$ this is automatic. For $`t=S\gt0`$ write

```math
w=y+z,\qquad Fy=t z .
```

Indeed $`F+tI`$ is bounded below by $`tI`$ and invertible, so solve $`(F+tI)y=t w`$. Apply the parallelogram identity twice. First,

```math
4\sum_i\lVert A_i y\rVert^2
=4t\langle z,y\rangle\le t\lVert w\rVert^2=t.
```

Second, commuting $`B_j`$ through the products and their adjoints gives

```math
\begin{aligned}
B &\ge4\sum_{i,j}\langle B_j A_i y,B_j A_i z\rangle\\[0pt]
  &=4\sum_j\langle B_j Fy,B_j z\rangle
    =4t\sum_j\lVert B_j z\rVert^2.
\end{aligned}
```

On the equal pairs, use $`B_i A_i y+A_i B_i z`$ and drop the outside contractions to get

```math
S\le2\sum_i\lVert A_i y\rVert^2+2\sum_i\lVert B_i z\rVert^2.
```

Hence $`2tS\le t^2+B`$, which proves the claim. There is no sum over private measurement transcripts, approximation or bound on dimension.

## What earlier tools already imply

For finite dimensions one can also take $`G=\sum_j B_j^*B_j`$ and $`H=\sum_i A_i^*A_i B_i^*B_i`$. Since $`0\le H\le F,G`$, the block matrix with diagonal $`F,G`$ and both off-diagonal blocks $H$ is positive. Subtract the block matrix with every entry equal to $H$ to see this. [Ando, 1979, p. 208, Theorem 2 attributed to Pusz and Woronowicz](https://doi.org/10.1016/0024-3795(79)90179-4) bounds $H$ by the geometric mean of $F$ and $G$. Add $`\delta I`$ to both diagonal blocks and let $`\delta`$ decrease to zero to cover singular matrices. The means commute, so this gives $`H\le (FG)^{1/2}`$. Cauchy in $w$ gives the same $`S^2\le B`$. Thus the finite total bound is an immediate combination of a transcript calculation and operator theory.

Even for commuting operators, the **zero-error** consequence alone already follows from sequential deletion. On a yes branch put $`E_i=A_i^*A_i`$ and $`D_j=B_j^*B_j`$. If unequal pairs never cause yes, $`E_i^{1/2}D_j^{1/2}w=0`$ whenever $`i\ne j`$. Test $`E_1,E_2,\ldots`$ sequentially on $w$, continuing on a negative outcome by applying $`(I-E_i)^{1/2}`$. Up to step $j$, the unnormalized remaining vector $v$ still satisfies $`D_j^{1/2}v=D_j^{1/2}w`$ because earlier negative operators commute with $`D_j`$ and leave this vector unchanged. Consequently step $j$ removes squared norm at least $`\lVert E_j^{1/2} D_j^{1/2} w\rVert^2=P_{jj}`$. The sum $S$ is at most one. This uses the mechanism of [Klauck and de Wolf, corrected v2, Claim 1](https://arxiv.org/pdf/1204.4619v2#page=6), in the commuting-effect form of [Gazi et al., v1, equation (8)](https://arxiv.org/pdf/2610.41448v1#page=9). The thesis's Theorem 3.3.3 and Corollary 3.3.4 cover finite-dimensional exact communication by rank. Lemma 4.2.19 covers commuting one-way equality. Summing the deletion estimate over accepting branches avoids the finite-rank step also for interactive commuting equality.

## Many branches

Let $s$ and $b$ be the total yes probabilities averaged respectively on uniform equal and independent inputs. With at most $`M=2^c`$ leaves, Cauchy over leaves gives

```math
N^2s^2=\left(\sum_{\ell}S_{\ell}\right)^2
\le M\sum_\ell B_{\ell}=M N^2 b .
```

This inequality is preserved by mixing protocols, by convexity of the square. In particular it allows an extra independent shared seed. At worst-case error $`\epsilon`$,

```math
s\ge1-\epsilon,\qquad
N b\le s+(N-1)\epsilon,\qquad
N(1-\epsilon)^2\le M\big(1+(N-2)\epsilon\big). \qquad (1)
```

For the last implication use that $`x^2/(x+(N-1)\epsilon)`$ is nondecreasing on the nonnegative axis, with value zero at a vanishing denominator. These estimates persist in limits of achievable errors. At zero error this proves $`N\le M`$. For the balanced score, maximizing $`s-s^2/M`$ recovers the upper bound in [the parent's equation (2)](comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#protocol-and-finite-score) after teleportation.

For positive error suppose $`n\ge c+2`$, so $`N\ge4M`$. Otherwise $`c\ge h-1`$ is automatic. With $`M\ge4`$, if $`2M\epsilon\le1`$ then $`8\epsilon\le1`$. The left side of (1) is at least $`3N/4`$, while the right side is strictly below $`M+N/2\le3N/4`$ for positive error. Hence $`\epsilon\gt 1/(2M)`$ and $`c\ge h-1`$. Zero bits cannot achieve error below a half since the answering party sees only one input. The one-bit case needs a little more care at eight names.

## The additional constraint at one bit

By permuting the parties, take Alice to speak. If at either leaf Alice herself answers, its contribution to $`s-4b/3`$ is nonpositive since the branch is independent of Bob's input. Replace that contribution by zero for an upper bound, with Bob always saying no there. For message $m$ let $`C_{im}`$ be Alice's effect of sending it, $`D_{jm}`$ Bob's effect of accepting, and

```math
F_m=\mathbb E_i C_{im},\qquad G_m=\mathbb E_j D_{jm},\qquad
H_m=\mathbb E_i C_{im}D_{im}.
```

Now $`F_0+F_1=I`$. Suppress the subscript. We have $`0\le H\le F,G`$. For each vector $v$, split it into $`(I-Z)v+Zv`$ with $`Z=(2/3)(2F)^{1/2}`$. Apply weighted Cauchy in the seminorm of $H$. Since $G$ commutes with $F$,

```math
H\le 3F(I-Z)^2+\tfrac32 G Z^2
    =3F(I-Z)^2+\tfrac43 FG .
```

For $`f=y^2/2`$ with $`y\ge0`$, the difference

```math
\frac{1-f}3+\frac43\left(f-\tfrac12\right)^3
  -3f(1-2y/3)^2
=\frac{(y-1)^2}6
  \left[(y^2-1)^2+2y(y^2-y+1)\right]
```

is nonnegative. Apply this scalar inequality to $F$ by continuous functional calculus. On summing over the two messages the cubes cancel, so $`s-4b/3\le1/3`$. Using the first two inequalities in (1) gives

```math
(7N-8)\epsilon\ge 2N-4 .
```

Thus $`\epsilon\ge 1/4`$ when $`N\ge8`$, as needed for $`c=1`$. This last step uses a shared normalization across the outcomes, the same feature that distinguished the [strict split test](what-all-four-replies-cost-at-thirteen-names.md).

## Verification and limitations

[EqualityLeaves.lean at the signed check](https://github.com/amcnamara/__research/blob/7824fb213b5c22db6f3e313720f1f3668d19d461/lean/EqualityLeaves.lean) proves the branch decomposition and bound in `Leaf.split`, `Leaf.weighted` and `Leaf.bound`. The declarations `allLeaves`, `smallError` and `exactNames` check aggregation and (1) for any finite family of such leaves, using its actual cardinality. The last three declarations check the scalar remainder and the two arithmetic cases. The exact passage from a protocol to contractions, counting leaves by depth, the one-bit operator comparison, taking limits and the hash construction are handwritten.

The [query saved before search](../metrics/lean-search-benchmark/captures/equality-lower-bound-for-commuting-protocol-leaves.json) retrieved the finite split argument `InteractiveEquality.noThirteen`, which uses finite rank. [Mathlib's coercive operator lemma](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/InnerProductSpace/Positive.lean#L115) gave an inverse without a dimension premise. From a clean archive with Lean 4.19.0 and the linked Mathlib revision run

```sh
proof="$PWD/lean/EqualityLeaves.lean"
(cd "$MATHLIB_PROJECT" && lake env lean -DwarningAsError=true -t 0 "$proof")
```

All nine printed declarations reported only `propext`, `Classical.choice` and `Quot.sound`. The thesis PDF at the linked public repository has SHA-256 `9b3c2c46acf178b5a5bc1daeb1d8f4802649236b74f1e02b52e47f7028e149cd`. Its title page is dated August 28, 2023. The repository file is dated 2024, the year used in Kundu and Lalonde's reference.

Counting leaves imposes no lower bound on the time needed to find a satisfying word in a public circuit. It leaves the uniform comparison advantage required in [the original transfer](comparing-two-satisfying-inputs-over-a-bounded-quantum-channel.md#what-an-improvement-on-public-circuits-would-give) entirely open.
