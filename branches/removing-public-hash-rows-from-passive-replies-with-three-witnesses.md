# Removing the public hash from passive examples with three witnesses

Suppose a signed proper ternary formula has exactly three unknown satisfying words. Keep the [original public verifier and tag mask](one-witness-from-the-average-over-forced-histories.md#one-activated-input). From independent **passive** observations with mean agreement at least $c$ in sign on forced histories, one can form five kinds of uniform binary examples. At least one has a positive Fourier coefficient of size at least $`4c/(35q)`$ whose tag decodes a genuine witness. Each transformed example consumes one ordinary observed history and its one answer. This includes dependent selectors, inactive rows and failures.

As in the [two-word case](removing-the-seed-from-passive-replies-on-two-satisfying-words.md), this gives an equivalence for returning **any** verified solution, up to polynomial costs and changes in inverse-polynomial bias. On the other side of the equivalence one must handle the independent classification noise promises below, on the **same** public signed input. An efficient learner or supplier for general formulas remains missing.

## Public experiment

Denote the three words by $`x_1,x_2,x_3`$. These are used in the proof and the test census only. The receiver sees public signed data and ordinary independent samples. With $`q=2^{\lceil\log_2(n+2)\rceil}\ge8`$, two indices below $q$ give the width $m$, zero when the second is below four and equal to the first otherwise. The width probabilities are

```math
 w_m=\frac{q-4}{q^2}+\frac4q 1_{m=0},
 \qquad 0\le m\lt q .
```

Keep all $`q-1`$ independent uniform affine rows. The first $m$ define $`Ax=a`$. The full independent uniform mask $h$ has $D$ bits, the polarity $d$ is fair, and the observed reply is $b$. Use the original odd-power tag $`E_i=E(x_i)`$, write $`E_*=E_1+E_2+E_3`$, and let $J$ insert $n$ binary coordinates in the linear positions of the mask. Thus $`J(g)\cdot E_i=g\cdot x_i`$. All word and mask additions are binary. Define

```math
 D_i=Ax_i+a,\quad I_i=1_{D_i=0},\quad
 X_i=(-1)^{b+d+h\cdot E_i},\quad X_*=X_1X_2X_3 .
```

The three residuals are independent uniforms at fixed width. The augmented vectors $`(1,x_i)`$ of distinct binary points are linearly independent for three points. So are their three tags. Given exactly $k$ positive survival flags, the probability of force over the independent mask is $`2^{1-k}`$ when $`k\ge1`$, and zero otherwise. For $`t=2^{-m}`$ the forced fraction is

```math
 p=\sum_m w_m\left(3t(1-t)^2+\tfrac32 t^2(1-t)+\tfrac14t^3\right)
   =\frac1q+\frac{2(q-4)}{q^2}(1-2^{-q})^3 .
```

The equality follows by summing the three geometric series. In particular $`1/q\le p\le3/q`$.

The true signed agreement on forced histories, extended by zero everywhere else, is exactly

```math
 Z=\sum_i X_i I_i(1-I_j/2)(1-I_k/2)
     +\frac14 X_* I_1I_2I_3,\qquad \{i,j,k\}=\{1,2,3\}.
 \qquad (1)
```

On a singleton only the survivor contributes. With two survivors their signs average. With three survivors equal signs give the common sign. An opposite pair cancels and its product times the third cancels the third sign. Consequently $`\mathbb E Z\ge pc`$ even with arbitrary dead or flexible replies. At width zero the reply $`b=d+h\cdot E_*`$ is right on every forced mask while its correlations with all three individual tags vanish.

## Five streams of uniform masks

Choose the stream before receiving an ordinary observation. Use independent fresh uniform $m$-bit selectors $`r,u,v`$. Set

```math
 h'=h+J(A^\top r),\qquad b'=b+d+r\cdot a,\qquad g_u=A^\top u .
```

Write $`g_v`$ analogously. The following table specifies a proposed example and its retention probability. On failure emit a fresh uniform mask of the requested shape with a fair label. Use fresh observations on separate calls.

| Stream | Mask | Label | Retain with probability |
|---|---|---|---:|
| $S$ | $`h'`$ | $`b'`$ | $`(1-t/2)^2`$ |
| $G$ | $`h'`$ | $`b'`$ | $`t^2`$ |
| $P$ | $`(h',g_u)`$ | $`b'+u\cdot a+1`$ | $`1_{u\ne0}(1-t/2)`$ |
| $C$ | $`(h',g_u)`$ | $`b'`$ | $`1_{u\ne0}t`$ |
| $B$ | $`(h',g_u,g_v)`$ | $`b'+(u+v)\cdot a`$ | $`1_{u\ne0,v\ne0,u\ne v}`$ |

Every retention probability is dyadic. The first mask is uniform even conditional on the entire matrix and the selectors. The other blocks are uniform because the selected **row combinations** are independent as vectors of coefficients on the retained branch, and the original matrix is uniform. This averages over all matrices including rank failures. Conditioning on one matrix for the latter assertion would be incorrect. No label independence is used yet.

For each stream denote its correlation at a direction by the name of the stream with that subscript. Use $`j,k`$ in cyclic order after $i$. Then

```math
 \begin{aligned}
 \mathbb E Z={}&\sum_i S_{E_i}+\tfrac14 G_{E_*}
  +\tfrac12\sum_{i\ne j}P_{E_i,x_j}\\[0pt]
 &+\tfrac14\sum_i\left(C_{E_i,x_j+x_k}+C_{E_*,x_j+x_k}\right)\\[0pt]
 &+\tfrac14\left(\sum_i B_{E_i,x_j,x_k}
                  +B_{E_*,x_2,x_3}\right).
 \end{aligned}
 \qquad (2)
```

The twenty terms have positive weights totaling $`35/4`$. Therefore one of the displayed directions has correlation at least $`4pc/35`$. Even the triple direction is useful. The [odd-support decoder](one-witness-from-the-average-over-forced-histories.md#every-point-of-a-small-affine-hull) works through at least three summands including word zero. Decode the first block only, reconstruct the original names and check the signed formula on all proposed words.

### Why the diagonal selector is different

For any $m$-bit vector $D'$, the unrestricted average of $`(-1)^{u\cdot D'}`$ is $`1_{D'=0}`$. In particular the first shift enforces $`I_i`$ at tag $`E_i`$ and $`I_*=1_{D_1+D_2+D_3=0}`$ at $`E_*`$. Dropping zero selectors without renormalizing gives the centered indicator, subtracting $t$.

Write $`e_{jk}=1_{D_j=D_k}`$. In the two-selector average of $`(-1)^{u\cdot D_j+v\cdot D_k}`$ keep just nonzero unequal selectors. The discarded cases are the two axes and their diagonal. All three pairwise intersections and their triple intersection are the origin. The retained average, still dividing by the number of all pairs, is

```math
 R_{jk}=I_j I_k-t(I_j+I_k+e_{jk})+2t^2 .
```

In particular the coincident selector term tests a **difference** and uses no right-hand-side sign. Now expand

```math
 (1-I_j/2)(1-I_k/2)
 =(1-t/2)^2+\frac{1-t/2}{2}(2t-I_j-I_k)
   +\frac t4(e_{jk}-t)+\frac14 R_{jk}.
```

This accounts for the individual tags in (2). Under $`I_*=1`$, equality of any two residuals is equivalent to the third being zero. Hence

```math
 I_1I_2I_3=I_*\left(t^2+t\sum_i(e_{jk}-t)+R_{23}\right).
```

This gives the five contributions with a triple first block, with three possible differences in the middle sum. The calculation is pointwise in the observed answer before any auxiliary selector average. The signs require no additional reply.

## Independent classification errors and the converse

Consider a receiver that has the same signed verifier and independent examples of one parity direction from (2), with uniform masks of the corresponding dimensions. It knows the stream type. It need not know the identities or the order of the solutions. The noise signs are identically distributed, independent across examples and independent of **all** blocks, with mean at least the specified positive inverse-polynomial threshold. The receiver may return any verified solution. The guarantee must hold for each of the twenty possible directions. A learner for arbitrary parities with independent classification errors would suffice.

For the forward implication grant [Feldman, Gopalan, Khot and Ponnuswami, full version, Lemmas 1–2 and Theorem 8](https://cs.nyu.edu/~khot/papers/hs-parity-monomial_SIAM.pdf#page=10) and [the preceding projection argument](removing-the-seed-from-passive-replies-on-two-satisfying-words.md#turning-a-useful-coefficient-into-the-promised-noise-model). Given a cap of $H$ samples for success at least two thirds on the independent-noise promise at bias $`4c/(35q)`$, try independent projections on all five streams. A fresh projection with $`\lceil\log_2(64H^2)\rceil`$ rows preserves the useful nonzero direction with probability of order $`H^{-2}`$. Conditional on preservation, with probability at least a half the product of $H$ projected examples is within total variation $`1/8`$ of the promised independent-noise law. This uses Parseval and the pairwise independent projection constraints. The projection is on the new example space with fresh independent rows.

Thus $`O(H^2)`$ capped calls per stream suffice for constant success. Charge $`O(H^3)`$ original observations including all failed trials, polynomial overhead per observation and per projection, and an original check on every returned word. This transfer allows classical or quantum processing of the received classical examples. It does not provide a coherent source. An invalid projection or a spurious high coefficient gives no unverified success.

Optionally retain only widths through $`l=\lceil\log_2(6/c)\rceil`$. The lost numerator is at most $`3\cdot2^{-l}/q\le c/(2q)`$ since any singleton or larger live set has probability at most $`3\cdot2^{-m}`$ at width $m$. Retention has probability between $`4/q`$ and $`(l+5)/q`$. Try at most $q$ ordinary observations per example and on failure emit the appropriate independent uniform mask and fair label. The probability of any retention exceeds one half. Equation (2) now gives a coefficient of at least $`c/(35(l+5))`$ at cost at most $`qH^3`$ times an absolute constant for this version.

For the reverse implication take independent-noise samples with the stated uniform masks and mean error sign $`\eta\gt0`$. Generate a new ordinary history with the proper width indices, unused rows, row constants, full mask and polarity. The primary block of each example supplies $h$. On the specified width replace the active matrix rows, in order, by the extra mask blocks. They are independent uniform rows as required. If the example label is $e$, use the indicated reply there, and a fair reply on **all other widths**.

| Direction type in (2) | Use at width | Reply | Signed numerator at this width divided by $`\eta`$ |
|---|---:|---|---:|
| $S$ or $G$ | 0 | $`e+d`$ | $`1/4`$ |
| $P$ | 1 | $`e+d+a_1+1`$ | $`3/32`$ |
| $C$ | 1 | $`e+d`$ | $`1/32`$ |
| $B$ | 2 | $`e+d+a_1+a_2`$ | $`1/256`$ |

To verify the table, averaging over $h$ in (1) leaves just the indicated first tag or the triple tag. At width zero its coefficient is a quarter. At width one the $P$ direction has one partner weighted by the negative sign of its residual. Its mean on that factor is $`1/4`$ after weighting by $`1-I_j/2`$. The remaining partner contributes $`3/4`$ and the first survival factor contributes a half. For $C$ both partner factors contribute $`-1/4`$ or, on the triple tag, all three words must survive and the sign is positive there. At width two the first survival has mean a quarter. Each partner has a fair chosen residual bit whose sign, weighted by its survival factor, has mean $`-1/8`$. On the triple tag the same score is a quarter of the probability all three survive.

Consequently the new ordinary law has forced correlation at least $`\eta/1536`$ by the width weights and $`p\le3/q`$. The construction consumes one sample per new history including unhelpful widths. The same signed input is retained. The direct calculation needs independent errors. Arbitrary positive agreement with a parity before projection would leave additional correlations in this calculation.

## Why two extra blocks can matter

Take the actual one-hot words one, two and four on three names, in that order. Off width two answer fairly. At width two respond with

```math
 b=d+h\cdot E_1+(D_2)_1+(D_3)_2.
```

By the width-two calculation the signed numerator there is $`1/256`$. The force fraction at that width is $`127/256`$. This rule gives positive correlation $`w_2/(256p)`$ on ordinary forced histories.

Even reveal all row constants. Fix any first-mask selector $r$ and at most one auxiliary row selector $u$, both independent of the matrix and original mask. After shifting the first mask, conditional on its new value, the sign still depends on the matrix through the coefficient array

```math
 r x_1^\top + e_1 x_2^\top + e_2 x_3^\top ,
```

where the two unit vectors index the rows. The last two witness columns give rank two whatever $r$ is. Conditional also on $`A^\top u`$, a determined linear functional on $A$ would need coefficient array $`u v^\top`$ for some vector $v$. This has rank at most one. Thus the bit is fair at every observed mask in all four streams using at most one auxiliary block, including after the indicated sign corrections. In the $B$ stream at the ordered direction $`(E_1,x_2,x_3)`$ the coefficient at width two is $`1/64`$. Only the selectors $`u=e_1`$, $`v=e_2`$ and $`r=0`$ contribute. Indeed the residual coefficient vectors on the three independent residuals are $`r,u+e_1,v+e_2`$, respectively. Its quarter in (2) recovers the full numerator.

This control concerns the specified shifts, retaining one mask and up to one additional linear row combination. Arbitrary processing of the received matrix or the original signed formula is outside this obstruction.

## Reproduction

[The checker](../experiments/removing_public_hash_rows_from_passive_replies_with_three_witnesses.py) at `30c825e61` enumerates 33,818,624 row, mask, polarity and selector combinations through width two, contracting in the four-character basis. Widths one and two each realize all eight survivor sets. All 1,024 physical masks and both polarities enter. All twenty reverse directions passed. The 400 one-row histograms in the adverse case were exactly fair. All 56 possible distinct three-word supports on three names decoded correctly, including those containing word zero.

Using the public ordered layout with a blank circuit template, 6,400 passive conversions read the actual pins. Of 3,840 signed checks, 696 passed exactly as stipulated. The controls include a negative source, inconsistent and repeated rows, both pins and disabled rows. A further 240 checks verified the reverse injection. The actual layout uses signed active offsets and fixed disabled defaults. Charge the two complete layouts of $`8\binom{J}{3}`$ slots on $J$ body names, their prefixes, all gate completions and verification when constructing or checking a full returned assignment. The receiver itself needs only the public pins to convert samples and the original source to verify a decoded word. No passive operation asks the supplier for a second answer at chosen rows. Direct truth-table inspection solves the finite example more cheaply.

[Lean 4.19](../lean/ThreeSurvivorParity.lean) checks the two decomposition identities, both sign cases and the weighted coefficient bound. From the adjacent Mathlib checkout run `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/ThreeSurvivorParity.lean`. The declarations `ThreeSurvivorParity.single`, `triple`, `agree`, `disagree` and `heavy` use `propext`, `Classical.choice` and `Quot.sound`. The sampling and reduction arguments are mathematical proofs. Cross-checks covered learning noisy parities, passive heavy Fourier coefficients, sparse parity mixtures and the earlier odd power-sum decoder. The projection and decoding are granted. The step tested here is the conversion when the supplied rows themselves determine which replies count. No result for arbitrary witness counts or general SAT follows.
