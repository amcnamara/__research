# The price of choosing which old bits to forget after a question

December 17, 2026. BIAS, family 947, r1875.

A short question about the measurements can change how many old bits it is safe to discard. On the [genuine printed law](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) at parameter one, we can price this effect even with arbitrary interleaving. We use the [uniform old flips](how-many-old-bits-can-be-omitted-before-the-signed-measurements.md#information-and-order-of-play) of any one proper unique old instance. The result is an average over generated data. A pointwise guarantee on all genuine promised pairs must also meet its upper bound. The constructions for the reverse inequality use access to the true old bits on the sending side.

## Two budgets and a choice of masks

Write $`n=\lfloor m/k^3\rfloor`$ for the number of old positions with $`m=2^k`$. Complement them independently in the old clauses alone, giving a uniform old word $x$. Fix the outer ordering, polarity and public layout independently of the random choices. Give the old side the old data, including $x$ if desired, before the new measurements. Give the receiver the whole exterior, which can even include its generating specifications. The receiver must output one ordinary parity with a correction on at most $h$ positions. Let $`S_{\rm act}`$ be the actual sign with the distinct-hit indicator. We maximize $`-\mathbb E S_{\rm act}`$.

Fix coins first. Use any binary protocol tree, with the speaker and termination specified by the public path. Count all information, including any choice of timing visible across the split. The worst-case budgets are $s$ bits toward the old side and $S$ bits toward the receiver. Here $s$ is a feedback budget, unrelated to the number of raw summands in the generator. Take fixed $a$ and $h$ and set
```math
  0\le s\le ak,\qquad S=n-2k-g\ge0,\qquad g\ge0,\qquad
  r=\min\{i\in\mathbb Z_{\ge0}: i(g+i)\ge s\}.
```
Budgets and $g$ are integers.

One optional restriction measures how many array masks can be chosen after the late coefficients arrive. At each possible transcript fix a list of at most $`2^u`$ ordinary masks on the array, using arbitrary early data and coins fixed before those coefficients. The receiver may select from this list after seeing everything available to it and may choose its support and correction table then too. Take $`2048k\le u\le k^4`$. The unrestricted case below needs no list premise.

**The maximum signed gain has order**
```math
  \Theta_{a,h}\left(\frac{\sqrt k}{ m }
      \left(2^{r/2}+\sqrt{\frac uk}\,2^{-g/2}\right)\right).                      \qquad (1)
```
In (1) use $`u=k^4`$ for the unrestricted case as well. The constant in the upper bound then includes the absolute constant in the logarithm of the number of physical array masks. The reader with no correction attains the orders in (1), using at most one question and one reply. The first term takes polynomial time given the old word. The second can take $`2^{O(u)}`$ time. The list measures a range of choices before late data, so the number of masks actually tried by an algorithm on one printed input need not bound this range.

In particular for $`g\ge\lceil3\log_2 k\rceil`$, even without any list restriction, beating **every fixed multiple** of $`\sqrt{k}/m`$ as $k$ grows is possible in this model exactly when $`s/(g+1)\to\infty`$. Indeed this is equivalent to $`r\to\infty`$. At $s$ proportional to $k$ and $`g=o(\sqrt{k})`$, the improvement factor from just the root is $`2^{\Theta(\sqrt{k})}`$. In both regimes of unbounded improvement we obtain genuine minus fresh separation on the same scale. These conclusions do not give an efficient means of obtaining the required old replies.

## How the old input can vary at a leaf

At fixed new data the possible leaves partition the old inputs into at most $`2^S`$ cells. The receiver's turns make no branches once its input is fixed. At any transcript the corresponding old set $C$ consists of exactly the words consistent with the old turns there. If the new turns are consistent, the cell is $C$ itself, since none of those turns can distinguish two such words. Thus given the new data and the reached leaf, $x$ is uniform in $C$. For $`T=|C|`$ at the actual leaf this gives
```math
                         \mathbb E(1/T)\le 2^{S-n}.                      \qquad (2)
```
In the other direction, fix $x$ first. There are at most $`2^s`$ possible sets $C$ through this word, obtained by driving the old turns with fictitious feedback tapes. These sets are fixed **before** drawing the new data, even though the final choice can depend on all of them. We need both counts. Charging every old cell against all feedback strings in (2) would lose the dependence on $r$.

## Measuring the mass after feedback

For hashing to $R$ bins, let $Q$ be the linear part of the fresh binary map. It is uniform. Write $`\pi_C`$ for the distribution of the affine image of a uniform word in the nonempty set $C$. All sums and norms on bin probabilities use counting measure. For an integer $`j\ge1`$ we have
```math
   \mathbb E\|\pi_C\|_2
    \ \le\ \sqrt{(1+2^j)/R}+\sqrt{2^{1+s/j+S-n}}                       \qquad (3)
```
at the adaptively chosen transcript. No surjectivity is assumed.

The [fixed-bin independent tuple argument of Bshouty, version 1, Lemma 1](https://arxiv.org/pdf/2605.18335v1#page=7) counts extensions outside a short span. We use it in the **dual** of the bin space with nonnegative weights. This avoids a union over all possible old inputs. For a fixed cell and nonzero bin frequency $`\beta`$ put
```math
 w_\beta=\left(\frac1T\sum_{x'\in C}(-1)^{\beta\cdot Qx'}\right)^2,
 \qquad W=\sum_{\beta\ne0}w_\beta=R\|\pi_C\|_2^2-1.
```
The identity follows by character orthogonality. A constant shift of the bins drops out. Each weight belongs to $`[0,1]`$. On any ordered linearly independent tuple of $j$ frequencies, the vectors $`\beta Q`$ are independent uniform, so the expected product of weights is $`T^{-j}`$. If $`W\ge2^j`$, the sum of those products is at least $`(W/2)^j`$. At a prefix of length $i$ the forbidden span has at most $`2^i`$ elements. Thus at each choice at least half the total weight is still available. If no such tuple exists, the large-mass case is empty.

For fixed $x$ take the maximum $Z$ of $`TW/R`$ over its possible transcripts with $`W\ge2^j`$, with zero for an empty collection. The count through $x$ gives
```math
                 \mathbb E Z^j
           \le 2^s 2^j (T/R)^j R^j T^{-j}=2^{s+j}.
```
Here the product following the two powers of two is evaluated separately at each transcript and equals one before summing. This bound holds after averaging over $x$. For the chosen cell, $`\|\pi_C\|_2\le\sqrt{(1+2^j)/R}+\sqrt{Z/T}`$. Take the moment bound for $Z$, then Cauchy–Schwarz with (2), to get (3).

Let $q$ be the actual cell's weights on the $`N=2^{2k}`$ roots and $p$ its weights on all $`P=2^{26k}`$ addresses. For $q$ take $`j=\max(1,r)`$, so $`s/j\le r+g`$. For $p$ take $`j=k`$. We obtain
```math
 \mathbb E\|q\|_2=O(2^{r/2}/m),\qquad
 \mathbb E\|p\|_2=O_a(2^{-12k}+2^{-g/2}/m).
```

The largest individual root weight also matters. For a fixed cell and fixed integer $`L\gt4a+8`$ the [affine span calculation](how-many-old-bits-can-be-omitted-before-the-signed-measurements.md#the-two-conditional-measures) gives
```math
          \mathbb E\|q_C\|_\infty^L
        \le \prod_{i=0}^{L-2}(1/N+2^i/T)
        \le C_L(1/N+1/T)^{L-1}.
```
Divide by the last power of $`1/N+1/T`$ **before** summing over the possible transcripts through $x$. Apply Hölder with exponents $L$ and $`L/(L-1)`$ at the chosen leaf and use (2). This yields
```math
 \mathbb E\|q\|_\infty
   \le C_L^{1/L}2^{s/L}(1/N+2^{S-n})^{1-1/L}
   =o(1/(m^{3/2}\sqrt{k})).
```

## Choosing a corrected physical parity

For each possible transcript through a fixed $x$, first operate on the uniform measure in its entire old cell. This does not condition any generator randomness. Apply the [two weighted estimates](how-many-old-bits-can-be-omitted-before-the-signed-measurements.md#revealing-the-low-data), equations (3) and (4) there. The uniform measure is used even when several old words have the same measured address and give different readings at the correction sites.

In the low comparison the number of ordinary masks is at most $`2^u`$ in the list model. Even with all supports and tables the count is $`\exp(O_h(u))`$. Use the even moment of order $`2u`$ instead of $`2k^4`$. This is within the $`2k^5`$ available independent evaluations. The cost is $`O_h(\sqrt{u}\|p\|_2)`$, including the frequency test for the visible string. Without a list use the original $`\exp(O_h(k^4))`$ count and moment. The high comparison was simultaneous over ordinary parities already. Its order proportional to $k$ does not have to grow with $u$.

For clarity on failure probabilities, in each comparison increase the constant multiplier on the moment norm. In the low one the extra union costs at most $`2^{ak}`$. In the high one [the net and the even moment](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#summing-the-errors-at-the-correct-scale) have log size $`O_h(k)`$ and order $`\Theta(k)`$ respectively. An arbitrarily large constant multiple of $k$ in the **negative log of the tail** is therefore available by Markov. No increase in the order of independence is needed. Take the failure after the union through $x$ to be $`O_{a,h}(m^{-4})`$. Common generator promise failures can be charged just once. Thus outside the exceptional event the negative of the mean sign on the chosen cell is at most
```math
   C_{a,h}\left(\sqrt u\|p\|_2+\sqrt k\|q\|_2
                     +k m^{1/2}\|q\|_\infty+m^{-3}\right).               \qquad (4)
```
For the actual score we first take its mean given the new data and transcript. This replaces it by the true cell mean. Only then charge the exceptional event by its probability, since this new random variable is bounded by one. The exceptional event may depend on $x$. The estimates above give the upper half of (1). As in the [single message comparison](how-many-old-bits-can-be-omitted-before-the-signed-measurements.md#returning-to-the-real-separation-question), restricting to the genuine promised draws with distinct hits changes the bound on separation excess by a constant factor. We keep the indicator until the end.

## One question attains the root term

If $`r\le1`$, the [common calibrated parity](one-public-parity-law-with-equal-gain-at-every-legal-address.md) suffices for this term. It does not require an old reply. Suppose $`r\ge2`$. Then $`g+1\lt s\le ak`$. Put $`b=2k`$, $`l=b+g`$ and $`t=r-1`$. Thus $`t=O_a(\sqrt k)`$ and $`l=O_a(k)`$.

Before the measurements, use shared randomness to draw $`2^s`$ independent uniform binary matrices $`U_i`$ of size $`n\times l`$. The chance any of them lacks full column rank is at most $`2^{s+l-n}`$. For fixed full-row-rank root map $Q$, before rejecting any matrices the $`QU_i`$ are independent uniform $`b\times l`$ matrices. For $`v=b-t`$ their probability of rank exactly $v$ is
```math
 2^{-bl}\prod_{j=0}^{v-1}
     \frac{(2^b-2^j)(2^l-2^j)}{2^v-2^j}
       \ \ge\ c_0\,2^{-t(g+t)}.                                       \qquad (5)
```
Indeed factor through a $v$-space by a surjection and an injection, dividing by its number of bases. Each normalized numerator product is at least $`\prod_{i\ge1}(1-2^{-i})\gt0`$. This is the rectangular rank mechanism behind [Bshouty, Proposition 4](https://arxiv.org/pdf/2605.18335v1#page=8). As $`s\gt t(g+t)`$, the probability of at least one such matrix is bounded below by a positive constant. Deduct the negligible cost of rejecting deficient $`U_i`$ and of a deficient root map.

Ask for the first such index, meaning the receiver transmits its $s$ bits to the old side. Only the row space of $Q$ matters. The old side returns the $S$ coordinates of $x$ in the quotient by the columns of $`U_i`$, using a fixed basis convention. The image of this affine cell in the roots has size $`N/2^t`$. On failure use a fixed dummy exchange and a fair parity. There is no need for the old side to know whether the index is a dummy.

These operations can use the [signed exterior](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#finding-the-questions-without-a-layout). The old side uses the physical order and polarity. The receiver computes the root row space on those names after old erasure. The projection table labels each key by its within-root quotient. One solution of the reply and the columns of $`U_i`$ therefore give the target set of roots by enumerating their images. In the underlying coordinates this partition is fixed before the high and low labels. Neither the affine shift nor a field basis has to be recovered.

Use the [bin weights and correction on all root coefficients](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#probability-of-the-check-and-matched-score). For a bin of size $`n_1=N/2^t`$ choose $`j=\Theta(k)`$ as there. With the tested law the separation gain, to within $`m^{-5}`$, is
```math
       \gamma=\frac{\sqrt{j/n_1}}{1024}
```
on the indicated bin and zero outside it. The at most $`2^t`$ bins are fixed for this estimate. The bound there permits even $N$ bins. With the original public tests, the unconditional failures and rounding cost $`O(m^{-3})`$. The palette consists of diagonal parities constant within each high group. There are fewer than $`2^{1024k}`$ such masks in the fixed layout. Include one fair fallback fixed by the coins. For a literal predetermined list in (1) one can use that layout from the exterior. In the clause implementation a failed recovery can use an arbitrary output at the charged exceptional cost.

Let $`p_*`$ denote the single-address probability of distinct full hits and $`\sigma`$ the probability of finding the desired index on a full-rank early map with full-column-rank matrices. Before the public tests, the true root is always in the target bin when this succeeds, and an independent uniform address has its root there with probability $`2^{-t}`$. Each fixed address has distinctness probability $`p_*`$ in the new late data. Consequently
```math
 \begin{aligned}
 -\mathbb E S_{\rm act}
    &=2\sigma p_*\gamma+O(m^{-3}),\\[0pt]
 \mathbb E(S_{\rm sub}-S_{\rm act})
    &=2\sigma p_*\gamma(1-2^{-t})+O(m^{-3}).
 \end{aligned}
```
Here $`S_{\rm sub}`$ uses the **same** mask, including the chosen bin, on the fresh uniform address with its own distinctness indicator. Both leading expressions have the desired order because $`\sigma,p_*=\Omega(1)`$ and $`t=r-1\ge1`$. The first term of (1) at $`r\le1`$ was only an assertion about the genuine sign.

## Spending the larger mask list

If $`2^g\gt u/k`$ the second term is already bounded by the first. Otherwise $`g\le3\log_2 k`$. Ignore all feedback bits and omit the last $`l=2k+g`$ sites. Use the [alternating mask calculation](one-parity-for-every-live-completion-of-the-partial-store.md#sampling-on-the-same-list) with
```math
                      j=\lfloor c u\rfloor,\qquad D=2^{40j+24k}.
```
Take the absolute constant $c$ sufficiently small for the large order covariance estimate there and $`c\le1/100`$. Thus $`D+1\le 2^u`$, including the fallback. Use the early public coins to draw this list in the fixed array order. Each mask is nonsingular alternating, or the whole sampling step declines as there.

Here are the parameter checks for the intermediate orders. The number $`T=2^{2k+g}`$ of completions is between $N$ and $`Nk^3`$. The image is injective on them except with probability $`\le 2^{l-26k}`$. With probability tending to one at least $`T/100`$ are live. If $M$ are live, the ideal independent-sign coefficient has magnitude at least a constant times $`\sqrt{j/M}`$. All the covariance estimates with the subspace test in the cited proof require only $`4j+2\le 2k^5`$, $`j\le c k^4`$, $`M\ge T/100`$ and the same upper bound on $T$. The resulting normalized variance is at most
```math
                    2 e^{4j}/D+2^{-\Omega(k^2)}.
```
Multiplying by $`O(M^2/j)`$ still gives a vanishing bound. This pays for accuracy $`\sqrt{j/M}/24`$ on all live coefficients and the total mass. Thus the checks and capped draw give at least a constant times $`\sqrt{j/T}`$ on each live entry with probability tending to one. Decline on any failed check. The substituted mean is $`O(k^2 2^{-13k})`$ outside the previously charged failure, simultaneously on every nonsingular matrix. Hence the signed difference also reaches the second term's order. Costs include $D$ draws and sums, with polynomial work per trial and a separate old reply. Choosing between the two constructions from the parameters loses at most a constant factor in (1).

## Signed controls and limits

The [independent-weight and signed checks](../experiments/choosing_the_unsaved_old_directions_from_the_public_root.py) and [finite tuple bound](../lean/IndependentWeightedTuplesInTheFeedbackCell.lean) passed on the clean signed archive `bfa2d5b64`. Lean 4.19 at trust zero reports only the standard axioms on `FeedbackCell.plentiful`. The lemma covers weights capped at one and a forbidden-set size bound. Its application to frequencies and the protocol argument are above.

On all 32,768 maps from five bits to three, a 16-point subspace and a seven-point nonaffine set give ordered independent-pair weight means $`21/128`$ and $`6/7`$. These are exactly $`42/T^2`$ for the two cell sizes. Of 4,096 three-by-four matrices exactly 106 have rank at most one.

The same reduced signed control as in the [partial list test](one-parity-for-every-live-completion-of-the-partial-store.md#signed-check-and-a-failed-shortcut) has 1,236,892 names, 5,118,749 clauses and 37 old positions. Recover the old names, the 222 old clauses, the key and the group images from this layout. Here the old word can be recovered by binary linear algebra. Check the actual pair on the original signed print and carry the same exterior through 32 old polarity choices with different keys, verifying recovery on the changed old clauses. Keep exactly 32 old bits in every case.

The 37 consecutive cyclic erasures of five bits give 32 full root images and five images of rank two. None gives rank one. A fixed list of 256 scattered erasures gives counts 209, 45 and two at ranks three, two and one. Ask for the first index minimizing rank in the indicated initial segment, independently of the hidden old values. With $I$ the possible root set after the reply, on a group mask $a$ give integer weight
```math
                 \left(R-\sum_{i\in I}(-1)^{a\cdot J_i}\right)^2
```
using $`R=2`$ for four or eight entries and one for two. Round the total up to a power of two and fill overflow with fair parity. The following are separation probabilities on the small control, including overflow and checking all 32 keys. The second column starts at zero.

| Question bits | Index | Rank | Genuine | Fresh |
| --- | --- | --- | --- | --- |
| 0 | 0 | 3 | $`5/8`$ | $`5/8`$ |
| 1, 2 or 4 | 1 | 2 | $`3/4`$ | $`5/8`$ |
| 8 | 120 | 1 | $`3/4`$ | $`9/16`$ |

The genuine means at ranks one and two agree, but their contrasts with a fresh address differ. This checks the two scores separately. These are coordinate erasures in one layout. The asymptotic protocol uses random subspaces. Neither the finite case nor the general calculation limits an algorithm which reads the entire source jointly with the late data. In particular no class equality or separation follows.

```sh
python3.13 -B experiments/choosing_the_unsaved_old_directions_from_the_public_root.py --signed
D="$PWD"
(cd ../math && ~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true "$D/lean/IndependentWeightedTuplesInTheFeedbackCell.lean")
```
