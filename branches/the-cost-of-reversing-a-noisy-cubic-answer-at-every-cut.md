# The cost of reversing a noisy cubic answer at every cut

Consider [the noisy cubic source and its full receiver charge](correcting-a-fully-supported-noisy-cubic-answer.md#registers-and-protocol) at `70793379d`. For $h$ independent variable bits, fix the top bit of a binary field word $x$ to one. The public mask $a$ is a uniform binary linear form on the field of order $`2^{h+1}`$. The requested sign is $`S=(-1)^{a(x^3)}`$. At the first site put a uniform pad $U$ and the tag $`USZ`$ with independent sign noise $`\Pr(Z=-1)=q`$. Take $`0\lt q\le1/2`$. Count half the conditional mutual information in bits with the full purification of the actual input at each fixed mask, for each crossing of each cut, then average over masks. Write $C$ for this sum. The product of the local answers must be right with probability one.

For $`D=\lfloor h^2/4\rfloor`$, every $`h\ge2`$ satisfies

```math
 C\ \ge\ \sqrt{q(1-q)}\max\left\{\frac{\log_2 3}{4}D,\ D-\frac{17}{3}\right\}.\space
 \qquad (1)
```

The first comparison is positive where the previous lower bound was vacuous, including two variable bits. Its constant is best possible for the entropy comparison below over this entire range of sizes and noise levels. Optimality for all possible protocol lower bounds is open. At $`h=4097`$, $`q=2^{-20}`$, the previous $4085.998$ bits become more than $4097.992$. The upper bound in the parent remains approximately $28699.704$ bits.

## What reverses

The search for a clean phase return, quantum information flow and opposite receiver costs led to [Laurière and Touchette, version one, Lemma 3](https://arxiv.org/pdf/1701.02062v1#page=10) and [Proposition 51, especially equality (9.6)](https://arxiv.org/pdf/1701.02062v1#page=33). The first works on a general input. Replacing the initial information by zero in the second uses the product law. The inputs in this check can be correlated after fixing $a$.

At a forward transfer write $A$ and $B$ for the sides exclusive of the message, $M$ for the message and $R$ for the untouched purification. Keep all local work. At that instant the joint state is pure, so either choice of receiver gives the same unhalved cost

```math
 I(M:R\mid B)=H(MA)+H(MB)-H(A)-H(B)=I(M:R\mid A).
```

Encode local answers isometrically. Exactness forces the output into the correct product-sign space on each input in support. Phasing the local answers therefore has the same action on this vector as the diagonal sign on the reference copies of the flags. This is an equality on the reached state. If the reference basis has been changed by an entangling $W$, the reference action becomes $`W\,\mathrm{diag}(S)W^*`$. It still commutes with every inverse operation. At each inverse transfer the physical state is consequently the original state up to a unitary on **all** of $R$, preserving its charge even though the receiver changes.

For any fixed split $`R=R_A R_B`$, track $`I(R_A:B R_B)`$. Local isometries preserve it. A send to Alice cannot increase it, and a send to Bob increases it by at most the unhalved cost by the chain rule. Exactly one copy of each forward wire in this round trip goes to Bob. At cut $j$ this proves

```math
 2C_j(a)\ge I_{\rm end}(R_A:B R_B)-I_{\rm start}(R_A:B R_B).\space
 \qquad (2)
```

The two terms separately depend on the split. By [direct pulse contraction](../experiments/turning_a_noisy_cubic_pulse_back_on_the_full_reference.py) at two variable bits and $`q=1/16`$, their averages in time order are $`0.483207,0.681635`$ for the word split and $`2.104072,2.110157`$ after entangling the sixteen reference coordinates. Keeping the old diagonal sign in the new basis misses the return by mean vector distance $1.177374$. Every full-reference fee agrees between bases. The test uses all eight masks, two rotations, four forward and four inverse sends, including the blank directions, at $`q=1/2,1/16,2^{-14}`$. Charging only the final term would count information already present before the first message.

As a control, give one nonblank entry of Bob's phase table an additional $0.13$ radians and use the corresponding inverse gate on the return. The mean vector error is $0.064954$. The largest difference between opposite unhalved charges is $0.01967874$ bits. Purity at one instant still holds. The identification of that instant with its reversed counterpart fails, so this argument supplies no robustness to an imperfect sign.

## Two eigenvalues suffice

Choose the original reference split, giving the left copies of prefix $u$, pad and tag to $`R_A`$, and the suffix copy of $v$ to $`R_B`$. In (2) the change equals the change in right entropy. The copied left labels remain classical with the same probabilities after tracing Alice, and the physical left state is unchanged. Independent prior entanglement cancels. Multiplying the coefficient matrix with entries proportional to $`\sqrt{\Pr(Z=y S_{uv})}`$ by its adjoint on the word side, before and after phasing, gives [the opposite mixtures](correcting-a-fully-supported-noisy-cubic-answer.md#opposite-mixtures-for-the-noisy-answer). Here $y$ is the unpadded guess. Write

```math
 \sigma_t=(1-t)Q+tP/n,\qquad Q=|+\rangle\langle+|,\qquad\space
 P/n=S^*S/2^h,\qquad n=2^r,
```

where $r$ is the binary rank of the cross term on this cut. Row and column signs do not affect the singular values, and the distinct row characters are orthogonal with equal multiplicity. Thus $P$ is a projection of rank $n$. The entropy difference is $`H(\sigma_d)-H(\sigma_b)`$ for $`b=1/2-\sqrt{q(1-q)}`$ and $`d=1-b`$.

Set $`w(r)=(1-2^{-r})\log_2(2^r+1)`$. For every pair of these projections and every $`0\le b\le 1/2`$,

```math
 H(\sigma_d)-H(\sigma_b)\ge (d-b)w(r).\space
 \qquad (3)
```

To see this, separate $`n-1`$ directions of $P$ orthogonal to $Q$, each with eigenvalue $`t/n`$. The two remaining eigenvalues, padding by a zero when necessary, have sum and product

```math
 L_t=1-t+t/n,\qquad B_t=t(1-t)(1-\mathrm{Tr}(PQ))/n.
```

This follows by writing the uniform vector as its two components inside and outside $P$. In particular $`B_b=B_d`$. At fixed sum $L$ the entropy contribution of two positive eigenvalues $`\lambda_+,\lambda_-`$ has derivative in their product $B$ equal to

```math
 \frac{\ln\lambda_+-\ln\lambda_-}{(\lambda_+-\lambda_-)\ln 2}\space
 =\frac1{\ln 2}\int_0^\infty \frac{dx}{x^2+Lx+B}.
```

Use continuity at equality. Since $`L_d\le L_b`$, the entropy difference is nondecreasing in the common product. The interval from zero to its actual value is admissible for both sums. By continuity of entropy the minimum occurs at zero, achieved when $Q$ lies in $P$.

For $`n=1`$ the difference vanishes. Otherwise let $`k=1-1/n`$. At alignment the entropy is $`H_2(kt)+kt\log_2(n-1)`$ with derivative $`k\log_2(n/t-(n-1))`$. Pair the derivatives at $t$ and $`1-t`$. The product of their logarithm arguments is

```math
 \left(\frac nt-(n-1)\right)\left(\frac n{1-t}-(n-1)\right)\space
 =(n+1)^2+\frac{n(1-2t)^2}{t(1-t)}.
```

Integration from $b$ to $`1/2`$ proves (3), including endpoints by continuity. At alignment the ratio tends to $`w(r)`$ as $b$ tends up to one half. [Lean](../lean/TwoSlopesOfANoisyReturn.lean) checks the ordered integrands and the product inequality in `TwoSlopesOfANoisyReturn.ordered` and `opposite`. The spectral argument and integration are on paper.

## Summing the rank loss

Let $`l=\min(j,h-j)`$. For a nonzero field element $u$ in the smaller coordinate subspace the map $`v\mapsto uv(u+v)`$ is binary linear on the opposite subspace and injective there. Its only possible nonzero kernel element would be $u$, which lies outside that subspace. A uniform mask annihilates its image with probability $`2^{l-h}`$. Counting nonzero vectors in the smaller kernel now gives exactly

```math
 \mathbb E_a(2^{l-r}-1)=(2^l-1)2^{l-h}=p_j.
```

Thus $`\mathbb E(l-r)\le p_j`$. Summing $`p_j\le 2^{-|h-2j|}`$ uses at most $`1+2\sum_{m\ge1}4^{-m}=5/3`$ for even $h$, or $`2\sum_{m\ge0}2^{-1-2m}=4/3`$ for odd $h$. Also

```math
 \mathbb E(r-w(r))\le l\mathbb E 2^{-r}\space
 \le l(2^{-j}+2^{j-h})\le j2^{-j}+(h-j)2^{-(h-j)}.
```

The right side sums to at most four. Since the sum of $l$ is $D$, this proves the second part of (1). For the first part use $`p_j\le l/2`$ by separating $`l=1`$ from $`l\ge2`$. Further $`w(r)\ge r w(1)`$ by direct comparison through rank two and $`1-2^{-r}\ge7/8`$ thereafter. At $`h=2`$ exactly half the masks have rank one, then $`P=I`$. The other masks give zero gain. Hence the first constant in (1) is sharp for (2) on this split as $q$ tends to zero.

[The rank and slope audit](../experiments/averaging_the_rank_loss_on_both_sides_of_a_noisy_cubic_cut.py) constructs fresh primitive binary polynomials and tests all $14344$ mask and cut pairs at $`2\le h\le9`$. It computes both entropies by Gram matrices at $`q=1/16,2^{-24}`$, also testing the exact kernel count for each cut. At two bits and $`q=2^{-256}`$, a $150$-digit calculation gives $0.39624062518$ for the ratio of the mean entropy gain to $`d-b`$.

The [two local quantum states](correcting-a-padded-cubic-sign-from-a-local-quantum-state.md#a-reference-split-that-keeps-the-purifier-outside-the-protocol) give exactly the same mixtures with $`d-b=F`$, their root fidelity. Replace the factor $`\sqrt{q(1-q)}`$ in (1) by $`F/2`$. For [the orthogonal split record](what-it-costs-to-read-an-orthogonal-sign-across-a-cubic-cut.md) with individual cut bound $`\min(r/2,n)`$, the kernel calculation alone shows that replacing $r$ by $l$ in that lower bound loses at most $`5/6`$ in total. Here $n$ is the register length of that separate construction.

## The cost of announcing a clock

The [noisy protocol](correcting-a-fully-supported-noisy-cubic-answer.md#exact-correction-by-repeated-returns) sets the same even rotation count for every word. At $`q=2^{-14}`$ and the last of eight masks, the direct test with $128$ rotations costs $0.076544207$ forward receiver bits, below the $0.411949135$ entropy cap. The blank still crosses the cut every time. No information about where to stop is supplied.

For comparison put $`p=H_2(q)`$ and use an independent mode. Give the first site the perfect padded answer with probability $`1-p`$, and a fair dummy tag in the other mode. The mask information is $`1-p`$ in either this model or the noisy model, since $`x^3\ne0`$ for every word. In the dummy mode send the first bit. Otherwise send a distinguishable blank. For the two variable bits, Alice keeps the mode and input labels. At Bob the first unhalved price is exactly $`H(M\mid B)`$ because Alice's labels determine the message and its coherent copy remains there. With a [supplied persistent mode at both ends](when-a-uniform-cubic-question-is-correlated-with-the-private-input.md#a-silent-source-at-the-threshold) it is $p$. With the mode only at Alice it is $`H_2(p)+p`$, as the prefix is uniform even given the suffix. At $`q=1/16`$ the two half prices are $0.168645$ and $0.629746$. These are charges for this particular wire. A different encoding might cost less. None of these comparisons supplies an algorithm for finding a witness.
