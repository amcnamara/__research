# Detecting cubic information cost from visible collisions

[Coherent access to an original attempt and its inverse](coherent-collision-testing-at-the-original-herald-rate.md) changes the query bound at constant contrast, while still charging the failed heralds.

Only two observations are needed from each fresh attempt. Did it pass, and if so, what label appeared? With enough attempts a **lack of collisions along three directions** certifies a lower bound on a combination of input tails, transmission costs and information in joint records. The observer never sees those records. A single short list of observed labels cannot establish full graph uniformity.

## Public data and the test statistic

Use [the aligned cubic verifier](the-entropy-above-a-free-subfield-in-a-cubic-verifier.md), with $`d\ge3`$ odd, $`q=2^d`$, $`b=2d`$, $`K=\mathbb F_q`$, and $`Q(a,h)=ah(a+h)`$. Each attempt is independent with the same unknown success probability $p$. All discarded branches count. A successful label $Y$ has input $`(a,h)`$ and visible output $`Q(a,h)`$. Two successful labels are close when their inputs agree on at least one of $`a,h,a+h`$, including exact repeats. Write $`\mu`$ for the conditional label law,

```math
 w(y)=\Pr_{Y'\sim\mu}(Y'\text{ close to }y),\qquad
 C=\mathbb E_\mu w(Y).
```

Here $C$ is the union probability. Counting a coincident pair three times would change it.

The test also works if the supplied verifier evaluates a promised quadratic map

```math
 f(x)=U Q(Tx+u)+Lx+v
```

in hidden coordinates, with invertible binary $`U,T`$ and binary linear $L$. Jointly mapping the observed input and output back is an affine bijection. It preserves the tape model, point probabilities, prefix action identities and entropies. There is no need to acquire this bijection. Grant the quadratic Jacobian and extended-affine invariants of [Canteaut, Couvreur and Perrin, Propositions 13–14 and Algorithm 1](https://arxiv.org/pdf/2103.00078v3#page=9). On the promised chart the needed pair relation is exactly

```math
 \mathrm{rank}_{\mathbb F_2}\bigl(z\mapsto f(x+x'+z)+f(x+x')+f(z)+f(0)\bigr)\lt d.
 \qquad (1)
```

Indeed at a displacement $`(a,h)`$, the polar map at $`(s,t)`$ in original coordinates is $`h^2s+hs^2+a^2t+at^2`$. Rank drops precisely when some nonzero $`\lambda\in K`$ annihilates this expression under the absolute trace pairing. The coefficient of $s$ in that pairing is $`\lambda h^2+(\lambda h)^{q/2}`$, which vanishes just when $`h=0`$ or $`h^3=\lambda^{-1}`$. The same holds for $a$. Cubing permutes $K$, so both entries must lie in $`\{0,r\}`$ for one $r$, exactly the three directions. Evaluations at zero, the $b$ basis vectors and their $`\binom b2`$ pair sums give every polarization coefficient. One can test $n$ labels in $`O(n^2 b^3)`$ bit operations after this acquisition. Access to the output-valued map is assumed in hidden coordinates. A membership predicate alone need not supply its values.

## What a small probability forces

Use the [two kinds of records](the-entropy-above-a-free-subfield-in-a-cubic-verifier.md#the-price-including-the-selected-information) $P$ at a fixed $`0\lt\epsilon\lt1`$. Let $`U_*`$ denote their weighted log transmission cost, either five times the selected cost or five times the earlier plus three times the later. Take $R$ as the per-cut rank allowance, $`\Delta`$ the sum of discarded squared Schmidt tails of the initial state and $B$ the [unconditioned true message loss](what-the-quantum-messages-actually-carry-before-a-cubic-filter.md). There are $m$ ordered sites. Entropies and communication averages are under retention. Then

```math
 \begin{aligned}
 -\log_2 C &\le \mathbb E[-\log_2 w(Y)]\\[0pt]
 &\le I(Y;P)+\mathbb E[U_*]+\log_2(8\cdot6912\cdot64\,R^8/\epsilon^8)\\[0pt]
 &\quad+\tfrac23\left(1+\frac{(\sqrt{(m-1)\epsilon}+\sqrt{\Delta+B})^2}{p}\right).
 \end{aligned} \qquad (2)
```

This removes the $d$-bit free-line term in the entropy bound. Even a law of much less than $d$ bits may spread across all three projections.

**A fractional cover per record.** Give lines nonnegative weights so each possible label receives at least one in total. On a parallel-line hit the earlier proof gives an ordinary cover. For a point record use the gap $g$, one listed suffix total and one earlier row. In this row, the assigned labels lie in a common affine image of dimension at most $g$. Let $N$ be their number and $`M=2^{2g/3}`$. If $`N\le4M`$, give each label a line. Otherwise count triples whose second point is off the first point's three lines, with the third distinct from both. The [displacement count](../lean/AlignedCubicTriples.lean) bounds the number by $`4\cdot2^{2g}`$, using just the upper side of the double count. Thus some first point has at most

```math
 \frac{4\cdot2^{2g}}{N(N-2)}\le M/2
```

points outside its three lines. Three lines and one per remaining point give a cover of size at most $`4M`$.

For each listed suffix and row, weight that cover by the earlier row leverage divided by the point threshold. The earlier projector is common to all earlier permission actions. Each label gets coverage at least one by the same assignment argument used for point lists. The total price for either record type is at most

```math
 L_P=8\cdot6912\cdot64\,R^8\epsilon^{-8}2^{U_*+2g/3}.
```

**Information for unknown records.** If $`\nu`$ is the label law given this record, then

```math
 \sum_{\nu(y)\gt0}\frac{\mu(y)}{w(y)}\le L_P.
```

Indeed summing over one covering line costs at most one, since each of its points is close to its whole line. Weight and add. Jensen applied to $`\mu(y)/(\nu(y)w(y))`$ now gives

```math
 \mathbb E_\nu[-\log_2 w(Y)]\le \log_2 L_P+
                 D_{\mathrm{KL}}(\nu\Vert\mu).
```

[ObservableCubicCover.record](../lean/ObservableCubicCover.lean) proves this fractional-cover inequality in natural logs on the positive conditional support. Average and use the earlier mean gap bound. The left side of (2) follows by Jensen. No independence of the two selected crossing transcripts or bound on their separate marginal entropies is needed.

## Counting every attempt

Grant [Diakonikolas and coauthors, Theorem 1](https://arxiv.org/pdf/1611.03579v1#page=4) for testing proximity to uniformity on a specified domain and [Skorski, Theorem 1](https://arxiv.org/pdf/2006.07366v4#page=1) for concentration of ordinary collision estimates. Here the threshold is chosen by the observer and may be much higher than inverse domain size. The following no-collision calculation gives explicit constants with failures included.

Fix $`n\ge64`$ and $`T_0\ge n`$. Make $`T_0`$ original attempts. Report spread only if there are at least $n$ successes and the first $n$ successful labels contain no close pair. Except with false-report probability at most

```math
 (e/4)^{n/2}+26e^{-12}\lt 0.00017,
```

a spread report certifies both

```math
 p\ge p_0=n/(2T_0),\qquad C\lt 1728/n^2.
```

This is a bound on reporting a false statement under repeated trials.

For $`p\lt p_0`$, use the binomial exponential moment at base two. Conditional on any success pattern with enough labels the first $n$ are independent with law $`\mu`$. For $`C\ge1728/n^2`$, one of the three projections has collision mass $`c\ge C/3`$. Write $`r_i`$ for its symbol frequencies. Use a Poisson count of mean $`s=n/2`$ for analysis only. The chance of no repeat then is

```math
 e^{-s}\prod_i(1+sr_i)\le (1+s\sqrt c)e^{-s\sqrt c}.
```

The product follows by summing the multinomial probabilities. For the inequality, the function $`(z-\ln(1+z))/z^2=\int_0^1 t/(1+tz)\,dt`$ decreases, and $`r_i\le\sqrt c`$. By Markov, at least half of the Poisson mass has count at most $n$. No-repeat probability decreases with count, so at exactly $n$ it is at most twice the display, at most $`26e^{-12}`$. For completeness, if $`p\ge2n/T_0`$, the chance of failing to report is at most $`e^{-n/4}+\binom n2 C`$ by the binomial lower tail and a union bound.

Take $`\epsilon=p_0/m`$ in (2). The square in parentheses after division by $p$ is at most $`(1+\sqrt{(\Delta+B)/p})^2`$. Thus a spread report implies a quantitative necessary cost, with an **either-or** conclusion if communication and record information are unknown. It cannot distinguish a large input tail from an expensive continuation.

**Numerical scale.** For open flags, no messages, $`R=1`$, $`m=3d`$, take $`d=511`$, $`n=b^{20}`$, $`T_0=2nb^2`$. The log fee plus the log of the at most $`m-1+m(m+1)/2`$ records is at most $`303`$. Spread gives at least $`389`$ bits on the left, forcing $`\Delta/p\gt100`$. The uniform graph at $`p=b^{-2}`$ passes this test except with probability at most $`e^{-n/4}+2^{-110}`$. This is an analytic calibration. Writing the number of attempts alone takes $`221`$ bits. Asymptotically these same polynomial choices certify $`\Omega(p\log b)`$ summed tails for the stated continuation.

## Limits of this observation

Give the observer the same public map. Choose a hidden uniform subset of $k$ inputs from all $`q^2`$, once for all trials. Take a pure tape supported equally on the corresponding valid graph words with total mass $p$, plus one fixed rejected word of mass $`1-p`$. Use direct output bits and no messages. This gives zero discarded mass at rank $`k+1`$ on every cut. Compare to all inputs at the same $p$. With $`\log_2 k=o(b)`$, the [aligned bound](the-entropy-above-a-free-subfield-in-a-cubic-verifier.md) forces $`\Delta/p\ge3d-o(b)`$ for the latter even at the same rank, directly by its finite inequality at polynomial $`1/p`$.

Couple the two success patterns. Conditional on the successful inputs being distinct, both ordered lists are uniform without replacement after averaging the hidden subset. The full-label total variation distance for the two experiments is at most

```math
 \binom{T_0}{2}\frac{p^2}{k}.
```

Indeed conditional on $s$ successes the larger repeat probability is at most $`\binom s2/k`$. This proves a worst-case $`\Omega(\sqrt{k}/p)`$ attempt requirement for distinguishing these two classes by independent measurements. Taking $`k=2^{\lfloor\sqrt b\rfloor}`$ hides the linear separation from any polynomial sample budget. No such lower bound on coherent access is inferred. The hidden support example supplies the state, with no claim of efficient preparation for a uniformly random large support.

**Replay.** [The measured controls](../experiments/what_two_visible_cubic_labels_can_certify.py) compare the public rank test to all $`1088`$ displacements for half-widths $`3,5`$ and $`500`$ larger ones. At $`d=21`$ compare a uniform choice among $`256`$ parallel lines with uniform position on each, against the whole plane. Each run retained $`140`$ of $`225792`$ attempts at $`p=1/1764`$. The first $`64`$ had six versus zero close pairs. In the small mixture, conditional on enough labels, the probability of no repeat of the line index is at most $`0.000181`$. In the whole plane the chance of any close pair is below $`0.002884`$. These runs demonstrate the statistic. Their size is insufficient for a positive tail certificate from (2).

The same checker contracts synthetic record laws against overlapping fractional covers. For $`q=8`$, $`k=8`$, $`p=1/36`$, exact counting by distinct labels gives total variation $`0.047462`$ to six decimal places after $`36`$ attempts. This includes every failure pattern. The Lean result covers the single-record inequality only.
