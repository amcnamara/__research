# Pruning at the finite harmonic price of a witness set

Independent check of [the small-set pruning law](the-harmonic-cost-of-thinning-a-small-witness-set.md) at `2bf794971`. The input is a Boolean circuit of description length $L$ with between one and $`N=\lfloor L^\alpha\rfloor`$ satisfying assignments, for fixed rational $`\alpha\gt0`$. The transformation can inspect the whole circuit before returning a Boolean predicate on its input. All probabilities count the original words retained. There is no affine promise.

Score one for a singleton, or in the second problem for a nonempty set on which a **fresh** uniform parity of the [odd-power tags](the-forced-prefix-charge-for-odd-power-tags.md#a-fee-one-can-compute-without-a-witness-in-a-changed-slot) is constant. Put $`C=1`$ or $`C=2\ln2`$, respectively. In the second problem the mask is drawn after fixing the filter. No prediction of the bit is required.

* The two leading rates in the parent survive. More precisely, for either problem a polynomial-size randomized pruning procedure guaranteeing
```math
 \frac{C}{\alpha\ln L+\gamma-\delta}
```
for a fixed $`\delta\gt0`$ at every sufficiently large length would imply $`\mathrm{NP}\subseteq\mathrm{P/poly}`$. Here $`\gamma`$ is Euler's constant. This refinement assumes the usual circuit encoding with fixed layout and padding to within a factor $`1+o(1)`$ of a chosen polynomial length. For forcing use the linked tag order, or the tail condition below.
* One uniform polynomial-time sampler achieves both rates with denominator $`\alpha\ln L+\exp(1)-1+(2\ln2-1)+o(1)`$. For the singleton problem alone omit $`2\ln2-1`$. This is a finite comparison, leaving a gap in the additive terms.

[Ben Daniel v1, Theorem 1.2](https://arxiv.org/pdf/2609.29302v1#page=2) grants the inverse-logarithmic comparison with an affine promise at exponent $`1/3`$. [Dell, Kabanets, van Melkebeek and Watanabe, Theorem 4.2 and (4.3)](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf#page=32) use independent membership at one scale against a fixed test. That calculation suggested reversing roles and mixing the inclusion probabilities directly for the sampler. Their black-box upper bound does not handle the circuit observer here. Searches also covered oblivious contention resolution and simultaneous transmissions in radio networks. No priority claim.

## Simultaneous losses

Write $`H_m=\sum_{i=1}^m 1/i`$ and $`V_f(m)=\sum_{i=1}^m f(i)/i`$, both zero at zero. For isolation take $`f(i)={\bf1}_{i=1}`$ and for forcing take $`f(i)=2^{1-i}`$ at $`i\ge1`$, with $`f(0)=0`$. These are lower bounds on the two conditional scores. In both cases $`0\le f(i)\le1/i`$ for positive $i$.

Delete the bucket $`Ax=b`$ for independent uniform binary $`A,b`$ with $q$ possible bucket labels, a power of two. Given the current $m$ words before drawing this round, the number $k$ removed has mean $`m/q`$ and second factorial moment $`m(m-1)/q^2`$. Indeed for any distinct $`x,y`$, first require $`A(x+y)=0`$, then $`b=Ax`$. These two moment identities require averaging the new map. In contrast, after exposing **every** map to the filter, only the first identity is assured against the independent new right side.

At $`m\ge2`$ and $`0\le k\le m`$,
```math
 \frac{k}{m}\le H_m-H_{m-k}\le\space
 \frac{k}{m}+(H_m-1)\frac{k(k-1)}{m(m-1)} . \qquad (1)
```
The excess after subtracting $`k/m`$ is $`\sum_{i=0}^{k-1} i/(m(m-i))`$. Divide by $`\binom k2`$ at $`k\ge2`$. This is a weighted mean of $`1/(m(m-i))`$ with weights $i$, increasing with the right endpoint. Take $`k=m`$ for the upper bound. At $`k=0,1`$ the excess is zero. [Lean](../lean/ExcessHarmonicDeletion.lean) checks the cleared inequality, including the endpoints.

For $`k\ge1`$ remove the last summand $`f(m)/m`$ from the potential drop. The rest is at most
```math
 \sum_{i=m-k+1}^{m-1}\frac{2}{i(i+1)}\space
 =\frac{2(k-1)}{m(m-k+1)}\space
 \le \frac{2k(k-1)}{m(m-1)}.
```
Thus the expected drop of $`V_f`$ is at most $`f(m)/q+2/q^2`$. The case $`k=0`$ contributes zero. At $`m=1`$ both expected drops equal $`1/q`$, and at zero both vanish.

Let $`X_h`$ be the remaining count after $h$ independent rounds, with $`X_0=M`$. Write $B$ for the number of rounds. Set $`\eta=M(1-1/q)^B`$. Bounding both final potentials by the remaining count, telescoping gives
```math
 H_M-\eta-\frac{B H_M}{q^2}\space
 \le\frac1q\sum_{h=0}^{B-1}\Pr(X_h\gt0)\le H_M,\qquad\space\space
 \frac1q\sum_{h=0}^{B-1}\mathbb E f(X_h)\space
 \ge V_f(M)-\eta-\frac{2B}{q^2} . \qquad (2)
```
The upper bound on nonemptiness uses the lower half of (1).

For the original uniform sampler take $`D=\alpha\ln L`$, $q$ within a constant factor of $`D^4`$ and $`B=q(D+\sqrt D+O(1))`$. Then $`\eta=o(1)`$ uniformly for $`M\le N`$. The extra $q$ identity tickets contribute $`f(M)`$ in the normalization of (2). For forcing,
```math
 \frac{2\ln 2-V_f(M)}{f(M)}=\sum_{j\ge1}\frac{2^{-j}}{M+j}\le 2\ln2-1.
```
The parent allowance suffices. The sampler needs $B$ affine tests of $`\log_2 q`$ rows on the original arity, with that many independent sets of coefficients and right sides. Using $`\lceil3\log_2(B+q)\rceil`$ fair bits for the ticket by rounded cumulative weights gives total variation $`O((B+q)^{-2})`$. This proves the original rate and checks the circuit size directly.

## What an exposed observer costs

Use the [regional hybrid](the-harmonic-cost-of-thinning-a-small-witness-set.md#excluding-a-bucket-after-the-circuit-has-been-seen) with these changed parameters. At unique source length $`\ell`$ set
```math
 d=\lceil 2\alpha\log_2\ell\rceil,\quad M=2^d,\quad D=\ln M,\quad\space
 q\asymp D^4,\quad B=\lceil q(D+\sqrt D)\rceil .
```
Use a power of two for $q$. In each block put one independent unique source per bucket and expose the matrix for that block. A tag selects one slot per block, with the inactive witnesses fixed to zero. No information about later right sides or depth enters this all-positive graph. Before padding the size is $`\ell`$ times a polylogarithm, including all source copies, zero tests and the matrix products. Append unused gates up to the first fixed length $`L\ge M^{1/\alpha}`$. This target is of order $`\ell^2`$. With standard binary gate names even a change of name width by one changes total length by a vanishing relative amount. Hence $`D=\alpha\ln L+o(1)`$, and all $M$ words fit the promise. This padding uses **description length**. It does not identify the arity with that length.

Fix all source descriptions, all matrices and the filter coins. The retained tag set is arbitrary. As each fresh right side is drawn, charge the score inside the new nested region. With $`g=f`$ for isolation, and with $`g=f`$ through $K$ tags followed by $`g(i)=\min(2^{1-K},1/i)`$ for forcing, the parent tag argument majorizes the true score. Here $K$ is twice tag order. Linear independence up to $K$ gives the first formula, and injectivity and the first $K$ tags give the second. We require $`D K 2^{-K}=o(1)`$ for the additive correction, satisfied by the linked order and growing circuit arity. Without this condition the leading assertion still holds if $`K\to\infty`$.

For $m$ retained tags in the region before a step the drop of $`V_g`$ is at least $`k g(m)/m`$ when $`m\gt0`$. The first-moment identity alone gives the initial score summed over depths $0$ to $`B-1`$ and divided by $q$ at most $`V_g(M)\le C+o(1/D)`$. This remains true even for a fixed zero map deleting everything on a hit.

Now replace each forbidden source through the chosen depth by a negative instance. The last input region contains **all** surviving tags. Its survival law averages over the maps and the right sides before using (2). Since $`\eta=o(1)`$ and $`BH_M/q^2=o(1)`$, the last score in that same normalization is at least
```math
 \frac{C(H_M-o(1))}{D+\gamma-\delta+o(1)}\space
 = C+\frac{C\delta+o(1)}D .
```
This uses the expected number of nonempty levels, allowing extinction at late levels. Uniform depth therefore gives an expected gap of order at least $`1/D^2`$.

Hold the final region fixed during the replacements. A genuine step challenges a slot excluded for every tag in the region. The tester can enumerate $M$ tags and supply only untouched witnesses as advice. Their padded raw inputs are identical on both sides of the step. With gate variables present, recompute every gate from the public description on that raw input. Gate values in unused source circuits **can change**. Fix the other sources, coins, maps, right sides, depth and any mask by averaging. All are independent of the challenger, and the gap divided by $B$ is still inverse polynomial. The [minimax argument on pairs](random-prefixes-remove-the-list-price-in-affine-witness-isolation.md#from-a-gap-for-distributions-to-a-decider) gives the stated nonuniform implication. The proof produces no uniform decider.

## Independent retention with two endpoint masses

For $`N\ge2`$ choose a common retention probability $p$ and keep words independently given $p$. Start with unnormalized measure $`dp/p`$ on $`[1/N,1]`$. For $`1\le j\le m\le N`$, the mass for exactly $j$ successes under the integral from zero to one is $`1/j`$ by the beta integral. Put $`u=1/N`$. The missing mass divided by the binomial probability at $u$ is
```math
 \int_0^1 t^{j-1}\left(\frac{1-ut}{1-u}\right)^{m-j}dt\space
 \le \int_0^1 \left(\frac{1-ut}{1-u}\right)^{N-1}dt\space
 = \left(\frac{N}{N-1}\right)^{N-1}-\frac{N-1}{N}=R_N .
```
Equality holds at $`m=N,j=1`$. Thus add weight $`R_N`$ at $u$ to cover every positive occupancy. Add weight $`V_f(N)-1`$ at $`p=1`$ for the forcing score, using its $f$. This covers the difference $`V_f(N)-V_f(m)`$ by the tail calculation above, truncated at $N$. For isolation alone no second atom is needed.

Use $`J=N^3`$ and weights $`1/i`$ at $`p=i/J`$ from $`i=N^2`$ to $`J-1`$. These dominate the corresponding interval masses and have sum $`\ln N+O(N/J)`$. Coupling each of the $m$ trials by the same uniform variable under the two nearby probabilities costs at most $`m/J`$ per interval in expected score, hence at most $`m\ln N/J`$ overall against the continuous measure. All discrete weights are rational with polynomial bit length, including after summation.

Use $`b=\lceil4\log_2 N\rceil`$ bits and $`2^b`$ slots. A random linear fingerprint to $b$ bits has any collision on the fixed satisfying set with probability at most $`\binom N2 2^{-b}`$. Independently fill the slots with bits of the chosen bias. Without collisions the required trials are independent. Round cumulative interval boundaries and each bias down to $b$ bits, using fresh fair bits for each slot. The score loss is at most $`(J+2+N)2^{-b}`$ plus the collision bound. The fingerprint takes $b$ rows of the arity, and table construction and lookup cost polynomial time and size for fixed $`\alpha`$. No test for an actual collision is needed. All errors together are $`o(1/\ln^2 N)`$, so enter the asserted denominator as $`o(1)`$. For $`N=1`$ always return the identity.

## Direct controls

[Every retained subset](../experiments/challenging_one_slot_on_a_fixed_pruning_region.py) on eight tags passed at five exposed maps and $`q=16`$. The prefix counts include 218,592,705 unchanged and 11,348,887 multiple-loss events from positive counts. Testing all raw words at two binary blocks gave 14,336 frozen-slot trials. Among the fixed comparisons 2,512 required changed gate values. An observer using the gate values alone with the public inputs and source sum had a symmetric total of 1,376 singletons per probe. Restricting that observer to circuits displaying a negative slot gave 1,376 for either negative probe against 768 for either positive one.

[The independent replay](../experiments/charging_every_level_of_an_independent_witness_filter.py) counts right sides preserving each specified subset, sums finite geometric series and expands the generating function at one. All 255 positive starts passed at both 64 and 113 rounds. At $`q=32`$ and 113 rounds the minimum normalized forcing score grew from $`0.97233543`$ to $`1.16591065`$ with the parent's identity weight. The alternative endpoint formula passed 1,770 exact occupancy tests and six bounded-coin controls. At cap 16 the two rounded minimum scores conditional on no fingerprint collision were $`0.2060756`$ and $`0.2944346`$. These finite tests do not establish optimality of either additive constant.
