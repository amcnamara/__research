# Fixed-time local errors in the cold parity walk

Start the random single-parity heat bath at the printed coherent wrong word on the connected YES family with $m=32r$ old clauses and $k=22230r$ raw parities. For every deterministic time through $10^6 k$ updates, the probability that the first raw parity gives the correct answer is below $`2^{-332000}`$. This holds at every original allowed strength, every legal private order and every fixed penalty in the cold decoding interval. The probability averages over the full update history. [Initializer, literal transition and equilibrium decision](a-cold-parity-walk-on-positive-expander-copies.md)

There is a second conclusion at growing numbers of sweeps. Fix $`\epsilon>0`$, an upper polynomial horizon, and any deterministic time $`t\ge k^{4+\epsilon}`$ within that horizon. With probability at most $`(2^{20}-9)^{-1}+o(1)`$ the named bit is correct and its connected set of erroneous switch halves has size at most $`c\log k`$, where $`c>0`$ depends on the fixed parameters and $`\epsilon`$. The earlier hitting estimate bounds the chance of ever reaching a correct majority before the readout. Thus a correct endpoint with probability at least $2/3$ at such a time would require a connected minority component larger than $`c\log k`$ at the named address with probability at least $`2/3-(2^{20}-9)^{-1}-o(1)`$. Its occurrence probability from the coherent start remains open.

## Propagation from the printed word

Write the target parity mass as $`W(z)\eta^{B(z)}`$. The integrated microscopic mass $W$ has adjacent ratios bounded in both directions by $`L\ge2^{88}`$, and $`\eta\le(2^{-20}L^{-24})^{1563}`$. The word $z^0$ satisfies every table and consecutive match. Let $`N_i`$ consist of its mate and the other members of its first-round table, with repetitions removed. There are at most three neighbors. Conditional on updating $i$ with every neighbor at its initial value, the coherent choice satisfies all incident observations and the opposite choice breaks at least the match. Its probability is therefore at most $`a=L\eta/(1+L\eta)`$. This bound already allows every distant physical variable to influence the integrated odds.

For $`p_{t,i}=\Pr(Z_{t,i}\ne z^0_i)`$, the union bound at the selected site gives
```math
 p_{t+1,i}\le(1-1/k)p_{t,i}+k^{-1}\left(a+\sum_{j\in N_i}p_{t,j}\right).
```
Induction from zero gives $`\max_i p_{t,i}\le a((1+2/k)^t-1)/2`$. In particular $`L\eta\le 2^{-3332228}`$ and $`e^{2}<8`$, so $`t\le 10^6 k`$ gives the asserted bound. The first parity is initially one and the correct YES answer is zero. The same recurrence can use the individual neighbor lists and $`a_i=L\eta^{b_i}/(1+L\eta^{b_i})`$, where $`b_i`$ is the number of observations broken by a single flip at the coherent word.

## Local equilibrium at a prescribed update time

Here is a general estimate for any strictly positive law $`\pi`$ on $k$ bits. Let $`P_i`$ resample its exact single-site conditional and let $`P=k^{-1}\sum_iP_i`$. Assume both conditional outcomes have probability at least $`u>0`$ on every exterior. Set $v=u/2$, let $`H_0=D(\mu_0\Vert\pi)`$ in nats, and use total variation distance. For $`t\ge1`$,
```math
 \max_i\|\mu_0 P^t-\mu_0 P^tP_i\|_{\rm TV}
 \le d_t=\left(\frac{kH_0}{\sqrt{t v(1-v)}}\right)^{1/2}. \qquad (1)
```

To see this, $`R_i=(P_i-uI)/(1-u)`$ is stochastic and preserves $`\pi`$. The thinned kernel $Q=(P-vI)/(1-v)$ is the uniform average of $`cP_i+(1-c)R_i`$, where $`c=(u-v)/(u(1-v))\ge1/2`$. Put $`\nu_s=\mu_0Q^s`$. Convexity and data processing for relative entropy, followed by its conditional chain rule, give
```math
 D(\nu_s\Vert\pi)-D(\nu_{s+1}\Vert\pi)
 \ge\frac{c}{k}\sum_i D(\nu_s\Vert\nu_sP_i)
 \ge\frac{2c}{k}\sum_i\|\nu_s-\nu_sP_i\|_{\rm TV}^2 .
```
The last inequality is Pinsker's inequality. Sum over $s$. The law $`\mu_0P^t`$ is a mixture of $`\nu_s`$ with $`s\sim\mathop{\mathrm{Bin}}\nolimits(t,1-v)`$. The squared distance to its $`P_i`$ update is convex. The largest binomial atom is at most $`1/\sqrt{tv(1-v)}`$. Indeed Fourier inversion bounds it by the average on $`[-\pi,\pi]`$ of $`|v+(1-v)e^{ix}|^t\le\exp(-2tv(1-v)x^2/\pi^2)`$, using $`\sin(|x|/2)\ge |x|/\pi`$. These estimates yield (1). The same entropy chain rule applied directly to $P$ bounds the number of deterministic times with any single-site distance above $`d>0`$ by $`kH_0/(2d^2)`$, over the entire run.

For $b$ specified bits $B$, let $`P_B`$ redraw their joint conditional given the entire exterior. At fixed exterior a systematic sweep $K$ through these $b$ sites has every transition probability at least $u^b$. It contracts zero-total signed measures on that fiber in total variation by at most $1-(2u)^b$. For $`\mu=\mu_0P^t`$, telescoping over individual updates and using contraction gives $`\|\mu-\mu K\|_{\rm TV}\le b d_t`$. Both laws have the same exterior marginal. Telescoping the sweeps, or applying the contraction to $`\mu-\mu P_B`$, gives
```math
                 \|\mu-\mu P_B\|_{\rm TV}\le b(2u)^{-b}d_t. \qquad (2)
```
No spatial locality assumption on $W$ enters either estimate.

## Applying a conditional redraw to the named component

In the physical law take $`u=(1+L\eta^{-2})^{-1}`$, since the two incident observations can change their total loss by at most two. The coherent start has $`H_0=\log(1/\pi(z^0))\le k\log2+10944r\log L`$. This uses the exact initial odd count and the fact that the integrated unobserved mass is maximized at the all-even word. In particular $`H_0=O_L(k)`$, and $`d_t=O_{L,\eta}(k t^{-1/4})`$. [Printed inventory and physical odds](a-cold-parity-walk-on-positive-expander-copies.md#a-shell-bound-from-the-actual-starting-atom)

Let $D$ be a fixed connected set of $`j\le H/2`$ vertices of the switch half-spin graph containing the named half, where $H$ is the switch size. Let $`E_D`$ specify that its members have phase one and all their exterior neighbors have phase zero. At every full word in $`E_D`$, toggle precisely these half-spins while fixing every cell flag, other half-spin and padding bit. In raw coordinates this is XOR with a *fixed* vector supported on $`B_D`$, with $`|B_D|\le24j`$. In particular it preserves the entire exterior of $`B_D`$, including any neighboring bits on which the event depends. The affine inverse for a terminal changes 24 raw coordinates. An ordinary half changes one. The involution removes the whole weighted cut of $D$, at least $j/1563$ actual violations. The input-to-image mass ratio is at most $`L^{24j}\eta^{j/1563}\le 2^{-20j}`$. For each fixed raw exterior, summing the injective comparison proves $`P_{B_D}(x,E_D)\le 2^{-20j}`$. This comparison needs no majority conditioning and holds under arbitrary observed exterior values. [Affine erasure, native costs and degree-three graph](two-positive-rounds-on-the-first-physical-path-parity.md)

There are at most $`9^{j-1}`$ candidate sets of size $j$, by tracing a depth-first traversal of a spanning tree from the named vertex with a fixed neighbor order. For an integer $`1\le n\le H/2`$, (2) gives the explicit bound
```math
 \Pr(1\le |D_{\rm root}|\le n)
 \le \sum_{j=1}^n9^{j-1}\left[2^{-20j}+24j(2u)^{-24j}d_t\right], \qquad (3)
```
where the component is empty when the root phase is zero. Fix $`t\ge k^{4+\epsilon}`$ and put $`M=9(2u)^{-24}`$. Taking $`n=\lfloor\epsilon\log k/(8\log M)\rfloor`$ for sufficiently large $k$ makes the second sum $`O_{L,\eta,\epsilon}(k^{-\epsilon/8}\log k)`$. The first is at most $`(2^{20}-9)^{-1}`$. The published probability of reaching a correct majority through time $t$ is at most $`(t+1)2^{-21000r}`$. Together these give the fixed-time minority claim.

## Checks on the printed and microscopic updates

The checker evaluated 244,530 printed single-site neighborhoods. On three path sizes it erased 108 rooted components with unrelated exterior words, confirming the same raw edit vector on each repeated support and the exact loss difference. On a four-site nonproduct example it propagated 23 deterministic times, checked 276 binomial mixture terms, 345 conditional block redraws and 368 local odds. The final named-error probability was 0.2498081 on that control. A separate literal microscopic transfer supplied all 16 syndrome masses and agreed with 128 directional update probabilities, at two positive penalties. [Executable checks](../experiments/check_fixed_time_cold_parity.py)
