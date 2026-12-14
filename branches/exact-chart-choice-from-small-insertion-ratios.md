# Exact selection among charts with small polymer activities

Let a finite simple host have $m$ vertices and maximum degree $`d\le64`$. In chart $i$ a connected nonempty set $C$ has an exactly evaluable rational weight $`0\le w_i(C)\le r^{|C|}`$ with $`r=2^{-28}`$. A configuration is a collection of disjoint, mutually nonadjacent polymers. Write $`Z_i`$ for the sum of their product weights, including the empty collection. Given positive rational prefactors $`E_i`$, one can draw a chart with probability $`E_iZ_i/\sum_j E_j Z_j`$ in expected polynomial bit time if each activity takes polynomial bit time. The number of charts can be polynomial. The algorithm uses one uniform binary expansion and deterministic rational enclosures. Its cost for an additional precision bit grows slowly enough that the expected total cost is finite and polynomial.

## Insertion ratios and their truncation

Fix the chart and retain its activities on every induced residual graph $G$. For $`v\in G`$ let $`g(G,v)=Z_G/Z_{G-v}`$. Every configuration either omits $v$ or contains a unique polymer $`C\ni v`$. Order the sites $u$ of $`N_G[C]\setminus\{v\}`$ by their original indices and let $`G_u`$ omit $v$ and the preceding sites from $G$. The resulting recursion is
```math
 g(G,v)=1+\sum_{C\ni v} w(C)
       \prod_{u\in N_G[C]\setminus\{v\}}g(G_u,u)^{-1}.
```
The product telescopes to $`Z_{G-N_G[C]}/Z_{G-v}`$. In particular $`g\ge1`$.

Use $`\widehat g_0=1`$. At integer budget $`\ell\ge1`$, include sizes $`k=|C|\le\ell`$, evaluate their child ratios with budget $`\ell-k`$, and round **each summand** down to a multiple of $`2^{-30-26\ell}`$. The sum plus one defines $`\widehat g_\ell\ge1`$. The code enumerates actual rooted sets by adding each possible boundary vertex and deduplicating each size layer. Every rooted connected set can be grown in this way. A deterministic traversal of a spanning tree encodes each rooted $k$-set by a word of length $2(k-1)$ on at most 64 ports, so their number is at most $`d_0^{2(k-1)}`$ with $`d_0=64`$.

Set $`s=d_0^2r=2^{-16}`$, $`\gamma=2^{-14}`$, $`b=2^{-26}`$. Uniformly in every induced $G$,
```math
                  |\widehat g_\ell(G,v)-g(G,v)|\le b\gamma^\ell .
```
At budget zero the sum above one is at most $`r/(1-s)\lt b`$. At positive budget the omitted tail is at most $`rs^\ell/(1-s)`$. Rounding costs at most $`2^{12\ell}2^{-30-26\ell}`$. Products of inverse numbers at least one change by at most the sum of the changes in their arguments. Each retained $k$-set reads at most $65k$ child ratios. Thus, dividing the propagated error by $`b\gamma^\ell`$, its coefficient is at most
```math
       \sum_{k\ge1}65k\,d_0^{2(k-1)}r^k\gamma^{-k}
       =\frac{65r/\gamma}{(1-s/\gamma)^2}<0.008.
```
In the same units the tail and rounding cost less than $0.251$ and at most $1/16$, respectively. Induction proves the bound.

Computing one truncated ratio takes at most $`2^{13\ell}\mathop{\mathrm{poly}}\nolimits(m,\ell,L)`$ bit operations, where $L$ includes the instance and its activity algorithm's input length. The weighted number of recursive calls satisfies
```math
     \sum_{k\ge1}65k\,d_0^{2(k-1)}2^{-13k}=260/8192<1 .
```
Growing, deduplicating and processing each enumerated set has polynomial overhead. The summand before its single rounding contains at most $65k$ dyadic child ratios and one exact input weight. The running sum has a common dyadic denominator. All individual operations therefore have polynomial bit cost in $`L,m,\ell`$. The implementation uses an explicit evaluation stack.

## Comparing one uniform draw to the exact chart boundaries

Telescoping one insertion per vertex recovers $`Z_i`$. Multiply their lower bounds $`\max(1,\widehat g_\ell-b\gamma^\ell)`$ and their upper bounds $`\widehat g_\ell+b\gamma^\ell`$. The resulting upper-to-lower partition ratio is at most $`\exp(2mb\gamma^\ell)`$. Multiplication by $`E_i`$ gives the same guarantee for each chart weight, however small its normalized probability.

At precision $j$, choose the least nonnegative $`\ell`$ such that $`2^{\lceil\log_2(m+1)\rceil}b\gamma^\ell\le2^{-j-4}`$. For a prefix of the chart list with summed mass in $`[A_-,A_+]`$ and the remainder in $`[B_-,B_+]`$, its cumulative probability lies in
```math
     \left[\frac{A_-}{A_-+B_+},\frac{A_+}{A_++B_-}\right].
```
Each such interval has width $`O(2^{-j})`$, as follows from the common mass ratio. The first $j$ digits of a uniform number determine another interval of width $`2^{-j}`$. Return its chart when this entire interval fits between the adjacent cumulative enclosures. Otherwise draw one more digit, retaining every earlier digit. With $q$ charts, continuing past $j$ has probability $`O(q2^{-j})`$ by a union bound on neighborhoods of the true boundaries. Testing level $j$ costs at most $`2^{13j/14}\mathop{\mathrm{poly}}\nolimits(L,m,q,j)`$, since $`\ell\le (j+\log_2(m+1))/14+O(1)`$. Summing the product of these bounds gives expected polynomial time. Termination is almost sure and every returned index agrees with the exact inverse cumulative distribution. This gives an elementary example where the precision exponent $`13/14<1`$ suffices for exact sampling from approximate counts.

## Application to the signed physical double

At every original permitted strength $`\lambda=(1-1/2560)^a\le2^{-96}`$. Bernoulli's inequality at exponent 1280 gives $`(1-1/2560)^{1280}>1/2`$, hence $`a>96\cdot1280`$. The bound $`\rho^{2D_1}\le2`$, $`D_1\ge5a`$, rules out $`K\le2`$, because then $`2D_1(\rho-1)\ge10a\cdot3/(2^{20}-1)>1`$. Consequently the boundary activity $`\kappa=3/(1024^K-1)`$ is less than $`2^{-28}`$. The passive raw activity bound is $`32\lambda`$; the active bound is $`32(2\lambda)^{2/5}\le2^{-33}`$ on raw components having at most half the sites. The selector bound is $`6\lambda^5`$. All three charts therefore meet the envelope above on the packet host. A zero activity encodes a disallowed component. The exact empty-term transfer supplies $`E_i`$. After drawing the chart and its perfect gas sample, an unsuccessful canonical majority test restarts the entire chart choice. [Packet transfer and perfect gas sampler](perfect-passive-sampling-on-the-signed-expander.md) · [Active cut and selector bounds](escape-from-the-exact-passive-sector.md#small-incoming-sets-at-the-two-gauges)

Run `python3 -B experiments/bounded_activity_chart_choice.py` to compare 2,304 rounded ratios, 12 partition enclosures and 142 chart choices with exact sums on a six-site host. The choices include test points at distance $`2^{-57}`$ on both sides of each interior boundary. [Implementation and exact controls](../experiments/bounded_activity_chart_choice.py)
