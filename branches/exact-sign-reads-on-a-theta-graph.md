# Overlapping cycles force extra sign reads for exact thermal sampling

Join the same two vertices by three internally disjoint equality paths of length $L$, with an independently hidden sign $`h_e`$ on each of the $n=3L$ edges. The algorithm can query individual signs adaptively and must output the exact active spin law on every signing. Thermal errors $`e=h\oplus y`$ are the differences between the hidden signs and the output spin differences $y$. The target has independent Bernoulli($p$) errors conditioned on its two cycle parities, and a fair root spin. Fix $`0\lt p<1/2`$ and write $u=1-2p$, $r=u^L$, $D=(1+3r^2)(1-r^2)$.

Let $`R^*`$ be the minimum worst-signing expected number of distinct reads. The sum of the edgewise fair-sign stopping bounds is

```math
 R_0=3L\left(u-\frac{2r^4(1-u^2)}{uD}\right).
```

**Every exact sampler exceeds this bound.** For constants $K,b$ depending only on $p$,

```math
 \frac{4r^3}{1+3r^2}\ \le\ R^*-R_0\ \le\ K L^b r^3.
```

Thus $`\lim_{L\to\infty} L^{-1}\log(R^*-R_0)=3\log u`$. For every exact sampler there is a signing on which it reads the entire graph with probability at least $2r^3/(1+3r^2)$. For $`u\le1/2`$ an exact sampler attains an all-read probability $O(r^3)$ on every signing, and its expected-read excess is $O(Lr^3)$. On the six-edge graph at $p=1/4$ the edgewise bound is $279/95$. A rational dual certificate raises it to $284/95$. The subsequent exact finite solution gives $859/285$ and an additive law on bridge-connected copies. [Six-edge optimum](optimal-sign-reads-on-six-edge-theta-chains.md) · [Single-cycle optimum and query model](exact-mean-reads-on-a-hidden-signed-cycle.md)

## A stopping certificate from the four sectors

Let $A,B,C$ denote the three arms, $P$ the unconditioned product error distribution, and $`\chi_A(e)=(-1)^{|e_A|}`$, with the analogous definitions on the other arms. The two independent cycle checks assert that the output path difference parities are all equal. Choose the hidden signs uniformly. This makes the four error syndromes equiprobable. Under $P$, the probability of syndrome zero is $(1+3r^2)/4$ and each other syndrome has probability $(1-r^2)/4$, by independence of the arm parities and $`\mathbb E_P\chi_A=r`$. Therefore the required balanced error law $q$ is

```math
 q(e)=\frac{P(e)}{D}
 \big[1+2r^2-r^2(\chi_A\chi_B+\chi_A\chi_C+\chi_B\chi_C)\big].
```

For an individual edge $i$, taking its parity against this expression gives $`\mathbb E_q(-1)^{e_i}=u-2r^4(1-u^2)/(uD)`$. Two cycles contain $i$ and have product expectation $r^2/u$ after toggling $i$. The third gives $r^2u$. For the total error count $J$, the three cycle terms each leave the character of a single arm. Hence

```math
  \mathbb E_q(-1)^J
   =\frac{(1+2r^2)r^3-3r^3}{D}
   =-\frac{2r^3}{1+3r^2}.
```

Fix all sampler coins and a stopping transcript. Write $`\ell`$ for its number of unread signs and $H$ for the number of errors on the read signs. The output is fixed and the unread signs are independently fair, so $J$ has conditional law $`H+\mathop{\mathrm{Bin}}\nolimits(\ell,1/2)`$. In particular $`n-\mathbb E\ell=R_0+2\mathbb E H`$, with $`R_0=n-2\mathbb E_q J`$. Every leaf with $`\ell>0`$ contributes zero to total parity. The negative mean forces an all-read leaf with odd $H$ with probability at least $2r^3/(1+3r^2)$ averaged over signings. These leaves have $`H\ge1`$. The worst read cost dominates the average and gives the claimed lower bound.

Equivalently the rational count-dual prices $`v_j=2j+2(-1)^j`$ satisfy $`\mathbb E[v_{H+\mathop{\mathrm{Bin}}\nolimits(\ell,1/2)}]\ge\ell`$ on every possible column. For $`\ell>0`$ the left side is $`2H+\ell`$; for $`\ell=0`$ it is $`2H+2(-1)^H\ge0`$. At $L=2,p=1/4$ the total parity is $-1/38$, giving the extra $1/19$ read. The argument permits signing-dependent stopping, arbitrary private randomness, and errors on read edges.

## A signed expansion and an exact sampling rule

For a subset $U$ of edges put $`\kappa_U(e)=2^{-|U|}{\bf1}_{e\subseteq U}`$. View error words as sets of defective edges. These measures form a basis: their multivariate generating polynomials are $`\prod_{i\in U}(1+z_i)/2`$. Write $`\ell_I=|U\cap I|`$ and $`b_U=(1-u)^{|U|}u^{n-|U|}`$. Substituting $`z_i=2s_i-1`$ into the generating polynomial of $q$ gives $`q=\sum_U w_U\kappa_U`$ with

```math
 w_U=\frac{b_U}{D}\left(1+2r^2-
       \sum_{I\lt J}(-u)^{\ell_I+\ell_J}\right).
```

In the unconditioned product each factor becomes $`u+(1-u)s_i`$. A cycle character changes that factor to $`1-(1-u)s_i`$ on its two arms. The outer coefficient $r^2$ cancels the factors $`u^{-1}`$ on those edges, leaving $`(-u)^{\ell_I+\ell_J}`$ in the coefficient ratio. The empty-mask coefficient is the negative parity just computed.

Call a mask rank two if its unread edges meet at least two arms. The two syndrome checks restricted to these sites then have full binary rank. Suppose $`q_0=\sum a_U\kappa_U\le q`$ pointwise with $`a_U\ge0`$ supported on rank-two masks. Put $`\eta=1-\sum a_U`$. With probability $`a_U`$, leave $U$ unread, copy all read signs and fill the unread differences uniformly subject to the two checks. This multiplies $`\kappa_U`$ by four on the syndrome of the given signing. With the remaining probability $`\eta`$, read all signs and draw from $`q-q_0`$ conditioned on that syndrome. Each sector has residual mass $`\eta/4`$, since both $q$ and every retained mask give it a quarter of their respective masses. Add a fair root and propagate the differences. The sampler is exact on every signing, has the same read cost on each, and incurs read errors only on the residual branch. Its excess over $`R_0`$ is at most $`6L\eta`$.

There is a simple version at every finite size. Take $`a_U=b_U/(1+3r^2)`$ for rank-two masks, zero otherwise. Its partial law is dominated by $`P/(1+3r^2)\le q`$. A product mask misses at least two arms with probability $3r^2-2r^3$, so $`\eta=(6r^2-2r^3)/(1+3r^2)`$. This sampler uses $69/19$ expected reads on the six-edge, $p=1/4$ instance.

## Recovering the exponential rate on growing graphs

Let $`\sigma=\sum_{\mathop{\mathrm{rank}}\nolimits(U)<2}w_U\kappa_U`$ be the signed contribution of masks confined to a single arm, including the empty mask. For $`U\subseteq A`$, the numerator correction in $`w_U`$ is $`2(r^2-(-u)^{|U|})`$. Let $`P_A`$ be the raw product error law on $A$ and $`b_A(V)=(1-u)^{|V|}u^{L-|V|}`$ its mask law. The signed sum $`\sum_V b_A(V)(-u)^{|V|}\kappa_V(e_A)`$ equals $`r(-1)^{|e_A|}P_A(e_A)`$ by multiplication of the one-site factors. Summing over the three arms counts the empty mask three times, so

```math
 \sigma(e)=\sum_I {\bf1}_{e_{\bar I}=0}
     \frac{2r^2}{D}\left(r^2-r(-1)^{|e_I|}\right)P_I(e_I)
       +{\bf1}_{e=0}\frac{4r^3}{1+3r^2}.
```

Its total mass is $4r^3/(1+3r^2)$ and its total variation norm is $O(r^3)$. Its only possible negative contributions are bounded below by $`-(2r^3/D){\bf1}_{e_{\bar I}=0}P_I(e_I)`$ on each arm. This cancellation in word probabilities makes the upper rate possible.

First consider $`u\le1/2`$. Every rank-two coefficient has its bracket in the formula for $`w_U`$ at least $1/4$. If all arms are occupied, each cycle power has absolute value at most $u^2$. If exactly two arms are occupied and their counts are both even, the sum is at most $2u^2+u^4$. With either count odd the sum is at most $u^2$. We can therefore reserve some of these coefficients to compensate $`\sigma`$.

For each arm $I$, take product masks $V$ within $I$ with law $`b_I`$, and one uniformly chosen unread site on each other arm. Subtract from the rank-two coefficients the resulting mask distribution times $8r^3/D$. For a mask with one specified site on each other arm, the subtraction is $`8r^3 b_I(V)/(D L^2)`$. The available coefficient is at least $`r^2((1-u)/u)^2 b_I(V)/(4D)`$. Even if three choices use one mask, the subtraction fits for all sufficiently large $L$. The reserved measure is nonnegative and contributes $`(2r^3/D)P_I(e_I)`$ on every word supported in $I$, since each of the other two fair bits is zero with probability $1/2$. Thus $`\sigma`$ plus all three reserves is nonnegative. The remaining rank-two expansion gives the required $`q_0`$, with

```math
 \eta=r^3\left(\frac4{1+3r^2}+\frac{24}{D}\right).
```

For this construction the expected-read excess is

```math
 \frac{6Lr^4(1-u^2)/u+24r^3(L(1-u)+2)}{D}.
```

Indeed the derivative of the full signed expansion gives $`\sum w_U|U|=2\mathbb E_q J`$. The omitted single-arm terms contribute $6Lr^4(1-u^2)/(uD)$ to this sum, by differentiating $(u+(1-u)s)^L$ at $s=1,-u$. Each reserve has mean mask size $L(1-u)+2$.

For all other fixed $`u<1`$ there can also be negative rank-two coefficients. The following finite cutoff absorbs them into a nonnegative word measure with mass polynomial in $L$ times $r^3$.

1. Choose $M$ with $`2u^M<(1-u)/2`$ and set $s=3M$. For a rank-two mask with $`|U|>s`$, its largest arm count exceeds $M$ and the other arm counts sum to at least one. The three cycle powers then have sum at most $2u^M+u$, so the bracket is bounded positively away from zero.
2. Choose a fixed $`h>s`$ with $`3u^{2h}<1/2`$, and discard from the rank-two expansion all masks of size at most $T=3h$. Their signed sum $`\tau`$ in word probabilities is nonnegative for all sufficiently large $L$. On an error word of size $`j>s`$ every contributing mask is positive. For $`j\le s`$, at most $`O(L^{s-j})`$ negative masks can contain the word and each contributes at most $O(r^3)$ in magnitude. At least a constant times $`L^{3h-j}`$ masks containing it have exactly $h$ sites in each arm. Each contributes at least a positive constant times $r^3$, since $h$ is fixed and its bracket is at least $1/2$. These estimates are uniform in the word. The total mass of $`\tau`$ is $O(L^T r^3)$ by counting all its bounded-size masks.
3. Choose fixed $d$ with $`2d>T`$ and $`2u^d+u^{2d}<1/2`$. For each arm $I$ again use the unrestricted product mask on $I$, now taking uniformly random $d$-subsets on the other two arms. Reserve this distribution times $`2^{2d+1}r^3/D`$. Every such mask is above the cutoff, with bracket at least $1/2$. For any individual mask in the reserve its available coefficient is at least $`r^2((1-u)/u)^{2d}b_I(V)/(2D)`$, while the amount reserved is $`2^{2d+1}r^3 b_I(V)/(D\binom Ld^2)`$. The sum of all three reservations fits for large $L$. On words supported in $I$ the two $d$-subsets contribute a combined factor $`2^{-2d}`$, exactly covering the possible negative contribution bounded above.

After these deletions the retained coefficients are nonnegative. The residual is $`\sigma+\tau`$ plus the three positive reserves and is pointwise nonnegative. Its mass is $O(L^T r^3)$. Use the simple finite sampler for the finitely many smaller lengths. This proves the claimed upper bound.

All these rules admit polynomial-time exact sampling at fixed rational $p$. The coefficients are symmetric within arms. Enumerate the $(L+1)^3$ mask count triples, multiply by their binomial multiplicities, and choose uniform subsets at those counts. To compute $`q_0(e)`$ sum over mask triples containing the given error counts using products of binomial coefficients and $`2^{-|U|}`$. After all signs have been read, enumerate residual error count triples of the required syndrome with their multiplicities, then draw uniform positions. Rational operations and exact discrete draws use polynomial bit length and expected polynomial time.

The checker verifies 139,264 individual spin probabilities across all raw signings of the six- and nine-edge cases at the indicated odds, and 1,724 rational dual columns. At $p=1/4$, $L=16$, the lower bound on excess reads is $`1.42\cdot10^{-14}`$ and the construction gives $`8.53\cdot10^{-13}`$. At $p=1/8$ on 48 edges, 13 rank-two count triples have negative coefficients. A cutoff of seven and a reserve of four sites on each other arm give a nonnegative residual on all 4,913 joint count layers, with exactly the same residual mass in all four syndromes. [Exact spin, mask and dual controls](../experiments/theta_sign_queries.py)

    python3 -B experiments/theta_sign_queries.py
