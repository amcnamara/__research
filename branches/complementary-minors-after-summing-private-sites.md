# Complementary cuts and positive marginals of terminal supports

The proposed bound on complementary nonsingular principal minors is false with seven sites. Its counterexample does not yield a good proposal for the connected repeated-XOR path. There is also a positive replacement theorem. If a component's multiaffine weight polynomial is Hurwitz stable, the sharp two-word probability bound survives ordinary positive summation over *any number* of hidden sites. This gives the same exponential variance obstruction on the physical path for those components as for directly observed symmetric terminal tables. [Direct terminal law and physical transfer](product-weights-on-repeated-terminal-witnesses.md)

## Seven sites separate complementary cuts from probabilities

Over the binary field take the symmetric matrix with rows written as low-bit-first integer bitmasks
```math
 (98,57,112,26,46,55,69).
```
Thus its first row is $(0,1,0,0,0,1,1)$. Let $D$ be its seven indices and let $V$ comprise the first three. For a cut $S$ keep it when both $`A[S]`$ and $`A[D\setminus S]`$ are nonsingular. For a full terminal word $S$ keep it when $`A[S]`$ is nonsingular. Exact binary elimination gives the following counts, with the empty determinant equal to one.

| Pattern on $V$ as an integer | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Complementary cuts | 10 | 2 | 2 | 2 | 2 | 2 | 2 | 10 | 32 |
| Feasible full words | 12 | 8 | 12 | 8 | 8 | 4 | 8 | 12 | 72 |

Both endpoints pass. The all-zero visible pattern occupies $10/32$ of complementary cuts, above the conjectured $`2^{-\lceil 3/2\rceil}=1/4`$. Taking $s$ independent copies gives a visible complementary-cut fraction $(5/16)^s$ at distance $3s$. This seven-site example falsifies the ceiling bound at $s=1$. Its tensor powers still satisfy the weaker fraction $`2^{-3s/2}`$.

Under the ordinary uniform law on feasible full words, the visible endpoints each have probability $1/6$. For independent blocks of eight gadgets per path difference, the uniform repeated target on $k$ path differences has normalized importance second moment $(6^8/2)^k$, by summing over its $2^k$ atoms. Even arbitrary product tilts within each independent triple gadget cannot repair this construction. In each triple the geometric mean of the two opposite marginal probabilities is at most $1/2$, since they are disjoint events. Hence for a component independent across triples, two path codewords differing on $j$ underlying bits have geometric mean probability at most $`2^{-8j}`$. The heavy points of mass at least $`2^{-3k/2}`$ are therefore within underlying distance $3k/16$ of each other. For a polynomial mixture the union of those balls has exponentially small clean mass since $`H_2(3/16)<1`$. The same event comparison as in the direct sampler proof gives an exponential lower bound. This independence argument permits arbitrary latent distributions within an individual triple. It concerns triples wired to distinct blocks of the 24 copies.

## A sharp endpoint bound from right-half-plane stability

Let $`F(z)=\sum_S a_S\prod_{i\in S} z_i`$ be a nonzero real multiaffine polynomial with nonnegative coefficients. Assume $F$ has no zero when every variable has strictly positive real part. Give each feasible word probability proportional to $`a_S`$ times arbitrary nonnegative single-site activities, and marginalize ordinary probabilities over any hidden sites. For any two visible words $w,y$ at distance $d$ under the resulting law $q$,
```math
             q(w)q(y)\ \le\ 4^{-\lceil d/2\rceil}.
```
The result also holds after fixed site flips. It suffices that the particular univariate specialized polynomial below has the stated zero location. Full multivariate stability supplies a simultaneous guarantee for all activities, flips and subsets.

For strictly positive activities absorb their ratios by scaling variables. Flipping a bit replaces $F$ by $`z_iF(\ldots,1/z_i,\ldots)`$, which preserves stability in the open right half-plane. Drop all coordinates except those where $w$ and $y$ disagree by substituting one for each. This sums ordinary weights and can only increase each endpoint probability compared to the specified full visible words. Flip the differing sites where $`w_i=1`$, and set every retained variable equal to $t$. Write $h(t)$ for the result. If either extreme has zero probability the bound is immediate. Otherwise $h$ has degree $d$, has positive constant term, and its roots lie in the closed left half-plane. The extreme probabilities are $h(0)/h(1)$ and $`[t^d]h/h(1)`$. Writing $`h(t)=c\prod_i(t+\lambda_i)`$ gives their product as $`\prod_i |\lambda_i|/|1+\lambda_i|^2`$. For $`\Re \lambda_i\ge0`$, $`|1+\lambda_i|^2\ge 1+|\lambda_i|^2\ge 2|\lambda_i|`$. Odd degree has at least one real root, and for its nonnegative $`\lambda`$ one has $`(1+\lambda)^2\ge4\lambda`$. Multiplying proves the bound, including the extra factor for odd distance. Zero activities follow by positive approximation when normalization is nonzero. Products of disjoint uniform equal-bit pairs, with a uniform singleton if required, attain equality. Their factors $`1+z_i z_j`$ and $`1+z_k`$ have the required stability.

In particular, a supplied real matrix $L$ with positive semidefinite symmetric part gives this result for the weights $`a_S=\det L[S]`$. Each principal determinant is nonnegative by pairing conjugate eigenvalues and using nonnegativity of every real eigenvalue. The polynomial is $`\det(I+\mathop{\mathrm{diag}}\nolimits(z)L)`$. When every $`z_i`$ is in the open right half-plane, $`\mathop{\mathrm{diag}}\nolimits(1/z_i)+L`$ has positive definite Hermitian part and is invertible, proving stability directly. A binary terminal law falls in this class if those real principal minors equal its integer zero/one support indicators; an explicit skew-symmetric principally unimodular lift, or the project's supplied detector of the form $`K+tt^\top`$, gives examples. Deng and Zhang's 19 November 2026 v1 preprint, Theorem 1 and Corollary 14, extends this implication to symmetric binary tables admitting *any* exact real principal-minor detector. The explicit accretive-matrix argument and the stable-polynomial bound require no preprint premise. [Project detector construction](symmetric-rank-one-detectors.md) · [Deng and Zhang](https://arxiv.org/abs/2611.25715v1) · [Real nonsymmetric determinantal laws](https://arxiv.org/abs/1905.12962)

The seven-site example has no principally unimodular signing of its bordered parity lift. For $`t=\mathop{\mathrm{diag}}\nolimits(A)`$, the alternating binary lift has upper block $`A+tt^\top`$ and final column $t$. Its graph is connected with 8 vertices and 17 edges. Diagonal sign switches normalize a spanning tree; only $`2^{17-7}=1024`$ skew signings remain. Direct integral Pfaffian expansion gives a principal Pfaffian of magnitude greater than one for each. Under the same preprint's Theorem 1 this excludes any exact real detector. The same preprint leaves the general converse from stability to existence of a detector open. Here stability can be decided directly. In the ordinary feasible-set polynomial set $`z_1,\ldots,z_5=-i`$ and $`z_6=0`$ in zero-based order. The resulting polynomial is $`(-4+2i)+(2+2i)z_0`$ and has root $`z_0=(1-3i)/2`$. Adding a sufficiently small positive real $`\varepsilon`$ to each of the six fixed variables changes the root continuously, since its denominator is nonzero. All seven real parts are then strictly positive. This proves the polynomial is nonstable even though its ordinary unweighted projected endpoint probabilities remain small. [Exact enumeration](../experiments/complementary_minors_after_summing_private_sites.py)

## What this decides about the sampler

For polynomial mixtures of such stable components, the earlier repeated-XOR proof now works on the *projected* physical-site marginal, even if each component first sums over linearly many or more private bits. After differencing $j$ underlying path bits the physical distance is $24j$. Two codewords of component mass at least $`2^{-3k/2}`$ must have $`j\le k/8`$. Deleting the covered Hamming balls leaves almost all of the clean $2^k$ path words and proposal mass at most $`2^{-k/2}`$. With the same fixed-strength clean-sector lower bound the full physical relative second moment exceeds $`2^{0.49k}/64`$ for all sufficiently large $k$. The target clean marginal has an exact sampler by drawing the $k$ path differences and writing their copies.

The counterexample retires the proposed complementary-cut frequency bound. The later three-site affinity theorem proves exponential full physical variance for ordinary marginals of all product-weighted binary symmetric terminal laws, including nonstable components coupled across the repeated blocks. The optimal two-endpoint distance exponent remains open. The small control evaluates all 128 binary minors, the Gaussian-integer root certificate, all normalized lift signings and 984 exact projected endpoint comparisons for real accretive laws. [Full variance theorem](sampler-counterexamples.md#three-copies-obstruct-every-positive-projected-terminal-law)

## Which endpoint exponent suffices on the full ring?

On the connected 24-copy XOR path, write $c(x)$ for the physical output bits repeating each of the $k$ logical differences in $x$ exactly 24 times. The clean output law is uniform on these $2^k$ words. Its mass in the full fixed-strength target is at least $`\alpha=[4(1+u)^{1656k}]^{-1}`$, where $`u\le 2^{-95}`$. Put $`\eta=3312\log_2(1+u)<2^{-82}`$. [Weight comparison](product-weights-on-repeated-terminal-witnesses.md#transfer-to-the-full-positive-spin-law)

**Sufficient exponent.** Suppose the output marginal of the proposal is a mixture of $R$ laws $`q_i`$. It suffices that each component satisfies
```math
 \sqrt{q_i(c(x))q_i(c(y))}\le 2^{-24\gamma d_H(x,y)}
 \qquad\text{with}\qquad 24\gamma>1+\eta .
```
In particular, $`\gamma=1/20`$ suffices. The previous $1/8$ research target can be relaxed. The estimate is a sufficient test for arbitrary component laws. Establishing it for unrestricted positive nonstable terminal marginals remains open.

Choose $`1+\eta\lt a<24\gamma`$ and put $`\delta=1-a/(24\gamma)`$. For each component take the set $`A_i`$ of logical words with $`q_i(c(x))\ge 2^{-ak}`$. Its diameter is at most $`(1-\delta)k`$. Only the endpoint inequality for pairs farther apart than this diameter bound is needed.

For any nonempty $A$ of that diameter, $A$ and its bitwise complement translate $`\bar A=\{\mathbf1\oplus y:y\in A\}`$ have Hamming separation at least $`\delta k`$. For a uniform cube point $X$, $`f(X)=d_H(X,A)`$ changes by at most one per bit. Its tails at distance $s$ from its mean are each at most $`\exp(-2s^2/k)`$. To see this, reveal the independent fair bits in order. The two conditional means at each revelation differ by at most one. The centered increment has conditional exponential moment at most $`\cosh(\lambda/2)\le e^{\lambda^2/8}`$. Multiply these bounds and optimize in $`\lambda`$. If the mean of $f$ is at least $`\delta k/2`$, use the lower tail on $A$. Otherwise use the upper tail on $`\bar A`$. The two sets have the same size, giving $`|A|/2^k\le e^{-\delta^2 k/2}`$.

Let $G$ be the physical event that the observed outputs equal $c(x)$ with $x$ outside all the $`A_i`$. Its full target probability is at least $`\alpha(1-R e^{-\delta^2 k/2})_+`$. Each component gives $G$ mass at most $`2^{-(a-1)k}`$. Cauchy–Schwarz on this event gives the full relative second moment
```math
 C(\pi,Q)\ \ge\ \frac{2^{(a-1-\eta)k}}{16}
       (1-R e^{-\delta^2 k/2})_+^2 .
```
For $`\gamma=1/20`$ take $a=11/10$. Then $`\delta=1/12`$ and the discarded clean fraction is at most $`R e^{-k/288}`$. Any polynomial number of components gives exponential growth.

Two boundary cases locate the remaining test. The uniform clean code law itself satisfies the endpoint inequality at $`\gamma=1/24`$, since $`d_H(x,y)\le k`$. Thus this exponent alone cannot force loss of clean mass. Also, splitting that uniform law according to the first logical bit makes every exact antipodal product zero in each of just two components. Their equal mixture still gives the entire clean law. Controlling a range of near-antipodal pairs matters. These controls concern the clean code and make no assertion that a terminal presentation exists or that the full thermal law has a low-variance proposal.
