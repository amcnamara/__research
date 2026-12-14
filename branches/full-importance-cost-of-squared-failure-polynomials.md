# Full importance cost of squared failure polynomials

For $n$ disjoint positive OR triples, the two native five-row printings are connected through their common anchor. Let $`I_i`$ record failure of the $`i`$th triple. Their base law $`\mu`$ under fair source bits is the product of Bernoulli variables with $p=1/8$. Consider mixtures of laws proportional to $`f(I)^2\mu(I)`$ with real polynomials of total degree at most $d$. The target is the full native law $`\pi`$ at $`t=2^{-256}`$ and the cost of a proposal $Q$ is $`C(\pi,Q)=\sum_w\pi(w)^2/Q(w)`$, infinite if it misses a target word.

There are two ways to complete the sample. Holding only the failure indicators fixed permits exact conditional generation with a cost determined by their marginal. Holding all three original source bits fixed incurs an additional exponential cost if satisfying triples were drawn uniformly. Both results apply on the same easy satisfiable inputs as the [strict verifier degree bound](the-polynomial-degree-needed-to-tilt-independent-clause-loss.md). At $n=1024$ its degree-32 proposal passes the verifier with probability above $0.99984$. Even with exact completion given the failures, every degree-32 mixture costs more than $`4.17\cdot10^{25}`$ on both native targets.

## The exact price of keeping a satisfying triple

Let $`H_i`$ be the [summed clause weights](sat-loss-at-five-row-private-junctions.md) for $i=0,1,2,3$ true literals, $`S=3H_1+3H_2+H_3`$, and put

```math
 q=\frac{H_0}{H_0+S},\qquad A=\frac{7(3H_1^2+3H_2^2+H_3^2)}{S^2}.
```

The target failure vector has product Bernoulli law $`\pi_q`$. Given failure, the source triple is fixed at zero. Given success, each of its seven words $x$ has probability $`H_{|x|}/S`$. Fixing the common anchor leaves independent clause blocks and the weight of each is independent of the anchor. Thus a fair anchor and local conditional draws complete any source word exactly. Conditioning also shows that exact completion given the failure vector attains the minimum full cost for its given law $`Q_I`$, namely $`C(\pi_q,Q_I)`$.

If the original source bits are drawn by $f(I)^2$ reweighting of the fair law, their conditional law at success is uniform on the seven words. Even after optimal completion of every auxiliary, the exact cost is

```math
 \sum_y\frac{\pi_q(y)^2 A^{n-|y|}}{Q_I(y)}
 = \big(q+(1-q)\sqrt A\big)^{2n}\,C(\pi_{\tilde q},Q_I),
 \qquad \tilde q=\frac{q}{q+(1-q)\sqrt A}.
```

Indeed $A$ is the one-clause conditional second moment against the uniform satisfying-word proposal. Multiplication at independent target clauses and completing the square give the displayed identity. The prefactor alone is the **sharp unrestricted minimum**, attained by the independent law $`Q_I=\pi_{\tilde q}`$. Its square-root density is an allowed polynomial at degree $n$. At the native penalty the exponential base is $`1.4352440682\ldots`$ bare and $`1.5984417930\ldots`$ decorated. The failure probabilities are approximately $`2.3163\cdot10^{-78}`$ and $`1.7882\cdot10^{-78}`$ respectively. This is a limitation even for an unbounded mixture if the uniform satisfying words are retained.

## Exact maximum probability of one count

Write $`A_k`$ for the largest probability of $`\sum I_i=k`$ at degree $d$. The Rayleigh quotient for the orthogonal compression of multiplication by this layer indicator attains $`A_k`$. Its top eigenspace is invariant under all permutations. A maximizing vector invariant under all transpositions is radial, meaning that it depends only on the count. If a top vector is changed by a transposition $(a,b)$, subtract its permuted copy. The difference is still a nonzero top eigenvector, antisymmetric in that pair. Its multilinear form is exactly $`(I_a-I_b)g(I_{\rm rest})`$, where $`\deg g\le d-1`$. The squared contrast forces exactly one failure on the pair, with normalizing factor $2p(1-p)$. The quotient is the corresponding layer quotient on $n-2$ bits, at $k-1$. Conversely every such contrast and every radial polynomial is admissible. Recursing reduces the full optimum to radial problems after removing $h$ disjoint pairs. In particular on two bits, $`I_1-I_2`$ hits layer one surely at degree one, while the best radial probability is $25/32$.

For each $`0\le h\le\min(d,k,n-k)`$ set $m=n-2h$, $s=k-h$, $`\ell=\min(d-h,m)`$. Under the remaining $m$ fair-source failure bits the orthogonal radial basis has evaluations and norms
```math
 E_j(s)=[z^j](1-7z)^s(1+z)^{m-s},\qquad N_j=\binom mj 7^j.
```
Let $`B_m(s)=\binom ms 7^{m-s}/8^m`$. Cauchy–Schwarz on radial coefficients gives
```math
 A_k=\max_h B_m(s)\sum_{j=0}^\ell E_j(s)^2/N_j.
```
Choosing coefficients $`E_j(s)/N_j`$ attains the bound in the indicated sector. This is the Christoffel variational principle applied after the pair reductions. Uniformly permuting the maximizing squared law makes words uniform within each count and preserves its layer masses. This permutation is sampled implicitly. It can have more than polynomially many possible values. The formula therefore concerns unrestricted mixtures with efficient draws, including all individual labeled squares in its upper bound on hit probability. [Christoffel variational principle, Theorem 9.2](https://web.ma.utexas.edu/mp_arc/c/08/08-107.pdf) · [Exact rational layer calculation](../experiments/failure_layer_polynomial_kernels.py)

For example $`A_0=\Pr(\mathop{\mathrm{Bin}}\nolimits(n,1/8)\le d)`$ since $`E_j(0)=\binom nj`$. The target has mass $(1-q)^n$ at zero failures. Thus $`C\ge(1-q)^{2n}/A_0`$ even with optimal full conditional completion. This one layer gives the $1024$-clause comparison above. At $n=256,d=2$ it gives more than $`9.96\cdot10^{11}`$ even though degree two already beats the verifier in mean.

## A polynomial-time finite test for full cost

For any exchangeable target on failure bits, write $`P_k`$ for its count law. Put
```math
 B=\max\left(1,\sum_{k=0}^n P_k^2/A_k\right).
```
Each proposed count has probability at most $`A_k`$ in any mixture. Aggregating the full cost on each layer by Cauchy–Schwarz proves $`C\ge B`$. To attain a cost at most $(n+1)B$, choose $k$ uniformly from $`0,\ldots,n`$, draw the corresponding maximizing kernel, and permute its labels uniformly. Its count probability at $k$ is at least $`A_k/(n+1)`$. All words in a layer have equal probability, so the reverse moment equals the sum of the count ratios. This handles all rare layers, including zero and $n$. For the rational native count law the sums and mixture scores take deterministic polynomial bit time, and exact draws take expected polynomial bit time with fair random bits. For fixed $p$ the binomial coefficients and basis values have linear bit length per entry, the common denominators for each kernel have polynomial bit length, and only polynomially many kernels are combined.

It follows that along **any** degree sequence the unrestricted mixture optimum has polynomial full cost with exact failure-conditional completion if and only if the explicit sequence $B$ is polynomial. At fixed $n$ the procedure gives certified lower and upper costs. The multiplicative factor $n+1$ leaves open a bounded-cost versus polynomial-cost distinction. For the thermal product law a fixed degree fraction above the critical value gives a sampler whose moment converges exponentially to one. [Critical degree formula](the-critical-degree-for-full-failure-law-importance-sampling.md) · [Elementary bounds at the native parameters](degree-bounds-for-the-full-cold-failure-law.md)

The executable samples a count, its uniform failed subset, and the true satisfying words or the uniform ones according to the completion requested. It then draws the common anchor, three retained differences, the private bits on each packet, optional NAE bits and the closing pads from their literal conditional laws. [Full cost and native draw](../experiments/thermal_failure_layer_cost.py) · [Full labeled matrices and literal physical controls](../experiments/check_thermal_failure_layer_cost.py)

These are bounds on specified proposals on satisfiable independent triples. A direct verified source word and an exact full native sampler already exist for this family. The general five-row gap promise and the conditional P versus NP objective remain open.
