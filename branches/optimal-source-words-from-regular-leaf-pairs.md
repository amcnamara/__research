# How a pair of private leaves measures the optimum native loss

The [two-leaf agreement test](decoding-regular-cuts-from-private-leaves.md#two-leaves-around-a-uniformly-chosen-vertex-distinguish-the-gap) estimates the optimal violation fraction on arbitrary signed NAE sources, including intermediate values. Write $`v_*=\min_s V(s)/m`$. Already on the fixed-degree logarithmic-girth graph the mean product $p$ of its two private signs satisfies
```math
 \left|p-\beta_0-b v_*\right|\le
              3\eta+b\left(4\eta+\frac{n}{4TKm}\right).
```
Here $n$ counts source variables, and the graph constants and the named-site bound $`\eta`$ are as in the two-leaf proof. To see this use the [comparison of exact majority-sector masses](collective-moves-on-regular-source-sectors.md#comparing-the-exact-weights-of-any-two-majority-sectors) with an optimizing phase $`s_*`$. Its error in base-two logarithm is at most $`16\eta TKm`$ for any other phase. The entropy of the majority vector is at most $n$ bits, and its log partition sum is at least $`\log_2 Z_{s_*}`$. Hence $`4TK(\mathbb E V-V_*)\le16\eta TKm+n`$. The wedge mean differs from $`\beta_0+b\,\mathbb E V/m`$ by at most $`3\eta`$. This exposes the native objective measured by the anonymous observable on every signing.

## A logarithmic-degree version recovers the exact optimum

For every fixed $`c>0`$ a deterministic polynomial-time lift to a **simple regular graph of degree $`O(\log(m+2))`$** has the following property. Its true uniform perfect-word law is within $`(m+2)^{-c}`$ in total variation of the following explicit target: draw a uniform native *minimum-loss* sign word, synchronize every data fiber to it, then generate all private leaves independently from their exact conditionals. Both directions of this sampling equivalence preserve this accuracy by a computable map: use synchronization and completion in one direction and fiber-majority projection in the other. Here the target includes all minimizers with equal weight. Short cycles are allowed in this version.

Use the original proper bounded-occurrence source and the base compiler with fixed $W$ a sufficiently large common multiple of the possible occurrence counts. Make $K$ a power of two of order $(m+2)^2$ with an adjustable fixed prefactor. On every logical edge occurrence place a bipartite batch of degree $`T=\lceil C\log_2(K+2)\rceil`$ between its two $K$-vertex clouds. All batches have centered normalized singular norm at most $1/2$ and preserve simplicity, including between the same pair of clouds. Here is a deterministic construction.

Identify cloud coordinates with $`\mathbb F_2^{\log_2 K}`$. Each chosen offset matches a site to its translate in the other cloud. Process the batches on any given pair of clouds successively, forbidding previously used offsets there. The number of previous batches is bounded by the fixed base degree. As a starting experiment, select $T$ independent uniform offsets with replacement. Count as bad events repeated offsets, offsets in the forbidden set, and any nonconstant character whose sum on the offsets has absolute value greater than $T/2$. The expected total number of such events is bounded by
```math
       {T\choose2}/K+O(WT^2/K)+2(K-1)\exp(-T/8).
```
Choose $C$ and the minimum $K$ so this is strictly less than one. Fix the offsets one at a time by minimizing the conditional expected count over the $K$ choices. The expectations for collision pairs and forbidden offsets are immediate. For each character sum the remaining character signs are independent fair bits, so its two tails are finite binomial sums computable exactly. Thus the final integer count is zero in deterministic polynomial time. Fourier diagonalization on the finite group gives the normalized singular bound. The graph degree is $(W+2)T$ and its size is polynomial. This construction uses the spectral hypotheses of the majority-energy proof without needing the fixed-degree girth template.

Set $N=6mK$ and $`\mathcal B=T(W/4-2)>0`$. For every majority phase $s$ its synchronized word contributes $`2^{k(t_s)}`$, with $`k(t_s)=AM-4TKV(s)`$. All the words of that phase with $j$ defects individually weigh at most $`2^{k(t_s)-\mathcal B j}`$. Summing subsets gives
```math
       1\le Z_s/2^{k(t_s)}\le (1+2^{-\mathcal B})^N .
```
Therefore all nonsynchronized mass relative to all synchronized mass is at most $`(1+2^{-\mathcal B})^N-1`$. Among synchronized words, nonoptimal mass divided by optimal mass is at most $`2^{n-4TK}`$, since every nonoptimal word has at least one extra integer violation. Choose $C$ and the fixed template-size floor so the sum of these two errors is at most $`(m+2)^{-c}`$. This is possible since $`n\le3m`$, $N$ is polynomial in $m$ and $`\mathcal B`$ grows linearly with $T$. Conditioned on synchronized optimal data the native word is exactly uniform among optimizers, since all their completion counts are equal. Conditioning the private leaves as usual preserves the full total-variation estimate.

In particular, for any requested fixed inverse-polynomial tolerance in this construction, the anonymous wedge product mean differs from $`\beta_0+bv_*`$ by at most twice the total-variation tolerance. The known slope $b$ stays bounded away from zero at fixed $W$. Choose parameters making the error at most $b/(8m)$. A procedure estimating that same product mean to additive $b/(8m)$ on all outputs yields the integer optimum $`V_*`$ by subtracting $`\beta_0`$, multiplying by $m/b$, and rounding. The agreement probability carries the same information with its factor of two. These are accuracy and reduction statements. Computing this joint probability from the graph without a native optimization oracle remains open. [Finite controls](../experiments/optimal_source_words_from_regular_leaf_pairs.py)

## Logarithmic degree is necessary for the full synchronized law

There is a matching order-of-growth obstruction for this full-word approximation. On any graph with maximum data degree $D$, under $`\pi(x)\propto2^{k(x)}`$ each sign at a named vertex has conditional probability at least $`\alpha=1/(1+2^D)`$ given all other data. Flipping it changes at most $D$ edge contributions. The same bound holds given any subset of the other data by averaging.

Reveal one anchor data spin for each used source variable. Conditional on these $n$ spins, synchronization prescribes all other $N-n$ data values. Successively exposing them shows that the probability of synchronization is at most $`(1-\alpha)^{N-n}`$, regardless of the native constraints or of how the source phases are distributed. Any law supported on synchronized lifts therefore has total variation distance at least $`1-(1-\alpha)^{N-n}`$ from the true law. In particular, distance at most $`\varepsilon<1`$ requires
```math
            1+2^D\ \ge\ (N-n)/[-\log(1-\varepsilon)]
```
with natural logarithm. Fixed positive overlap already needs degree at least $`\log_2(N-n)-O(1)`$. The growing-degree construction attains this order for inverse-polynomial error since $N$ is polynomial in $m$. This necessity is for the full synchronized lift, allowing arbitrary conditionals on the private leaves. Fiber-majority projection or a scalar measurement can retain information even when that full-word overlap vanishes.

## An exact full sampler from an evaluable optimum-word generator

Suppose the number $L$ of optimum native sign words and the optimum value are known, and an exact uniform optimum-word generator is available. The logarithmic-degree construction then admits **exact** full physical sampling with a constant expected number of trials. This hypothesis holds on the [zero-allowance logarithmic-dimensional sources](finding-small-spectral-subspaces-for-nae.md#listing-every-exact-solution-at-zero-allowance) with at least one perfect word, even with unknown stiff blocks. The exact native list computed there provides both $L$ and the generator. Global linear growth of the loss with distance from one reference is unnecessary here.

With probability one half propose a uniform optimizing word and otherwise a uniform native word $s$. Its probability $q(s)$ is evaluable using the optimum value and $L$. As data propose the synchronized lift with independently flipped sites $D$, each with odds $`r=2^{-\lfloor\mathcal B\rfloor}`$. Reject if the resulting majority vector differs from $s$. This gives every data word a unique accepted chart. Before rejection its proposal atom in that chart is $`Q(s,D)=q(s)r^{|D|}/(1+r)^N`$.

Write $`k_*`$ for the best synchronized cut count. In a consistent chart the unnormalized target mass is at most $`2^{k(t_s)}r^{|D|}`$. For an optimal $s$, $`2^{k(t_s)}/q(s)\le2L\,2^{k_*}`$. For every other $s$ it is at most $`2^{n+1-4TK}2^{k_*}\le2L\,2^{k_*}`$. Thus one may use the known envelope
```math
                      A=2L\,2^{k_*}(1+r)^N .
```
Accept a consistent proposal with its exact rational probability $`2^{k(x)}/(A Q(s,D))`$. The target partition sum is at least $`L2^{k_*}`$, so a trial succeeds with probability at least $`[2(1+r)^N]^{-1}`$, bounded below by a constant at the chosen parameters. Refreshing the leaves gives the exact full law, with every nonoptimal sector represented. All rational weights have polynomial bit length. This separates the work of generating the native optima from the cost of including the rare nonsynchronized and nonoptimal configurations exactly.
