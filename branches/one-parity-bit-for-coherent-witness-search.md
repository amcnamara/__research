# Recovering a satisfying word with one shared parity bit

For the [native SAT search characterization](native-witness-search-with-one-coherent-sample.md), the complete word can be read with **a single layer of Hadamards and no Boolean decoding of the measured bits**. Assuming SAT is in SZK, a deterministic polynomial-time classical constructor prints a sampler with an $N$-bit register $s$, one check bit $R$, and data. The ideal positive-amplitude state of that sampler reveals a satisfying native word on measuring $s$ after the layer, with inverse-polynomial probability on every YES. The constructor can equally well target an exact satisfying assignment of the original SAT formula. Conversely, the [entropy upper bound](affinity-from-conditional-entropy.md) and the constant-arity gap verification imply SAT belongs to SZK given such ideal-state descriptions on every native YES. Neither direction presupposes a quantum algorithm to erase the sampler's coins.

## Two polarized probes per position

Use one affine isolation hash as in the [preceding construction](native-witness-search-with-one-coherent-sample.md#from-szk-to-a-single-ideal-sample-carrying-a-native-word). On a YES with $N$ word bits it isolates a unique exact word $w$ with probability $`\Omega(1/(N+1))`$. For each $i$ use the two NP queries asking whether an exact surviving native word has bit zero or bit one, respectively. From SAT in SZK, a false query has two sampler laws at total variation distance at most $a$; a true query has distance at least $1-a$. Take $`a\le1/(128N)`$. Call the zero-query pair $`P_{i,0},P_{i,1}`$ and the one-query pair $`Q_{i,0},Q_{i,1}`$. With isolation, exactly one of these pairs is far for each position. Both use ordinary positive probabilities. [Statistical Difference completeness and polarization](https://www.cs.ucla.edu/~sahai/work/web/2003%20Publications/J.ACM2003.pdf)

The classical circuit prints its hash. It draws independent fair $`s,r\in\{0,1\}^N`$. At each position it independently samples
```math
              Y_i\sim P_{i,r_i},\qquad Z_i\sim Q_{i,r_i+s_i}.
```
It outputs the hash, $s$, all $`Y_i,Z_i`$, and the **single** bit $`R=\sum_i r_i\pmod2`$. The private string $r$ and the individual sampler coins are omitted. Drawing this joint distribution is efficient under the hypothesis, whether or not isolation succeeded.

First suppose each close pair is identical and each far pair disjoint. Fix an isolating hash. At a zero bit of $w$, the public $`Y_i`$ identifies $`r_i`$, while the law of $`Z_i`$ is independent of $`r_i+s_i`$. At a one bit $`Z_i`$ identifies $`r_i+s_i`$, while $`Y_i`$ does not depend on $`r_i`$. After averaging the fair $`r_i`$, the full data $`z=(Y_i,Z_i)_i`$ have one law $D$ independent of $s$. For each $z$ in its support there is a bit $d(z)$ such that
```math
                       R=d(z)+w\cdot s.
```
No computation of $d(z)$ is required. On the ideal positive-amplitude state, conditional on $z$ the two small registers are exactly $`2^{-N/2}\sum_s|s,d(z)+w\cdot s\rangle`$. Hadamards on the $N+1$ small qubits give
```math
 \frac1{\sqrt2}\bigl(|0^N,0\rangle+(-1)^{d(z)}|w,1\rangle\bigr).
```
Measuring $s$ yields $w$ with probability at least $1/2$. The allowed dependence of the sign on $z$ has no effect. The circuit need not postselect the check bit. This uses the elementary Fourier readout of a hidden linear function. [Bernstein and Vazirani](https://doi.org/10.1137/S0097539796300921)

## Stability on the actual sampler

Replace a close pair by its common mixture. Under its fair input the change in total variation is at most $a/2$. For a far pair partition outputs by which input law has larger point mass, with deterministic tie breaking. The optimal labeling error for a fair input is $`(1-\mathrm{TV})/2\le a/2`$. Condition each input law on its correct part to get a pair with disjoint supports. Both parts have positive correct probability for the chosen $a$. Averaged over the fair input this changes its law by at most $a/2$. These replacements only analyze the actual classical sampler. They need no efficient likelihood comparison.

At a fixed isolated hash the full joint law including $s,r$ is thus at distance at most $Na$ from a perfect law by coupling each of the $2N$ draws. Marginalizing to the printed outputs preserves that bound. The positive square-root states have trace distance at most $`\sqrt{2Na}`$ because their inner product is at least $1-Na$. All measured probabilities change by at most $1/8$ with the chosen precision. The isolated word therefore appears with probability at least $3/8$ on each successful hash. The hash is a retained label, so ignoring it mixes the conditional success probabilities exactly. This proves the claimed inverse-polynomial unconditional probability. The upper direction only needs that exact words pass all native tests. It follows that SAT in SZK is **equivalent** to the existence of a polynomially constructible classical sampler whose positive square-root state and one Hadamard layer reveal an exact native word on every YES with inverse-polynomial probability.

## A classical decoder when data labels can be reused

In the perfect chart suppose the data law has collision probability $`c=\sum_z D(z)^2\ge1/\mathop{\mathrm{poly}}\nolimits(N)`$. Draw independent pairs of full classical samples at the same isolating hash, retaining those with identical data. Since $s$ is uniform independently of the data, each retained pair supplies a fair independent direction $s+s'$ and its correct bit $`R+R'=w\cdot(s+s')`$. With $N+3$ retained pairs, a union bound over nonzero kernel vectors gives failure probability at most $1/8$ for binary elimination. One may also group the data by a computable function if the orientation $d(z)$ is constant in each group. This criterion involves collision mass of the reusable labels, and permits individual word atoms of arbitrarily small mass.

For an actual law within total variation $b$ of the perfect chart, the pair law is within $2b$; an accepted pair is wrong with probability at most $2b/(c-2b)$ and the conditional pair law differs from its ideal counterpart by at most $4b/(c-2b)$. Taking $`b\ll c/(N+3)`$ preserves constant success across all the retained equations. A polynomial cap on pair draws and repetition over fresh hashes suffice when an inverse-polynomial collision bound holds on the successful hashes. One always verifies the returned word. In the constructed product charts the collision mass may be exponentially small; the Fourier readout has no collision requirement. Thus compressing these data into repeatable orientation-preserving labels on the complete image would have the stronger consequence SAT in RP. [Finite chart, perturbation and collision controls](../experiments/one_parity_bit_for_coherent_witness_search.py)
