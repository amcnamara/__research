# The independent retention game at every polynomial witness bound

Use the [finite game](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#the-finite-independent-retention-game) on **all** counts from $1$ to $M$. Let $`f(0)=0`$ and for $`j\ge1`$ take $`f(j)={\bf1}_{j=1}`$ for isolation or $`f(j)=2^{1-j}`$ for forcing. Write
```math
 F_k(p)=\mathbb E f(\mathrm{Bin}(k,p)),\qquad\space
 V_M=\max_\lambda\min_{1\le k\le M}\mathbb E_{p\sim\lambda}F_k(p)
```
where $`\lambda`$ ranges over laws on $`[0,1]`$. Each score has its own game.

**Description length.** Let $`M=\lfloor L^\alpha\rfloor`$ for the circuit's bit length $L$ and fixed rational $`\alpha\gt0`$. Suppose a randomized polynomial-size circuit can read the entire input circuit, use advice depending on length and specify a retention predicate on its original input bits. Use one common seed to evaluate the predicate on every tested word. Score a singleton retained solution, or a nonempty retained set forcing a fresh uniform parity of the [odd-power code](one-witness-from-the-average-over-forced-histories.md#one-activated-input). Draw that mask after the predicate is fixed.

For any fixed $`0\lt c\lt1/2`$, a guarantee of at least $`V_M+L^{-c}`$ on every circuit with one through $M$ solutions at every sufficiently large length implies $`\mathrm{NP}\subseteq\mathrm{P/poly}`$. On the other side a **uniform** polynomial-time sampler using only the public sizes achieves $`V_M-L^{-a}`$ for every fixed positive rational $a$. Neither implication supplies a predictor of a forced value.

For $`\alpha\lt1`$ the [short-description construction](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#short-descriptions-for-length) at `c94d04572` already allows every fixed $`c\gt0`$ and arbitrary allowed subsets of the counts. The [arity comparison](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#a-single-shared-register-for-arity) also handles arbitrary polynomial bounds in the number of input bits. It can put one source per tag in the description. Here the number of tags exceeds the description length. For $`\alpha\ge1`$ the argument needs a guarantee at **every count in the interval**. It need not produce a specified large count exactly. There is no affine promise.

[Ben Daniel v1, Theorem 1.2](https://arxiv.org/pdf/2609.29302v1#page=2) and [Dell et al., Theorem 4.4](https://pages.cs.wisc.edu/~dieter/Papers/isolation-full.pdf#page=33) give the earlier inverse-logarithmic and black-box comparisons. Grant these and [the finite harmonic check](pruning-at-the-finite-harmonic-price-of-a-witness-set.md). The remaining issue is to compare an arbitrary subset chosen **after** exposing all maps with independent retention. A search under radio contention, Poisson point process approximation and size-biased couplings led to [Pianoforte and Turin v2, Theorem 1.1, (1.1)–(1.2)](https://arxiv.org/pdf/2105.01599v2#page=2). Its bound charges disagreements on preceding coordinates. This avoids conditioning on a rare exact population. I use that theorem below, with zero residual in (1.1).

## One graph before either experiment

Take $`\alpha\ge1`$ and fixed rational exponents $`c\lt b\lt\theta\lt1/2`$. At unique source length $`\ell`$ use $`P=\ell^s`$ for a fixed integer $s$ with $`1/s+2\theta\lt1`$. Choose a padded length $`P\le L\le2P`$. Set
```math
 R=\lceil P^b\rceil,\quad q=2^{\lceil\theta\log_2 P\rceil},\quad\space
 d=\lceil(2\alpha+3)\log_2(2P)\rceil,\quad U=2^d.
```
Plan the graph with these parameters before the final length is known. There are $U$ possible tags, the $d$-bit vectors. Each row $i$ has a published map $`A_i`$ from tags to its slots. The all-positive circuit requires $`E_{i,A_i(x)}(w_i)=1`$ on each row, with tag $x$ and one shared $`\ell`$-bit witness register $`w_i`$ per row. The slots are independent unique YES circuits from an arbitrary distribution. Give every slot the same padded layout, even after replacing it by a NO source. There is one full word per tag.

Include **both** collections of rows before sampling the requested count.

* For the small counts use the parent's separating construction. Take $`J=\lceil d+3\log_2(2P)\rceil`$ independent random linear maps to $`Q=2^{\lceil\log_2(2R)\rceil}`$ slots each.
* For the larger counts take $`H=\lceil 2q\ln U\rceil`$ independent maps, each with $q$ slots. For a fixed even integer $t$ with $`t(1/2-b)\gt c`$ use $t$-wise independent uniform outputs. For instance, evaluate an independent uniform polynomial of degree below $t$ in the field of $U$ elements and project to the required binary coordinates. The Vandermonde matrix at any $t$ distinct tags has full rank. Binary polynomial arithmetic for each map needs only polynomially many gates in $`\log P`$. The field presentation may be fixed as advice.

The number of slots is $`JQ+Hq=O((R+q^2)\log P)`$. The total bit cost, including all slot descriptions, wires, selection logic and shared-register tests, is at most $`\ell(R+q^2)\,\mathrm{polylog}\, P=o(P)`$ before padding. Thus a common layout and length exist. The arity $`d+(J+H)\ell`$ is at least a fixed positive power of $L$. The usual code order growing as the square of log arity makes the error in using $f$ instead of the actual forcing fraction smaller than every inverse polynomial. Indeed any at most twice the order many distinct tags of full words are linearly independent, and beyond that size the probability is bounded by its value at that cutoff. The graph with all slots positive is outside the count promise. The transformation still defines a predicate there, with no accuracy requirement.

Expose this entire graph and fix the transformation's coins. Write $T$ for the corresponding arbitrary retained set of tags and $`p=|T|/U`$. The [finite dual distribution](how-well-can-an-arbitrary-filter-separate-two-witnesses.md#the-finite-independent-retention-game) on $`k\in\{1,\ldots,M\}`$ satisfies $`\mathbb E_k F_k(p)\le V_M`$ at every $p$. Sample $k$ independently. The same $T$ is used at **all** these choices.

## What survives at the end

For $`k\le R`$ choose a uniform $k$-subset of tags independently of the exposed graph. Use that set as the test region. In the first collection mark every slot outside the corresponding image of the region. An outsider survives in a given row with probability at most $`k/Q\le1/2`$ over the map, so the chance that any survive is at most $`U2^{-J}`$. This is an average over maps for a fixed region. On the initial graph, the retained count in this region differs in total variation from $`\mathrm{Bin}(k,p)`$ by at most $`\binom k2/U`$, coupling samples with and without replacement. This comparison is unconditional on success in removing outsiders.

For $`k\gt R`$ choose the first $h$ with
```math
 a=(1-1/q)^h,\qquad \mu=Ua\le(1-1/R)k .
```
There is such an $`h\le H`$, and $`\mu\ge(1-1/q)(1-1/R)k`$. In each of the first $h$ rows of the second collection mark one independent uniform slot. The region consists of tags using none of those slots. No other slot changes.

For this full region average over both maps and marked slots. The survivor indicators are $t$-wise independent, even conditional on the slot choices alone. If $X$ is the size, $`\Pr(X=0)\le1/\mu=O(1/R)`$. Also
```math
 \mathbb E(X-\mu)^t=O_t(\mu^{t/2}),\qquad\space
 \Pr(X\gt M)=O_t\left((R^2/M)^{t/2}\right)=o(P^{-c}).
```
To see the moment estimate, expand in centered indicators. Each index must occur at least twice, and a fixed index of multiplicity at least two costs at most its survival probability. Sum over at most $`t/2`$ distinct indices. For the tail use $`M-\mu\ge M/R`$, $`M\ge P`$ and the choice of $t$. No such independence is assumed for the observer's subset.

## Reroll only hits on one prescribed tag

Except with probability $`o(P^{-c})`$ over maps, every two distinct tags have at most $`C\ln U`$ equal map values across all $H$ rows of the second collection. For each fixed pair this count is binomial of mean at most $`2\ln U+1`$. Exponential Markov with parameter one and a union bound over fewer than $`U^2`$ pairs suffice with $`C=20`$. Fix any such maps. Every subset below may depend on them.

To condition on tag $x$ surviving the $h$ rows, whenever its slot is marked redraw from the other $`q-1`$ slots. This gives the exact conditional law independently row by row. For $`y\ne x`$ with $l$ collisions in these rows put $`a'`$ for its new survival probability and $j$ for the probability it survives both times. Then
```math
 j=a\left(1-\frac1{(q-1)^2}\right)^{h-l}\space
   =a'(1-1/q)^l .
```
Given original survival of $y$, loss takes an initial hit on $x$ and a redraw hitting $y$ in a differing row. Conversely a new survivor could have been dead originally only on an equal row. There the unconditioned draw hits with probability $`1/q`$ independently of the automatic new survival. As $`l/q\le1/2`$ eventually, $`a'\le2a`$ and
```math
 a+a'-2j\le a\left(\frac h{(q-1)^2}+\frac{2l}q\right)\space
 \le a\kappa,\qquad \kappa=O(\ln U/q). \qquad (1)
```
[Lean](../lean/ResamplingOneExposedHit.lean) checks this disagreement inequality given the two joint identities.

Apply Pianoforte and Turin to the vector of survival indicators on an arbitrary subset of size $m$. Each coordinate has mean $a$. In their notation take $`Z^{(i)}`$ to be the new prefix through coordinate $i$ minus the old prefix and minus the $i$th unit vector, conditioning that tag to survive by this redraw. Adding back the unit vector gives precisely the size-biased prefix since the coordinate is binary. Thus the residual terms vanish. The expected absolute last-coordinate correction is $a$, and each earlier correction has mean absolute value at most $`a\kappa`$. Their Wasserstein estimate dominates total variation on integer vectors. Summing and then passing to the total count gives distance from $`\mathrm{Poi}(\lambda)`$, $`\lambda=ma`$, at most
```math
 ma^2+m(m-1)a^2\kappa\le \lambda a+\kappa\lambda^2 . \qquad (2)
```
Only the independent slot choices remain random here. In particular no averaging over $T$ was used.

## Why only logarithmic means need approximation

On $T$ write $`z=kp`$ and $`\lambda=\mu p`$. When $`\lambda\le B=10\ln P`$, (2) is $`o(P^{-c})`$ since $`a\le M/U`$ and $`\theta\gt c`$. Coupling Poisson variables of the two means costs at most $`z-\lambda=O(B/R)`$. The binomial law with parameters $`k,p`$ differs from $`\mathrm{Poi}(z)`$ by at most $`kp^2=z^2/k=O(B^2/R)`$, by coupling each Bernoulli trial to an independent Poisson with mean $p$ and summing. All these errors are $`o(P^{-c})`$.

Otherwise choose a subcollection of $T$ with mean $`\lambda_0`$ between $B$ and $`B+a`$, using no knowledge of the marked slots. If its surviving count is $Y$, a singleton in the whole test requires $`Y\le1`$. The forcing proxy on the whole test is at most $`2^{1-Y}`$ even when $`Y=0`$. At a Poisson law the corresponding bounds on expectations are
```math
 (1+\lambda_0)\exp(-\lambda_0),\qquad 2\exp(-\lambda_0/2).
```
Both are $`o(P^{-c})`$, and (2) on the subcollection adds at most twice its variation bound. Thus the initial regional score is at most $`F_k(p)+o(P^{-c})`$ for every $k$. We only needed an upper bound when the mean was large.

## Testing without a witness in the challenged slot

Average the initial bound over the dual distribution and charge the exceptional maps at unit cost. The result is at most $`V_M+o(P^{-c})`$. Now replace all marked slots by independent NO sources from any fixed negative distribution. The last graph has exactly the test region as its solutions except for possible extra small-case outsiders. Together with empty and excessive sizes the failure probability is $`o(P^{-c})`$. The final regional score is therefore at least $`V_M+L^{-c}-o(P^{-c})`$ if the stated transformation exists.

Retain exactly this region in evaluating every intermediate predicate. Replace one slot at a time in fixed order with idle steps on unmarked slots. Every regional tag uses **only unmarked slots**, so its whole raw input is computed from the same unmodified witnesses in all comparisons. At an inactive source the shared register can be nonzero. Evaluate that source on the known register and recompute gate values whenever needed. In particular no witness for a marked slot is requested. On average some step gains at least the total gap divided by $`JQ+Hq`$. Fix all remaining data, including other sources, maps, positions, coins and a possible forcing mask, by averaging. These data are independent of the fresh YES or NO source at the prescribed slot. A positive step necessarily changes it.

The resulting Boolean test enumerates at most $U$ tags, costing polynomial size in $`\ell`$ including the untouched witnesses, the pruner and all predicate evaluations. The gap is inverse polynomial uniformly over the two source laws. Now [minimax on pairs, sampling and the unique-source transfer](testing-an-arbitrary-isolator-on-one-shared-register-per-table.md#charging-the-full-output-circuit) give the implication. Sampling the dual distribution efficiently was never required.

## Uniform lower comparison

Fix an inverse-polynomial tolerance $`\epsilon`$. A dyadic grid of mesh at most $`\epsilon/(8M)`$ changes any $`F_k`$ by at most $`\epsilon/8`$ under rounding, by coupling the $k$ Bernoulli trials. Write $v$ for the grid value. Initially weight all counts by one. Choose a grid probability maximizing the current weighted sum of payoffs and for each count $k$ multiply its weight by $`1-\eta F_k(p)`$, with dyadic $`\epsilon/16\le\eta\le\epsilon/8`$. Repeat for a power of two $`D\ge 8\ln(2M)/(\epsilon\eta)`$ within a factor two of that threshold.

The total weight at the end is at most $`M\exp(-D\eta v)`$ because every round achieves weighted average at least $v$. Each final weight is at least $`\exp(-(\eta+\eta^2)\sum F_k(p))`$ by the elementary logarithm bound for $`0\le\eta\le1/2`$. Thus a uniform round gives each count expected score at least $`v-\eta-\ln M/(\eta D)`$. Exact rational payoffs and updates have bit lengths polynomial in $`M,1/\epsilon`$. For each public size this algorithm computes the distribution without advice.

Use an independent random linear fingerprint to a power of two at least $`8M^2/\epsilon`$, with a table of independent bits at the sampled grid bias. The collision loss on the fixed input set is at most $`\epsilon/8`$. The grid and the number of rounds use bounded fair bits, and a fresh mask is still drawn only after fixing this table. These choices suffice for error below $`\epsilon`$, with everyone charged for the full polynomial table. One can round the requested tolerance down to a dyadic within a factor two and use a bit-length upper bound in place of the logarithm in the round budget.

## Controls and limits

[Exact redraws](../experiments/resampling_hits_on_one_exposed_witness.py) use eight tags and all 256 choices of the retained set after the maps are exposed. At requested size three and at most three collisions per pair, the worst distance of the overlap law conditioned on size from that of a uniform three-subset falls from $`0.05833274`$ to $`0.00328481`$ at $`q=16`$ and $`256`$. Always merging a single input bit makes every odd population impossible. The proof avoids conditioning on exact size in the large-count experiment.

[One two-scale circuit](../experiments/learning_a_single_retention_law_for_every_population.py) gave 2,784 changed-slot probes, 576 nonzero unused reads and 765 changes to the returned count. At populations one through twelve, 256 rounds on a grid of denominator 64 give minimum singleton probability above $`0.2484`$ and forcing proxy $`0.34375`$. Every single fixed probability gives at most $`6/25`$ and $`1/3`$, respectively. Test count one at smaller probabilities. Above the first threshold use $`12p(1-p)^{11}`$, decreasing there, and above the second use $`2(1-p/2)^{12}`$. These are finite bounds, without an assertion that the short mixtures attain the exact optimum.

The new length argument leaves smaller inverse-polynomial margins unresolved for $`\alpha\ge1`$. The class implication remains nonuniform. It gives no unconditional class separation or uniform algorithm.
