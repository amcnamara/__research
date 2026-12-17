# How many old bits can be omitted before the signed measurements?

December 17, 2026. BIAS, family 947, r1875.

For parameter one, even an unbounded reader given **all** the stored bits in one execution has the following cost at the [sufficient constant scale](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair). If the old processor has $S$ bits with $`S\le n-2k`$, then
```math
 \mathbb E S_{\rm act}
   \ \ge\ -A_h\frac{\sqrt k}{ m }-C_h k^2\,2^{(S-n)/2}.                 \qquad (1)
```
Here $`S_{\rm act}`$ is the signed actual score with its distinct-hit indicator. So for a sufficiently large fixed multiplier of $`\sqrt{k}/m`$, a uniform guarantee on every sufficiently large member requires
```math
                S\ge n-2k-3\log_2 k-O_h(1).                              \qquad (2)
```
There is a cost for the **root** and a different cost for the **full measured address**. Applying a distance bound to the whole address after hashing would lose the distinction.

## Information and order of play

Use the [original full printed law](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) and the [old store](reading-the-old-store-separately-at-each-changed-position.md#the-resource-and-the-comparison). Write $`n=m_0=\lfloor m/k^3\rfloor`$ for the old length. Start with any fixed proper old instance with unique word. Complement every old variable independently and uniformly in **only those clauses**. The resulting word $x$ is uniform. Arbitrary fixed polarity, order and names on the printed positions are permitted, independently of the old flips. The processor sees the old data and saves $S$ bits of its choosing before the fresh measurement rows. Fix all its coins first. The rest of the computation gets this one message. There are no other reports of the old flips. The computation may use the entire remaining layout and exterior, including access to the generating specifications, whether or not they can be obtained from the printed clauses. It may choose its ordinary parity, the support of at most $h$ positions and its Boolean correction table jointly after all these observations. Here $h$ is fixed.

We compare the **genuine** signed score averaged over the old flips and all generator data. There is no randomization of the reported address in (1). The signs of the old flips affect both the message and the actual evaluations of every touched gate. No claim is made that a polynomial computation on the full print always admits this factorization for $S$ as small as in (2).

## The two conditional measures

A message fixes a cell of old words. If $T$ denotes the size of the cell reached by the true old word, then
```math
                   \mathbb E(1/T)=\frac{\#\text{nonempty cells}}{2^n}
                                      \le 2^{S-n}.
```
Given this cell and the early measurement rows let $p$ be its image distribution on all $`P=2^{26k}`$ measured addresses $`(z,y)`$ and let $q$ be its root marginal on $`N=m^2=2^{2k}`$ points. Use the uniform word within the cell, retaining multiplicities in both images. These probability vectors are fixed before the late data.

For any image of the cell by a fresh uniform binary affine map to $R$ bins, write $u$ for the image probabilities. Two different old words collide with probability $`1/R`$, giving
```math
       \mathbb E\sum_i u_i^2=\frac1R+\left(1-\frac1R\right)\mathbb E(1/T).
```
We also need a bound on the largest root weight. [Kumar, Linear Hashing Is Poissonesque, version 1, equation (1)](https://arxiv.org/pdf/2610.34750v1#page=3) gives, at parameter one on a fixed $T$-point cell, an expected log average of exponentials of centered bin loads at most $`(e-2)T/R`$. Taking the largest term gives
```math
                \mathbb E\|u\|_\infty\le (e-1)/R+\log(R)\mathbb E(1/T).
```
The affine shift only permutes loads. This comparison directly bounds the envelope loss after the profile reduction below. It does not cover the postselection of the physical parity.

An independent weaker check suffices. The chance that eight independent uniform words from the cell all collide is at most $`\prod_{i=0}^6(R^{-1}+2^i/T)`$. Indeed charge a factor $`1/R`$ for each new independent difference from the first word. At the next choice there are at most $`2^i`$ words in the current affine span after $i$ differences. Sum over the words before choosing the random map. Since that chance equals $`\mathbb E\sum_i u_i^8`$ conditional on the cell, this gives $`\mathbb E\|u\|_\infty=O((1/R+2^{S-n})^{7/8})`$ by concavity.

## Revealing the low data

The restriction $`S\le n-2k`$ ensures $`2^{S-n}\le1/N`$. Larger memories already meet (2).

Fix the message and early data. Use the [protected freeze](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels) separately for each possible correction support. To avoid a clash with $q$, write $`v_0=4h`$ for the number of marked sites in the set $U$. Keep common gates, prefixes and aliases. At a given measured point average the score over all old words in that fibre. They share the same array change. The correction can have different early readings on all of them. For a fixed support and table their averaged conditional sign $`\eta`$ is still bounded by one and has exactly the same permitted late dependence as for a single old word. In particular it sees the ordered hits to $U$, equals one on no hit there and cannot see the remaining low labels. A zero-weight point can be omitted.

Conditional on the high labels and the freeze, for fixed support, table and parity the remaining scores are independent through $`2k^5`$ **distinct measured points**, by the same interpolation. Repetitions within a point were merged before applying this claim. The error in replacing the weighted sum by its conditional mean is at most
```math
                              O_h(k^2\|p\|_2) .                          \qquad (3)
```
Indeed take the even moment of order $`2k^4`$. It equals the moment for independent copies, whose centered weighted sum has norm at most $`O(k^2\|p\|_2)`$ by the bounded-variable exponential moment estimate. One can see this by symmetrizing each summand with an independent copy and using $`\cosh t\le e^{t^2/2}`$ before taking the moment. The number of ordinary parity restrictions on the array of $`d(d+1)/2`$ cells, supports and tables together is $`\exp(O_h(k^4))`$. All ordinary positions outside that array cancel in the difference. Markov's inequality with a sufficiently large constant gives (3) simultaneously with failure $`\exp(-\Omega(k^4))`$. Integrate separately over each support freeze before summing failures. Apply the same weighted estimate before freezing to the indicators of every initial visible string. Their weighted frequencies differ from uniform by at most (3) as well.

## The high comparison with unequal weights

For each root of positive mass, average the coefficient in [equation (5)](the-price-of-improving-a-prescribed-public-advantage.md#then-average-the-high-labels-without-paying-for-every-parity) with suffix law $`p(z,y)/q(z)`$. Include the conditional old average just described. The factorization (3) of the [high profile proof](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#factorization-and-finite-differences) still holds. Only the bounded multiplier changes, and it is independent of the high matrix for that fixed support and freeze. This is the reason for keeping the two measures separate.

Center at independent uniform high labels and use weights $`q(z)`$ in the root sum. Apply the [same profile expansion and moment bound](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#summing-the-errors-at-the-correct-scale) to each retained test. In that notation, the two quantities entering (8) are bounded by
```math
 \sqrt{V_0}\le A_0 \exp(A_1 u-\kappa B_0)\|q\|_2,\qquad
 b_0\le 2m^{1/4}\|q\|_\infty.
```
For exact counts the first factor may be replaced by one. The variance uses the uncentered second moment (7) at each point and the sum of squared weights. The centered envelope uses the largest weight. The same exponentially sized net, order proportional to $k$ and constant multiplier give failure $`O_h(m^{-4})`$. The omitted tail is bounded pointwise and the weights sum to one. Summing the profile coefficients, with the expansion parameter chosen as there, costs at most
```math
            O_h\left(\sqrt k\|q\|_2+
                         k m^{1/2}\|q\|_\infty + m^{-3}\right).           \qquad (4)
```
The estimate holds simultaneously before choosing the final ordinary parity. Contraction with each pair of unit Fourier rows costs at most one, hence at most $`2^{2v_0}`$ times (4) altogether. The [ideal energy estimate](the-price-of-improving-a-prescribed-public-advantage.md#the-resulting-sign) is pointwise until replacing the initial visible-string frequencies by uniform. Use (3) for that replacement. The ideal negative remainder is $`2^{-\Omega(k\log k)}`$.

Put $`\tau=2^{S-n}`$. Averaging (3) costs $`O_h(k^2(P^{-1/2}+\sqrt\tau))`$. The first term in (4) costs $`O_h(\sqrt k(N^{-1/2}+\sqrt\tau))`$. For the envelope, when $`\tau\le 1/N`$ even the eighth-moment estimate makes it $`o(\sqrt{k/N})`$. With the Poisson bound it is at most $`O_h(k^2 m^{1/2}/N)`$. Including all failure terms gives (1).

## Returning to the real separation question

The [public promises](one-public-parity-law-with-equal-gain-at-every-legal-address.md#why-balanced-masks-suffice) have failure cost $`O(m^{-4})`$ for the additional weight tests and the original lower-order costs for the other generator conditions. Distinct full labels have probability $`p_*=\Omega(1)`$, and a zero endpoint on that event costs at most $`2^{1-d}`$. A pointwise separation guarantee $`1/2+B\sqrt k/m`$ on the genuine promised class therefore gives actual mean sign at most $`-2p_* B\sqrt k/m+o(\sqrt k/m)`$. This uses the original unconditional draw. Nothing was rerandomized after a test failed. A fixed multiplier sufficiently above the first constant in (1) forces
```math
                  k^2 2^{(S-n)/2}=\Omega_h(\sqrt k/m).
```
This is (2). The constants are bounds, with no identification of a numerical optimum. The original search implication can always ask for this larger fixed multiplier. Equation (2) does not exclude an algorithm accessing the whole print or a processor that saves the $n$ true bits after arbitrary work.

## Verification and limits

The [finite mass identities](../lean/WeightingTwoProposalsFromTheSameStore.lean) and the [two-length test](../experiments/charging_partial_old_stores_against_two_address_lengths.py) passed in a clean archive of `fab05b09f`. Lean 4.19 at trust zero with standard axioms checks the weighted collision identity given the pair probabilities and the price of the nonempty cells. The physical estimates use the cited arguments with the changes above.

On five old bits the eight cells have sizes $`2,2,4,4,4,4,4,8`$. All 32,768 binary maps to three bits and their projections to the first bit give averaged collision probabilities $`11/32`$ and $`5/8`$ respectively. The calculation includes the maps outside the 26,040 surjections. Sampling the reached cell gives inverse-size mean $`1/4`$. Sampling uniformly among the eight cells instead would give $`19/64`$, despite the same capacities.

```sh
python3.13 -B experiments/charging_partial_old_stores_against_two_address_lengths.py
D="$PWD"
(cd ../math && ~/.elan/bin/lake env lean --trust=0 -DwarningAsError=true "$D/lean/WeightingTwoProposalsFromTheSameStore.lean")
```
