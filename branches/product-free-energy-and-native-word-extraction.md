# Extracting a native word from a product free-energy certificate

On a specified fixed-parameter version of the zero-field selector construction, every YES input admits a **fully independent Bernoulli law on the absolute physical spins** with a publicly checkable variational score. From any product law passing that test one can deterministically recover a native word below the original NO budget. The supplied product can bias selectors, references and private gates arbitrarily. The decoder uses only the biases of the clause-assignment vertices. Thus finding a useful variational point suffices. Producing the exact Gibbs measure or matching its single-site marginals is unnecessary. [Selector Hamiltonian and gap frontend](thermal-parity-at-the-exact-interaction-order.md)

## An entropy test on the actual unpinned base

Use bits of entropy and inverse temperature $`\ln2`$. Write $`\mathcal F(Q)=H_2(Q)-\mathbb E_Q H_0`$ for the unnormalized variational score. Use the base Ising graph with two known constant ground configurations. Its $6m$ occupation vertices form the conflict graph of passing local assignments. For each orientation $`\rho=\pm1`$, read $`Y_\rho`$ as the set of occupation signs different from $`\rho`$, and put
```math
                   L_\rho=|Y_\rho|-e(Y_\rho)
```
where $e$ counts internal conflict edges. Delete one endpoint of each surviving conflict in any order. At most $`e(Y_\rho)`$ vertices disappear. The remaining assignments are consistent and distinct by clause, so they fill an original word passing at least $`L_\rho`$ clauses.

Fix the earlier constants more generously so $`h-q\ge40`$, $`gh/2\ge40`$, $`J-h\ge16`$, and $`q-(1-g)h>16`$. Here $`h=R\log_2(4/3)`$ and $`q=Q_s\log_2(4/3)`$ for the two reward banks. Take both expander rounding factors at most $`2^{m/4}`$, and let the sum of all weak penalties be at most $m/4$. These choices are possible in the order of the source proof. Let
```math
     K=(3/2)^{(6R+Q_s)m}2^p
```
include the $p$ otherwise free sites used only to pad the weak stiffness expander. Choose the public acceptance threshold $`\log_2 K+(h-4)m`$.

On YES take one conflict vertex from each clause according to a passing word. Fix all occupation spins accordingly and all selectors and references in the homogeneous active chart. Take every reward bit independently from its one-bit conditional Gibbs table and every padding bit fair. This gives an actual physical **product** distribution. Without the weak interactions and the extra unit marked penalty its score is exactly $`\log_2 K+hm`$, by summing the independent rewards. Those added terms can lower its score by at most $m/4+1$. The point therefore passes with linear slack. Its construction from an unknown satisfying word is an existence proof.

For soundness let $`\mathcal B`$ be the event that *both* scores $`L_\rho`$ are at most $(1-g/2)m$. The following bounds concern sums over actual physical words:
```math
    \log_2 Z_{\mathcal B}\le\log_2K+(h-32)m+2,\qquad
    \log_2 Z_{\rm all}\le\log_2K+(h+8)m+2 .
```
To verify them, drop the nonnegative weak and marked penalties. Round each expander layer to its majority, summing preimages at a cost at most $`2^{m/2}`$ for the two layers together. The event depends only on the occupation signs and survives both roundings. In the active chart with homogeneous references the integrated occupation weight is $`2^{h|Y|-Je(Y)}`$. On $`\mathcal B`$ it is at most $`2^{h(1-g/2)m}`$. For the unrestricted bound use $`L_\rho\le m`$ since removing conflicts gives an independent set of size at least $`L_\rho`$. There are at most $`2^{6m}`$ occupation words. The full passive chart contributes at most $`2^{qm}(1+2^{h-J})^{6m}`$ relative to $K$. Summing two reference signs and two selector choices costs at most two further bits. The displayed constants allow all these factors.

For **any** law $Q$ on the absolute spins, put $`t=Q(\mathcal B^c)`$. Grouping by this event and applying the entropy variational inequality inside each part gives
```math
 \mathcal F(Q)\le 1+(1-t)\log_2 Z_{\mathcal B}+t\log_2 Z_{\rm all}.
```
The inequality on each part is nonnegativity of relative entropy to its normalized Gibbs restriction. Thus a passing trial has $`t\ge(28m-3)/(40m)\ge5/8`$. On NO, $`\mathcal B`$ is the whole space by the greedy conflict deletion. This certificate holds on an unpinned system even for a trial that treats the reference and selector sectors very differently from equilibrium.

## Deterministic extraction

For some *fixed* orientation the probability of $`L_\rho>(1-g/2)m`$ is at least $5/16$. If the occupation bits under $Q$ are independent, changing one bit changes $`L_\rho`$ by at most $D+1$, where $D$ is the fixed conflict degree bound. Bounded differences imply that if its mean were at most $(1-g)m$, this probability would be at most $`\exp[-g^2m/(12(D+1)^2)]`$. Above a fixed size this is less than $5/16$. For smaller inputs one can enumerate all old words.

For each orientation compute $`\ell(p)=\sum_v p_v-\sum_{uv}p_up_v`$ with $`p_v=Q(v\in Y_\rho)`$. One orientation must exceed $(1-g)m$. With the other coordinates fixed, $`\ell`$ is affine in each $`p_v`$. Successively set each to the maximizing endpoint, then remove conflicts and fill all unused Boolean sites arbitrarily. The resulting word passes more than $(1-g)m$ clauses. In fact the concentration proof leaves order-$`m`$ slack for large $m$ by using an intermediate cutoff such as $(1-3g/4)m$. Polynomial-precision biases suffice. The score of a rational product trial can be certified in polynomial time to additive one bit from its single-site entropies and quadratic energy. The completeness slack permits a slightly raised threshold when certifying numerically.

On the graph with the [energy reporters](total-energy-at-the-selector-temperature.md), augment any base trial by the exact independent two-spin tables conditional on their anchors and selectors. Its score increases by precisely $`Bm\log_2(13/8)`$ by the conditional entropy identity. Conversely any decorated trial has score at most its base marginal score plus this same constant. The decoder consequently applies to any passing decorated trial with independent occupation bits, even with arbitrary correlations among its other spins. An explicitly listed polynomial mixture of product trials can also be decoded by trying each component and checking the native word: at least one component gives the requisite probability of a passing orientation. Its mixture entropy need not be evaluated for this extraction under the score promise.

## A stationary point on every input

In zero applied field the exact one-site marginal on every physical spin is fair. The fair product is a fixed point of simultaneous mean-field heat-bath iteration at every inverse temperature: each expected local field vanishes. Each one-site coordinate update with all other biases fair also leaves that coordinate fair. On every sufficiently large YES this particular product fails the score test. Indeed for either orientation its occupation mean score is $`3m-|E|/4\le -3m/4`$ from the $15m$ internal clique edges alone. The same bounded-difference bound rules out the required constant passing probability. This excludes mere stationarity, even starting with all exact one-site marginals. The open step is a uniform way to find a passing product score on every YES. A deterministic construction would yield $P=NP$ directly. A bounded-error quantum construction with verifiable output would put SAT in BQP and yield $P=NP$ under the external premise $P=BQP$. [Finite decoder checks](../experiments/product_free_energy_and_native_word_extraction.py)

For the specified family the uniform complexity statement also has a converse. If SAT is in P, run SAT self-reduction on the native NAE formula to find a perfect old word on every YES. If SAT is in BQP, amplify each prefix decision to error $o(1/n)$ and verify the word at the end. In either case the successful word gives an explicit list of rational product biases: deterministic chart and occupation bits, conditional reward biases $1/3$ or $1/2$ in the bit gauge, and fair padding. Producing such a passing product list in deterministic polynomial time on every YES is therefore equivalent to $P=NP$. A bounded-error quantum constructor is equivalent to SAT in BQP. An inverse-polynomial-success randomized classical constructor is equivalent to $NP=RP$, since false candidates can be checked and no word beats the budget on NO. For the reverse randomized implication use amplified RP decisions in native self-reduction. These equivalences concern the variational certificate on the specified image. They require neither estimating an arbitrary partition sum nor preparing the exact thermal law.
