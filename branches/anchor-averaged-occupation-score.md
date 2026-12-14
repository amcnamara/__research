# Two-spin expectations certify the native loss of a global variational state

A sufficiently high unpinned variational score forces a directly observable native statistic above the NO bound, even when the physical trial spins are arbitrarily correlated. The statistic uses ordinary two-spin expectations in one jointly measurable output law. It also gives a deterministic SAT decision from a classical constructor of a suitable commuting-phase quantum circuit. A common positive semidefinite Gram with perfect commuting measurements for each of the individual tests attains the maximal score on a complete gap-NO image.

## Keeping the orientation inside the statistic

Use the $6m$ occupation sites of the [product certificate](product-free-energy-and-native-word-extraction.md) with conflict graph $E$ and maximum degree $D$. Choose one of the $m$ distinct clause references uniformly and denote its actual physical sign by $r$. In each full physical word let $`Y_r=\{v:b_v\ne r\}`$ and $`L_r=|Y_r|-e(Y_r)`$. It is always at most the maximum independent-set size, by deleting a vertex per conflict. Its exact expansion is
```math
 L_r=3m-\frac{|E|}{4}+
        \frac{r}{4}\sum_v(\deg(v)-2)b_v-
        \frac14\sum_{uv\in E}b_u b_v .
```
In particular a uniform anchor averages the first sum against the *sample's* reference magnetization. Every term in the expected value is an unconditional two-spin correlation. The sum of absolute coefficients after dividing by $m$, including the uniform averaging, is bounded by a constant depending only on $D$. Fixed small absolute errors in the individual correlations suffice.

Replacing $r$ with an externally fixed sign can lose the gap even in true equilibrium. The sum $`L_++L_-`$ counts $6m$ minus all edges whose endpoints have the same occupation sign. Each internal six-clique has at least six such edges. Hence the sum is always nonpositive. Under any reversal-symmetric law each of the two fixed-sign expectations is nonpositive. In the quadratic statistic the reference co-varies with the occupations.

## From the variational score to a constant expectation gap

Strengthen the same fixed couplings as follows. Put $C=3D$, so $`-Cm\le L_\rho\le m`$, and choose $`\delta=g/(32(C+1))`$, $`A=\lceil32/\delta\rceil+10`$. On YES, under the true Gibbs law at $`\ln 2`$ we can enforce
```math
 \Pr\big[L_{\rho}\le(1-g/4)m\ \text{or more than }\delta m
          \text{ of the chosen anchors differ from }\rho\big]\le 2^{-Am}
```
for all sufficiently large $m$, where $`\rho`$ is the actual reference majority. Here and below the probability event concerns the entire old word before choosing the random anchor.

For the first event round references to their majority, preserving $`\rho`$ and all occupation signs, then selectors to their majority. Drop nonnegative weak penalties in upper bounds. The active homogeneous contribution on this event is at most $`K2^{6m+h(1-g/4)m}`$ because $`J\ge h`$. The entire passive contribution is at most $`K2^{qm}(1+2^{h-J})^{6m}`$. Both rounding factors together cost at most $`2^{m/2}`$, with four orientations. The YES witness product gives $`Z\ge K2^{hm-m/4-1}`$. Choose $gh/4$ and $h-q$ both larger than $2A+16$, retaining $`q-(1-g)h>16`$ by choosing $q$ near $(1-g/2)h$. For the second event increase the reference penalty so its per-site rounding gain $`b_R`$ satisfies $`b_R\delta>N_R/m+2A+4`$ uniformly, using the constant upper bound for its size. The bound $`2^{N_R-b_R\delta m}`$ applies in the actual weak-overlay graph at fixed exterior, with a factor of two for inserting the optional unit probe last. A minority among the chosen distinct anchors is included in the total minority count. These choices give the stated union bound. None changes the normalization $K$ other than via the prescribed bank sizes.

For any trial $Q$ passing the previous threshold $`\log_2K+(h-4)m`$, its relative entropy to the physical Gibbs law in bits is at most $12m+2$ by the full mass upper bound. Grouping relative entropy by the bad event shows that its $Q$-probability is at most $`(12m+3)/(Am)\le\delta`$. For a quantum trial with a von Neumann entropy certificate, measuring all spins in the computational basis preserves energy and can only increase entropy. The same classical bound applies. A uniformly chosen anchor is wrong on at most a $`\delta`$ fraction of the remaining words' choices of anchor. Therefore
```math
  \mathbb E_{Q,r}L_r/m\ \ge\ 1-g/4-2\delta(C+1)
                =1-5g/16\qquad\text{on YES}.
```
On NO **every jointly sampled output word**, at either orientation, has $`L_r/m\le1-g`$. There is no score requirement on NO. The same implication holds on the reporter model at the threshold shifted by its known log partition multiplier, by the conditional variational bound. These claims require no proposal independence and the threshold is computable from the printed compiler constants. The finite range of smaller inputs can be handled directly.

Thus any uniform deterministic prediction of this normalized mean within $g/8$ on the promised trial family decides SAT. A polynomial-time quantum constructor and verifier give SAT in BQP if they produce a suitable trial on every YES with bounded success probability. In the latter case sampling spins and greedily deleting conflicts also produces a verifiable native word with constant probability on a successful trial, by the strict slack and $`L_r\le m`$. Only that latter quantum route invokes the external premise $P=BQP$ to conclude $P=NP$.

## Dense commuting gates with product readout

A deterministically constructed circuit of the following form can be assessed in classical polynomial time, even when measuring its entire output distribution is inconvenient. Start from arbitrary product qubit states, apply arbitrary diagonal one-qubit and two-qubit phase gates in one common product basis, and perform arbitrary product basis changes before measuring. Allow extra ignored qubits and a polynomial-size list of such circuits. The interaction graph of the diagonal gates is unrestricted. Prepare and read in the gate basis by absorbing single-site basis changes into the product endpoints.

For a site set $S$ of size one or two, evaluate each entry of its reduced density matrix before the final basis change. Fix two basis strings $a,b$ on $S$. It equals the input reduced entry times the phase difference of gates internal to $S$ and a product over sites $`j\notin S`$. The factor for $j$ is the average over its two input populations of the phase difference between the crossing gates at $a$ and at $b$. This follows by tracing with identical exterior strings on bra and ket, which cancels every exterior-only gate. The result contracts with the local readout matrices. Bounded-modulus factors allow inverse-polynomial gate precision to control the total error for polynomial-size circuits. This computes all terms of the score deterministically. More generally one may use any circuit class with efficient unconditional pair inference, for example disjoint two-qubit layers of depth $d$ with $`2^d=O(\log m)`$ and polynomial-time computable product inputs, by direct simulation inside each backward cone.

If a deterministic polynomial-time constructor supplies such a circuit with a passing variational score on every YES, evaluating the explicit quadratic statistic gives **$`P=NP`$ without a complexity-class premise**. It suffices that one member of a polynomial list crosses the YES score in the statistic. No such uniform constructor has been found. Once one is supplied for every input, ordinary SAT self-reduction can recover witnesses by further calls to the decision algorithm. Direct extraction on a single physical product trial was proved in the linked note. [Spin and circuit controls](../experiments/anchor_averaged_conflict_score.py)

## A low-dimensional contextual false positive on every input of one reduction

Apply the thermal frontend to the [guarded NAE construction](contextual-plane-relaxation.md). Each of its native triples admits an explicit commuting four-dimensional operator realization, with a single sign observable per site and no joint support on failed assignments. For each of the six passing local records of a clause take the product $`P_v`$ of the three designated spectral projections. These products are orthogonal projections and sum to the identity within the clause, allowing zero projections. For two different clauses' records that disagree at a shared site, the corresponding ranges lie in opposite eigenspaces of its one observable. Thus $`P_uP_v=P_vP_u=0`$ on *every* conflict edge. The latter argument only needs commutation inside each original clause.

Print the occupation observables $`B_v=I-2P_v`$ and use $I$ at all anchors. The normalized trace Gram on all these operators is positive semidefinite. In every scored two-site context the observables commute. The formal score equals $`\sum_v\tau(P_v)-\sum_{uv\in E}\tau(P_uP_v)=m`$. To make all single-spin means exactly zero replace each observable $B$ (including each anchor) by $`B\oplus(-B)`$. The correlations are unchanged. This gives dimension eight and can include all unused physical signs by assigning copies of the balanced identity observable. Hence all the pair tests individually admit genuine distributions and reach the maximal quadratic score, even when every native word loses at least $gm$ clauses. A common classical output law would violate the preceding pointwise bound on NO. A constructor must produce joint classical measurement statistics, or another sound way to bound this native objective. [Guarded projector checks](../experiments/contextual_occupation_projectors.py)
