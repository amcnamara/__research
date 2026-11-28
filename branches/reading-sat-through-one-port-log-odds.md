# Reading the complete reduction through a randomly chosen occurrence port

There is a nonadaptive decision reduction from SAT to **one-bit conditional marginals of the original occurrence ports**. It uses a constant number of randomly chosen pin masks on the same doubled physical instance. Each query leaves just one port of the first copy unpinned and leaves both copies' centers and the whole second port array free. A known constant accuracy suffices at each fixed original compiler strength on every legal layout. A deterministic estimator for all the queries yields \({\rm P}={\rm NP}\). Uniform quantum estimation with bounded error gives \({\rm NP}\subseteq{\rm BQP}\). Constructing the required marginal estimates remains open.

The reduction uses the conditional partition gap from anchoring all first-copy ports to one. It extracts only a single ordinary raw bit at each query and is insensitive to the joint output word except insofar as the queried marginal depends on it. [Pinned mass separation](anchoring-one-port-array-on-the-complete-reduction.md) · [Exact full sampler near the zero end on a packet order](exact-completion-at-a-cold-port-anchor.md)

## A telescoping observable on one instance

Order the \(L\) occurrence ports of copy one by their printed labels. At pin \(p_j\) its first \(j\) bits are one and the rest are zero. Let \(Z_j\) be the full physical weight at \(p_j\), summing all remaining degrees of freedom. At query \(j\in\{1,\ldots,L\}\) pin every port in this array **except the \(j\)-th** according to the common values of \(p_{j-1},p_j\). If \(b_j\) is its conditional probability of one, positivity gives the exact identities
\[
 \ell_j=\log_2\frac{b_j}{1-b_j}=\log_2\frac{Z_j}{Z_{j-1}},
 \qquad \sum_{j=1}^L\ell_j=\log_2\frac{Z_L}{Z_0}.
\]
The estimator never needs the partition values to form a query.

Write \(B=b_-^M\) in the usual common physical normalization, \(N\) for the selector count and \(v=v({\bf1})\) for the number of old tests false at the all-one ports. The known comparison scale is \(H=B2^N\lambda^v\). On YES \(Z_L/H\ge1\). On NO \(Z_L/H\le0.51^N+[2\cdot1.01(1+\zeta)/8]^N\le2^{-N/2}\) for all sufficiently large inputs. At the zero end, \(Z_0\ge B\). The passive contribution is at most \(B[1.01(1+\zeta)(1+\lambda)^2]^N\). The active contribution is at most \(B4.1^N\lambda^{m/8}\le B2^{-9N}\), since the original gauge makes at least \(m/8\) old tests false on zero ports and \(N\le224m,\ \log_2(1/\lambda)\ge21504\). Thus \(Z_0/B\le2^{N/16}\) for all large inputs, regardless of SAT. These are raw likelihood inequalities valid even when the packet sampler is unavailable. [Anchor inequalities](anchoring-one-port-array-on-the-complete-reduction.md#exact-likelihood-comparisons)

For a uniformly random port index \(J\), the resulting decision statistic is
\[
 S=\frac L N\,\mathbb E[\ell_J]-1-\frac{v}{N}\log_2\lambda
   =\frac{\log_2(Z_L/H)-\log_2(Z_0/B)}{N}.
\]
It is at least \(-1/16\) on YES and at most \(-1/2\) on NO. All additive offsets are computable from the input. In particular no hidden partition normalization needs to be supplied or estimated.

## Accuracy and number of queries

A port belongs to its own pin and to at most three raw tests, namely one old clause and two consistency implications. Holding every other Boolean bit and all ternary spins fixed, a flip changes at most \(a+15a\) physical private controls. Each table entry is either 341 or 342 and the unaries and the conventions for connector tautologies are unchanged by this flip. Summing the pointwise comparison over the free variables preserves both bounds. Hence for every mask and order
\[
 |\ell_j|\le A=16a\log_2(342/341),\qquad
 p_*\le b_j\le1-p_*,\qquad p_*=(1+2^A)^{-1}.
\]
For a reported probability, project to this interval before taking its log odds. On it the derivative of the base-two log odds is at most \(2/(p_*\ln 2)\), so additive error \(p_*/128\) in \(b_j\) gives log-odds error below \(1/32\). This absolute probability tolerance may be extremely small. It is independent of input length for fixed \(a\).

A deterministic polynomial estimator with this guarantee can average over all \(L\) queries and compare with \(-1/4\), since \(L/N\le1\). For randomized access, choose \(K=\lceil4096(A+1)^2\rceil\) independent uniform indices before receiving any estimates. The variance of each log odds is at most \(A^2\), so Chebyshev bounds the chance of sample-mean error above \(1/16\) by \(1/16\). An estimator with bounded failure can be amplified so that all \(K\) answers meet their tolerance with probability at least \(15/16\). The margin still allows an additional \(1/32\) of numerical arithmetic error. Exact independent Bernoulli samples of the individual bit also suffice by estimating each \(b_j\) to the indicated precision. The number of *indices* is \(O((A+1)^2)\); the number of bit samples per index can grow exponentially in \(A\). These are constants at fixed strengths.

There is also an unbiased readout from exact independent conditional bits. At the selected index write \(p=b_j\). Count \(X\) zeros before the first one and, on a fresh stream, \(Y\) ones before the first zero. With \(H_k=\sum_{h=1}^k1/h,\ H_0=0\), output \((H_Y-H_X)/\ln 2\). Indeed \(\Pr(X\ge k)=(1-p)^k\), so \(\mathbb E H_X=-\ln p\). The analogous expectation for \(Y\) is \(-\ln(1-p)\). For \(q=1-p\), summing the increments \(H_k^2-H_{k-1}^2=2H_{k-1}/k+1/k^2\) against \(q^k\) gives
\[
 \operatorname{Var}(H_X)=\sum_{k\ge1}q^k/k^2\le2 .
\]
Here \(2\sum_{k\ge1}H_{k-1}q^k/k=\ln^2(1-q)\), by differentiating the two power series. The two streams are independent, so the variance of the base-two readout is at most \(4/(\ln2)^2\) conditional on the index. The variance over uniform indices is at most \(A^2+4/(\ln2)^2\). Chebyshev's inequality again gives a constant-error decision with \(O(1+A^2)\) random indices. The expected bit calls at each index are \(1/p+1/(1-p)\le 2+2^A+2^{-A}\). A predetermined timeout at a sufficiently large constant times the total mean bound keeps failure probability small by Markov's inequality and gives worst-case polynomial time at fixed strengths. Rational harmonic sums and the fixed logarithm conversion can be evaluated within the available decision margin.

It suffices to approximate the **mean conditional log odds** on this predetermined path to additive \(1/8\) after the known scaling \(L/N\). Polynomial-time quantum evaluation with that promise on both cases would put SAT in BQP. Under the external premise P = BQP that would give P = NP. Constructing the required estimator beyond the cold range remains open. [Native one-port checks](../experiments/one_port_log_odds_sum.py)
