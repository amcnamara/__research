# Generating an adverse order of the physical cycle in polynomial time

Fix the original compiler strengths, including **any permitted fixed spacer length**, and any public allocation of implication slots and selector sites on the connected zero-sign equality cycle of length \(n\). There is a uniform randomized polynomial-time algorithm that outputs **one labeled legal permutation** of its private body edges. With probability at least \(1-e^{-c n}\), every proposal uniform conditional on its wall and ones counts has full relative importance second moment at least \(e^{c n}\) on that order. Both constants can be decreased to a common \(c>0\). The histogram may depend on the returned layout, and the proposal may use the exact physical conditional for all remaining variables. The same output guarantee holds simultaneously for all cyclic pattern histogram lengths through \(\lfloor\log_2 n\rfloor-B_0\), for a fixed \(B_0\).

The generator uses the printed Boolean clauses, their scalar penalties and three-state transfer matrices. Its guarantee is probabilistic for the individual returned order. A later donor-window certificate verifies individual layouts under ordinary uniform shuffling. [Uniform-order certificate](an-ordinary-uniform-shuffle-of-the-physical-cycle.md) The running-time constants depend on the fixed compiler strengths. [Existence by averaging private orders](permuted-private-edges-on-the-physical-cycle.md) · [Growing histogram bound](growing-pattern-histograms-on-the-physical-cycle.md)

A subsequent construction certifies a deterministic order for the wall/ones observable at the least legal spacer of a specified fixed-strength regime. The construction works for any legal allocation. Later geometric packing covers all original strengths with the given selector allocation. [Doubled trailing clause certificate](a-deterministic-adverse-order-on-the-physical-cycle.md)

When the constructor may also choose the selector roles, an all-strength deterministic result now covers wall/ones, every fixed pattern length, and a small explicit logarithmic range. The random generator here still accepts an arbitrary role allocation. [Deterministic construction with chosen roles](a-deterministic-cycle-layout-at-every-original-strength.md)

The same supplied allocations now admit a deterministic adverse ordering for wall/ones, fixed cyclic lengths and a small explicit coefficient times $\log n$. The full randomized logarithmic range is attained by that deterministic order and by ordinary shuffles with exponentially high probability. [Cross-arc envelope](the-logarithmic-histogram-threshold-under-uniform-shuffling.md) [Prescribed-role construction](adverse-cycle-orders-with-prescribed-selector-roles.md)

## Choosing one computable scalar model

Write \(y\) for the whole Boolean word, including gates and rewards. A uniform order \(\sigma\) of the \(M\) labeled body edges gives it weight \(h_\sigma(y)=\operatorname{tr}\prod_i P_{c_{\sigma(i)}(y)}\) before the read-only probe is appended. There are \(j=aV(y)\) false letters when \(V(y)\) printed clauses fail before repetition. Put \(G_j=\mathbb E_\sigma h_\sigma(y)\) and \(Z_A=\sum_y G_{aV(y)}\). The joint probability \(\mathcal A(y,\sigma)=h_\sigma(y)/(M!Z_A)\) has Boolean marginal \(G_j/Z_A\). Including the actual probe and its shifted outgoing bridge changes the **joint normalized density** by factors bounded above and below by positive constants. The preceding transfer proof gives these bounds uniformly in \(y,\sigma,n\). [Probe and positive matrices](permuted-private-edges-on-the-physical-cycle.md#the-two-positive-transfer-matrices)

Use the Perron vector of \(P(s)=(1-s)P_1+sP_0\), \(0\le s\le1\), in the common symmetric representation from the same proof. Let \(F(s),T(s)\) be its quadratic forms for \(P_0,P_1\), respectively. The scalar comparison there gives
\[
 F(s)^j T(s)^{M-j}\le A_M G_j,\qquad
 G_j\le3(M+1)\max_{0\le s\le1}F(s)^j T(s)^{M-j},
 \qquad A_M\le e^{\rho^2-1}M^{\rho^2-1}.
\]
The forms stay positive and their logarithms have bounded derivatives. Indeed the original positive pencil has a simple top eigenvalue throughout the compact interval, including its rank-one endpoint. On the plane of the two equal nonzero colors it is a \(2\times2\) matrix. Both forms equal the corresponding matrix entries paired with the positive left and right top vectors, divided by their inner product. [Coefficient and symmetric-tensor bounds](permuted-private-edges-on-the-physical-cycle.md#polynomial-comparison-with-isolated-activities)

Evaluate the grid \(s=i/M\), \(0\le i\le M\). Compute positive rational \(F_i,T_i\) to relative error \(O(M^{-2})\) by enclosing the positive quadratic root and its eigenvectors, using the original matrices. For fixed strengths this takes polynomial bit time. Replacing any \(s\) by the nearest grid point changes a product of \(M\) forms by at most a constant factor. Put
\[
 r_i=(F_i/T_i)^a,\qquad S_i(y)=T_i^M r_i^{V(y)},\qquad
 H(r)=\sum_y r^{V(y)},\qquad Z_i=T_i^M H(r_i).
\]
For all sufficiently large \(n\), every \(r_i\in[\lambda/3,3\lambda]\). Before numerical rounding the sharper bounds are \(\lambda\rho^{-2a}\) and \(\lambda\rho^{2a}\), with \(\rho^{2a}\le2\). The scalar comparisons imply, with a polynomial \(p\),
\[
  S_i(y)\le p(n)G_j\quad\text{for every }i,y,\qquad
  Z_A\le p(n)\max_i Z_i .                                      \tag{1}
\]
For the second bound, dominate each \(G_j\) by the sum over grid points and then sum over words. If \(Z_i\) can be compared within a constant factor and a Boolean draw pointwise dominated by a constant times \(r_i^{V(y)}/H(r_i)\) can be made, maximizing the approximate \(Z_i\) produces a Boolean distribution bounded by \(\operatorname{poly}(n)\mathcal A_Y\). Both operations are available at the original strengths.

## Integrating the gates gains four powers in the selector bound

Write \(r\) for any of these rational scalar penalties, \(t=2r/(1+r^2)\), and \(A(r)=(1+r)(1+r^2)\). Summing the two private gate bits on an equality edge gives \(A(r)\) on aligned source endpoints. At a wall the additional factor is \(t^{\tau_g}\) for the selector of the violated implication direction. Summing rewards gives \(1+r\) at an inactive selector and \(2\) at an active selector. A variable pin has factor \(r^{(1-\tau_{p(v)})x_v}\). The equality cost for an inactive set \(S\) is \(r^{J|\partial S|}\). These formulas hold for any slot ordering. [Direct gate calculation](balanced-cuts-of-the-physical-cycle-source.md#source-bits-which-interact-attractively-with-the-selectors)

Drop just the wall factor of the closing source edge, keeping its common \(A(r)\). Each collapsed weight changes by a factor in \([1,1/t]\). In the all-active open reference the source is a path, starting fair, and at each transition is refreshed to a fair bit with probability
\[
             s_r=\frac{2t}{1+t}=\frac{4r}{(1+r)^2}.
\]
Otherwise copy its predecessor. Its full normalizer is \(H_0=A(r)^n2^N\,2(1+t)^{n-1}\). Relative to this reference and the same \(x\), changing a selector to inactive can save at most one factor \(t\). Each selector serves at most one implication or pin, its reward ratio is at most one, and an inactive pin only lowers the weight. Thus for any changed set of size at most \(N/2\), regardless of \(x\), the relative weight is at most
\[
        r^{J|\partial S|}t^{-|S|}\le q^{|S|},\qquad
        q=r^{Jh-1}\le r^5 .                                     \tag{2}
\]
Here \(Jh-5\ge1\) is already required in the original compiler. This uniform bound on the **integrated** open-source model permits long refresh blocks without increasing \(J\). The gap condition implies \(\lambda\le2^{-96}\). [Original constants](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

## Counting and sampling the isolated chart at every original strength

Use \(B=\lceil\lambda^{-2}\rceil\). Split the \(n-1\) path transitions into blocks of length \(L_j\in[B,2B]\) when \(n-1\ge B\). Smaller sizes are bounded at fixed parameters. Put \(b_j=(1-s_r)^{L_j}\) and \(z_j=b_j/(1-b_j)\). Give each block an independent seed package of flags conditioned to contain a refresh and the associated fair values. If marked, override its flags to all copies. Give the initial bit its own independent package. A set \(D\) of marked blocks, weighted by \(\prod_{j\in D}z_j\) with common multiplier \(\prod_j(1-b_j)\), recovers the original path distribution exactly.

The host objects are blocks and selectors. A selector's source reads lie at a pin or an adjacent pair on the open path. For each such read in block \(j\), its nominal packages are \(j,j-1\), using the initial package at the beginning. The initial site itself reads just that package. A block object lists its own and preceding packages. Join all objects sharing a package, and join selector neighbors in the expander. Selectors without source reads require no source package. Each object lists at most three packages, and a package is listed only by blocks in its vicinity and the pins and two directed slots per path edge in those blocks. There are at most \(2B\) transitions per block and the expander has degree at most eight. These counts give a host degree bound \(d=200B\), uniformly in the public allocation.

If an actual read must go beyond the immediately preceding block, that block is marked, belongs to the same occupied component, and supplies its own predecessor package. This continues down to a refresh or the initial bit. Thus every source read for the relative weight of a component uses only the union of its listed packages. Distinct occupied components have disjoint such unions. Every selector edge incident to two inactive sites stays in one occupied component. Define the integrated activity \(w_C\) of a connected nonempty set \(C\) as the expectation of its open relative weight times the \(z_j\) for its marked blocks. The joint weight factors over distinct components. Enforce \(|S_C|\le N/2\) on each component. By (2)
\[
            0\le w_C\le R^{|C|},\qquad R=(3\lambda)^5,\qquad
            d^2R<1/100.                                          \tag{3}
\]
Indeed \(s_r\ge2r\ge 2\lambda/3\), so \(z_j\le e^{-2/(3\lambda)}/(1-e^{-2/(3\lambda)})\le R\). Also \(d\le400\lambda^{-2}\), giving \(d^2 R\le400^2\,3^5\lambda<1/100\). Enumerating the packages of a \(k\)-site connected set takes \(\exp(O(Bk))\operatorname{poly}(n)\) bit time. Each consists of only \(O(B)\) bits, and all seed probabilities and weight factors are rational. This also gives the package law tilted by the component weight. [Regeneration with marked predecessors](regeneration-blocks-for-physical-cycle-sampling.md#local-components-with-random-dependence-lengths)

Let \(v\) denote the host size. Retain just components of size at most \(L=O(\log(v+1))\), choosing \(L\) so \(v\sum_{k>L}d^{2(k-1)}R^k\le1/4\). This bounds the chance of any longer component under the gas with just the per-component selector cap. Inclusion probability of a specified component is at most its activity, by deleting it from any configuration. A rooted connected \(k\)-set can be encoded by a depth-first walk of length \(2(k-1)\). Let \(Y\) be the resulting short-component partition, and put
\[
                    U(r)=H_0\prod_j(1-b_j)\,Y .
\]
Before either restriction, the sum over inactive sets, block marks and seeds is the entire open model. Both restrictions only remove terms. All configurations with active selector majority obey the component selector cap before truncation. The closed scalar model has active majority probability \(1-e^{-\Omega(n)}\), uniformly for \(r\le3\lambda\). In detail, at fixed nonselectors the full-clause penalty bound on a minority set is \(r^{(Jh-5)|S|}\le r^{|S|}\) against its homogeneous majority. The passive homogeneous partition is at most \((1+r)^{2N}\) and the active one at least \(2^N\) by satisfiability. The ratio of passive-majority mass to active homogeneous mass is at most \(((1+r)^3/2)^N\), including any passive ties. Dropping the closing factor only increases the active mass. It follows for large \(n\) that
\[
                        \tfrac12 H(r)\le U(r)\le H(r)/t .          \tag{4}
\]
The upper bound uses the full open model and requires no global majority test.

For completeness, \(Y\) and its induced-subgraph counts have deterministic polynomial-time relative estimates. Give each component a formal activity \(u^{|C|}w_C\). For \(|u|\le2\), every vertex deletion ratio \(Y_G(u)/Y_{G-v_0}(u)\) lies within \(1/[2(d+1)]\) of one. Induct on vertex count by expanding the choice at \(v_0\). For a component of size \(k\) remove its closed neighborhood from \(G-v_0\), applying at most \((d+1)k\) inverse deletion ratios. Their product has modulus at most \(e^k\). Hence the deviation is at most \(\sum_{k\ge1} d^{2(k-1)}(2eR)^k\le1/[2(d+1)]\) by (3). The polynomial has no roots in \(|u|\le2\) and degree at most \(v\). Factoring it over its roots bounds the Taylor tail of \(\log Y_G(1)\) after order \(k\) by \(v2^{-k}\).

Compute coefficients through \(k=O(\log(v/\delta))\) by enumerating connected supports of size at most \(k\). On a support \(A\) compute the alternating sum of the formal logarithms on induced \(A'\subseteq A\), summing occupied subsets of each \(A'\) explicitly with their original activities and caps. Giving each site its own formal variable shows that this retains precisely monomials using every site of \(A\). Factorization cancels every disconnected support. No term of total degree \(k\) uses more than \(k\) sites. This gives a relative \(1+\delta\) estimate in \(\operatorname{poly}(n,1/\delta)\) bit time, with constants depending on the fixed strengths. Rational series arithmetic through logarithmic degree and certified exponentiation suffice. The same argument applies on every residual host. [Connected-support counting in this repository](exact-mixture-of-weakly-coupled-source-phases.md#computing-the-coin-without-rounding-its-probability) · [Helmuth, Perkins and Regts on truncated log partitions](https://arxiv.org/abs/1806.11548)

Use these counts with \(\delta=1/(20v)\). At the least remaining vertex draw either empty, with mass its vertex-deleted residual count, or a retained component \(C\) containing it, with mass \(w_C\) times its closed-neighborhood-deleted count. Normalize the approximants. Each transition is within factor \((1+\delta)^2\) of its true probability. Over at most \(v\) choices the output density is at most twice that of the truncated gas. Draw the tilted packages independently on the selected components and the original independent packages on the remainder. For every \(x,\tau\) this density is at most twice its unrestricted open weight divided by \(U(r)\). Equations (4) and the single closing-edge comparison bound it by \(4/t\) times its normalized **closed** scalar marginal. Draw the private gates and rewards from their closed isolated conditionals given \(x,\tau\), by local two-value tables. This gives the needed full Boolean draw. The count of \(U(r)\) also estimates \(H(r)\) within fixed factors by (4), uniformly on the chosen compact interval. Multiplying by \(T_i^M\) and maximizing this computed count supplies an index meeting (1).

## Placing the labels and transferring the success probability

Given the scalar Boolean draw, form its two lists of false and true private-edge labels. For \(m\) remaining positions and \(k\) remaining false controls compute matrices
\[
 D_{0,0}=I,\qquad D_{m,k}=P_0D_{m-1,k-1}+P_1D_{m-1,k},
\]
with out-of-range terms zero. Starting with prefix \(E=I\), choose truth \(c\) with weight \(\operatorname{tr}(E P_c D_{m-1,k-(1-c)})\), update \(E\) to \(E P_c\), and use a uniform remaining label of that truth. The DP telescopes to the actual conditional order law \(\mathcal A(\sigma\mid y)\). There are \(O(M^2)\) fixed-size integer matrices of \(O(M)\) bits at fixed strengths. Append the probe and its designated exceptional bridge. The path and physical layout are both fully specified by the output labels.

Since the conditional order is exact, the joint law before numerical timeouts, and hence its layout marginal, is at most a polynomial times its counterpart under \(\mathcal A\). This also holds against the true partition-weighted layout distribution after the bounded probe adjustment. No physical ordering's partition was evaluated. Every rational draw uses uniform-integer rejection with success probability at least one half per attempt. Capping it after \(n\) attempts and emitting a fixed legal fallback order on failure adds at most \(\operatorname{poly}(n)2^{-n}\) to any bad-output probability. This gives a worst-case polynomial-time randomized generator.

Let \(Q_0\) be the universal arc-product envelope for length \(\ell=\lfloor\log_2 n\rfloor-B_0\) from the growing-pattern proof. Under the true partition-weighted order distribution, concavity gives \(\mathbb E_\sigma H(\pi_{\sigma,X},Q_0)\le e^{-c_1n}\) for a fixed \(c_1>0\). This uses only the previously proved affinity of the normalized average with \(Q_0\). Markov's inequality makes orders of affinity above \(e^{-c_1n/2}\) exponentially unlikely. Polynomial domination and the timeout bound preserve exponential unlikelihood under the new generator. Increasing the fixed \(B_0\) makes the arc-envelope square-root cost at most \(e^{c_1n/4}\). Projecting to source bits and using \(C\ge H^{-2}\) proves the assertion. The longest histogram determines every shorter histogram, and its length-two counts determine both walls and ones. These implications give the simultaneous guarantee for the stated classes. [Arc envelope and its cost](growing-pattern-histograms-on-the-physical-cycle.md#a-conditional-product-covering-every-histogram-calibration)

The rational control exercises the fixed-count sampler on 1,530 truth words at three spacer lengths, checks the joint density ratio at all 960 atoms of a labeled five-edge example, and verifies opening the closing edge and the selector defect bound on 4,096 source-selector words of a three-site cycle with nine Margulis selectors. Another 256 path words check the full refresh expansion. An end-to-end control selects among rational scalar activities by direct small-chart counting, draws the Boolean word and emits five legal orders of all 90 labeled edges with the designated probe bridge. The finite controls use smaller penalties for visible probabilities. The asymptotic estimate (3) uses the compiler's original strengths. [Exact control and labeled-order routine](../experiments/generating_adverse_cycle_orders.py)

    python3 -B experiments/generating_adverse_cycle_orders.py
