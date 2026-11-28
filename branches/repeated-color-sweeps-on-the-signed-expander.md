# How long can a phase start affect a heat-bath importance proposal?

Decode a satisfiable signed equality instance by its recovered gauge. On the resulting loopless multigraph \(G\) of \(n\) sites, the homogeneous active law is \(P(X)\propto t^{|\partial X|}\), with fixed \(0<t<1\). Suppose every site has positive degree and the largest degree counting parallel edges is \(\Delta\), fixed independently of \(n\). One sweep updates each vertex once in at most \(k\) ordered independent color classes, taking the exact one-site heat bath with independent update randomness within each class. On the Margulis source one may take \(\Delta=8,\ k=9\).

**Theorem.** From a mixture of monochromatic starts, polynomial reverse importance moment \(C(P,Q)=\sum_x P(x)^2/Q(x)\) requires \(\Omega_{t,\Delta,k}(\log n)\) sweeps. At \(s=o(\log n)\) the moment is at least \(\exp(n^{1-o(1)})/2\); at fixed \(s\) it is exponential. Colorings and their orders can change between sweeps and depend on the whole input. Even an arbitrary distribution on schedules chosen before the spin updates, possibly correlated with the starting orientation, satisfies the bound. For \(\Delta(1-t)/(1+t)<1\), \(O(\log n)\) sweeps suffice for bounded moment and for a bounded pointwise ratio on all words. The necessary and sufficient *orders* therefore agree in this high-temperature regime. The lower bound also applies to the very small fixed \(t\) in the spin compiler. [Single-sweep result and normalized physical source](first-color-defects-on-a-single-expander.md)

## A disagreement along one edge survives \(s\) sweeps

For a site of degree \(d\) with \(j\) incident ones, put
\[
 g_d(j)=\frac{t^{d-j}}{t^j+t^{d-j}},\qquad
 b=\frac{t^\Delta}{1+t^\Delta},\qquad
 \kappa=\min_{1\le d\le\Delta,\ 0\le j<d}\bigl(g_d(j+1)-g_d(j)\bigr)>0.
\]
Fix a deterministic schedule of at most \(s\) sweeps, and let \(q_v\) be its final one probability at \(v\) from all zero. Let \(T=ks\) and freeze the exterior of the graph ball of radius \(T+1\) about \(v\) to any assignment. Start the upper chain inside the ball in its exact Gibbs law for that boundary. The lower chain starts at zero with zero exterior. Use the same uniforms for corresponding heat baths. Monotonicity keeps the upper configuration above the lower one. Each independent color update preserves the conditional Gibbs law in the upper chain. The lower final bit at \(v\) has probability exactly \(q_v\): information advances by at most one edge per color layer, so the exterior is beyond its entire backward dependence region.

Fix a neighbor \(u\) of \(v\). From the last update of \(v\) go back to the latest preceding update of \(u\), then the latest preceding update of \(v\), and continue to time zero. If there is no preceding update at a needed endpoint, read its initial bit. The path is determined by the schedule and includes at most \(2s\) updates because each of the two endpoints is updated at most once per sweep. The initial upper bit is one with probability at least \(b\), by its single-site conditional. If the predecessor is different in the two chains, it is still different immediately before the next chosen update. All other neighbors are ordered, so the fresh uniform at that update transmits the difference with conditional probability at least \(\kappa\). Parallel copies of the edge can only increase the change in \(j\). Iterating in forward time proves that the upper final one probability exceeds \(q_v\) by at least
\[
                                 \delta_s=b\kappa^{2s}.
\]
Spin complementation gives the same lower bound \(q_v+\delta_s\) on the upper final **zero** probability for any frozen exterior, by applying the one bound to the complemented boundary. These estimates still hold when conditioning only on a subset of the exterior, by averaging. They require no boundary mixing within the ball.

## A common test for all schedules

Choose a graph-dependent set \(I\) whose pairwise distances exceed \(2(T+1)\), greedily removing the radius-\(2(T+1)\) ball of each selected site. With \(B_\Delta(r)=1+\Delta\sum_{j=0}^{r-1}(\Delta-1)^j\) the resulting size \(m\) is at least \(n/B_\Delta(2(T+1))\) (for \(\Delta=1\) use ball size at most two). For a fixed schedule and fixed start, the final bits on \(I\) use disjoint sets of update uniforms and hence are independent. Let \(q_v^*\) be the supremum of the zero-start one marginal over all permitted schedules, using the same schedule family for both start orientations if necessary. Given any pinned prefix of sites in \(I\), the target probability of either sign at the next site \(v\) is at least \(q_v^*+\delta_s\), by the common exterior bound.

For any exogenous schedule distribution conditional on starting at zero, the proposal probability of a one at the next site, conditional on its observed prefix, is at most \(q_v^*\). Indeed it is a posterior average of the fixed-schedule marginals, since the bits are independent for each schedule. Starting at one gives the corresponding upper bound on zero. Each conditional Bernoulli law thus differs from the target by total variation at least \(\delta_s\) within either orientation. The affinity \(H(p,q)=\sum\sqrt{pq}\) obeys \({\rm TV}(p,q)\le\sqrt{1-H(p,q)^2}\) by Cauchy–Schwarz. Summing backwards over the exposed sites bounds affinity with each orientation by \((1-\delta_s^2)^{m/2}\). The two orientations cost at most \(\sqrt2\) by square-root subadditivity; projecting to \(I\) can only increase affinity. Finally Hölder gives \(1\le H(P,Q)^{2/3} C(P,Q)^{1/3}\). Consequently
\[
             C(P,Q)\ \ge\ \tfrac12(1-\delta_s^2)^{-m}
                 \ \ge\ \tfrac12\exp\!\left(\frac{n b^2\kappa^{4s}}
                                      {B_\Delta(2ks+2)}\right).
\]
For fixed \(t,\Delta,k\) the exponent is bounded below by \(c n e^{-A s}\) for some \(c,A>0\). Polynomial cost forces \(s\ge(\log n-\log\log n-O(1))/A\). This argument allows input-dependent mixtures with arbitrarily large support. A schedule that looks at the evolving spins or update uniforms is outside the independence step; a sequential scan with unboundedly many dependency layers per sweep is outside the spatial bound.

## A matching order at high temperature

Let \(\theta=\Delta(1-t)/(1+t)<1\). Changing one incident neighbor changes its one-site conditional by at most \((1-t)/(1+t)\) per edge. Indeed the two conditional odds differ by \(t^{-2}\), and the largest difference of the associated Bernoulli means is attained at reciprocal odds \(t,1/t\). Couple any two configurations with common uniforms. If all site disagreement probabilities are at most \(a\) before a sweep, they stay at most \(a\) throughout and are at most \(\theta a\) at every updated site. Hence after \(l\) full sweeps the total variation distance of any initial law to stationarity is at most \(n\theta^l\). This applies equally to the reverse schedule. The contraction is the standard Dobrushin systematic-scan argument. [Dyer, Goldberg and Jerrum (2008)](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/dobrushin-conditions-and-systematic-scan/01B3E931E0C9DDE75DA9D77F1CA74FF5)

Split \(2l\) sweeps into kernels \(K_1,K_2\). Each independent color block is reversible, so \(K_2^*\) is the second half run in reverse. For any starting and final words \(x,y\), let \(f=K_1(x,\cdot)/P\) and \(h=K_2^*(y,\cdot)/P\). Then
\[
 \frac{(K_1K_2)(x,y)}{P(y)}
     =\mathbb E_P(fh)
     \ \ge\ 1-\mathbb E_P(1-f)_+-\mathbb E_P(1-h)_+
     \ \ge\ 1-2n\theta^l .
\]
The first inequality follows by multiplying the two densities truncated at one. Choose \(l\ge\log(4n)/\log(1/\theta)\) to get \(Q(y)\ge P(y)/2\) on every word, also after mixing schedules or starts. This proves bounded reverse moment; the sampler itself requires only the stated local updates. The density of a multistep proposal on a general graph need not be available from the sampled trajectory, so an evaluable likelihood remains a separate requirement when the application needs one.

## Transfer to the physical low-temperature expander

Take the balanced signing and compiler penalty of the single-sweep construction, so \(t\le2^{-95}\). Allow a mixture of the active sweeps and the original passive product on raw source bits, with arbitrary conditional completion of all other variables. Let \(B\) be the two radius-\(n/64\) phase balls. Expansion gives \(P(B^c)\le e^{-c n}\) and the passive product gives \(Q_{\rm pas}(B)\le e^{-c n}\) for some fixed \(c>0\) and all large \(n\). Splitting the affinity over \(B,B^c\) shows \(H(P,Q_{\rm pas})\le2e^{-c n/2}\). Write
\[
 z_s=\frac{n b^2\kappa^{4s}}{B_\Delta(2ks+2)},\qquad
 d_n=\rho^{-M}(1+\lambda^{Jh_{\rm sel}-B_{\rm work}})^{-N}
       \frac{Z_1}{Z_0+Z_1}.
\]
The active-source comparison in the single-sweep proof gives \(\pi_{\rm src}(x)\ge d_n P(x)\) for every source word. Observing only the source and using the active and passive affinity bounds therefore gives
\[
 C(\pi_{\rm full},Q_{\rm full})\ \ge\
       d_n^2\left(\sqrt2\,e^{-z_s/2}+2e^{-c n/2}\right)^{-2}.
\]
For **each fixed sweep budget**, \(z_s\) is linear in \(n\). Choose \(J\) and then \(K\) sufficiently large, fixed as \(n\) grows but possibly depending on that budget, to retain an exponential physical obstruction. For a **growing budget**, the logarithmically strengthened compiler permits \(\rho^M\le2\) and \(\lambda^{Jh_{\rm sel}-B_{\rm work}}\le1/N\); on this YES family \(Z_1/(Z_0+Z_1)\ge1/2\). Its \(d_n\ge1/(4e)\) preserves the logarithmic necessary burn-in even with arbitrary conditional completions and a passive mixture. A single fixed pair \(J,K\) in this argument has a comparison cost exponential in \(n\); the estimate alone does not establish the growing-budget conclusion for arbitrary completions at that pair. Separate induced-matching bounds apply to product selector conditionals. [Phase-ball and physical estimates](first-color-defects-on-a-single-expander.md#transfer-at-sufficiently-strong-fixed-compiler-parameters) · [Product selector restriction](physical-burn-in-on-the-equality-cycle.md#independent-flips-at-the-original-strengths)

## An evaluable low-temperature comparison on a single cycle

On a simple equality cycle the pointwise upper bound actually holds at **every fixed** \(0<t<1\). In sign coordinates the conditional mean at a site with neighbor signs \(l,r\) is
\[
                \frac{1-t^2}{2(1+t^2)}(l+r).
\]
The two neighbors together therefore have total influence \(\theta_{\rm cyc}=(1-t^2)/(1+t^2)<1\). The same contraction and reverse-scan proof gives \(P/Q\le2\) after \(2\lceil\log(4n)/\log(1/\theta_{\rm cyc})\rceil\) sweeps. Together with the lower bound above this gives the logarithmic order on cycles even at the very small compiler odds. The upper bound also holds with signed edges (insert each edge's sign in its neighbor term), including a frustrated cycle. The monochromatic-start lower bound here concerns the gauge-consistent case.

For a fixed supplied schedule the multistep **output density** on a cycle is evaluable in polynomial time on this logarithmic schedule. Use one time column per vertex comprising its bits at the ends of all sweeps; its first bit at initialization and last bit at the requested output are prescribed. For sweep \(j\), the local factor at \(v\) reads the two neighboring columns at time \(j\) or \(j-1\) according to whether that neighbor updated before \(v\), and the new value at \(v\). The product of all such factors is the exact trajectory probability. Summing over the at most \(2^{s-1}\) internal assignments to each column gives the final marginal. Pin the first two columns, run a dynamic program along the cycle retaining only the two most recent columns, then multiply the wraparound factors and sum over the initial pins. This uses \(O(ns\,2^{5s})\) arithmetic operations. At fixed rational odds the local tables have bounded common denominator; even after summing all paths the resulting bit sizes are polynomial in \(ns\). Fairly mixing the two initial orientations just sums two densities. The strengthened physical lifting theorem therefore yields an evaluable full proposal and bounded expected single-envelope rejection from these local heat-bath sweeps on the consistent cycle, at the specified logarithmic budget. The earlier exact cutoff calculation used cluster recoloring, a different transition rule. [Physical lifting constants and selector restrictions](physical-burn-in-on-the-equality-cycle.md)

The exact controls checked 228 pinned equilibrium comparisons on two weighted cycles and all 1,024 forward/reverse midpoint identities on a five-cycle. After three sweeps on the nine-site Margulis instance at odds 1/2, the zero-start one probabilities remained at least 0.388 below the equilibrium value 1/2. A separate transfer implementation agreed with 1,344 output probabilities from exhaustive Markov propagation on even and odd sign parities and changing schedules. [Pinned and midpoint controls](../experiments/repeated_color_sweep_defects.py) · [Cycle density implementation](../experiments/cycle_heat_bath_output_density.py)
