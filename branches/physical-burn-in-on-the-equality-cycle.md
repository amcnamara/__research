# Physical importance and rejection thresholds on the equality cycle

Use the printed cycle of \(n\ge3\) padded equalities, with fixed \(0<\lambda<1\) and wall odds \(t=2\lambda/(1+\lambda^2)\). The proposal uses the two homogeneous source distributions as anchors. In the active anchor it draws the result \(Q_s\) of \(s\ge1\) Swendsen–Wang sweeps from a monochromatic solution. In the passive anchor it draws its exact law \(Q_0^{\rm pas}\). Independently flip each of the \(N\) selector sites with odds \(r\), then sample the private bits at the actual selector word and finish the physical ternary ring with its exact conditional. Assume \(\lambda^{Jh-B}\le r\), and write \(L=\rho^M\) for the bridge ratio bound. These are the parameters and operations of the existing logarithmically strengthened compiler. [Physical proposal and normalizations](gate-packet-spin-proposals.md#lifting-a-source-proposal-to-every-physical-variable) · [Periodic sweep theorem](swendsen-wang-burn-in-on-an-equality-cycle.md)

Let \(\mu\) be the active source target, \(C_s=\sum_x\mu(x)^2/Q_s(x)\), \(D_s=\max_x\mu(x)/Q_s(x)\) and \(\alpha=(1-t)/2\). With \(r=1/N,\ L\le2\), and fair anchors, the full physical second moment is \(\Theta(C_s)\) and the full maximum likelihood ratio is \(\Theta(D_s)\), uniformly in \(s\ge1\) at fixed \(t\). For polynomially many sweeps the resulting thresholds are

| Full physical cost | Polynomial iff | Bounded iff |
|---|---|---|
| Relative second moment | \(n\alpha^{2s}=O(\log n)\) | \(n\alpha^{2s}=O(1)\) |
| Expected trials of optimal single-envelope rejection using this proposal | \(n\alpha^{s}=O(\log n)\) | \(n\alpha^{s}=O(1)\) |

There is an explicitly evaluable rejection envelope attaining the second line up to a constant even though the physical partition is unknown. With \(r=N^{-2}, L=1+o(1)\) and anchors chosen proportionally to their isolated partition functions, both full physical costs agree with their source counterparts to relative error \(o(1)\) (for rejection this comparison is to the optimum envelope). These choices still need only logarithmically growing \(J,K\). This result concerns the specified proposal and compiler scaling. At the original fixed strengths, the independent-selector proposal instead has exponential cost for every sweep count. The last section gives the lower bound and identifies the remaining correlated-selector problem.

## Keeping the active contribution after physical completion

Let \(H_0,H_1\) be the two isolated homogeneous partition functions and \(h_b=H_b/(H_0+H_1)\). Remove common edge factors and set \(A=(1+\lambda)(1+\lambda^2)\). Each cycle edge supplies \(A\) passively, and \(A t^{[x_i\ne x_j]}\) actively. The \(N\) rewards are free in the active anchor, while the passive pins on both sources and rewards have odds \(\lambda\). Thus
\[
 H_0=A^n(1+\lambda)^{N+n},\qquad
 H_1=A^n2^N\big((1+t)^n+(1-t)^n\big).
\]
The second identity counts both lifts of every even wall subset. Since \(t>\lambda\), \(H_0/H_1<((1+\lambda)/2)^N\). In particular \(h_1\to1\) exponentially. [Edge factors](sampler-counterexamples.md#a-connected-source-with-two-concentrated-phases)

Let the proposal mix the active and passive anchors with positive probabilities \(\beta_1,\beta_0\). Write \(R=(1+r)^N\), \(\delta=r^N(2/t)^n\). From any starting state all bonds open on the last sweep with probability at least \(t^n\); then all \(2^n\) spin words are fair. Hence \(Q_s(x)\ge(t/2)^n\) and \(r^N Q_0^{\rm pas}(x)\le\delta Q_s(x)\). We have \(\delta=o(1)\) for both selector scalings since \(N\ge3n\).

Write \(S\) for the event that all selectors are active. Majority comparison bounds the full normalizer above by \(b_+^M R(H_0+H_1)\) in reduced units. On \(S\) the unnormalized true mass at \(x\), integrating out all auxiliaries, is at least \(b_-^M H_1\mu(x)\). In the proposal the exact marginal on this same event is \(R^{-1}(\beta_1 Q_s(x)+\beta_0 r^N Q_0^{\rm pas}(x))\). Cauchy–Schwarz after marginalizing to \((S,x)\) bounds the full second moment below. The corresponding marginal ratio bounds the full maximum ratio below. For upper bounds keep only the majority-anchor contribution to the proposal and the two homogeneous contributions to the true normalizer, as in the physical lifting proof. With \(C_{\rm ph}=\sum\pi^2/q,\ D_{\rm ph}=\max\pi/q\), the results are
\[
 \frac{h_1^2 C_s}{L^2 R(\beta_1+\beta_0\delta)}
 \ \le C_{\rm ph}\le\
 L^2R^2\left(\frac{h_1^2}{\beta_1}C_s+\frac{h_0^2}{\beta_0}\right),
 \qquad
 \frac{h_1D_s}{L(\beta_1+\beta_0\delta)}
 \ \le D_{\rm ph}\le\
 LR\max\left\{\frac{h_1}{\beta_1}D_s,\frac{h_0}{\beta_0}\right\}.
\]
Indeed before the upper second-moment sum over source words, each sector contributes the squared isolated mass divided by its anchor probability. The sum over selector flips is bounded by \(R\), and summing over the private and physical conditional factors uses the uniform bridge bound. Fair anchors with \(R\le e,L\le2\) give the two constant-factor comparisons. When \(\beta_b=h_b,\ R,L\to1\) the upper and lower bounds squeeze both ratios to one uniformly in \(s\). For \(n\alpha^{2s}\to u<\infty\) this gives the full physical limit \(C_{\rm ph}\to e^{tu}\).

## Why exact rejection needs more sweeps

Set \(p=t/(1+t)\) and \(p_s=p(1-\alpha^s)\). The periodic pointwise estimate gives the wall proposal between \(2P_{p_s}(y)(1-\varepsilon_n)^s\) and \(2P_{p_s}(y)(1+\eta_n)^{s-1}\) on every even word, for exponentially small \(\varepsilon_n,\eta_n\). The target is \(2P_p(y)/(1+(1-2p)^n)\). The proxy ratio increases with the number of walls, attaining its maximum at \(k=2\lfloor n/2\rfloor\). Therefore for \(s\) polynomial in \(n\) and some \(\theta_t<1\),
\[
 D_s=\bigl(1+O_t((s+1)\theta_t^n)\bigr)
   (1-\alpha^s)^{-k}\,(1+t\alpha^s)^{-(n-k)}.
\]
The two spin lifts cancel in this ratio. Its logarithm is \(n[-\log(1-\alpha^s)]+O_t(\alpha^s+(s+1)\theta_t^n)\), giving the stated thresholds. By comparison the second moment costs only order \(n\alpha^{2s}\) in its logarithm. Thus a schedule giving bounded variance may still require exponentially many trials in \(\sqrt n\) to produce one exact draw by this proposal's rejection rule. This concerns a single envelope for the given law; the active cycle itself also admits direct exact sampling.

In the actual rejection implementation the unnormalized reduced target is bounded by
\[
 b_+^M R(H_0+H_1)\max\{h_1D_s/\beta_1,h_0/\beta_0\}\,q .
\]
All quantities here, including \(D_s\) by even wall-count enumeration, are available in polynomial bit time for fixed rational penalty and polynomial \(s\). The true normalizer is at least \(b_-^M(H_0+H_1)\); dividing gives the same upper bound as for \(D_{\rm ph}\). The optimal single-envelope cost is \(D_{\rm ph}\) by definition. Thus the computable envelope also achieves the sharper relative limit under mass-proportional anchors. [Exact wall count recurrence](../experiments/equality_cycle_cluster_burn_in.py)

The exact checker verified 144 source envelope comparisons and eight joint moment/envelope comparisons on 8,192 reduced atoms with nine actual Margulis selector sites. The bridge perturbation in that finite control is a synthetic factor in the allowed interval which depends on a private gate bit. The theorem for the physical ring uses the proved bridge interval and complete ternary conditional. [Reproducer](../experiments/physical_burn_in_on_the_equality_cycle.py)

## Independent flips at the original strengths

The fixed-strength obstruction for the ladder uses only the **selector** graph once the original source word is exposed. On the present cycle the selector graph is again the square Margulis graph, now with \(N=\lceil\sqrt{3n}\rceil^2\) vertices. All source sites have their own pins, all clause-gate bits are private to one selector and every site has the same reward. The local body and probe incidence bounds in the ladder proof still hold. Hence its conclusion applies on this cycle to *any* mixture of \(R_{\rm mix}\) source proposals with product selector conditionals given the full source in each component:
\[
 C_{\rm ph}\ \ge\ (1-\eta_J^2/9)^{-N/72}/R_{\rm mix},\qquad
 \eta_J=\tfrac14(341/342)^{2D_1},\qquad D_1=a(5+2J\Delta)+1,\quad \Delta=8 .
\]
Here \(a\) is the fixed body repetition count. In particular even an exact active source draw and a polynomial mixture of source-dependent product selector rules still give exponential cost at the original fixed compiler constants. A correlated conditional sampler of selectors lies outside this lower bound. [Pair determinant proof and physical controls](sampler-counterexamples.md#independent-selector-defects-after-exact-ladder-sampling)

For the transfer, the selector multigraph has minimum nonloop degree four and maximum degree eight, giving an induced matching of at least \(N/72\) pairs by the same deletion count. Fix the entire source and all exterior selectors. At each pair, with any earlier pairs fixed, deleting the bridges incident to the two local groups makes the pair table proportional to \(f_i(b) f_j(c)\lambda^{Jm[b\ne c]}\), where \(m\ge1\) is the internal edge multiplicity. Both local functions are unary because the source is fixed. The remaining private gates and reward bits sum at their own sites. Under \(\rho^{2D_1}\le2\) and \(\lambda\le2^{-96}\) the restored odds ratio exceeds two; the two-site finite-energy floor is \(\eta_J\). The square-root probability matrix has determinant at least \(\eta_J/3\), bounding its affinity to every product law by \(\sqrt{1-\eta_J^2/9}\). Conditional multiplication on the matching and then the mixture bound give the displayed inequality. No rail, rung or short source cycle enters this argument.

This same estimate applies with \(J=J_N\) and fixed \(a,\lambda\) if the local bridge control is maintained. For polynomial \(R_{\rm mix}\) and polynomial full second moment it forces \(N\eta_J^2=O(\log N)\). With \(c=\log(342/341)\) this requires
\[
             J_N\ \ge\ \frac{\log N-\log\log N-O(1)}{8a\Delta c}.
\]
The sufficient logarithmic growth of \(J\) above thus has the necessary order for this family of product selector completions under the stated bridge condition. The estimate does not assert a necessary order for \(K\).

For the specific homogeneous-anchor rule at \(r\to0\), even the single-site finite-energy estimate gives a stronger lower bound at fixed \(J\). Every assigned selector value has probability at least \(\sigma_J=[1+(342/341)^{D_1}]^{-1}\), under any preceding selector pins, by conditioning on all other variables and then averaging. Prescribe one selector vector with \(\lfloor N/2\rfloor\) ones. Its true probability is at least \(\sigma_J^N\), and under either anchor its proposal probability is at most \(r^{\lfloor N/2\rfloor}/(1+r)^N\). The second moment is therefore at least \(\sigma_J^{2N}(1+r)^N r^{-\lfloor N/2\rfloor}\), regardless of source burn-in. At odds \(r=N^{-1}\) or \(N^{-2}\) this gives growth at least \(\exp(\Omega(N\log N))\) at fixed strengths.
