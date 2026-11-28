# The leading full moment in the critical failure-degree window

Fix \(0<q<p<1\). A degree-\(d\) proposal draws a labeled failure word from a convex mixture of squared polynomials of degree at most \(d\) against the Bernoulli-\(p\) product measure. Its target is the Bernoulli-\(q\) product measure. Let \(C_{\rm opt}\) be the infimum of the full reverse importance moment. Use the critical fraction \(\theta\), positive slope \(s_*\), rare count fraction \(r_*\), saddle variance \(v_*\), and negative curvature \(E''(r_*)\) of the previously established contact. [Critical-window proof](full-failure-law-cost-in-the-critical-degree-window.md)

Define
\[
 X_n=\sqrt n\,\exp[-s_*(d-\theta n)],\qquad
 \kappa_*=\frac{(1-e^{-s_*})v_*}
 {\sqrt{r_*(1-r_*)\theta(1-\theta)}}\sqrt{\frac{2\pi}{-E''(r_*)}} .
\]
For every fixed \(K\), uniformly over integer \(d\) with \(|d-\theta n|\le K\log n\),
\[
                 C_{\rm opt}(n,d)=(1+o(1))(1+\sqrt{\kappa_* X_n})^2.       \tag{1}
\]
In particular at \(d=\lfloor\theta n\rfloor\) the leading term is \(\kappa_*e^{s_*\{\theta n\}}\sqrt n\), including the rounding factor. On any sequence with \(d-\theta n-(\log n)/(2s_*)\to c\), the moment tends to \((1+\sqrt{\kappa_*}e^{-s_*c/2})^2\). The theorem applies to both connected five-row printers with exact native completion. At their actual \(t=2^{-256}\), high-precision evaluations give \(\kappa_*\) approximately \(5.31516\cdot10^{-39}\) and \(4.67004\cdot10^{-39}\) for the bare and decorated versions. These are fixed-parameter asymptotics in the number of clauses.

## A common direction for nearby rare counts

Use the point-count basis \(|k\rangle\) and symmetric degree basis \(|j\rangle_J\). Choose the one-bit contrast positive at zero. Write \(\Pi_d\) for the allowed-degree projection, \(P(k)=\|\Pi_d|k\rangle\|^2\), and \(g_k=\Pi_d|k\rangle/\sqrt{P(k)}\) on the symmetric subspace. In the degree basis, index the coordinates of \(g_k\) from the top allowed degree by \(\ell=d-j\), extending the vector by zeros. As \(k/n\to r_*\) and \(d/n\to\theta\),
\[
       g_k(\ell)\ \longrightarrow\ \sqrt{(1-e^{-s_*})e^{-s_*\ell}}
              \quad\hbox{in }\ell^2(\mathbb N_0).                         \tag{2}
\]
Indeed the sharp coefficient estimate in the critical-window proof gives positive amplitudes and consecutive squared ratios tending to \(e^{-s_*}\) going down one degree, uniformly for every fixed number of top degrees. Its compact geometric bound controls the remaining tail, including the exponentially smaller terms near degree zero. This proves (2) and \(P(k)\sim w_{n,k}(d)/(1-e^{-s_*})\). The limit is common to all such sequences. In particular a single evaluation state at \(k_0=\operatorname{round}(nr_*)\) puts mass \(P(k)|\langle g_k,g_{k_0}\rangle|^2=(1+o(1))P(k)\) uniformly throughout \(|k-nr_*|\le L\sqrt{n\log n}\) for fixed \(L\).

With \(b_q(k)=\binom nk q^k(1-q)^{n-k}\) and \(\xi=(k-nr_*)/\sqrt n\), Stirling's estimate and the coefficient prefactor give
\[
 \frac{b_q(k)^2}{P(k)}
 =(1+o(1))\frac{(1-e^{-s_*})v_*}{\sqrt{r_*(1-r_*)\theta(1-\theta)}}
       \exp[-s_*(d-\theta n)+E''(r_*)\xi^2/2].                            \tag{3}
\]
The relative error is uniform on the same window. The cubic shell remainder costs \(O((\log n)^{3/2}/\sqrt n)\), the mixed degree-shell term costs the same order, and the degree-quadratic term costs \(O((\log n)^2/n)\). Summing the Gaussian on its lattice gives \((\kappa_*+o(1))X_n\). If \(|\xi|\le A\) is held fixed, the constant is the truncated integral \(\kappa_A\), increasing to \(\kappa_*\).

## The typical mass and the rare direction use separate amplitude

Let \(T_n=\{k:|k-nq|\le n^{2/3}\}\), and let \(\mathbf1_T,\mathbf1_k\) denote the corresponding multiplication projectors on the full word space. For every fixed \(A\), uniformly on \(|k-nr_*|\le A\sqrt n\), the **labeled** degree projection satisfies
\[
        \left\|\Pi_d\big(\mathbf1_T+\mathbf1_k/P(k)\big)\Pi_d\right\|
                         \le 1+o(1).                                      \tag{4}
\]
To reduce this positive operator, take a top eigenvector and subtract a transposed copy if it is nonradial. Both projections commute with all permutations. A nonzero antisymmetric difference factors as a one-degree pair contrast times a polynomial on the remaining bits. The two removed sites have exactly one failure on its support. The Rayleigh quotient is that for the residual degree cap and the count shifted by one. Conversely such a product attains its residual quotient. Recursion reduces the norm for this *sum* of observables to the maximum of the radial norms after \(h\) disjoint contrasts. This uses the same pair argument as for a single layer. [Labeled pair reduction](full-importance-cost-of-squared-failure-polynomials.md)

In the residual problem put \(m=n-2h,\ k'=k-h,\ d'=\min(m,d-h)\). A missing shell has zero rare term. Write \(P_h=P_{m,d'}(k')\) for its radial capacity when present. For fixed \(h\),
\[
 \frac{P_h}{P(k)}\longrightarrow \rho^h,\qquad
 \rho=e^{-s_*-t_*-2\Lambda_*}<1 .
\]
The compact prefactors and geometric sums in the two capacities have ratio tending to one. Taylor expansion of their exponents gives, per removed pair,
\[
 -2e+(2r_*-1)e_r+(2\theta-1)e_x
 =-2\Lambda_*-t_*-s_*=\log\rho
\]
at the contact \(e=s_*\theta+t_*r_*+\Lambda_*\). The estimate for all growing \(h\) uses the fixed-\(A\) window. For \(h\le\epsilon n\), the residual compact prefactor bound and the positive tensor tilt give \(P_h/P(k)\le C_A\rho^h\). Indeed \(P(k)\) is within fixed factors of \(n^{-1}e^{s_*d+t_*k+n\Lambda_*}\) on this window by tangency. For \(h>\epsilon n\) the tensor bound without the prefactor gives \(C_A n\rho^h\). The typical term has norm at most one. This proves (4) for any sequence with \(h\to\infty\).

For fixed \(h\), the normalized residual rare vector has the same limit (2). Its full-space probability of \(T_n\) tends to zero. To see this, consider the **uncompressed** operator \((h+V_m)/n\), which measures the actual fraction of failures. At degree \(j\) its diagonal is \([h+mp+(1-2p)j]/n\), and its entry to \(j+1\) is \(-\sqrt{p(1-p)(j+1)(m-j)}/n\). These follow by acting on one factor at a time in the normalized symmetric tensor basis. Near \(j=d'\) the entries tend to \(a=p+(1-2p)\theta\) and \(b=-\sqrt{p(1-p)\theta(1-\theta)}\ne0\). [Standard Krawtchouk recurrence](https://dlmf.nist.gov/18.22#T1)

For a vector supported within a fixed number of degrees of \(d'\), each fixed moment of this operator is a finite sum over nearest-neighbor paths, so it tends to the corresponding moment of \(aI+b(S+S^*)\) on the two-sided integer line, where \(S\) is translation by one. Both ends of the full degree interval recede to infinity. The limiting spectral measure for a finite vector is the image of its squared Fourier polynomial times \(d\phi/(2\pi)\) under \(a+2b\cos\phi\). It has no atom at \(q\). Polynomial approximation on a fixed compact interval gives weak convergence from the moments. Truncating (2) to finitely many degrees changes expectations of bounded tests by arbitrarily little. A fixed continuous majorant of the shrinking interval at \(q\), followed by shrinking its support, proves that the \(T_n\) probability tends to zero. This proof also gives uniformity along the indicated \(k\)-window.

The compressed rare term in this radial sector is a rank-one projection onto that vector multiplied by \(P_h/P(k)\le1+o(1)\). The typical term \(B\) is a positive contraction. For the rare unit vector \(g\), \(\|Bg\|^2\le\langle g,Bg\rangle=o(1)\). Splitting any test vector along \(g\) and perpendicular to it gives norm at most \(1+o(1)\) for the sum. Taking the maximum over the sectors proves (4), including sequences where the maximizing sector varies with \(n\).

For any labeled mixture write \(\gamma=Q(T_n)\). Equation (4) gives \(Q(k)\le(1-\gamma+o(1))P(k)\) on the fixed rare window. The target gives \(T_n\) mass \(1-o(1)\), and the two windows are disjoint. Cauchy–Schwarz on the typical set and within each rare shell bounds its full cost below by
\[
 \frac{(1-o(1))^2}{\gamma}
 +\frac{(\kappa_A+o(1))X_n}{1-\gamma+o(1)}
 \ \ge\ \frac{[1-o(1)+\sqrt{(\kappa_A+o(1))X_n}]^2}{1+o(1)} .
\]
Zero proposal mass on a positive target event gives infinite cost. Sending \(A\to\infty\) proves the relative lower bound in (1), whether \(X_n\) vanishes, stays bounded away from both endpoints, or diverges.

## Exact proposal achieving the leading term

Give weight \(\epsilon=1/(n+1)\) to the uniform mixture of radial evaluation states over **all** counts. In the remaining mass give share \(u\) to the single radial state \(g_{k_0}\) and \(1-u\) to the projected target product used in the critical-window proof. The target neighborhood of \(q\) costs at most \((1+o(1))/[(1-\epsilon)(1-u)]\). Equations (2) and (3) bound the rare window contribution by \((\kappa_*+o(1))X_n/[(1-\epsilon)u]\).

The reserve gives every other count at least \(P(k)/(n+1)^2\). Near \(r_*\) but beyond \(L\sqrt{n\log n}\) in count, the Gaussian bound in the earlier proof gives a total \(O(n^2 X_n n^{-cL^2})\) before increasing \(L\). On compact regions away from \(r_*\) and the target neighborhood, that proof gives exponential slack, including the turning point, small counts and counts above the base mean. Taking \(L\) large makes all these costs \(o(1+X_n)\).

The sum of the two main bounds is minimized at \(u=\sqrt{\kappa_*X_n}/(1+\sqrt{\kappa_*X_n})\). An integer grid suffices. For \(n>2\), choose \(i\) nearest to \(1+(n-2)u\). Then \(i/n\ge(1-2/n)u\) and \(1-i/n\ge(1-2/n)(1-u)\). Both costs therefore retain their leading bounds. At native rational parameters the algorithm evaluates all \(n+1\) possible centers and chooses the best \(i/n\) for each by convexity. The earlier dyadic approximation to the projected target preserves its exponentially accurate typical behavior. All count probabilities and scores are rational with polynomial bit lengths. This gives deterministic polynomial-time scores and expected polynomial-time exact full native draws, without input of a contact or a critical fraction beyond the supplied degree cap. Completion by the exact native conditional preserves the computed moment. [Scored construction](../experiments/critical_degree_full_failure_moment.py)

At \(p=1/8,q=1/16\) the numerical constant is \(0.21780889\). At \(n=65536\) the exact polynomial coefficients give a normalized rare-window sum \(1.00818\) times the predicted truncated Gaussian, minimum squared overlap \(0.99964\) with the center vector over that window, and first pair-sector ratio \(0.99565\) times \(\rho\). The finite suite compares 1,566 rational center/weight choices, 86 full labeled joint-observable determinants against their radial sector products, 612 literal spectral moments and 24 microscopic draw probabilities. The cold constants and the warmed growing-size controls use different parameter values. [Finite and asymptotic controls](../experiments/check_sharp_critical_failure_window.py)
