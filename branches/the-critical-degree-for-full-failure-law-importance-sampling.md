# The critical degree for full failure-law importance sampling

For \(0<q<p<1\), let \(\pi_q,\mu_p\) be Bernoulli product measures on \(n\) failure bits. A proposal of degree \(d\) is a convex mixture of laws \(f^2\mu_p/\mathbb E_{\mu_p}f^2\) with \(\deg f\le d\). Its reverse importance moment is \(C(\pi_q,Q)=\sum_x\pi_q(x)^2/Q(x)\). Define
\[
 u_r=(\sqrt{1-r},\sqrt r)^T,\qquad V=\operatorname{diag}(0,1),\qquad J=I-u_pu_p^T .
\]
For \(s>0,t\in\mathbb R\) put
\[
 M(s,t)=e^{-tV/2}e^{-sJ}e^{-tV/2},\qquad
 \Lambda(s,t)=\log\lambda_{\max}M(s,t),\qquad
 \theta(p,q)=\sup_{s>0,\ t\in\mathbb R}
 \frac{2\log(1-q+qe^{-t/2})-\Lambda(s,t)}{s}.
\]
All logarithms are natural. For **every fixed \(\delta<\theta\)** and \(d/n\le\delta\), every degree-\(d\) proposal costs \(C\ge\exp(cn)\). For **every fixed \(\delta>\theta\)** and \(d/n\ge\delta\), an explicit mixture of at most \(n+2\) radial squared polynomials has \(C=1+O(e^{-c'n})\). The constants may depend on \(p,q,\delta\). The boundary sequence \(d=\lfloor\theta n\rfloor\) has now been resolved, including its floor factor and the leading moment throughout the logarithmic degree window. [Critical-window theorem](the-leading-full-moment-in-the-critical-failure-degree-window.md)

On the connected printers of disjoint proper OR triples, \(p=1/8\) and each printer specifies its own fixed rational \(q=H_0/(H_0+3H_1+3H_2+H_3)\). The proposal draws the failure bits, then uses the true native conditional to complete all remaining bits. This preserves \(C\) exactly. Above the critical fraction the mixture can be chosen rational, sampled exactly in expected polynomial bit time, and scored exactly in deterministic polynomial bit time at these parameters. Its degree fraction satisfies \(\eta(q)<\theta\le\eta(q/4)\) for the two native laws, where \(\eta(r)=(\sqrt{p(1-r)}-\sqrt{(1-p)r})^2\). [Native parameters and estimates on the degree](degree-bounds-for-the-full-cold-failure-law.md) · [Full failure-layer optimization](full-importance-cost-of-squared-failure-polynomials.md)

## Tensor bound and loss-layer generating function

Write \(J_n,V_n\) for the sums of the one-site operators on the \(n\) factors. Degree-\(d\) amplitudes \(f\sqrt{\mu_p}\) lie in the spectral subspace \(J_n\le d\). Cauchy–Schwarz tested with the positive observable \(e^{-tV_n/2}\) gives
\[
 C(\pi_q,Q)\ge \exp\big\{n[2\log(1-q+qe^{-t/2})-\Lambda(s,t)-sd/n]\big\}.
\]
Indeed, insert \(e^{-sJ_n/2}e^{sJ_n/2}\) before a normalized component amplitude in its tilted norm \(\|e^{-tV_n/2}f\sqrt{\mu_p}\|\). The first two factors have squared operator norm \(e^{n\Lambda}\) by tensorization, and the remaining squared norm is at most \(e^{sd}\). Averaging gives the same upper bound on the proposal expectation. Either sign of \(t\) is permitted. Taking one pair with ratio above \(\delta\) proves the exponential part. The exact product is itself a degree-\(n\) tilt, so \(\theta\le1\). The earlier small-\(s,t\) certificate proves \(\theta>\eta(q)\) for every fixed \(0<q<p\) by the same local two-dimensional computation. [Strict lower certificate](degree-bounds-for-the-full-cold-failure-law.md)

Let \(|k\rangle\) be the unit vector uniform on the \(k\)-failure layer in the point basis, and \(|j\rangle_J\) the symmetric unit vector on degree level \(j\) in the tensor basis diagonalizing \(J\). These are two orthonormal bases of the permutation-invariant subspace. Put
\[
 w_{n,k}(j)=|\langle k|j\rangle_J|^2,\quad
 F_n(k,s)=\sum_{j=0}^n w_{n,k}(j)e^{-sj},\quad
 H(r,s)=\inf_{t\in\mathbb R}\,[\Lambda(s,t)+tr].
\]
For \(r=k/n\) there is a uniform finite bound
\[
 (n+1)^{-1}e^{nH(r,s)}\ \le\ F_n(k,s)\ \le\ e^{nH(r,s)} .       \tag{1}
\]
For each \(t\), \(e^{-tk}F_n(k,s)=\langle k|M(s,t)^{\otimes n}|k\rangle\le e^{n\Lambda}\), proving the upper bound. For \(0<r<1\) write
\[
 e^{-sJ}=\begin{pmatrix}A&B\\B&E\end{pmatrix},
 \quad A=1-p+pe^{-s},\quad E=p+(1-p)e^{-s},\quad
 B=\sqrt{p(1-p)}(1-e^{-s}).
\]
With \(R=\sqrt{r/(1-r)}\), choose \(y=e^{-t/2}\) as the unique positive root of \(Ey^2+B(1/R-R)y-A=0\). Then \(u_r\) is the positive top eigenvector of \(M(s,t)\), and \(\lambda_{\max}=A+ByR\). Its product eigenvector contributes \(e^{n\Lambda}\binom nk r^k(1-r)^{n-k}\) to the displayed diagonal. The binomial mass is at least \(1/(n+1)\) because \(k\) is a mode. This choice also attains the infimum in \(H\). The derivative \(\partial_t\Lambda=-\langle u_r,V u_r\rangle=-r\) follows by differentiating the eigenvalue equation. Convexity follows from \(\Lambda(s,t)=\lim_{m\to\infty}m^{-1}\log\operatorname{tr}(M(s,t)^m)\), whose finite traces are positive sums of exponentials of affine functions of \(t\).

The endpoint values \(F_n(0,s)=A^n\), \(F_n(n,s)=E^n\) give (1) there. The root equation gives \(y/R\to A/B\) as \(r\downarrow0\) and \(y/R\to B/E\) as \(r\uparrow1\). Substitution in \(H=\log(A+ByR)-2r\log y\) yields \(\log A,\log E\) at the endpoints, also obtained by sending \(t\) to \(+\infty,-\infty\) respectively in the infimum. Consequently \(H\) is continuous in \(r\) on \([0,1]\) for every \(s>0\), and real analytic in \(s>0\) for every fixed \(r\), including both endpoints.

## Recovering the cost of a layer below a fixed degree

Consider any sequence \(k_n/n\to r\in[0,1]\), including along a subsequence of dimensions. From (1), \(n^{-1}\log F_n(k_n,s)\to H(r,s)\). As a limit of scaled log generating functions, \(H\) is convex and decreasing in \(s\). Set \(H(r,0)=0\), its continuous extension since \(-s\le H(r,s)\le0\). Also \(H(r,s)\ge -D(r\|p)\), where \(D\) is binary relative entropy. Indeed the \(j=0\) term of \(F_n\) is \(\binom n{k_n}p^{k_n}(1-p)^{n-k_n}\).

For \(0<x<\delta\) put \(I(r,x)=\sup_{s\ge0}[-H(r,s)-sx]\). Then
\[
 \liminf_{n\to\infty}\frac1n\log\sum_{j\le \lfloor\delta n\rfloor}w_{n,k_n}(j)
 \ \ge\ -I(r,x).                                               \tag{2}
\]
To prove this, tilt \(w_{n,k_n}(j)\) proportionally to \(e^{-sj}\) at any fixed \(s>0\), and write \(m(s)=-\partial_s H(r,s)\). Under the tilted distribution \(j/n\) concentrates exponentially about \(m(s)\). For an upper deviation by \(\alpha>0\), exponential Markov with \(0<u<s\) gives the scaled log bound \(H(r,s-u)-H(r,s)-u(m(s)+\alpha)<0\) for sufficiently small \(u\). The lower deviation uses \(s+u\). Whenever \(m(s)<\delta\), undoing the tilt on a fixed width-\(\alpha\) neighborhood inside the allowed degree upper bound, then sending \(\alpha\downarrow0\), proves that the left side of (2) is at least \(H(r,s)+s m(s)\).

The supremum defining \(I\) is attained at finite \(s\), since \(H\) is bounded below and \(x>0\). If it is attained at \(s>0\), differentiation gives \(m(s)=x<\delta\), proving (2). If it is attained at zero, convexity gives \(m(s)\le x\) for every \(s>0\). Sending \(s\downarrow0\) in the preceding bound gives zero as required. The proof applies unchanged to shells with \(k_n=o(n)\) or \(n-k_n=o(n)\).

Fix \(\theta<x<\delta\le1\). The defining inequality for \(\theta\), together with
\[
 -2D(r\|q)-tr\le 2\log(1-q+qe^{-t/2}),
\]
gives \(-H(r,s)-sx\le 2D(r\|q)-s(x-\theta)\) for every \(s>0\). The entropy inequality is the binomial log moment bound optimized over the Bernoulli parameter \(r\), valid also at \(0,1\). At \(s=0\) the left hand side is zero. Thus for every \(r\ne q\), \(I(r,x)<2D(r\|q)\), by evaluating at a finite maximizer. Writing \(b_q(k)=\binom nk q^k(1-q)^{n-k}\) and \(P_{n,d}(k)=\sum_{j\le d}w_{n,k}(j)\), we obtain for every fixed neighborhood of \(q\) a constant \(\gamma>0\) such that
\[
 \frac{b_q(k)^2}{P_{n,d}(k)}\le e^{-\gamma n}                  \tag{3}
\]
outside that neighborhood for all sufficiently large \(n\). Otherwise take a sequence of offending maximizers on the closed complement with exponent tending to a nonnegative value, and a subsequence \(k_n/n\to r\). The binomial type bound and (2) bound its upper exponent by \(-2D(r\|q)+I(r,x)<0\).

## An exactly scorable mixture with nearly unit moment

The normalized projection of \(|k\rangle\) onto symmetric degrees \(j\le d\) has probability \(P_{n,d}(k)\) of returning to layer \(k\). This projection is nonzero since the degree-zero component has positive overlap. Its polynomial in \(V_n\) is proportional to the radial evaluation kernel for the binomial inner product. At rational \(p\) it has rational coefficients up to a common scalar, obtained by solving the Gram system for evaluation at \(k\) on \(1,V_n,\ldots,V_n^d\). Let \(Q_{\mathrm{res}}\) be the uniform mixture over these \(n+1\) normalized squared-polynomial laws.

For the main component, project \(u_q^{\otimes n}\) onto degrees through \(d\), then normalize. The discarded squared norm is the upper tail of \(\operatorname{Bin}(n,\eta(q))\), exponentially small since \(\delta>\theta>\eta(q)\). The resulting amplitude has Euclidean distance \(\le e^{-\kappa n}\) from \(u_q^{\otimes n}\) for some fixed \(\kappa>0\) and large \(n\). Choose the neighborhood of \(q\) so small that \(D(r\|q)<\kappa/2\) throughout. There \(\sqrt{b_q(k)}\ge e^{-\kappa n/4}/\sqrt{n+1}\), so the main component's probability on each such shell is at least \((1-e^{-\Omega(n)}) b_q(k)\). For rational \(p,q\), replace the one-site failure-to-success ratio of the polynomial, \(\sqrt{q(1-p)/(p(1-q))}\), by its nearest positive \(n\)-bit dyadic approximation for sufficiently large \(n\). The normalized one-site amplitude then changes by \(O_{p,q}(2^{-n})\). Telescoping its tensor powers and applying the same projection preserves an exponentially small Euclidean error. Reducing \(\kappa\) if necessary preserves the neighborhood argument.

Mix \(Q_{\mathrm{res}}\) into this main component with weight \(2^{-\lceil cn\rceil}\), where \(0<c\log2<\gamma\) in (3). All components are radial, so the full moment is exactly the sum of the count-mass ratios. Inside the neighborhood its contribution is at most \(1+e^{-\Omega(n)}\). Outside it is at most \((n+1)^2\,2^{\lceil cn\rceil}e^{-\gamma n}\). Finally \(C\ge1\), proving the estimate. One can dispense with selecting \(c\) from these estimates. Compute the exact moment for each dyadic reserve weight \(2^{-h}\), \(0\le h\le n\), and use the smallest exact moment. The proved guarantee uses a sufficiently small \(c<1\) and this menu contains its weight. The dyadic main component and every reserve component take polynomially many rational operations with polynomial-size integers, using binomial weights, rational Gram systems, and exact count draws followed by uniform choices within the count. Finitely many dimensions before the central estimates apply can always use the base law.

The finite checker compares (1) directly with the positive binomial contraction for every shell, verifies the arbitrary-\(t\) inequality on both signs, and tests the degree spectral expansion independently. [Finite tensor check](../experiments/check_critical_failure_tilt.py) · [Exact mixture draw and score](../experiments/thermal_failure_layer_cost.py)
