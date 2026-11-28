# Full failure-law cost in the critical degree window

Let \(0<q<p<1\) be fixed, let \(\pi_q\) and \(\mu_p\) be the corresponding Bernoulli product laws on \(n\) labeled bits, and minimize \(C=\sum_x\pi_q(x)^2/Q(x)\) over all mixtures of squared degree-at-most-\(d\) polynomial densities against \(\mu_p\). At the critical fraction \(\theta=\theta(p,q)\) of the published variational formula, the optimal full moment grows as **\(\Theta_{p,q}(\sqrt n)\)** for \(d=\lfloor\theta n\rfloor\).

More generally there is a uniquely determined \(s_*>0\) such that for every fixed \(K\), uniformly for integer degrees with \(|\Delta|=|d-\theta n|\le K\log n\),
\[
 C_{\rm opt}(n,d)\asymp_{p,q,K}
       \max\{1,\sqrt n\,e^{-s_*\Delta}\}.                            \tag{1}
\]
Within this window bounded cost starts at \(\Delta=(\log n)/(2s_*)+O(1)\), in the sense that the cost is bounded precisely when the displacement below this center is bounded above. When the displacement above the center tends to infinity, an explicit mixture has moment tending to one. All logarithms here are natural. On both connected five-row printers of disjoint proper OR clauses, \(p=1/8\) and \(q\) is the actual positive cold failure probability. Exact native conditional completion preserves these bounds. The upper proposal accepts the integer degree as input and has polynomial-time exact native draws and scores at these rational parameters. [Critical fraction and fixed-margin theorem](the-critical-degree-for-full-failure-law-importance-sampling.md) · [Labeled layer maxima and printed completion](full-importance-cost-of-squared-failure-polynomials.md)

## The radial degree probability on an atypical shell

Write \(b_p(k)=\binom nk p^k(1-p)^{n-k}\), \(r=k/n\), \(x=j/n\), \(\alpha=(1-p)/p\), \(H(x)=-x\log x-(1-x)\log(1-x)\), and \(D(r\|p)\) for binary relative entropy. In the symmetric subspace the probability that the unit pure degree-\(j\) amplitude yields failure count \(k\) is
\[
 w_{n,k}(j)=\frac{b_p(k)}{\binom nj\alpha^j}\,
     \left([z^j](1+z)^{n-k}(1-\alpha z)^k\right)^2 .               \tag{2}
\]
This follows by multiplying the one-site orthogonal contrasts, summing over the \(j\)-subsets, and normalizing their squared norm. Conversely \(P_{n,d}(k)=\sum_{j\le d}w_{n,k}(j)\) is the maximal shell probability of a radial squared polynomial. It is attained by the normalized projection of the shell vector into these degrees.

Put \(\eta(r)=(\sqrt{p(1-r)}-\sqrt{(1-p)r})^2\). For \(0\le r<p\) and \(0<x<\eta(r)\), take the smaller positive saddle \(z\) solving
\[
 x=(1-r)\frac z{1+z}-r\frac{\alpha z}{1-\alpha z}.
\]
At \(r=0\) this is \(x/(1-x)\). In the interior the quadratic has coefficients \(\alpha(1-x),-[1-(1+\alpha)r-(1-\alpha)x],x\). The smaller root lies below \(1/\alpha\) and has positive
\[
 v=z\left(\frac{1-r}{(1+z)^2}-\frac{\alpha r}{(1-\alpha z)^2}\right).
\]
The maximum of the saddle's right side on its increasing branch is \(\eta(r)\), as follows by setting its derivative to zero. Define
\[
 e(r,x)=-D(r\|p)+2[(1-r)\log(1+z)+r\log(1-\alpha z)-x\log z]
                                  -H(x)-x\log\alpha .              \tag{3}
\]

On any compact subset of this region bounded away from \(r=0\), the following estimates are uniform:
\[
 w_{n,k}(j)=(1+o(1))\frac{\sqrt{x(1-x)/[r(1-r)]}}{2\pi n v}
                    e^{ne(r,x)},\qquad
 P_{n,j}(k)\asymp n^{-1}e^{ne(r,x)}.                               \tag{4}
\]
On compacts allowing \(r=0\), the first probability is between \((n+1)^{-O(1)}e^{ne}\) and \((n+1)^{O(1)}e^{ne}\). These estimates concern the lower forbidden part of the spectrum.

For a direct proof of (4), integrate the coefficient in (2) on the circle of radius \(z\). With \(u=\sin^2(\phi/2)\) the log modulus per site relative to its value at angle zero is
\[
 \tfrac12(1-r)\log[1-4zu/(1+z)^2]
 +\tfrac12r\log[1+4\alpha zu/(1-\alpha z)^2]\le-2vu .
\]
Near zero the centered complex log integrand per site is \(-v\phi^2/2+O(|\phi|^3)\), by the saddle equation. The remainder is uniform on the compact set. On \(|\phi|\le n^{-2/5}\) the cubic error in the exponential is \(o(1)\). The rest is exponentially small in \(n^{1/5}\) relative to the unscaled integrand by the modulus bound. The coefficient is therefore positive eventually and equals its modulus at zero divided by \(z^j\sqrt{2\pi n v}\), times \(1+o(1)\). Stirling's formula gives the first estimate; the binomial type bounds give the endpoint version. The derivative
\[
               e_x=\log\frac{x}{\alpha(1-x)z^2}>0
\]
uses the product of the two quadratic roots and the choice of the smaller one. Thus terms a bounded distance below \(j\) have a uniformly geometric upper envelope relative to the last term. To see this also for much smaller degrees, apply the circle modulus bound without a prefactor for every \(i<j\), together with the binomial type bounds. Its exponent is \(e(r,i/n)\), continuous down to degree zero with \(e(r,0)=-D(r\|p)\). Below half the compact interval's smallest degree fraction, monotonicity gives a uniform exponential gap from \(e(r,j/n)\). Above that cutoff the first estimate and the positive minimum of \(e_x\) give the geometric sum. This proves the cumulative estimate.

At the turning point \(x=\eta(r)\), the continuous limit of \(e(r,x)\) is zero. Indeed \(z^2=x/[\alpha(1-x)]\) there, with \(1+z=\sqrt{(1-r)/[(1-p)(1-x)]}\) and \(1-\alpha z=\sqrt{r/[p(1-x)]}\). Substituting gives zero in (3). No uniform saddle expansion at the turning point is needed.

## The single contact that determines the cost

Set \(V=\operatorname{diag}(0,1)\), \(J=I-u_pu_p^T\), \(u_p=(\sqrt{1-p},\sqrt p)^T\), and \(M(s,t)=e^{-tV/2}e^{-sJ}e^{-tV/2}\), with \(\Lambda=\log\lambda_{\max}M\). Recall
\[
 \theta=\sup_{s>0,t\in\mathbb R}
       [2\log(1-q+qe^{-t/2})-\Lambda(s,t)]/s,\qquad \theta>\eta(q)>0.
\]
The strict lower bound is the published small-tilt certificate. A positive maximum has \(y=e^{-t/2}<1\): at \(y\ge1\), the rank-one lower bound \(e^{-sJ}\succeq u_pu_p^T\) gives \(\lambda_{\max}\ge1-p+py^2\ge(1-q+qy)^2\). For \(y\le1\), the ground diagonal gives \(\lambda_{\max}\ge1-p+pe^{-s}\), so the quotient tends to at most zero uniformly as \(s\to\infty\). At the other end, Cauchy–Schwarz applied to \(\langle u_q,e^{-tV/2}u_q\rangle\) after inserting \(e^{sJ/2}e^{-sJ/2}\) bounds the quotient by \(s^{-1}\log[1-\eta(q)+\eta(q)e^s]\). Its limit is \(\eta(q)\). A maximum therefore exists with \(0<s_*<\infty\). It has \(0<y_*<1\), because at \(y=0\) the numerator's logarithm has positive right derivative and the top eigenvalue has zero derivative in \(y\). Strict Jensen on \(1-p+pe^{-s}>e^{-ps}\) gives \(\theta<p\). Write \(t_*=-2\log y_*\) and
\[
                        r_* = \frac{q y_*}{1-q+q y_*}\in(0,q).
\]
At this tilt \(s_*\theta+t_*r_*+\Lambda_*=-2D(r_*\|q)\) by the elementary binomial tilt identity.

Let \(r_t\in(0,q)\) satisfy \(\eta(r_t)=\theta\), and define \(E(r)=-2D(r\|q)-e(r,\theta)\) on \([0,r_t]\). Then \(E\le0\). If \(E(r)>0\) in the forbidden region, the same strict gap persists at a slightly larger fixed fraction \(x>\theta\) still below \(\eta(r)\). The circle upper bound and monotonicity just proved give \(P_{n,\lfloor xn\rfloor}(k)\le(n+1)^{O(1)}e^{ne(k/n,\lfloor xn\rfloor/n)}\) for \(k/n\to r\). Every radial mixture would have exponentially large moment from this single shell. The published above-threshold theorem constructs a radial mixture with moment tending to one, giving the contradiction. At \(r=r_t\) the turning identity gives \(E=-2D(r_t\|q)<0\).

For any tilt the positive operator bound on the projected shell gives
\[
 P_{n,d}(k)\le e^{sd+tk+n\Lambda(s,t)}.                            \tag{5}
\]
Indeed the degree projector is bounded by \(e^{s(d-J_n)}\), and the shell diagonal after further tilting \(V_n\) is bounded by the tensor operator norm. At \(r_*\), (5) forces an exponentially small shell capacity at fraction \(\theta\). If \(\eta(r_*)<\theta\), the product vector \(u_{r_*}^{\otimes n}\) projects into the allowed degrees with exponentially small discarded norm by a binomial tail. Its original overlap with the nearest shell is at least an inverse polynomial, since that shell is a binomial mode up to integer rounding. This contradicts (5). If \(\eta(r_*)=\theta\), apply (4) at a slightly smaller fixed degree and use \(e\to0\) at the turning point for the same contradiction. Thus \(0<r_*<r_t\). In this interior region (4) and (5), by integer approximation followed by a limit, give \(e(r,x)\le sx+tr+\Lambda(s,t)\) for all fixed tilts. At \((r_*,\theta)\) this and \(E\le0\) give equality. Differentiating the touching affine upper bound gives \(e_x(r_*,\theta)=s_*\) and \(e_r(r_*,\theta)=t_*\).

The equality point is a unique nondegenerate maximum of \(E\). Differentiating (3) with \(x=\theta\) fixed yields
\[
 E''(r)=-\frac1{r(1-r)}
    +\frac{2}{v}\left[\frac{z(1+\alpha)}{(1+z)(1-\alpha z)}\right]^2 .
\]
The ratio of the positive term to the magnitude of the negative one is
\[
 T(r)=\frac{2rz(1+\alpha)^2}
              {(1-\alpha z)^2-\alpha r(1+z)^2/(1-r)}.
\]
On \((0,r_t)\), \(z\) increases strictly with \(r\) by the saddle equation and \(v>0\). The numerator increases and the positive denominator decreases to zero. Thus \(T\) increases from zero to infinity and \(E''\) changes sign exactly once, from negative to positive. Also \(E'(0+)=+\infty\) since \(z(0)=\theta/(1-\theta)<1/\alpha\). As \(E\le0\), \(E(r_t)<0\), and there is an interior contact at zero height, it must be the single strict maximum on the concave portion. This proves \(E''(r_*)<0\), uniqueness of \(r_*\), and then uniqueness of \(s_*\) and \(t_*\) from the two derivatives. [Diagnostic for the contact equations](../experiments/critical_degree_full_failure_moment.py)

## A lower bound for every labeled mixture

The exact maximum \(A_k\) of the \(k\)-shell probability over all labeled squares is the largest radial projection after removing \(h\) disjoint antisymmetric pairs. Its candidates are \(P_{n-2h,d-h}(k-h)\) with \(0\le h\le\min(d,k,n-k)\), capping the residual degree at \(n-2h\) if necessary. This decomposition follows by antisymmetrizing a maximizing eigenvector in a pair, which factors out the degree-one difference of the two labeled bits and forces one failure in that pair. [Exact labeled capacity](full-importance-cost-of-squared-failure-polynomials.md)

For \(|k-nr_*|\le\sqrt n\), uniformly throughout the logarithmic degree window,
\[
                  A_k\le C_0 n^{-1}e^{s_*d+t_*k+n\Lambda_*}.        \tag{6}
\]
For \(h\le\epsilon n\) with \(\epsilon>0\) sufficiently small, the residual shell and degree fractions lie in a compact interior forbidden region. Apply the upper bound in (4) and then \(e(r,x)\le s_*x+t_*r+\Lambda_*\). Relative to the exponent in (6) there is a factor
\[
 \rho^h,\qquad \rho=e^{-s_*-t_*-2\Lambda_*}
             =\lambda_{\min}(M_*)/\lambda_{\max}(M_*)<1.
\]
The identity follows from the determinant; the two eigenvalues differ since the off-diagonal entry is positive. For \(h>\epsilon n\), use (5) directly on the residual space with degree upper bound \(d-h\). The same factor \(\rho^h\) pays the entire \(n^{-1}\) prefactor. Taking the maximum proves (6).

Cauchy–Schwarz within each shell bounds the full cost of every mixture below by \(\sum_k b_q(k)^2/A_k\). In this window \(b_q(k)^2\asymp n^{-1}e^{-2nD(k/n\|q)}\). At the contact the exponent agrees with (6) for \(d=\theta n\), and its derivative in the shell fraction agrees since \(-2D'(r_*\|q)=t_*\). Its quadratic remainder on the stated window is bounded in the exponent. Each of the order-\(\sqrt n\) shells contributes at least a constant times \(e^{-s_*\Delta}\). Combining with \(C\ge1\) proves the lower half of (1).

## A single pure degree covers the rare shells together

Use the normalized pure degree-\(d\) amplitude from (2), a uniform mixture of normalized radial evaluation kernels on every shell, and the normalized projection of \(u_q^{\otimes n}\) into degree at most \(d\). Let the first two components together form an equally weighted reserve of total weight \(\beta\), with the projected product as the remaining component.

Near \(r_*\), divide the target shell probability squared by the probability from that single pure degree. By (4), the ratio is at most a constant times \(\exp[-2nD(r\|q)-ne(r,d/n)]\). The prefactors cancel uniformly since \(r_*\) is interior. Taylor expansion at \(\theta\) and nondegeneracy show that this is at most
\[
                   C_1 e^{-s_*\Delta}e^{-c n(r-r_*)^2}.
\]
Indeed \(e_x(r,\theta)-s_*=O(|r-r_*|)\), and the term \(O(|\Delta||r-r_*|)\) is absorbed by half the Gaussian exponent plus \(O((\log n)^2/n)\). Summing over all these counts costs \(O(\sqrt n e^{-s_*\Delta})\) before the reserve weight. On compact forbidden shells away from the contact and turning point, \(E<0\) by a uniform margin. The polynomial prefactor estimate, including at zero, suffices for exponentially small total cost.

The other shell regions require only coarse controls. In a fixed neighborhood of \(r_t\) choose a slightly smaller fixed fraction \(x<\theta\) so that \(e(r_t,x)>-2D(r_t\|q)\), using its zero limit at the turning point. Shrink the neighborhood so \(x<\eta(r)\) and the strict inequality holds uniformly. The reserve's evaluation kernel targeted at each count has hit probability at least its pure degree-\(\lfloor xn\rfloor\) weight, yielding exponentially small cost even after the factor \(n+1\) for choosing the shell. For \(r_t+\epsilon\le r\le p\), \(\eta(r)\) is below \(\theta\) by a fixed amount. Projecting the product \(u_r^{\otimes n}\) therefore proves an inverse-polynomial shell hit uniformly. The evaluation kernel attains at least that much. Outside any neighborhood of \(q\) the target probabilities there are exponentially small. For \(r\ge p\) the degree-zero component already gives the evaluation kernel hit at least \(b_p(k)\), and \(b_q(k)\le b_p(k)\) with exponentially little target mass. These intervals can be chosen to overlap at their endpoints.

Near \(r=q\), the projected product itself gives each shell at least \((1-e^{-\Omega(n)})b_q(k)\) on a sufficiently small fixed neighborhood, since the discarded norm is exponentially small at the strict gap \(\theta>\eta(q)\). This yields total cost at most
\[
 (1-\beta)^{-1}(1+e^{-\Omega(n)})
       + O\big((\sqrt n e^{-s_*\Delta}+e^{-\Omega(n)})/\beta\big).
\]
Use \(\beta=1/2\) when the rare-shell sum is bounded below, or a dyadic share comparable to the square root of that bound when it tends to zero. This proves (1) and the convergence-to-one statement.

At the rational native parameters the degree basis and evaluation kernels have rational coefficients up to scalar. The projected product can use an exponentially accurate rational one-site amplitude as in the published fixed-margin construction. Exact comparison over dyadic reserve weights chooses a share with the promised estimate. All count masses, full-word atom scores and draws take polynomial bit work, with expected polynomial time for random integer selection. A complete microscopic word of native mass \(\pi(z)\) on shell \(k\) receives proposal mass \(\pi(z)Q(k)/b_q(k)\) under exact conditional completion. For any completion preserving the drawn failure indicators, Cauchy–Schwarz within their fibers gives the same physical lower bound. [Exact proposal and native score](../experiments/critical_degree_full_failure_moment.py)

The finite suite checks 81 rational mixtures, 139 exact labeled layer pencils and 24 complete word scores by replaying their elementary random choices. On both original printers at \(n=16\) the certified degree is one and the optimum is between 2.57775332 and 2.57776914. The two actual cold parameters are of order \(10^{-78}\); their numerical contact ratios \(r_*/q\) are about 0.41421356. These finite sizes do not display a populated Gaussian window around that cold contact. At the warmer coefficient control \(p=1/8,r=1/64,x=1/32\), the ratio of the exact pure-degree weight to the leading prefactor in (4) progresses from 0.95910 at \(n=256\) to 0.99930 at \(n=16384\). [Finite certificates and warmed controls](../experiments/check_critical_degree_full_failure_moment.py)

The sharp leading constant and the full limiting crossover follow by jointly pricing the typical mass and the common rare-count direction. [Leading moment throughout the logarithmic window](the-leading-full-moment-in-the-critical-failure-degree-window.md)
