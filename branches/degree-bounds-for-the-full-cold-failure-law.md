# Degree bounds for the full cold failure law

On the connected native printing of \(n\) disjoint proper OR triples, let \(I_i\) be the indicator of the \(i\)-th source clause failing. The uniform source law induces independent Bernoulli variables of parameter \(p=1/8\). The native thermal law induces independent Bernoulli variables of parameter
\[
 q=\frac{H_0}{H_0+3H_1+3H_2+H_3}.
\]
Here \(H_j\) is the one-clause native mass at a specified source triple with \(j\) true literals, after summing its local variables at a common anchor. Both anchor values have the same factor. At \(t=2^{-256}\) the literal tables give \(H_0\le257t\) and \(H_j\ge18\) for \(1\le j\le3\) on both printers. In particular \(0<q<3t\). Conditioning the full microscopic target on the labeled failure word and drawing from this conditional preserves the importance moment of the failure proposal exactly. This conditional includes the choice among the seven satisfying truth words of each successful clause. [Original tables and native printing](sat-loss-at-five-row-private-junctions.md)

Write \(\mu\) for the Bernoulli-\(p\) product base, \(\pi_q\) for the Bernoulli-\(q\) product target, and \(C(\pi_q,Q)=\sum_x\pi_q(x)^2/Q(x)\), with infinite cost when a target atom is missing. Allow arbitrary convex mixtures of proposals \(f^2\mu/\mathbb E_\mu f^2\) for polynomials of degree at most \(d\) in the labeled \(I_i\). Put
\[
 \eta(r)=\bigl(\sqrt{p(1-r)}-\sqrt{(1-p)r}\bigr)^2.
\]
For each fixed \(0<q<p\) there are constants \(c(q),\epsilon(q)>0\) such that **every mixture costs at least \(\exp(c(q)n)\) for \(d/n\le\eta(q)+\epsilon(q)\)**. For \(0<q\le1/4096\), **every fixed degree fraction above \(\eta(q/4)\) admits a mixture with \(C=O(n^2)\)**. This includes each of the two literal native parameters. A [two-parameter variational formula](the-critical-degree-for-full-failure-law-importance-sampling.md) identifies the critical fraction inside this interval. At the native penalty the fraction lies strictly between $1/8-4\cdot10^{-39}$ and $1/8$, since $q<3\cdot2^{-256}$ and $2\sqrt{p(1-p)q}<4\cdot10^{-39}$. The verifier's less demanding loss cutoff has its own degree threshold. [Verified-word threshold](the-polynomial-degree-needed-to-tilt-independent-clause-loss.md) · [Finite layer optimization](full-importance-cost-of-squared-failure-polynomials.md)

## A two-dimensional lower certificate

Use the orthonormal point basis for one-site amplitudes, so the amplitude of a normalized polynomial is \(f(x)\sqrt{\mu(x)}\) on the full cube. Write \(u_r=(\sqrt{1-r},\sqrt r)^T\), \(J=I-u_pu_p^T\), and \(V=\operatorname{diag}(0,1)\). Sums \(J_n,V_n\) of their \(n\) individual copies count orthogonal polynomial degree and failed sites, respectively. The degree-\(d\) amplitudes belong to the spectral space \(J_n\le d\). For any \(a,b\ge0\),
\[
 C(\pi_q,Q)\ \ge\
 \left[
 \frac{(1-q+q e^{-b/2})^2}
 {e^{a d/n}\|e^{-bV/2}e^{-aJ/2}\|_{\rm op}^{\,2}}
 \right]^n.                                                   \tag{1}
\]
Indeed Cauchy–Schwarz with observable \(e^{-b V_n/2}\) bounds the moment below by the square of its target expectation divided by \(\mathbb E_Q e^{-bV_n}\). For a unit degree-\(d\) amplitude \(v\), insert \(e^{-aJ_n/2}e^{aJ_n/2}\) immediately before \(v\) in \(\|e^{-b V_n/2}v\|\). Tensorization and the support of \(v\) bound the squared norm by the denominator in (1) raised to the \(n\)-th power. Averaging works for every mixture.

Choose \(A=-1/\eta'(q)>0\). The smaller eigenvalue of \(H=V+AJ\) is \(q+A\eta(q)\). To see this, its negative off-diagonal allows a nonnegative unit minimizing vector. Its Rayleigh quotient on \(u_r\) is \(r+A\eta(r)\). The strictly convex function \(\eta(r)=p+(1-2p)r-2\sqrt{p(1-p)r(1-r)}\) decreases on \((0,p)\), so the minimum occurs at \(r=q\). With \(a=Ab\), the squared norm in (1) is the top eigenvalue of \(e^{-AbJ/2}e^{-bV}e^{-AbJ/2}\). The Taylor coefficients of this symmetric product through order two equal those of \(e^{-bH}\). The operator-norm remainder is \(O_q(b^3)\), hence the logarithm of its top eigenvalue is \(-b(q+A\eta(q))+O_q(b^3)\). On the numerator side,
\[
 2\log(1-q+q e^{-b/2})
   =-qb+\tfrac14 q(1-q)b^2+O_q(b^3).
\]
At \(d/n=\eta(q)\) the logarithm of the bracket in (1) is positive at all sufficiently small fixed \(b>0\). Fix one such \(b\). Increasing the degree fraction by \(\epsilon\) subtracts exactly \(Ab\epsilon\) from this logarithm. Taking \(\epsilon\) below half the positive margin divided by \(Ab\) gives the claimed exponential bound. Formula (1) also permits direct finite evaluation of a chosen certificate.

## A proposal covering every failure count

Put \(r_0=q/4\), \(\delta_0=\eta(r_0)\), and fix \(d/n\ge\delta>\delta_0\). Write \(b_r(k)=\binom nk r^k(1-r)^{n-k}\). Choose a label \(k\) uniformly from \(0,\ldots,n\), then run the construction below for that label. Every component, after averaging any sampled subset of indices, is invariant under permutations of the \(n\) sites. Thus on failure words the moment of the mixture is its count moment \(\sum_k b_q(k)^2/Q(V_n=k)\).

* For \(r_0\le k/n\le p\), set \(r=k/n\). The product amplitude \(u_r^{\otimes n}\) has squared norm discarded above degree \(d\) equal to \(\Pr[\operatorname{Bin}(n,\eta(r))>d]\). This is at most \(e^{-c n}\) uniformly, since \(\eta(r)\le\delta_0<\delta\). Its original norm on layer \(k\) is \(\sqrt{b_r(k)}\ge1/\sqrt{n+1}\), as \(k\) is a mode. The normalized projection onto degrees through \(d\) has \(k\)-layer mass at least \(1/[4(n+1)]\) for all sufficiently large \(n\). This is a radial squared-polynomial proposal. An exact rational replacement maximizes the mass on layer \(k\) among radial squared polynomials of the same degree. Its polynomial is the reproducing kernel at \(k\) for the binomial inner product, computed by inverting its rational Gram matrix on \(1,V_n,\ldots,V_n^d\). The norm of the evaluation functional proves it attains at least the projected product's mass.
* For \(k>pn\), take the original base law. Here \(b_q(k)\le b_p(k)\). The log likelihood ratio decreases with \(k\) and has value \(-nD(p\|q)<0\) at the real argument \(k=pn\), where \(D\) denotes binary relative entropy with natural logarithms.
* For \(0\le k<r_0n\), choose a uniform \(k\)-subset of indices and force their failure. On the other \(n-k\) bits take the squared evaluation kernel at the all-success word for degree \(d-k\). Incorporating the indicator that the chosen \(k\) sites fail gives a labeled polynomial of total degree at most \(d\). The squared norm of the all-success point vector projected to degrees through \(d-k\) is precisely
\[
    \Pr[\operatorname{Bin}(n-k,p)\le d-k].
\]
Indeed each one-site all-success vector has squared degree-one coefficient \(p\). Normalizing this projection gives that same probability of producing an all-success remainder, hence of hitting the desired layer. Here \(\delta_0>r_0\) by the estimates below. The subset choice is part of the mixture and has a polynomial-time uniform draw.

For the last bound only \(\lfloor\delta_0 n\rfloor\) degrees are needed once \(d\ge\delta n\). The binomial type estimate gives the displayed lower probability at least \(e^{-nB}/\operatorname{poly}(n)\), uniformly over these \(k\), where
\[
  B=(1-r_0)D\left(\frac{\delta_0-r_0}{1-r_0}\,\middle\|\,p\right).
\]
In detail, for \(x=k/n\) the analogous exponent is \((1-x)D((\delta_0-x)/(1-x)\|p)\). Its derivative is \(-\log((\delta_0-x)/(p(1-x)))\ge0\), since \(\delta_0<p\). Rounding the selected degree changes the exponent by \(O_q(1/n)\) on this compact range of \(x\), and the binomial mass at the rounded count is at least its exponential type bound divided by \(n+1\).

For a quantitative comparison write \(\sigma=\sqrt{p(1-p)}\) and
\[
 h=p-\frac{\delta_0-r_0}{1-r_0}
   =\frac{p r_0}{1-r_0}+2\sigma\sqrt{\frac{r_0}{1-r_0}}.
\]
Since \(r_0\le1/16384\), \(2\sigma=\sqrt7/4<2/3\), and \((1-r_0)^{-1}<65/64\), one has \(h\le(7/10)\sqrt{r_0}<1/128\). In particular \(p-h>15/128\). The second derivative of \(D(y\|p)\) is \(1/[y(1-y)]\), so
\[
 B\le \frac{h^2}{2(p-h)(1-p)}
  \le \frac{49}{100}\frac{512}{105}r_0 <\frac{3q}{5}.
\]
On the other hand \((1-r_0)\log((1-r_0)/(1-q))\ge q-r_0\). It follows that \(2D(r_0\|q)\ge q(3/2-\log(4)/2)>3q/4\). As \(D(x\|q)\) decreases up to \(q\), the target squared mass \(b_q(k)^2\le e^{-2nD(r_0\|q)}\) pays for every low-count layer even after dividing by its proposal mass and by the mixing weight.

Summing the low-count contributions costs \(o(1)\). In the middle, each proposal layer has mixture mass at least \(1/[4(n+1)^2]\), and \(\sum_k b_q(k)^2\le1\). In the upper range the base-law contribution costs at most \((n+1)\sum_k b_q(k)\). This proves the quadratic bound. For implementation, every required kernel is a univariate rational polynomial with a polynomial-bit representation at the native rational \(p\). Squaring its evaluations against binomial weights gives an exact count draw, followed by a uniform subset draw. For the planted component its count is \(k\) plus the kernel's residual count. These count distributions also give the exact mixture score of each labeled word by division by its layer size. The fixed native parameters can make the asymptotic onset large. No step here provides a failure-bit generator for overlapping SAT clauses.
