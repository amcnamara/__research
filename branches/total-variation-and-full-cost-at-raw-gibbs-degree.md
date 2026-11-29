# Total variation and the full moment at raw Gibbs degree

On either connected native printing of all consecutive positive triples on the \(n\)-cycle at \(t=2^{-256}\), let \(\pi_n\) be the true raw source marginal. A trial has a squared raw Walsh amplitude of degree at most \(d\) under fair bits. Its coefficients may use the entire signed instance. Write \(J=\sum_i(I-X_i)/2\), where \(X_i\) flips raw site \(i\), and define
\[
 \kappa=\lim_{n\to\infty}n^{-1}\langle\sqrt{\pi_n},J\sqrt{\pi_n}\rangle .
\]
At any fixed degree fraction below \(\kappa\), every such mixture has total variation distance at least \(1-e^{-\Omega(n)}\) from the native target, even after polynomially many adaptive trials and arbitrary completion retaining the chosen source word. Above \(\kappa\) by any fixed fraction, one rational amplitude has exact full draws and scores in polynomial bit time in expectation for draws and deterministically for scores. Its full total variation distance is at most \(e^{-\Omega(n)}\) with the true microscopic conditional.

| Printer | Sharp total variation fraction \(\kappa\) | Degree fraction still forcing exponential full reverse moment for every mixture |
| --- | --- | --- |
| Plain | \(0.22869947<\kappa<0.22869953\) | \(0.2416\) |
| Decorated | \(0.28332049932<\kappa<0.28332049935\) | \(0.2988\) |

Thus at fractions \(0.235\) and \(0.29\), respectively, exponentially good total variation and exponential reverse second moment hold for the same scored native proposal. The latter lower bound applies to every permitted raw amplitude at that degree. On the upper side for polynomial full moment, the explicit projected subcube fractions are \(0.418156\ldots\) and \(0.4502417924\ldots\). The optimum over all mixtures for that stronger task remains open. [Projected subcube theorem](full-raw-moment-on-the-sliding-triple-cycle.md) · [Earlier universal degree bound under edits](unate-source-bits-in-the-full-five-row-law.md)

## A local diagonal observable for every raw amplitude

Let \(v(x)=\sqrt{W(x)}\), where \(W=\prod_i H_{x_i+x_{i+1}+x_{i+2}}\) uses the actual four positive clause weights. Define the diagonal observable
\[
 F(x)=\frac{(Jv)(x)}{v(x)}
     =\tfrac12\sum_i\big[1-v(x^i)/v(x)\big] .
\]
Each summand only uses \(i-2,\ldots,i+2\). Multiplication by \(F\) raises raw degree by at most five. Bounds on its summands may depend on the fixed cold table, and are uniform in \(n\). The ground-state transform has the exact edge-square form
\[
 \langle w,(J-F)w\rangle
 =\tfrac12\sum_{\{x,y\}:\,x\sim y}v(x)v(y)
             \left|w(x)/v(x)-w(y)/v(y)\right|^2 .
\]
The Gibbs vector realizes equality. This is the usual positive ground-state correspondence with a reversible classical operator. The degree obstruction below uses its particular diagonal term in the unweighted flip basis. [Castelnovo, Chamon, Mudry and Pujol, Annals of Physics, 2005](https://doi.org/10.1016/j.aop.2005.01.006)

In particular \({\mathbb E}_{\pi_n}F/n=\langle\sqrt{\pi_n},J\sqrt{\pi_n}\rangle/n\). Tilting \(W\) by \(e^{sF}\) gives another finite-range positive cyclic transfer. At zero tilt the Perron eigenvalue is simple and strictly dominant since the full de Bruijn transfer is primitive. This holds after enlarging the memory to four bits for the five-site observable. The normalized log of the trace has an analytic limit near zero and its first derivative converges there. To see this, separate the leading eigenvalue on a complex disk and apply Cauchy's formula to the exponentially small relative trace of the others on a smaller disk. This proves existence of \(\kappa\) and exponential concentration of \(F/n\) about \(\kappa\) at every fixed margin, by taking a small real tilt of the appropriate sign.

Choose a constant \(R>0\) with \(G=F+Rn\ge0\). On the span of Walsh degrees through \(k\), the positive compression of \(G\) has operator norm at most \(Rn+k\) by the edge identity. If \(w\) has degree at most \(d\), the product \(G^j w\) has degree at most \(d+5j\). Insert this latter projection on both sides of the \(j\)-th multiplication. For \(d/n\le\kappa-\epsilon\) and \(h=\lfloor\epsilon n/20\rfloor\), the squared law of any unit \(w\) satisfies
\[
 \Pr_w\{F\ge(\kappa-\epsilon/2)n\}
 \le\left(\frac{Rn+d+5h}{(R+\kappa-\epsilon/2)n}\right)^{2h}
 \le e^{-c_\epsilon n}.
\]
The target gives that event mass \(1-e^{-\Omega(n)}\). Conditional trials obey the same estimate for every history. A union bound covers reporting any one of \(T\) attempts. Since each edited raw bit affects at most five bounded summands, \(o(n)\) informed raw edits also preserve the separation at fixed degree margins. The raw event lifts to any full proposal retaining that word.

## An exact source law above the total variation threshold

In the normalized Gibbs vector the generating function for the measured Walsh degree is \(\langle v,e^{sJ}v\rangle/\langle v,v\rangle\). Its numerator is a cyclic two-copy transfer on sixteen states. From \((ab,a'b')\) to \((bc,b'c')\), its entry is
\[
 \sqrt{H_{a+b+c}H_{a'+b'+c'}}\,\langle c| e^{s(I-X)/2}|c'\rangle.
\]
At zero tilt both appended bits must coincide. Two transitions erase discrepancies in the pair states. The transient block is nilpotent and the recurrent block is the primitive target transfer. The dominant eigenvalue and normalized log trace therefore have the same analyticity near zero as above, even though some real entries change sign away from zero. The derivative at zero is precisely \(\kappa\) in the limit. Chernoff gives exponentially small squared norm in degrees exceeding \((\kappa+\epsilon)n\). Normalized hard projection changes the amplitude norm and the total variation of its squared law by an exponentially small amount.

For exact scores and draws round each \(\sqrt{H_j}\) down to a positive dyadic with relative error at most \(2^{-4n}\), using integer square root. This changes every unnormalized amplitude by a relative \(O(n2^{-4n})\). Orthogonal projection is a contraction and its retained norm tends to one, so normalization preserves exponential accuracy. The integer pair transfer with degree markers scores the projected rational amplitude and its squared prefix sums. A conditional raw bit and its exact private fibers then give a full draw in expected polynomial bit time. The deterministic native score multiplies the raw score by \(t^{V}/[2^{n+1}W(x)]\). Rational coefficient and intermediate bit lengths are polynomial in \(n\). [Two-track projection and prefix sampling](the-critical-raw-degree-on-the-sliding-triple-cycle.md) · [Rational Gibbs amplitude and implementation](../experiments/raw_degree_of_the_cyclic_gibbs_amplitude.py)

The same fixed-margin total variation theorem holds for a fixed periodic list of strictly positive binary factors of fixed consecutive range \(s\), along cycle lengths divisible by the period. Each local ratio uses at most \(2s-1\) bits. Group a period of ordinary transfers, which is primitive since a sufficiently long positive word can join any contexts at the same phase. In the double transfer the two word histories coincide after \(s-1\) equal appended bits. The degree cutoff and the two concentration arguments follow as above, with the mean kinetic energy averaged over the period. For fixed rational factors the prefix algorithm uses the matrix belonging to each position and rounded local square roots. This includes periodic signs in the source clauses. The numerical bounds in the table are for the positive homogeneous cycle.

## An exponential tilt prices the full native density

Let \(K\) count zero source bits, \(Z(r)=\sum_x W(x)r^{K(x)}\), and let \(\lambda(r)\) be the Perron root of the transition \(ab\to bc\) with weight \(H_{a+b+c}r^{1-c}/H_3\). A fixed \(r\in(0,1)\) gives \({\mathbb E}_{\pi_n}r^K=Z(r)/Z(1)\ge c_r(\lambda(r)/\lambda(1))^n\) by the trace formula. For \(0<z<1\) put \(a=(1+z)/2,\ b=(1-z)/2\) and
\[
 L(r,z)=\lambda_{\max}\begin{pmatrix}ar^2&br\\br&a\end{pmatrix}.
\]
Inserting \(z^{J/2}z^{-J/2}\) before any degree-\(d\) unit vector gives \({\mathbb E}_Q r^{2K}\le z^{-d}L(r,z)^n\). The squared norm of the diagonal tilt followed by \(z^{J/2}\) factorizes over the fair raw sites. The other factor has squared norm at most \(z^{-d}\) on the degree cap. Applying Cauchy–Schwarz to the full target and proposal with observable \(r^K\) gives
\[
 C(\pi,Q)\ge c_r^2\left[
   \frac{(\lambda(r)/\lambda(1))^2\, z^{d/n}}{L(r,z)}
 \right]^n .
\]
This remains true with an additional factor \(r^{2k}/T\) after \(T\) history-dependent attempts and up to \(k\) informed edits to the selected source word. Indeed the reported positive exponential observable is bounded by the sum over attempts, and one raw edit multiplies \(r^{2K}\) by at most \(r^{-2}\). Arbitrary microscopic completion preserves the source test.

On the plain printer take \(r=1/2,\ z=49/100\) and \(d/n\le151/625\). On the decorated printer take \(r=9/20,\ z=14/25\) and \(d/n\le747/2500\). In both cases the bracket exceeds \(40001/40000\) by exact comparison. The respective certified lower bounds for \(\lambda(r)\) are \(1.04794658\) and \(1.02371801\). Upper bounds for \(\lambda(1)\) are \(1.09369799\) and \(1.05260864\), and for \(L\) are \(0.77271887\) and \(0.79537591\). The root bounds are componentwise ratios after sixteen positive-vector iterations. Two principal minors certify the \(2\times2\) bounds. Raising all positive rationals to the denominator of the degree fraction verifies the gain without approximating logarithms.

## Local verification

The two rigorous enclosures of \(\kappa\) use all four boundary bits of a 17-site free interval. For fixed central neighbors \(a,b,d,e\), let \(u_c=H_{a+b+c}H_{b+c+d}H_{c+d+e}\). The conditional kinetic contribution averaged over \(c\) is \(1/2-\sqrt{u_0u_1}/(u_0+u_1)\). Independent left and right pair transfers weight each of the 16 neighbor patterns. Clearing the common height denominator and enclosing the integer square root gives the tabulated bounds for every exterior. They hold also at finite \(n\ge21\). The reproducible checks include 4,032 edge-square comparisons on positive and signed inputs, 32 boundary enclosures, 304 independently projected atom scores and 20 full draws checked against 2,024 printed rows. [Exact controls](../experiments/check_raw_degree_of_the_cyclic_gibbs_amplitude.py)
