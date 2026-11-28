# The first informative degree of a physical SAT bit

On the protected neutral paths, the first informative scalar spacer degree is sharp for the decision promise. The first \(r\) coefficients at *every Boolean assignment* can be identical on inputs with opposite physical first-bit odds of at least \(e^{16m}\), where \(m\) is the clause count after the gap reduction. At degree \(r+1\), summing an explicit positive weight determined by those coefficients already gives the correct bit with odds at least \(e^{14m}\). Computing the weight at a **specified** Boolean assignment takes polynomial time in the explicit input. Estimating the bit after summing those weights is NP-hard under the same reduction. [Protected native pair reduction](a-sat-decision-beyond-any-fixed-spacer-order.md)

There is also one uniform polynomial-size SAT reduction whose number of uninformative degrees grows as \(\Theta(\sqrt{\log m/\log\log m})\). Its physical work, equality, and spacer parameters vary with \(m\). For each separately fixed \(r\), the preceding result uses fixed original strengths and has log odds linear in the number of physical parity sites. The growing-order result has log odds at least \(16m\).

## A color estimate at every Boolean word

Fix the complete Boolean word \(w\), including all work variables and selectors, on any of these original cyclic row orders with \(M\) spacers. The positive closed mass is \(Z_w(0)\). Up to a common normalization in the physical parameters, the color partition divided by that mass is
\[
                     P_w(s)=\mathbb E\prod_{i=1}^M(1+s f_i),
\]
where \(0\le f_i\le1\). The closed left colors are independent. Each \(f_i\) reads only colors \(i,i+1\) on the cycle. A false control gives the constant \(1/3\). A true control gives an equality indicator, with the corresponding shift at the demand. The probe changes a one-letter closed color law. This description holds for arbitrary prescribed Boolean values, including badly violated work and nonhomogeneous selectors. [Exact physical bridge calculation](obtaining-the-physical-parents-on-the-printed-xor-path.md#the-right-endpoint-gives-an-extra-spacer-step)

On \(|s|\le1/48\) the normalized partition has no zeros and its log continued from zero satisfies \(|\log P_w(s)|\le M/12\). Here is a direct bound for this cycle. For any induced site set \(H\) expand the product over marked sites. The weight of a connected occupied set \(C\) is bounded by \(|s|^{|C|}\), and separated components factor by independence. Induct on \(|H|\) to bound \(|\log [P(H)/P(H-v)]|\le4\rho\) on \(|s|\le\rho\), \(\rho=1/48\). Given a component \(C\ni v\) of size \(k\), the ratio of the residual partition to \(P(H-v)\) removes at most \(k+1\) other sites, including the other members of \(C\) and its at most two neighbors. The induction hypothesis bounds its magnitude by \(e^{4\rho(k+1)}\). At most \(k\) connected sets of size \(k\) contain \(v\) on a cycle, also after taking an induced subgraph. Summing the component expansion bounds the deviation of the insertion ratio from one by
\[
             \sum_{k\ge1} k\rho^k e^{4\rho(k+1)}
                =\frac{\rho e^{8\rho}}{(1-\rho e^{4\rho})^2}<2\rho .
\]
This ratio never vanishes and its analytic log has modulus at most \(-\log(1-2\rho)<4\rho\). Telescoping gives the stated bound. The closed partition and its induced subgraphs all equal one at zero in this normalization.

Let \(L_{w,d}(\theta)\) be the Taylor polynomial of \(\log P_w\) through degree \(d\) evaluated at the actual \(0\le\theta<1/48\). Cauchy's estimate gives the same rational error for all words,
\[
         |\log P_w(\theta)-L_{w,d}(\theta)|\le
         T(M,\theta,d)=\frac{M}{12}\frac{(48\theta)^{d+1}}{1-48\theta}.  \tag{1}
\]
The positive weight \(U_d(w)=Z_w(0)\exp L_{w,d}(\theta)\) needs only the coefficients of the full color mass through degree \(d\). Its closed factor and rational exponent are obtained by multiplying the degree-truncated three-by-three color matrices and taking the formal log. This takes polynomial bit time for one explicit word when \(d\) is fixed or grows at the rates below. [Pointwise weight and certified degree](../experiments/depth_of_a_hidden_physical_sat_bit.py)

Any Boolean observations and the two matchings restrict the same subset of words in these comparisons. Summing positive weights preserves the factors \(e^{\pm T}\). Accordingly the log odds of any two nonempty Boolean sectors change by at most \(2T\) on passing from the actual physical law to \(U_d\). Two inputs with the same degree-\(d\) tables at every Boolean assignment have log odds differing by at most \(4T\) when their common observations, \(M\), and \(\theta\) agree. Evaluating a truncated log *after* a sum over all Boolean words is unnecessary here. The estimate comes from taking the log separately at each full word.

There is a proposal consequence at every additional Boolean pin. Grant a draw from normalized \(U_d\), then finish its colors with the true conditional. Its entire relative second moment against the target is at most \(\cosh^2 T\). Indeed at fixed words the unnormalized likelihood ratio \(X\) lies in \([a,b]=[e^{-T},e^T]\), giving \(\mathbb E X^2\le(a+b)\mathbb E X-ab\). Maximizing the quotient of the right-hand side by \((\mathbb E X)^2\) gives \((a+b)^2/(4ab)\). The exact completion preserves this moment. Thus common wordwise coefficients to depth making \(T=O(\log M)\) suffice information-theoretically for polynomial moment. Sampling their normalized positive score can itself require solving the decision problem below.

## One more coefficient suffices for the sign

Use the protected two-matching reduction with \(\ell=r+1\), \(a=200000\ell\), \(\theta=3/(1024^{J+1}-1)\), and
\[
  g_\ell=(2/21325)(6/25)^{\ell-1},\qquad
  R=\lceil128/(\alpha g_\ell\theta^\ell)\rceil ,
\]
where \(\alpha>0\) is the fixed gap calibration and \(D\) the fixed occurrence cap. Each gap clause contributes at most \(C R\) physical sites, \(C=100+12D\). There are at most 144 selectors per parity site. With selector side \(s\), there are at most \(6a s^2\) work and \(8Ja s(s-1)\) equality rows on the whole body, plus the probe. Hence \(M\le m M_*\) for
\[
                        M_* =145(6+8J)a C R .
\]
In addition to the physical gap tests, choose \(J\) so that \(T(M_*,\theta,\ell)\le1\). The left side is \(O_{\alpha,D}(a(1+J)200^\ell\theta)\), since \(48(25/6)=200\) and \(R=O_\alpha((25/6)^\ell\theta^{-\ell})\). The rational test terminates for each fixed \(\ell\). At these strengths \(T(M,\theta,\ell)\le m\), while the actual first-bit log odds have the correct sign and absolute value at least \(16m\). By (1) the two sector sums of \(U_\ell\) have that same sign and absolute log odds at least \(14m\). Every step uses the actual signed native rows including the fluctuating selectors.

On the two opposite-promise eight-clause families and their disjoint clause copies, all pointwise coefficients through \(\ell-1\) are identical. Thus unlimited computation on these tables alone cannot determine the bit. The next coefficient suffices in conjunction with positive global summation on the reduction image. An additive-\(1/4\) estimator for this normalized truncated-score first bit would decide SAT, including when the score is supplied by its polynomial-size word-evaluation procedure. This hardness statement measures complexity in the printed instance or the word-evaluation description. The full table of all Boolean words would have exponential size.

## A uniform reduction at increasing depth

It suffices to take \(J=O_{\alpha,D}(\ell\log(\ell+2))\). To check uniformity, for \(J\ge190\) one has \(2^{-10(J+1)}\le\theta\le2^{-10J}\) and
\[
  \xi/\theta^\ell\le2^{-25J\ell},\qquad
  \delta\le1128a\theta,\qquad \zeta\le90aJ\theta .
\]
The first follows from \(\xi\le2^{-96\ell(2J/5-5)}\). The other two follow from the original neighborhood and work-zone counts. With \(e_\ell=2^{19}\xi+16\delta(16\zeta)^\ell\), these bounds give
\[
 \frac{e_\ell}{g_\ell\theta^\ell}
   \le 2^{34+3\ell-25J\ell}
        +2^{46}\ell\,2^{-10J}\,(2^{31}\ell J)^\ell .                    \tag{2}
\]
Choose \(J\) as the next admissible multiple of five above \(A\ell(1+\lceil\log_2(\ell+1)\rceil)+190\). A sufficiently large constant \(A\), depending on \(D,\alpha\), makes the second exponent negative of order \(\ell\log(\ell+2)\), uniformly below the required constant. This gives \(C e_\ell\le\alpha g_\ell\theta^\ell/32\). It also gives \(T(M_*,\theta,\ell)\le1\), the original spacer bounds, and enough native equalities. All constants can be chosen by the terminating exact tests in the printer. Searching successive multiples from the original lower bound takes at most \(O_{\alpha,D}(\ell\log(\ell+2))\) trials. All rational operands have bit length polynomial in \(\ell,J\).

Take \(b=\operatorname{bitlength}(m)\) and set
\[
             \ell=\max\{2,\lfloor\sqrt{b/(1+\operatorname{bitlength}(b))}\rfloor\},\qquad
             r(m)=\ell-1 .
\]
This is a single uniform procedure on the gap input. Then \(\ell^2\log(\ell+2)=O(\log(m+1))\), and
\[
     \log R=\ell\log(1/\theta)+O_\alpha(\ell)=O_{\alpha,D}(\log(m+1)).
\]
The path length \(K=O_D(mR)\), row count \(M=O_D(maJR)\), and explicit color-bridge expansion are polynomial in \(m\). Printing original literal names has polynomial bit cost. The two sector tests at degrees \(r(m)\) and \(r(m)+1\) apply unchanged, with the exponentially strong physical and truncated odds stated above. The planted family continues to force \(e^{\Omega(m)}\) full second moment against polynomial menus that read only the lower tables. The gap input is polynomial in the original SAT length. Taking disjoint copies of the equal-scope controls yields opposite promises at all sufficiently large multiples of eight for their common calibration.

The checker brackets exact rational word weights using an inverse-hyperbolic-tangent expansion of their logs. It compares normalized Taylor exponents with direct color transfers on all binary words of lengths three through seven, including demanded and probe steps. Finite original-strength budgets compare the last hidden and first sufficient degrees, including a retained degree of twenty, and exercise the uniform size selection on growing clause counts. [Uniform reduction, exact color score and row budget](../experiments/depth_of_a_hidden_physical_sat_bit.py) · [Rational enclosure and degree tests](../experiments/check_depth_of_a_hidden_physical_sat_bit.py)

    python3 -Bu experiments/check_depth_of_a_hidden_physical_sat_bit.py
