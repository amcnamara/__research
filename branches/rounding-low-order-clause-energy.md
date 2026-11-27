# Extracting a word from the linear and quadratic energy of proper 3CNF

Let \(m>0\) be the number of clauses, each on three distinct sites. Let \(V(x)\) count failed clauses and \(e(x)\) be the fraction on which the parity of \(x\) agrees with the forbidden corner (a preferred-parity error). For rational \(0<\eta\le1\), define
\[
     k=\lceil\log_2(48/\eta)\rceil,\qquad \Delta(\eta)=\frac{\eta}{192k}.
\]
**Deterministic search.** If some satisfying assignment \(w\) has \(e(w)\ge\eta\), a deterministic algorithm polynomial in the instance size and \(1/\eta\) returns a native word \(x\) with \(V(x)/m\le 1/8-\Delta(\eta)\). It uses the actual forbidden corners and requires neither \(w\) nor its parity errors as input. A different, elementary hyperplane law below gives ideal mean advantage \(\eta^{3/2}/(24\pi)\). The two estimates have different constants; the logarithmic dependence in the first bound is stronger as \(\eta\) tends to zero.

## Removing the cubic term

Use signs \(x_i\in\{\pm1\}\) and denote clause \(C\)'s forbidden signs by \(f_{Ci}\). Expanding its loss gives \(8\,1_{\rm fail}=\prod_{i\in C}(1+f_{Ci}x_i)\). Sum the three degrees separately to write \(8V=m+U+Q+T\). The combined absolute coefficient mass of \(U+Q\) is at most \(6m\) and \(T(x)=(2e(x)-1)m\). In particular
\[
           (U+Q)(w)=-2m e(w)\qquad\text{whenever }V(w)=0.
\]
For any proposed sign word \(y\), choose one common \(p=1/2\) with probability \(8/9\) and \(p=-1\) with probability \(1/9\). Conditional on \(p\), multiply the sites of \(y\) by independent signs of mean \(p\). Since \(\mathbb Ep=\mathbb Ep^2=1/3\) and \(\mathbb Ep^3=0\), the output \(x\) has
\[
                \mathbb E[V(x)\mid y]=m/8+(U(y)+Q(y))/24.
\]
The coefficient \(1/3\) on the unary term is best among all common-bias distributions with third moment zero: \((p+1)(p-1/2)^2=p^3-3p/4+1/4\ge0\) on the whole interval. The stated distribution also meets the quadratic condition. Given \(y\), choose the better of the two conditional means and fix each output sign by conditional expectation. All relevant numbers are rational and polynomially computable.

## SDP and the hyperplane bound

Introduce site 0 and variables \(s_i\) with \(y_i=s_0s_i\). Then \(U(y)+Q(y)=\sum_{i<j}J_{ij}s_i s_j\), still with \(\sum |J_{ij}|\le6m\). Minimize \(L(G)=\sum J_{ij}G_{ij}\) over positive semidefinite \(G\) with unit diagonal. Every sign word is feasible, so the optimum is at most \(-2\eta m\) in the theorem's case. Compute a feasible Gram to additive objective accuracy \(\eta m/4\), which gives \(L(G)\le-7\eta m/4\). Weak optimization here has polynomial bit cost: in off-diagonal coordinates the elliptope is bounded by a ball of radius \(O(n)\), contains a fixed-radius ball about the identity, and has rational PSD separation. Mixing slightly with the identity within the objective tolerance gives a positive definite matrix if needed for numerical factorization.

For a quick randomized bound, replace \(G\) by \(tG+(1-t)I\), with \(t=\sqrt\eta/2\). This is the Gram obtained by padding each vector with a private orthogonal coordinate. Hyperplane signs have expected product \((2/\pi)\arcsin(tG_{ij})\). For \(|z|\le1/2\), \(|\arcsin z-z|\le |z|^3/3\), by integrating \(1/\sqrt{1-z^2}-1\le z^2\). Using even the weaker objective \(L(G)\le-3\eta m/2\), the expected quadratic energy is at most
\[
          \frac{2m}{\pi}(-3\eta t/2+2t^3)=-\eta^{3/2}m/\pi .
\]
The common-bias law then gives the stated mean gain. [Goemans and Williamson, random hyperplane rounding](https://math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf)

## Clipped projections and deterministic extraction

Take unit Gram vectors \(v_i\), including the homogenizing site, a standard Gaussian vector \(g\), \(R=\sqrt{8k}\), and \(H(z)=\max(-R,\min(R,z))/R\). Draw the \(s_i\) independently given \(g\), with means \(H(\langle g,v_i\rangle)\). This is the clipped-Gaussian rounding used for general quadratic programs. Here the branch parameter is the ratio between the negative energy and the coefficient mass. [Charikar and Wirth, FOCS 2004](https://doi.org/10.1109/FOCS.2004.39)

For jointly standard normal \(X,Y\) with correlation \(\rho\), put \(b(z)=RH(z)\). Replacing one argument at a time and using Cauchy–Schwarz gives
\[
 |\mathbb E[b(X)b(Y)]-\rho|\le2\|X-b(X)\|_2
 \le 2(2\sqrt2)^{1/2} e^{-R^2/8}\le4e^{-R^2/8}.
\]
Here \(\mathbb E[X^2 e^{X^2/4}]=2\sqrt2\), and both \(X\) and \(b(X)\) have second moment at most one. The estimate is uniform in \(\rho\), including the singular cases. Since \(e^{-k}\le 2^{-k}\le\eta/48\), the conditional product law followed by averaging over \(g\) gives
\[
  \mathbb E\sum J_{ij}s_is_j
   \le R^{-2}\big(L(G)+24m e^{-k}\big)
   \le -5\eta m/(4R^2).
\]

For completeness, the rounding admits a deterministic finite-precision implementation. Normalize all energies by \(m\). Conditional on any fixed prefix of the \(d\le n+1\) Gaussian coordinates, the expected energy is a sum of products of two clipped projections averaged over their **joint bivariate normal** law. The remaining projections have conditional covariance given by the two remaining coefficient vectors, with marginal variances at most one. Its positive square root represents the pair using two independent standard normals even at rank zero or one. The conditional means are explicit prefix sums.

The normalized conditional objective is bounded in absolute value by 6. As a function of the next scalar Gaussian coordinate it is \(12/R\)-Lipschitz, since each \(H\) is \(1/R\)-Lipschitz, bounded by one and each vector coefficient has absolute value at most one. For a per-step budget \(\xi\), truncate a one-dimensional normal outside \([-B,B]\) with \(2e^{-B^2/2}<\xi/100\), and replace it inside by a grid of mesh at most \(\xi R/100\). Sending the tails to the endpoints changes the expectation by less than \(\xi/2\) including gridding. Thus some grid value has next conditional objective at most the previous value plus \(\xi/2\). Evaluate every candidate to error at most \(\xi/4\); choosing the best costs at most \(\xi\).

Each evaluation uses the same kind of quadrature in **two** independent normal coordinates, refining their tail and mesh bounds by a fixed factor. The bivariate covariance square root has row norms at most one, so the clipped integrands have the same uniform Lipschitz bounds coordinatewise, independent of the prefix means and singularity of the covariance. Normal cell masses can be approximated by rational integration of the normal density on the bounded interval to inverse-polynomial total error. For example, its derivative is bounded and a uniform Riemann grid with polynomially many points suffices. Square roots, normalized means and Gram vectors are needed only to inverse-polynomial accuracy: with all chosen coordinates bounded by \(B\), a uniform coordinate error \(\alpha\) moves every prefix mean by at most \(dB\alpha\). One may instead first obtain an interior Gram within the stated SDP tolerance and compute its factorization to this accuracy. For conditional covariances the PSD square root has \(1/2\)-Hölder continuity, so squaring a desired tolerance suffices even when the remaining rank drops.

Choose \(\xi\le\eta/(8dR^2)\), and reserve the remaining \(\eta/(8R^2)\) for approximating the final independent sign means by rationals and for arithmetic. The budgets are inverse polynomial whenever \(1/\eta\) is polynomial. After the Gaussian coordinates are fixed, ordinary conditional expectation on the independent rational signs gives a word with energy at most \(-\eta m/R^2\). Fixing the common-bias law as above yields \(V/m\le1/8-\eta/(24R^2)=1/8-\Delta(\eta)\). An unknown witness error can also be handled by trying \(\eta=j/m\) for \(1\le j\le m\) and verifying the best returned word.

## The restricted hard search problem

Fix a constant \(0<\eta\le1\) and rational \(0<\zeta<\Delta(\eta)\), and put \(\gamma=1/8-\zeta\). Håstad's perfect-completeness theorem gives a deterministic polynomial reduction from SAT with YES satisfiable and NO having \(V(x)/m\ge\gamma\) for every word. This uses the E3SAT theorem for satisfiable instances, distinct sites within each clause, and permits repeated clauses. [Håstad, JACM 2001, Theorem 6.5](https://people.kth.se/~johanh/optimalinap.pdf) · [Distinct-scope convention and the same hardness statement, O'Donnell, §7.4](https://www.cs.tau.ac.il/~amnon/Classes/2016-PRG/Analysis-Of-Boolean-Functions.pdf)

Run the constructive energy algorithm and verify its output on the raw input. Every YES with *some* satisfying witness of parity-error fraction at least \(\eta\) produces a word of loss strictly below \(\gamma m\). On NO the check can never pass. If it passes, replace the formula by a fixed YES consisting of all four clauses forbidding the corners of one parity on a single proper triple. Every satisfying word of this fixed formula realizes the opposite preferred parity on all four clauses. If the check fails, pass the original formula unchanged. This is a many-one reduction to the stronger promise
\[
 \begin{array}{ll}
 \mathrm{YES}:& F\text{ is satisfiable and }e(w)<\eta
                      \text{ for every satisfying }w,\\
 \mathrm{NO}:& V(x)/m\ge\gamma\text{ for every }x .
 \end{array}
\]
Thus the restricted promise is NP-hard. A verified native word below the strict NO threshold is enough. In particular, a Boolean parity-code decoder returning a codeword at distance strictly less than \(\gamma m\) suffices, since its binary preimage is obtainable by elimination and every raw failure is a preferred-parity error. A solver may use all forbidden corners. Perfect parity matching is already ordinary linear algebra. The remaining task is to handle imperfect matches on these YES instances.

A deterministic polynomial residual solver implies \(P=NP\). A bounded-time randomized constructor with inverse-polynomial verified success on every residual YES gives \(NP=RP\) after amplification. A uniform quantum constructor with the same verified guarantee gives \(\mathrm{SAT}\in BQP\); the further implication \(P=NP\) uses the external premise \(P=BQP\). A fallible quantum decision solver for the restricted promise also suffices by the many-one reduction. These statements assume fixed constants and do not assert a high-gap reduction at input-dependent soundness slack.

The [checker](../experiments/rounding_low_order_clause_energy.py) verifies the sign conventions, both noise moments and exact rounding, the finite cubic bound, the clipped-pair estimate on a grid, and the fixed YES replacement. The numerical controls illustrate the inequalities; the analytic bounds above give the theorem.
