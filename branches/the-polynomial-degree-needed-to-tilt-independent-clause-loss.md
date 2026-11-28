# The polynomial degree needed to tilt independent clause loss

Let \(n\) disjoint positive proper OR triples have uniform independent source bits. Write \(I_i\) for failure of clause \(i\) and \(V=\sum I_i\). Every real polynomial \(f\) of total degree at most \(d\) in the **labeled failure bits** gives a proposal proportional to \(f^2\) times the fair source law, provided \(\mathbb E f^2>0\). The verifier requires \(V<3n/32\). The smallest degree that brings the mean strictly below this cutoff is
\[
 d_*(n)=\frac{(\sqrt{29}-\sqrt{21})^2}{256}\,n+\Theta(n^{1/3}).
\]
The coefficient is approximately \(0.0025162081\). A fixed fraction of degree below it gives exponentially small verifier probability under every such proposal, including arbitrary mixtures. Above it an explicit rational polynomial in total loss passes with probability \(1-\exp(-\Omega(n))\). On these sources both native printers join all packets at a common retained anchor. Setting the first source bit of each clause to one gives a direct perfect word. [Original native promise and printing](sat-loss-at-five-row-private-junctions.md) · [Three-moment source test](tilting-the-first-three-loss-moments-on-a-parity-fiber.md)

## Finite minimum over labeled polynomials

Let \(p=1/8\), \(\sigma=\sqrt{p(1-p)}\), and write \(\mu\) for the product law of the \(I_i\). Multilinearization on the Boolean cube preserves values and can only reduce degree. In \(L^2(\mu)\) the products of \((p-I_i)/\sigma\) over subsets \(S\) form an orthonormal basis. Multiplication by \(V\), compressed to \(|S|\le d\), has diagonal \(np+(1-2p)|S|\) and entry \(-\sigma\) on each pair of subsets differing in one element. This follows by multiplying the two one-site basis functions by \(I_i\).

The least mean \(\lambda_{n,d}=\min \mathbb E[V f^2]/\mathbb E[f^2]\) is the bottom eigenvalue of this compression. Subtracting the matrix from a sufficiently large scalar identity gives a nonnegative irreducible matrix on the connected truncated subset graph. Its Perron eigenvector is unique up to scale. Every permutation preserves its positive unit normalization. Hence the least eigenvalue occurs among vectors constant on each level \(j=|S|\), including for \(d=0\). In the normalized level basis it is the least eigenvalue of the tridiagonal \(J_d\) with
\[
 a_j=np+(1-2p)j,\qquad (J_d)_{j,j+1}=-b_j,\qquad
 b_j=\sigma\sqrt{(j+1)(n-j)} .
\]
This gives the finite algebraic answer as the least zero of \(\det(J_d-xI)\). This orthogonal-polynomial recurrence is the binomial Krawtchouk recurrence. Its spectral asymptotics and its connections to sum-of-squares bounds on cubes have prior literature. The derivation below gives the native cutoff and its finite displacement directly. [Dominici, Krawtchouk asymptotics](https://arxiv.org/abs/math/0501042) · [Slot and Laurent, sum-of-squares hierarchies on the binary cube](https://arxiv.org/abs/2011.04027)

The leading determinants of \(32J_d-3nI\), indexed by their last level, satisfy
\[
 D_{-1}=1,\qquad D_0=n,\qquad
 D_j=(n+24j)D_{j-1}-112j(n-j+1)D_{j-2}.
\]
The first \(j\) with \(D_j<0\) is exactly \(d_*(n)\). Positive leading minors give positive definiteness. A first zero gives a semidefinite matrix by elimination of the preceding positive pivots. Its next leading minor is negative because the intervening off-diagonal is nonzero. At \(d=n\) the space contains the indicator of zero loss, so a strict crossing exists. At \(n=88\), \(D_1=0\) and degree two first passes. The same determinant test at rational cutoffs brackets the optimum to any specified precision by bisection.

For an explicit strict tilt put \(T_i=1-8I_i\), and let \(E_j\) be their elementary symmetric polynomial of degree \(j\). The \(E_j\) are orthogonal with squared norms \(\binom nj7^j\). Their recurrence follows from \(T_i^2=7-6T_i\). At the first crossing \(d\), take \(c_{-1}=0,c_0=1\) and choose \(c_{j+1}\) to annul
\[
 (n+24j)c_j-4jc_{j-1}-28(n-j)c_{j+1}
 \qquad (0\le j<d).
\]
This is the level-\(j\) coefficient of \((32V-3n)\sum c_i E_i\). The recursively obtained \(c_j\) equals \(D_{j-1}/\prod_{i<j}28(n-i)\). The remaining level-\(d\) residual has the sign of \(D_d\), hence is negative. When \(c_d>0\) the score is already strictly negative. When \(c_d=0\) its derivative in that coordinate is negative. In both cases setting \(c_d=4d c_{d-1}/(n+24d)\) minimizes the last scalar quadratic and gives a strict witness. Clear denominators for integer coefficients. On loss \(k\), the generating polynomial for the \(E_j\) is \((1-7z)^k(1+z)^{n-k}\). Sample \(k\) with weights \(\binom nk7^{n-k} f(k)^2\), then take a uniform failed subset and independent uniform satisfying triples elsewhere. These recurrences and integer weights have polynomial bit cost in the explicit source size and requested precision in bits. [Exact cutoffs, strict tilt and source draw](../experiments/polynomial_tilts_for_independent_clauses.py)

## Limiting fraction and finite displacement

Define
\[
 F(x)=p+(1-2p)x-2\sigma\sqrt{x(1-x)}
     =\bigl(\sqrt{p(1-x)}-\sqrt{(1-p)x}\bigr)^2 .
\]
It decreases strictly on \([0,p]\). For \(d/n\to x\le p\), \(\lambda_{n,d}/n\to F(x)\). For \(x\ge p\) the limit is zero. With \(\gamma=3/32\), the solution of \(F(x)=\gamma\) on \((0,p)\) is \(\delta_*=(\sqrt{p(1-\gamma)}-\sqrt{(1-p)\gamma})^2\).

For \(d/n\) in a fixed compact interval inside \((0,p)\),
\[
             \lambda_{n,d}=nF(d/n)+\Theta(n^{1/3}).
\]
Extend a unit vector by \(v_{d+1}=0\), use \(b_{-1}=0\), and keep the formula for \(b_d\). Its quadratic form equals
\[
 \sum_{j=0}^{d} U_j v_j^2+\sum_{j=0}^{d}b_j(v_j-v_{j+1})^2,
 \qquad U_j=a_j-b_{j-1}-b_j .
\]
Uniformly in \(j\), \(|U_j-nF(j/n)|=O(\sqrt n)\) by the square-root inequality. When \(j/n\) stays in a compact subinterval of \((0,1)\) the error is \(O(1)\) by rationalization. The magnitude of the negative derivative of \(F\) is bounded away from zero up to the upper end of the chosen interval. Consequently \(U_j\ge nF(d/n)+c(d-j)-C\) for all \(j\le d\). For \(j/n\) below half the left endpoint the distance \(d-j\) is linear, so half the slope gain absorbs the \(O(\sqrt n)\) error. Throughout the last \(L=\lfloor n^{1/3}\rfloor\) levels we also have \(b_j\ge c' n\).

If at least half the squared norm lies at \(j\le d-L\), the linear potential contributes at least \(cL/2-C\) above \(nF(d/n)\). Otherwise telescope to \(v_{d+1}=0\) and apply Cauchy–Schwarz to obtain \(\sum_{j=d-L+1}^d v_j^2\le L^2\sum_{j=d-L+1}^d(v_j-v_{j+1})^2\). The gradient term then gives at least \(c'n/(2L^2)\). For the matching upper bound use a normalized discrete sine on the last \(L\) sites with zeros on either side. Its potential is at most \(nF(d/n)+O(L+1)\), and its unweighted squared gradient sums to \(2-2\cos(\pi/(L+1))=O(L^{-2})\). These estimates give the two-sided displacement. At \(x=0\) the uniform \(O(\sqrt n)\) potential bound and a constant polynomial suffice. At and above \(p\), monotonicity in \(d\), nonnegativity and the interior limit as \(x\uparrow p\) give zero. Finally \(-F'\) is bounded above and below by positive constants near \(\delta_*\). The first strict crossing thus lies between \(\delta_*n+c_1n^{1/3}\) and \(\delta_*n+c_2n^{1/3}\) for fixed \(0<c_1<c_2\) and all sufficiently large \(n\).

## Probability of a verified word

The mean gives a strict existence certificate. For a fixed degree fraction separated from \(\delta_*\), the actual draw admits stronger estimates. Write \(P_j\) for the orthogonal projection onto degree at most \(j\) and \(A=n-V\) for multiplication by the number of successful clauses. The compression \(P_j A P_j\) is positive semidefinite, with norm \(n-\lambda_{n,j}\). Since \(A\) raises degree by at most one, for \(\|f\|_2=1\) and \(d+h\le n\),
\[
 \Pr_{f^2\mu}(V<\gamma n)
 \le \frac{\|A^h f\|_2^2}{[(1-\gamma)n]^{2h}}
 \le \prod_{i=1}^h \left(\frac{n-\lambda_{n,d+i}}{(1-\gamma)n}\right)^2 .
\]
For \(d/n\le\delta_*-\varepsilon\), take a positive linear \(h\) such that \((d+h)/n\le\delta_*-\varepsilon/2\). The least-mean limit and degree monotonicity bound each factor by a constant below one. This is uniform over arbitrary coefficients, label dependence and convex mixtures. Even \(T\) sequential trials obey the union bound when each conditional next law belongs to that class. On the native cold target the passing set has mass at least \(1-2^{-18n}\). Cauchy–Schwarz on this set gives exponential order-two importance cost for any polynomial number of these trials, with arbitrary remaining native completion preserving the proposed failure bits. A collaborator independently obtained the passing threshold by comparing two tensor-product projections. [Cold native target mass](sat-loss-at-five-row-private-junctions.md) · [Related unbiased coherent-query model](coherent-indexed-reads-of-signed-xor-clauses.md)

For \(d/n\ge\delta_*+\varepsilon\), choose \(q<\gamma\) close enough to \(\gamma\) that \(\eta(q)=(\sqrt{p(1-q)}-\sqrt{(1-p)q})^2<\delta_*+\varepsilon/2\). The normalized square-root density of the Bernoulli-\(q\) product law relative to \(\mu\) is a tensor product. Its squared coefficient on the constant one-site basis vector is \((\sqrt{pq}+\sqrt{(1-p)(1-q)})^2=1-\eta(q)\). Its degree-one squared coefficient is \(\eta(q)\). Thus its discarded squared norm above level \(d\) is the upper tail of \(\mathrm{Binomial}(n,\eta(q))\), exponentially small. Normalizing the truncated vector changes it by exponentially small \(L^2(\mu)\) distance from the product vector. The total variation of their squared laws is at most this distance by Cauchy–Schwarz. The Bernoulli-\(q\) product fails verification with exponentially small probability, so the truncation also passes with exponentially high probability. Rational coefficients suffice. For rational \(u\in(0,1/7)\) take the product \(\prod(1+u T_i)\) before truncation. Its one-site failure probability \((1-7u)^2/[8(1+7u^2)]\) varies continuously from \(p\) to zero, so a rational choice realizes both strict margins. A full importance upper bound would also have to control rare native tails.

The checker compares 147 full labeled monomial matrices to the radial cutoff, reproduces 4,096 individual amplitudes and gives strict crossing degrees \(1,2,5,27,177,1345\) at \(n=32,256,1024,8192,65536,524288\). At the last size all degree-256 proposals have passing probability below \(0.000837\). At \(n=1024\) the degree-32 truncation with \(u=1/25\) passes with probability above \(0.99984\). The checker scores the direct perfect words and eighteen tilted draws on 21,824 original bare or decorated rows. This growing source family is always satisfiable. The general five-row source promise remains open. [Rational checks and printed words](../experiments/check_polynomial_tilts_for_independent_clauses.py)
