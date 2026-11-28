# Raw source-bit degree for passing independent OR clauses

Take \(n\) disjoint proper signed OR triples on \(3n\) fair Boolean names. Both native printers join the packets at a common retained anchor. Tilt the raw word law by the square of any nonzero polynomial of total degree \(d\) in its individual truth bits. At the verifier cutoff \(V<\gamma n,\ \gamma=3/32\), the critical degree per clause is
\[
                 0.00363336457512<\delta_{\rm raw}<0.00363336457514 .
\]
Below this fraction by any fixed amount, every such draw passes with exponentially small probability. Above it by any fixed amount, a rational polynomial with an exact polynomial-time sampler passes with exponentially high probability. The lower bound extends to arbitrary systems of \(n\) proper signed triples of maximum occurrence \(\Delta\) at degree fractions below \(\delta_{\rm raw}/\Delta\). It gives exponential full native order-two cost on the corresponding YES inputs, with arbitrary microscopic completion preserving the proposed source. A direct satisfying word exists on every disjoint instance. [Native cutoff and cold target mass](sat-loss-at-five-row-private-junctions.md) · [Degree measured on clause-failure bits](the-polynomial-degree-needed-to-tilt-independent-clause-loss.md)

## A rank-one computation on the eight raw words

Use orthonormal Walsh characters for the uniform raw law. On one packet let \(K\) be diagonal in the Fourier basis with entries \(|S|\) for its eight subsets. Let \(F\) multiply by the indicator of the forbidden source word in the raw basis. Flipping the appropriate argument bits makes that word zero and preserves Fourier degree. In Fourier coordinates \(F=vv^\top\), with \(v_S=1/\sqrt8\). A normalized amplitude has mean degree \(\langle K\rangle\) and failure probability \(\langle F\rangle\).

For \(u>0\), put \(z=\lambda_{\min}(K+uF)\). Let
\[
 A(z)=\frac18\sum_{j=0}^3\frac{\binom3j}{z-j},\qquad
 B(z)=\frac18\sum_{j=0}^3\frac{\binom3j}{(z-j)^2}.
\]
On the interval from zero to the first zero of \(A\), \(u=1/A(z)\) strictly increases from zero to infinity. Indeed \(A'=-B<0\), and \(A\) goes from positive infinity to negative infinity on \((0,1)\). A vector with coordinates \(1/(z-|S|)\) is an eigenvector at \(u=1/A(z)\). The other eigenvalues are at least one by rank-one interlacing, so this ground eigenvalue is simple. Its normalized failure probability and mean cost are
\[
                 q(z)=A(z)^2/B(z),\qquad k(z)=z-uq(z).
\]
The derivative \(dz/du=q(z)\) follows by differentiating the simple eigenvalue. Strict decrease follows from the second derivative \(-2\sum_{\ell>0}|\langle e_\ell,F e_0\rangle|^2/(z_\ell-z)\), which is negative since this ground vector is neither orthogonal nor parallel to \(v\). Here \(e_\ell\) are orthonormal eigenvectors and \(e_0\) is the ground vector. The endpoints of \(q\) are \(1/8\) and zero. The unique \(z_*\) with \(q(z_*)=\gamma\) therefore maximizes \(z-u\gamma\) over \(u\ge0\). Set \(\delta_{\rm raw}=z_*-u_*\gamma\), where \(u_*=1/A(z_*)\). Rational bisection between \(1/50\) and \(1/30\) proves the bounds above. The resulting energy is \(0.02686641471716\ldots\) and coupling is \(0.2478192015\ldots\). A rational parameter just above \(z_*\) has \(q<\gamma\) and cost arbitrarily close to \(\delta_{\rm raw}\). [Rational parameter enclosures](../experiments/raw_bit_degree_for_independent_or_clauses.py)

## A lower bound for all raw polynomials, including overlapping triples

Write \(K_{\rm all}\) for total raw Fourier degree as an operator. For an arbitrary system of signed clauses, each proper three-name clause \(c\) has its own local cost \(K_c\) and loss projector \(F_c\). Each name occurs at most \(\Delta\) times, so \(\sum_c K_c\le\Delta K_{\rm all}\). The one-clause bound holds at every signing by conjugation with bit flips. Adding the operator inequalities gives
\[
       \Delta K_{\rm all}+u V\ \succeq\ n z I,\qquad V=\sum_c F_c .
\]
On degree at most \(j\), the least mean loss is at least \((nz-\Delta j)/u\). The cutoff here is a constraint on Fourier support, so this Rayleigh bound holds for every labeled polynomial, even one constructed with full knowledge of the source signs and incidences.

Let \(P_j\) project onto that degree space and \(H=n-V\). Multiplication by \(H\) raises degree by at most three because each failure indicator is a polynomial on three bits. The positive compression \(P_j H P_j\) has norm at most \(n-(nz-\Delta j)/u\). Apply this bound after each of \(h\) successive multiplications. For a normalized degree-\(d\) amplitude,
\[
 \Pr_{f^2}(V<\gamma n)
 \le \frac{\|H^h f\|^2}{[(1-\gamma)n]^{2h}}
 \le \left(\frac{n-(nz-\Delta(d+3h))/u}{(1-\gamma)n}\right)^{2h}.
\]
When \(d/n\le\delta_{\rm raw}/\Delta-\varepsilon\) with \(\Delta\) fixed, use \(u_*\) and a sufficiently small positive linear \(h\). The displayed ratio stays below one by a fixed amount. Rational strict lower certificates follow by choosing \(z\) sufficiently close to \(z_*\). At \(n=1,048,576,\ \Delta=1,\ d=h=512,\ z=1/40\), the bound is below \(0.000261\).

Mixtures obey the same probability bound. Reporting one of \(T\) trials costs a factor of at most \(T\) when every conditional next draw belongs to the stated class. The native cold law assigns passing source words mass at least \(1-2^{-18n}\) on every perfect input of either printer. By Cauchy–Schwarz, the order-two importance moment is at least the square of this target mass divided by the reporting law's passing probability. A polynomial number of trials therefore still incurs exponential cost. This applies to arbitrary signed proper bounded-occurrence sources with independent fair base truth bits, including connected overlapping sources. [Target concentration and original promise](sat-loss-at-five-row-private-junctions.md)

## An exact sampler above the disjoint threshold

Given \(d/n\ge\delta_{\rm raw}+\varepsilon\), fix a rational \(z>z_*\) such that \(q(z)<\gamma\) and \(k(z)<\delta_{\rm raw}+\varepsilon/2\). Take the product of the normalized one-packet ground vectors, then project to total Fourier degree at most \(d\). Before projection the raw failure indicators are independent with mean \(q(z)\). The squared Fourier coefficients have independent packet degrees in \(\{0,1,2,3\}\) of mean \(k(z)\). Hoeffding bounds the probability of failing verification in the first distribution, and the discarded squared norm in the second, by \(\exp(-\Omega_\varepsilon(n))\). Renormalization of the projection changes the amplitude by exponentially small Euclidean distance. Cauchy–Schwarz bounds total variation of the two squared distributions by that distance. Thus the final hard-degree law passes with exponentially high probability. This also brings its mean strictly below \(\gamma n\) for large \(n\), since the unprojected mean has a fixed strict margin and \(0\le V\le n\).

For execution, clear denominators in \(1/(z-j)\) to give four integers \(a_j\). For a fixed packet word \(x\) and formal variable \(w\), define
\[
 B_x(w)=\sum_{S\subseteq[3]} a_{|S|}(-1)^{S\cdot x}w^{|S|},\qquad
 H(w)=\sum_{j=0}^3\binom3j a_j^2w^j .
\]
Store the truncated product \(C=\prod B_x\bmod w^{d+1}\) for an observed prefix. With \(m\) packets remaining, the conditional squared norm averaged over their fair raw bits is
\[
        W(C,m)=\sum_{k\le d}[w^k]H(w)^m
                       \left(\sum_{\ell\le d-k}[w^\ell]C\right)^2 .
\]
This follows by orthogonality of the suffix Walsh masks. Sample the next of the eight words with integer weights \(W(C B_x,m-1)\). At the end, \(W(C,0)/(8^n W(1,n))\) is the exact probability of that complete raw word. A table of suffix coefficients and prefix sums gives polynomial bit cost. The exact pass check uses \(\mathbb E\binom Vk=\binom nk W(B_0^k,n-k)/(8^k W(1,n))\) and binomial inversion. On a 512-clause input the degree-14 choice \(z=1/20\) passes with probability \(0.9707795733\ldots\). This operational upper bound concerns the passing event. [Integer prefix sampler, exact atoms and passing probabilities](../experiments/raw_bit_degree_for_independent_or_clauses.py)

For comparison, a polynomial depending only on the failure bits and of failure-variable degree \(r\) has raw degree exactly \(3r\) on disjoint clauses. A maximal nonzero multilinear failure monomial has a nonzero raw coefficient on all three bits of each of its clauses, and no other monomial can cancel that coefficient. The restricted critical raw degree fraction is consequently \(3(\sqrt{29}-\sqrt{21})^2/256=0.0075486\ldots\). The raw law above can distinguish satisfying patterns within a clause. [Failure-variable degree](the-polynomial-degree-needed-to-tilt-independent-clause-loss.md)

## Finite optima over labeled Fourier amplitudes

For any \(n,d\), there are exact polynomial-time rational comparisons for both the minimum mean and the maximum verifier probability over **every** raw degree-\(d\) amplitude. The polynomial here has a large fixed exponent. The two operators are the compressions of \(V\) and \({\bf1}_{V<\gamma n}\) to the raw Fourier masks of size at most \(d\). In the all-positive gauge, both commute with permutations of packets and with the permutations of the three bits in each packet.

For any extremal eigenvector, pick a mask \(Y\) with a nonzero coordinate. Averaging the vector over the subgroup fixing \(Y\) preserves this coordinate and its eigenvalue. Thus it suffices to check the invariant space for one reference \(Y\) of each feasible profile (numbers of packets of reference weight zero, one, two and three). A mask \(X\) is classified relative to \(Y\) by counts of packet types \((j,s,t)\), where \(j=|Y_i|,\ s=|X_i\cap Y_i|,\ t=|X_i\setminus Y_i|\). There are twenty types. Equal counts give exactly one orbit by permuting equal-profile packets and the two sets of bits inside each. Hence all quotient sizes are polynomial in \(n\). This stabilizer argument retains a possibly nonsymmetric optimum. Related symmetry reductions on Hamming spaces occur in semidefinite code bounds. [Schrijver, code bounds from the Terwilliger algebra](https://ir.cwi.nl/pub/14098)

In the Fourier basis, \(8V\) sums over replacing the mask on a single packet by any of its eight masks. A destination type has \(\binom js\binom{3-j}t\) such local masks. For the verifier projector its entry for two Fourier masks differing on \(r\) packets is \(8^{-n}\) times the sum of coefficients through degree \(\lceil\gamma n\rceil-1\) of \((7+w)^{n-r}(w-1)^r\). Each untouched packet contributes the fair generating function for its loss, and a nonconstant character sums to zero on all eight raw words before the failure weight is applied. A dynamic table accumulates the number of destination masks by their twenty counts and \(r\), with total raw degree at most \(d\). Multiplying each quotient row by its orbit size gives a symmetric form relative to the corresponding diagonal matrix of sizes. Exact semidefinite tests at a rational threshold check the strict extremum. Counts and entries have polynomial bit length, as do the Schur complements by the minor bounds for rational matrices. [Both finite optimizations](../experiments/raw_fourier_orbits_at_disjoint_or_clauses.py)

For example, at \(d=1\) the empty mask couples to the normalized sum of all singletons in a two-by-two block of \(8V\) with diagonal \(n,n+2\) and off-diagonal \(\sqrt{3n}\). Contrasts inside one packet have eigenvalue \(n-1\), and contrasts of packet sums have eigenvalue \(n+2\). The least mean is \((n+1-\sqrt{1+3n})/8\), strictly below \(3n/32\) exactly when \(n<40\). The checker compares 126 fully labeled finite forms, 23,392 raw atoms, six exact rank-one matrices and three signed overlapping operator inequalities. It scores 45,716 original bare or decorated rows. The unrestricted SAT source constructor and both implications from the external premise \(\mathrm P=\mathrm{BQP}\) remain open. [Literal and spectral checks](../experiments/check_raw_bit_degree_for_independent_or_clauses.py)
