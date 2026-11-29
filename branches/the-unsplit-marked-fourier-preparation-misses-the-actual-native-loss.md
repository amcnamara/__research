# The unsplit Fourier preparation misses the actual native loss

November 29, 2026. On the same successful, sufficiently large regular SAT lifts as the marked Gibbs result, the original **single factor per pivot**, at \(t=1/98304\), already has exponentially small actual native passage under every syndrome-preserving erasure. This strengthens the marked-certificate bound for that preparation. It uses the logarithmic ordinary incidence girth. The earlier factor-refinement proof of actual passage requires only the fair-exterior tail and the smaller net label rate. The ideal normalized word law and the near-perfect classical label decoder are as before. [Original filter, input degree and instrument](recovering-the-fourier-labels-still-misses-the-marked-sat-gibbs-word.md)

More explicitly, a fresh raw measured exterior, followed by an informed change to at most \(N/30000\) bits, either global orientation, arbitrary pivots and arbitrary private completion, passes either original printer with joint probability at most
\[
             2\exp[-2^{-18}P/(1000\chi)],\qquad \chi=(D+1)^{258}.
\]
This holds with optional heralding and arbitrary retained garbage. On a satisfying output the full reverse moment for the best choice among \(T\) such trials is at least \((1-2^{1-8(30P)})^2\exp[2^{-18}P/(1000\chi)]/(2T)\). The degree \(D=3{,}571{,}320\) is fixed, and the finite constants are conservative. The claim concerns trials retaining the measured exterior up to the priced edits.

## Estimating the nuisance syndrome at a pivot

Let \(Q\) be the probability law of \(s=\bigoplus_i E_i a_i\) for independent \(\mathrm{Bernoulli}(p)\) mark labels with \(p=1/(98304^2+1)\). For a pivot \(i\), let \(U_i\) be its sixty distinct exterior sites and \(a_i\subset U_i\) its four marked sites. Define a statistic with sixty output bits. At every \(v\in U_i\), XOR into \(s_v\) the directed predictions \(\widehat E_{j\to v}\) for each *other* mark \(j\) incident to \(v\). Use sixteen AND rounds followed by eight majority rounds of the actual directed decoder. The bit \(\widehat E_{j\to v}\) omits the parent check \(v\). Denote the resulting vector by \(J_i(s)\).

All the syndrome entries used by these predictions are exterior to \(U_i\). To see this, start a nonbacktracking path at the ordinary pivot \(i\), take its own clause to \(v\), and depart by a different pivot's mark \(j\). Following a Tanner path between two exterior sites of one mark uses their shared ordinary clause when they lie in the same row, and otherwise uses the two clauses joined through their pivot. At the next site a different mark has a different ordinary clause. This gives a nonbacktracking ordinary walk. Reaching a different site of \(U_i\) would close a cycle with its path to \(i\) within the ordinary star. If that site shares the initial clause with \(v\), the two paths still differ after \(v\). Returning to \(v\) would likewise close a cycle. Twenty-four rounds read check sites at Tanner distance at most 47 from their initial directed mark. All syndrome bits and the underlying Bernoulli labels entering them lie within ordinary distance 128 of \(i\). For sufficiently large outputs the original girth makes these balls trees. The bounded radius is independent of \(P\). [Original logarithmic-girth construction](zero-loss-native-moments-on-the-full-signed-regular-sat-reduction.md)

The unsubtracted central label contributes exactly \(a_iE_i\). There are at most \(60D\) other incoming estimates. The directed recursion bounds each error by \(2^{-256}/(3D^2)\). Consequently
\[
       \Pr[J_i(s)\ne a_iE_i]\le \delta_0=2^{-256}.
\]
For any collection \(I\) of pivots at pairwise ordinary distance greater than 256, these statistics are independent under \(Q\), since they are functions of disjoint sets of raw Bernoulli labels. For any syndrome shift \(A\) supported on \(\bigcup_{i\in I}U_i\), they satisfy the exact translation identity
\[
                 J_i(s+A)=J_i(s)+A|_{U_i}\qquad(i\in I).
\]
This identity holds for every syndrome string, including one outside the image of the marked rows. It uses the excluded-parent direction of the estimates. Running an unrestricted decoder that reads the sixty shifted check bits would not justify this identity.

## A product bound for the literal optimized losses

For probability laws \(M,N'\) put \(B(M,N')=\sum_s\sqrt{M_sN'_s}\). Every unnormalized word law \(\nu\) after a selected syndrome-preserving instrument and the final Walsh transform satisfies
\[
        \left|\sum_x\nu(x)(-1)^{A\cdot x}\right|\le B(Q,Q+A).
\]
Indeed, purify the success branch. Its garbage vectors at syndrome \(s\) have norm at most \(\sqrt{Q_s}\), and the displayed Fourier coefficient is the sum of their inner products with the vectors at \(s+A\). Applying a deterministic statistic can only increase \(B\), by Cauchy–Schwarz on each preimage. For a shift across separated stars, apply the joint statistic \(J_I\) and use independence and equivariance. The resulting upper bound is the product of the local affinities of \(J_i\) and its translate.

The law of \(J_i\) admits a coupling of error at most \(\delta_0\) with the two-point law of \(a_iE_i\). The Euclidean distance of the two vectors of square-root probabilities is at most \(\sqrt{2\delta_0}\). The affinity of the true local law with its translate by \(B\subset U_i\) is therefore at most the ideal two-point affinity plus \(2\sqrt{2\delta_0}\). The ideal affinity is one at zero, \(2\sqrt{p(1-p)}\) at \(B=a_i\), and zero elsewhere. At zero use the exact upper bound one.

Let \(L_i(x)\) be the actual minimum original clause loss of pivot \(i\) after choosing its bit, with exterior fixed. Put \(\lambda=2^{-18}\) and \(f_i=e^{-\lambda L_i}\). For independent fair exterior bits,
\(\mathbb E L_i=\mu=405989817103029675/144115188075855872\): each bank has an independent \(\mathrm{Bin}(15,1/4)\) vulnerable count, and \(L_i\) is their minimum. In particular \(0\le L_i\le15\). Its zero Fourier coefficient obeys \(\mathbb E f_i\le1-\lambda\mu+225\lambda^2/2\). Every nonzero normalized Boolean Fourier coefficient of \(f_i\) has modulus at most \(15\lambda\) by subtracting the constant one. These bounds allow all literal sign choices. Expanding \(\prod_{i\in I} f_i\) over a separated collection, the product affinity bound gives
\[
 \sum_x\nu(x)\prod_{i\in I}f_i(x)
 \le \left[1-\lambda\left(\mu-\frac{225\lambda}2
               -30\sqrt p-15\cdot2^{60}\,2\sqrt{2\delta_0}\right)\right]^{|I|}.
\]
The quantity in parentheses exceeds \(45/16+60/30000+1/1000\). The exact numerical slack above \(45/16+60/30000\), even rounding \(\sqrt p\) up to \(1/98304\), exceeds \(0.0018859\). The small native gap is sufficient. As a direct check on the marked mode, the absolute coefficient of \(L_i\) at the four marked sites is exactly \(1564232384641751/144115188075855872\); the proof only required the uniform bound.

Greedily color the pivots so that equal colors have distance greater than 256. The ordinary graph has maximum degree at most \(D\), giving at most \(\chi\) colors. Apply Hölder in the same classical output measure \(\nu\) to the color products, with exponent \(\chi\), inserting empty classes as needed. Its total mass is at most one. For \(L=\sum_i L_i\) this yields
\[
  \sum_x\nu(x)e^{-\lambda L(x)/\chi}
       \le \exp[-(\lambda/\chi)(45/16+60/30000+1/1000)P].
\]
Changing \(N/30000\) sites can lower \(L\) by at most \(DN/30000=60P/30000\). Markov's inequality now gives the asserted native passing bound for one orientation. For the complement, absolute Fourier coefficients and the fair mean of each translated \(f_i\) are identical. A union bound supplies the factor two. The argument works even when the accepted instrument and the informed edits depend on all the received signs. It also applies to fresh conditionally chosen trials by another union bound. [Native loss identity and cold passing probability](sat-loss-at-five-row-private-junctions.md)

The executable checks 800 translations of two sixty-site statistics in the presence of a distinct nuisance mark at every socket. It sums 3,600 actual sign and bank-count contributions for the mean and marked coefficient and verifies the error and concentration margins using rationals. Another 288 joint Laplace comparisons use arbitrary small controlled sign patterns, entangled phases and subnormalized garbage. [Executable local and joint controls](../experiments/check_native_loss_after_extrinsic_decoding_at_sixty_sites.py)
