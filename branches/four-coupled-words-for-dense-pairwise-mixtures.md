# Dense pairwise mixtures on products of physical triples

Let \(P=\bigotimes_{i=1}^r\nu_i\) on \(3r\) visible binary sites. Each triple has atom floor \(s>0\) and alternating log odds
\[
 \left|\sum_{t\in\{0,1\}^3}(-1)^{|t|}\log \nu_i(t)\right|\ge d,
 \qquad 0<d\le1 .
\]
The \(\nu_i\) may all differ. Any pairwise Gibbs law \(Q\) on the **complete** visible graph has Hellinger affinity \(\mathcal A(P,Q)\le4e^{-\kappa r/8}\), with \(\kappa>0\) depending only on \(s,d\). In particular, polynomially many such laws in a mixture still have exponentially large reverse second moment. The number of pairwise components needed for polynomial cost has logarithm \(\Theta_{s,d}(r)\). A matching-order upper construction uses one binary conditioning value per triple.

On the original fixed-strength joined-expander layout with three adjacent marked private letters, polynomial mixtures of arbitrary complete-graph pairwise raw Gibbs laws have full physical second moment \(e^{\Omega(n)}\), even with arbitrary conditional completion. The result uses the same layout and the same pointwise comparison already proved for a single pairwise law. [Physical construction, eligibility and comparison](a-three-body-obstruction-to-dense-pairwise-source-laws.md)

## A reflection preserving the pair counts of four samples

Flip one coordinate in each triple with negative alternating log odds, so that all contrasts are at least \(d\). Let \(E\) be the four even words, a group under bitwise addition modulo two. Define
\[
 h=sd/32,\quad p=32h/3,\quad
 U_i(t)=\nu_i(t)-h(-1)^{|t|},\qquad U=\bigotimes_i U_i.
\]
The residual masses \(\nu_i(t)-p{\bf1}_{t\in E}/4\) are nonnegative and sum to \(1-p\). Independently for each block, activate it with probability \(p\). At an inactive block sample one common word from those residual masses divided by \(1-p\), and put it in all four rows. At an active block choose \(a,b,c\) independently uniformly in \(E\) and put
\[
                       a,\quad a+b,\quad a+c,\quad a+b+c
\]
in the four rows. Each global row \(X_j\) now has law \(P\).

Write each bit as a sign. Apply the same orthogonal matrix \(D={\bf1}{\bf1}^{\mathsf T}/2-I_4\) to **every column** of the four-row array. Every column is constant or balanced, since the coordinates at an active block are affine functions on the two-bit row index. The reflection fixes a constant column and negates a balanced column. Thus all four transformed rows \(Y_j\) are again binary. Column sums and every two-column inner product are unchanged, including between columns in different blocks. For binary sites these numbers determine all four cell counts of their joint table. Consequently, for any normalized product of unary and pair factors on the whole array of visible sites,
\[
                    \prod_{j=1}^4 Q(X_j)=\prod_{j=1}^4 Q(Y_j).
\]
This equality holds for zero-valued factors as well, and by continuity for limits of positive pairwise laws.

In an active triple the two directions \(b,c\) span dimension two with probability \(6/16\). Then all three coordinate columns are balanced and their negation changes the word's parity. At rank one, the nonzero direction has exactly two ones, so two columns are negated and the parity stays even. At rank zero the three columns are constant. The uniform base \(a\) makes each transformed word uniform within its resulting parity class: translating \(a\) by an even word commutes with the reflection. An active block therefore moves \(p(6/16)/4=h\) of the unconditional mass from each even atom to each odd atom. Independence across blocks gives each \(Y_j\) law \(U\).

For **any** set of visible words \(B\), all four original rows hit it with probability at least \(P(B)^4\). Condition first on the activation mask and on all frozen words. The active coordinates comprise a uniform parallelogram in the product group \(G=E^{\#\rm active}\). For \(f\) the indicator of the remaining section of \(B\), its four-point expectation equals
\[
       \mathbb E_{b\in G}\big(\mathbb E_{a\in G} f(a)f(a+b)\big)^2
          \ \ge\ (\mathbb E f)^4 .
\]
Indeed \(a\) and \(a+c\) are independently uniform given \(b\). Jensen after releasing the mask and frozen words proves the claim, including the empty mask. This is the elementary parallelogram inequality underlying the \(U^2\) uniformity norm. [Uniformity norms and additive averages](https://arxiv.org/html/1002.2210#S1)

## The high-density sets of an arbitrary mixture

Write \(H=H(P)\) in nats, \(g=sd^2/64\), \(L=\log(2/s)\), and
\[
                            \kappa=\min\{g/8,\ g^2/(32L^2)\}.
\]
Both product laws have triple atoms at least \(s/2\). The entropy gain is \(H(U)-H(P)\ge gr\). For completeness, shifting a single triple by \(-u(-1)^{|t|}\) has entropy derivative at zero at least \(d\), and second derivative \(-\sum_t 1/\nu_{i,u}(t)\ge-16/s\) for \(0\le u\le h\). The gain per block is at least \(hd-8h^2/s\ge g\).

For one pairwise law \(Q_j\), consider \(B_j=\{x:Q_j(x)\ge e^{-H-3gr/4}\}\). It contains at most \(e^{H+3gr/4}\) words. Under \(U\) the sum of the independent block surprisals \(-\log U_i\) falls below \(H(U)-gr/8\) with probability at most \(e^{-g^2r/(32L^2)}\), by Hoeffding on \([0,L]\). On the complementary event every word has mass at most \(e^{-H-7gr/8}\). It follows that \(U(B_j)\le2e^{-\kappa r}\). If all four \(X\) rows fall in \(B_j\), the product identity forces at least one \(Y\) row into \(B_j\). Thus
\[
               P(B_j)^4\le4U(B_j),\qquad
               P(B_j)\le8^{1/4}e^{-\kappa r/4}.
\]

Let \(T=\{x:-\log P(x)\le H+gr/8\}\); again \(P(T^c)\le e^{-\kappa r}\). On \(T\setminus B_j\), \(Q_j(x)/P(x)\le e^{-5gr/8}\). Cauchy–Schwarz on \(B_j,T^c\), and this pointwise bound on the remaining words give
\[
 \mathcal A(P,Q_j)=\sum_x\sqrt{P(x)Q_j(x)}
 \le 8^{1/8}e^{-\kappa r/8}+e^{-\kappa r/2}+e^{-5gr/16}
 \le4e^{-\kappa r/8}.
\]
For any mixing weights \(w_j\), subadditivity of the square root gives
\(\mathcal A(P,\sum_jw_j Q_j)\le4e^{-\kappa r/8}\sum_j\sqrt{w_j}\). The second moment is at least the inverse squared affinity, by Cauchy–Schwarz twice.

The physical comparison below benefits from retaining the common event. For any \(R\) components put \(A=T\setminus\bigcup_{j=1}^R B_j\). Then
\[
  P(A)\ge u(r,R):=(1-e^{-\kappa r}-8^{1/4}R e^{-\kappa r/4})_+,
   \qquad \sup_j Q_j(A)\le e^{-5gr/8}.
\]
For the second bound use \(|T|\le e^{H+gr/8}\) and \(Q_j(x)<e^{-H-3gr/4}\) on \(A\). All weights, including posterior weights after earlier observations, satisfy the same bound.

Conversely, condition on the vector of the first bit in each triple. Its \(2^r\) values give an exact mixture: choose the vector at its product marginal, pin those bits and use the conditional two-bit tables in disjoint pairs. For strictly positive factors, replace each pin by an independent bit with error probability \(1/(2r)\). Selecting the matching label shows that the resulting law dominates \((1-1/(2r))^rP\ge P/2\) pointwise and has \(C\le2\). Thus the linear order of the logarithmic menu size is necessary and sufficient. This construction uses the wired triple laws supplied in the product problem.

## Transfer on the original physical layout

Let \(P_{\rm act}\) be the active-majority physical raw marginal and \(O\) the exterior record leaving \(r\) eligible triples unread. For \(m=\lfloor c_1n\rfloor\) tested triples, the published construction gives \(P_{\rm act}(r<bm/2)\le e^{-bm/8}\). On each record, its actual conditional law dominates \(e^{-gr/8}P\), with \(s=s_0,d=\Delta\) and the same \(g=s_0\Delta^2/64\) used above. All constants are fixed at each original strength. [Uniform conditional domination](a-three-body-obstruction-to-dense-pairwise-source-laws.md#from-the-product-of-wired-triples-to-a-complete-pairwise-graph)

A complete-graph pairwise raw law stays pairwise when restricted to this fiber: eligibility is decided from the exterior and the remaining words form a full cube. Discard components of zero posterior weight at that record. Apply the common event to the remaining components. At every positive-mass proposal record the conditional second moment of the active target is at least
\[
                e^{-gr/4}u(r,R)^2 e^{5gr/8}
                       =e^{3gr/8}u(r,R)^2 .
\]
A missing target record gives infinite cost. Sum over \(r\ge r_0=bm/2\) using \(\sum_{\rm good}P_{\rm act}(O)^2/Q(O)\ge P_{\rm act}(\mathrm{good})^2\). The unconditional physical raw marginal dominates \((31/32)P_{\rm act}\), and restoring other physical coordinates can only increase the second moment. Hence, for the full law and every completion,
\[
 C(\pi,Q)\ \ge\ (31/32)^2(1-e^{-bm/8})^2
                       e^{3gr_0/8}\,u(r_0,R)^2 .
\]
This is exponential even for \(R\le e^{\kappa r_0/8}\) eventually. The argument allows unrestricted edge strengths, arbitrary cross-triple couplings and component weights using the whole printed instance. A proposal that generates new local conditioning labels while reading successive triples is a different sampler. [Exact four-row and mixture checks](../experiments/four_coupled_words_for_dense_pairwise_mixtures.py)
