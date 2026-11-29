# Weak parity predictions of a projective score above the visible zero baseline

On the fixed satisfiable paired graphs, let \(e\) be the probability that the publicly computable exterior or frozen suffix has scalar zero. Predicting zero on this event and flipping a fair coin otherwise gives accuracy \(b=(1+e)/2\) on the original distribution. Suppose that on each queried print a predictor returns one random binary inner product of the digits of its numerical score with joint accuracy at least \(b+cN^{-\alpha}\), where \(N\) counts **all** printed sites. For any fixed rational \(0\le\alpha<1/6\) and rational \(0<c\le1/2\), a uniform randomized polynomial-time oracle reduction recovers every integer zero-one permanent. A real lower-bound coefficient can be replaced by a smaller positive rational one. The uncentered accuracy \(1/2+cN^{-\alpha}\) for \(\alpha>0\) can already be supplied by the visible zeros. [Paired graph and registered sizes](random-numerical-scores-on-fixed-paired-exact-cover-prints.md) · [Earlier two-thirds hash theorem](one-random-binary-hash-of-a-paired-projective-score.md) · [Reduction](../experiments/weak_hashes_of_paired_scores.py)

The new estimate uses positive signed Walsh correlations as interpolation multiplicities. It needs \(p\epsilon^2\) of order at least the active degree for excess \(\epsilon\). Detecting fixed guards in the active core gives a genuine classical improvement over \(b\), of order \(m/p\) with \(m\) active sites. Below is also a bound on a classical predictor that can read almost all the magnitudes. Construction of a predictor meeting the counting threshold on the full family remains open.

## The computable contribution

A graph for dimension \(k\ge2\) has \(m=63\cdot4k(2k-1)\) sites before dilution. Append zero triples to reach \(s=m+3q\). The received formula has \(N=(s+16)^3\) sites, the least prime \(p\ge32(s+16)\), a consecutive not-all-equal path of length \(d=N-s-3\), and three additional zero pads. Its canonical activities independently take the values \((1,t)\), \(t\in\mathbb F_p\), and \((0,1)\) with equal probability. The core, added sites and path layout are publicly generated for each \(k,q\). Write \(E\) for a zero of the product \(D\) of the frozen and exterior factors. The event is recognized in linear field operations by checking the zero-site coordinates and using a four-state path recurrence. Computing its probability \(e\) is unnecessary for prediction or reduction. [Path transfer and uniform bound](integer-counts-from-prime-field-scores-at-the-cube-root.md#the-padding-estimate-in-arbitrary-characteristic)

Every fixed-zero site is erased by the direction \((0,1)\). On each of \(\lfloor d/3\rfloor\) disjoint triples of the path, either choice of three identical coordinate-axis pins excludes all allowed words. These events use disjoint activities, and they force \(E\). The earlier upper bound counts algebraic cancellation as well. Together they give
\[
 1-\left(1-\frac1{p+1}\right)^{s-m+3}
     \left(1-\frac2{(p+1)^3}\right)^{\lfloor d/3\rfloor}
 \ \le e \le\
 \frac{s-m+16}{p+1}+\frac{130N}{(p+1)^3}
 \le \frac{577}{16384}.
\]
For \(s\ge\max(16,2m)\), Bertrand's inequality gives \(p+1\le128s\), hence \(e\ge1-\exp(-1/256)\) from the frozen core sites alone. Even with \(s=m\to\infty\), the disjoint path triples give \(\liminf e\ge1-\exp[-2/(3\cdot64^3)]\). Consequently the fair-coin baseline meets every fixed vanishing uncentered demand on sufficiently large prints.

There is a second explicit predictor using the active core. In the paired compiler, the \(18V\) clause occurrences and the \(3(3V+3V/2)\) equality sites are followed by precisely as many zero guards, where \(V=4k(2k-1)\). Thus the last \(g=m/2\) active sites are fixed to zero by their seven forbidden corners. If any of them is erased, the true numerical residue is zero. Off both that event and \(E\), take a uniform guessed field element and return its requested parity. For a wrong guessed label a uniform parity agrees with probability \(1/2\). The exact improvement over \(b\) is
\[
 (1-e)\left[\frac{v}{2}+\frac{1-v}{2p}\right],
 \qquad v=1-\left(1-\frac1{p+1}\right)^g .
\]
It is \(\Theta(m/p)\) on the diluted hosts. Even the guess alone yields \((1-e)/(2p)\). Neither calculation assumes a distribution for the hidden true label. [Guard compiler](../experiments/signed_exact_cover_component_prints.py)

## Signed correlations on a uniform raw head

Let \(F\) be the multihomogeneous score of the \(m\)-site active core. The binary mask \(h\) is uniform among \(H=2^{\lceil\log_2 p\rceil}<2p\) masks. Conditional on a full activity vector, use fresh coins for one prediction at each \(h\), and set \(W_z=\sum_h(-1)^{\mathrm{answer}(h)+h\cdot z}\). The mean of \(W_Z/H\) at the true physical label \(Z\) is twice the overall accuracy minus one. The contribution from \(E\) is at most \(e\), so
\[
                  \mathbb E[{\bf1}_{E^c} W_Z/H]\ge2\epsilon .
\]
Only the joint guarantee over the original activities, the binary mask and fresh oracle coins has been used.

For a uniform raw vector \(x\in\mathbb F_p^{2m}\), a zero pair supplies \(F(x)=0\) exactly. Give that label reliability one. Otherwise normalize each pair as \(x_j=a_j\widehat x_j\) and draw fresh independent suffix and exterior directions. The normalized head has the required uniform projective law. On \(E\) give every label reliability zero. When \(D\ne0\), a field label \(y\) of the raw head corresponds to \(z=yD/\prod_j a_j\) on the print. Give \(y\) the reliability \(c_y=\max(0,W_z/H)\), dropping digit strings representing integers at least \(p\). Parseval, the public invertible relabeling, and the exact zero-pair rule give
\[
            \sum_y c_y^2\le1 \text{ on every draw},\qquad
            \mathbb E[c_{F(x)}]\ge2\epsilon .
\]
The raw zero-pair branch preserves the mean lower bound since \(2\epsilon\le1\). Drawing one label with squared Walsh probabilities gives a lower bound on the joint probability of a live exterior and a correct label of \(4\epsilon^2/(1-e)\) by Cauchy–Schwarz. Feeding just that guarantee to ordinary list interpolation asks for \(p\epsilon^4\) of order \(m\). On this cubic schedule the resulting sufficient range is \(\alpha<1/12\) when the list width is allowed to grow. [Homogeneous restoration](../lean/HomogeneousProjectiveScores.lean) · [Walsh sampling and field restoration](../experiments/one_random_hash_of_a_paired_score.py)

## Multiplicity interpolation on a hidden-anchor curve

Koetter and Vardy's published 2003 algorithm assigns integer interpolation multiplicities to a reliability matrix. Their score-versus-cost test is the ingredient used here. The inputs to our assignment are clipped signed Walsh correlations under exposed erasures. The later hidden-anchor choice and terminal verifier use earlier project results on recovering a scalar without advice. [Koetter and Vardy, IEEE Transactions on Information Theory 49, 2809–2825](https://www.site.uottawa.ca/~zhcheng/RS_soft_decision.pdf) · [Sudan, Trevisan and Vadhan, JCSS 2001, §4.3](https://people.csail.mit.edu/madhu/papers/1999/stv-journ.pdf)

Take a known inverse power of two \(\eta\) with \(\epsilon\ge\eta>0\). Let \(L=p-1\), \(R=4/\eta\), \(w=16/\eta^2\) and insist that \(L\eta^2\ge2^{17}(m+1)\). For target \(x\), choose a uniform anchor \(a\), independent uniform \(r\in\mathbb F_p^*\) and uniform vector \(B\). Use \(C(t)=x+tA+t^2B\), with \(A=(a-x-r^2B)/r\). In the joint experiment \(A,B\) are independent uniform and independent of \(r\). Distinct nonzero positions are pairwise independent. Query the raw reliability rule with fresh coins at every position, and put \(k_{t,y}=\lfloor R c_{t,y}\rfloor\). The true restriction \(G=F\circ C\) has degree at most \(2m\).

The number of linear conditions is at most
\[
  \sum_{t,y}\binom{k_{t,y}+1}{2}\le\sum_{t,y}k_{t,y}^2\le R^2L .
\]
Each true multiplicity has mean at least \(2R\eta-1=7R\eta/4\) and lies in \([0,R]\). Pairwise independence bounds the variance of their sum by \(R^2L/4\). Chebyshev bounds the probability that their sum is below \(R\eta L\) by \(4/(9\eta^2L)\).

Set \(u=\lfloor R^2L/(w+1)\rfloor\). The monomials \(T^iY^j\) with \(i\le u,j\le w\) outnumber the conditions. Find a nonzero \(Q\) whose expansion about \((t,y)\) has zero coefficients for all local monomials of total degree below \(k_{t,y}\). The linear Hasse rows are computed with binomial coefficients in the actual prime field. Substitution of a degree-\(2m\) curve has degree at most
\[
                u+2mw \le R\eta L/4+8Rm/\eta\le R\eta L/2.
\]
At each \(t\), \(g(T)-g(t)\) is a multiple of \(T-t\). Thus if \(g(t)=y\), substituting the local expansion into \(Q(T,g(T))\) supplies at least \(k_{t,y}\) factors of \(T-t\). A curve of total multiplicity at least \(R\eta L\) makes this polynomial identically zero. There are at most \(w\) distinct polynomial roots, by division in \(Y\). The implementation uses the least weighted-degree triangle within the same \(Y\)-degree cap that exceeds the **actual** cost, and so can use a lower threshold. Power-series root lifting and verification run in polynomial time as in the earlier odd-prime decoder. [Prime-field Hasse interpolation](../experiments/weak_hashes_of_paired_scores.py) · [Polynomial root enumeration](../experiments/prime_field_curve_lists.py)

Conditional on the curve and its sampled replies, \(r\) is uniform. The chance that some different listed curve has the true label at \(r\) is at most \(2mw/L\). Hence the trial assigned the unknown true anchor label returns \(F(x)\), with error over the joint choices at most
\[
              \frac{4/9+32m}{\eta^2 L}<\frac1{1024}
\]
for each fixed \(x\). A single anchor therefore has, with probability at least \(127/128\), a trial of average error at most \(1/8\). The earlier fresh quadratic unique correction gives pointwise error below \(1/8\), and logarithmic repetition makes the honest trial reliable throughout all adaptively visited points. Try every field label. When two trials disagree, descend through single-site pins until one violates linearity or disagrees with the original Boolean clauses at a fully pinned word. This returns the honest target with probability at least \(63/64\) per trial. [Correction, comparison budget and adaptive union bound](one-random-binary-hash-of-a-paired-projective-score.md#eliminating-incorrect-advice-by-the-physical-verifier)

## Paying for the complete printed size

Put \(T=s+16\), so \(N=T^3\), \(32T\le L\) and \(p<64T\). Round \(cT^{-3\alpha}\) down to the largest inverse power of two at most that value. It is greater than half the promised excess floor. Choose the starting size with
\[
                         8c^2T^{1-6\alpha}\ge2^{17}(m+1).
\]
The implementation doubles \(T\) and rounds upward to the first supported \(s=m+3q\). For fixed \(\alpha<1/6\) and \(c>0\) this is polynomial in \(m\). The displayed sufficient inequality is monotone and holds at **every** subsequent registered size, including dyadic-rounding transitions. Scan the stride-three sizes until the product of their distinct registered primes exceeds \(2^{k^2}\). The parent's prime-counting argument works from any polynomial starting size. Independent amplification and Chinese remaindering recover the integer permanent with probability at least \(2/3\), with polynomial worst-case bit cost. [Physical target, prime count and bounded randomness](random-numerical-scores-on-fixed-paired-exact-cover-prints.md#a-cubic-graph-fixed-before-the-matrix-entries-are-known)

At \(\alpha=1/6\), \(p(cN^{-1/6})^2<64c^2\) at every dilution. A promise at this floor cannot fund the term \(2^{17}(m+1)\) as the active core grows. For larger exponents the available quantity decreases. This identifies a limit of this sufficient interpolation estimate. The exact guard predictor earns \(O(m/p)=O(2^{-17}\eta^2)\) on its certified field schedule. An efficient quantum algorithm attaining the stronger hash promise would put integer #P functions in bounded-error quantum polynomial time, and would decide SAT. Its existence is an additional premise beyond \(P=BQP\).

## Withholding one of several magnitudes

Let \(J\) consist of \(r\) specified active sites, with a satisfying word taking bit one at each respective site. Different sites may use different words. This holds for all \(k^2\) representatives of the first copy's original edges, since every such edge belongs to a permutation. A classical predictor gets the full exterior, all axis flags and the hash mask. It can read other active magnitudes adaptively. Suppose that on each run at least one site of \(J\) remains unread. Its excess over \(b\) is at most
\[
 (1-e)\left[\frac{\operatorname{popcount}(p)+2}{2p}
                  +\frac{r(m+1)}{2(p+1)}\right].
\]
This bound charges a numerical read only when the finite nonzero coordinate of a canonical pair is inspected. Giving every activity outside \(J\) away is allowed.

For fixed \(j\in J\), on its finite chart the active scalar is \(A_j+B_jt_j\). The slope is a nonzero multihomogeneous polynomial on the other \(m-1\) sites. Its witness monomials have distinct Boolean positions and coefficient one, so they survive in every prime characteristic. A nonzero such polynomial on \(b'\) independent projective sites vanishes with probability at most \(b'/(p+1)\). To see this, retain a nonzero coefficient polynomial in the last pair, apply induction to that coefficient, and then exclude the unique zero direction of a nonzero linear form. A union bound over \(J\) gives probability at most \(r(m+1)/(p+1)\) that some slope vanishes or some site in \(J\) is on an axis.

Fix the predictor coins and mask. Select the least unread \(j\) at the end. On a live exterior, expose all coordinates except the selected magnitude. The event that this particular \(j\) was selected is invariant under changing its nonaxis magnitude, because every answer in its adaptive transcript is unaffected. On that event test **only its own** axis flag and slope. These also remain invariant. When the selected site is regular with nonzero slope, the true physical label is uniform on the field with one value removed. Its distance from uniform is \(1/p\). This conditioning avoids bias from testing other slopes that might themselves depend on the hidden site. The probability that the selected site fails one of the tests is bounded by the preceding union bound, independently of the exterior.

For a uniform field label at fixed mask \(h\), the best bit has excess \(\left|\sum_{z<p}(-1)^{h\cdot z}\right|/(2p)\). The initial interval \([0,p)\) partitions into \(\operatorname{popcount}(p)\) dyadic subcubes. For each subcube its character sum has mean absolute value one over \(h\). The triangle inequality gives the first numerator term in the bound, even if the choice of unread site depends on \(h\). Charge the extra \(1/p\) for the excluded label and at most \(1/2\) on the exceptional event. This proves the stated excess. If some runs read all of \(J\), add \((1-e)\Pr[\text{all of }J\text{ read}\mid E^c]/2\) to the bound.

For \(r=1\) on the certified schedule, leaving a specified programmable magnitude unread gives only \(O((m+\log p)/p)\) excess. For adaptive omissions among all \(k^2\) candidate representatives, one may use a larger polynomial starting size with \(8c^2 T^{1-6\alpha}\ge2^{17}(m+1)^2\). The same reduction then applies, and the omission bound is below its required excess for all sufficiently large cores. Reading every magnitude costs polynomial time. A candidate to test is a signed bipartite determinant on the resulting edge weights, with its actual correlation measured against the numerical permanent hash.

## Verification

Four suites ran from a clean archive of 63 committed Python modules at revision 88fb43ca. Exhaustive enumeration of a small exterior over \(\mathbb F_3\) gave erasure probability \(12739/16384\) against the disjoint-event lower bound \(5681/8192\). The printed two-, three- and five-dimensional hosts had 756, 1,890 and 5,670 certified active zero guards. For three exact-one sites, grouping every transcript and choosing its optimal bit when one of two sites is adaptively withheld gave accuracies \(1607/2048,\ 82343/128000,\ 308063/524288\) at primes 7, 19 and 31. These finite accuracies are measured on the three-site active core.

The tests checked the full Walsh tables at length eight and exhaustively compared 20 weighted prime-field lists with direct polynomial enumeration, including multiplicities exceeding the characteristic. On 16 positions in \(\mathbb F_{17}\), the true polynomial received soft score 32 against cutoff 14. One seeded squared-Walsh draw per position gave five hits against the ordinary cutoff seven. On a fully printed 10,648-site input, 32 live trials at \(p=709\) restored the correct signed correlation from 32,768 binary replies, including an axis and a cancelling target. A scaled all-label decoder at \(p=37\) separated two consistently plausible curves by following pins. It recovered the target 5 using 228,096 bit calls. The physical and scaled fixtures check different parts of the reduction. At exponent \(1/24\) and \(c=1/4\), the schedule test used three distinct genuine primes starting at 2,281,701,377. The complexity proof covers the larger prints without materializing them in this test. [Reproducer](../experiments/check_weak_hashes_of_paired_scores.py)

Pinned Lean 4.19.0 checks \(\texttt{HasseCurveSubstitution.curveMultiplicity}\) with no axioms. It factors \(u^k\) out of an arbitrary finite local expansion of total order at least \(k\) under the substitution \((u,uv)\). The coefficient operations and their laws are parameters. Instantiate the carrier with \(\mathbb F_p[T]\) and \(u=T-t\) for the Hasse root argument. Build the imported homogeneous-score file first, place its object on the Lean path, then build the substitution file and run the axiom audit. The remaining probability, query, field-size and complexity statements have paper proofs. [Lean declaration](../lean/HasseCurveSubstitution.lean)
