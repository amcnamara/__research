# Estimating a seven-layer prism edge with an arbitrary attachment

Family 947. Working result on the seven-layer alternative in the joint color parity investigation. It covers most path lengths for **every** attachment. The unresolved part includes lengths where the two counts are comparable.

## Sampling guarantee and its limitation

Use the [connected two-shore reduction](connected-unit-counts-from-a-prism-edge-with-equal-neighborhoods.md) at 92bd2e2f. Join two complete five-ary trees at their roots by the marked edge. On the front use height eight and connect one specified terminal by one bridge to an arbitrary connected rooted graph \(G\) of order \(m\) and degree at most six, with a spare degree at its root. Allow an empty exterior. On the back use height seven and a calibration path of length \(j\) **vertices** at a single terminal. Both induced marked balls agree through seven layers. The front has \(n=m+976562\) vertices. This includes the earlier front in which \(G\) itself contains an entire path of copies of a graph, with or without the extra leaves.

Generate the original numbered homogeneous prism by the earlier two-layer compiler, with the registered penalties, pins, observed matching and two unused addresses. Take all \(2n+1\) lengths \(0\le j\le2n\). On every fixed front a deterministic classical test of the received data certifies a pair sampler at total variation at most \(1/4\) on **more than 95% of the lengths**. On each certified input the sampler uses 17 fair bits. It can decline elsewhere. The guarantee is uniform over the valid renamings and signs of each input, even if they differ at every length. This counts calibration indices. It leaves the guarantee for any specified length open.

Conversely, if a uniform polynomial-time quantum sampler succeeds at this accuracy on all but a **vanishing fraction** of lengths for every front, even with the exceptional lengths undisclosed, then \(\mathrm{NP}\subseteq\mathrm{BQP}\). Already some sufficiently small fixed exceptional fraction would suffice. The argument gives no such implication at five percent. The converse from NP in BQP uses the [existing full sampler](one-edge-in-both-degree-six-prism-shores.md). Under the external premise P = BQP, existence of the vanishing-exception sampler on these general graphs is equivalent to P = NP. This does not resolve either objective. In particular the strong counting gap used below is for general graphs.

### Information crossing the attachment

The [reader](../experiments/calibrated_seven_layer_prism_weights.py) uses the earlier [recovered unit graph and signed parity](parity-of-correlated-occupations-on-a-numbered-prism.md) on each shore. It checks the two marked occupations are adjacent with zero offset, and that fixing the first free name halves the affine lift count without changing the logical constraints. It recovers the fan layers by distance, checking all parent incidences, collisions, interior degrees and the single outgoing contact. It tests both assignments of the two graphs to front and back. The height-eight fan cannot be the height-seven calibration because of its many edges out of the seventh layer. The remaining back subgraph must be a path entered at an end or be empty. No producer tags, graph description, order, root, true length or counts are supplied.

Use the parent's free and blocked marker totals \(V,W\) and their XOR-one counts \(V_1,W_1\). The corresponding symbols on the back have subscript \(L\). If \(u\) is the exterior root then the exact front mass in graph units is
\[
 A=V Z(G-u)+W\bigl[Z(G)-Z(G-u)\bigr],
 \qquad WZ(G)\le A\le VZ(G).
\]
Here \(Z\) counts independent sets. Erasure of the contact vertex gives \(V/2\le W\le V\). The same sum with \(V_1,W_1\) gives the numerator. Thus the rate is between the two terminal rates regardless of the contact's true occupation probability. For empty \(G\) use the free mass. On the back,
\[
 B_j=F_{j+1} V_L+F_j W_L,\quad F_0=0,\ F_1=1,\quad F_{j+2}=F_{j+1}+F_j .
\]
Compute the XOR numerator by the same recursion. The receiver includes the two recovered positive scalars when computing ratios. On the promised files the scalar \(3^\ell\) is common within each pair of shores, including the charged padding services, so it cancels before comparison. Affine named multiplicity also cancels. The scalar may vary across files.

## A pressure enclosure at degree six

For any simple \(G\) of maximum degree six, write \(Z(t)=\sum_I t^{|I|}\), \(P_t(v)=\Pr_t(v\in I)\), \(Q(v)=P_{3/4}(v)\), and \(S=\sum_v Q(v)\). The estimate is
\[
 X=Z(3/4)(4/3)^S,\qquad X\le Z(1)\le X(209/200)^m .
\]
It uses a reference pressure and its first derivative, with a uniform remainder bound. Logarithms are natural. The derivative of \(\log Z(t)\) in \(\log t\) is the mean cardinality, which is nondecreasing because its derivative is the variance. This proves the lower bound.

**Neighbor constraints.** For \(c=t/(1+t)\) put \(a=[1-(1-c)^6]/(6c)\). At any \(v\) the probability its neighborhood is empty equals \(P_t(v)/c\). Pad the list of neighbors to six with sites never occupied. Let \(K\) count the occupied neighbors. The weight of any exact occupied subset \(J\) is \(t^{|J|}\) times a number nonincreasing under inclusion. Indeed deleting members of \(J\) preserves every compatible outside assignment. Thus the weight at rank \(i\), divided by \(\binom6i t^i\), decreases weakly in \(i\), by averaging along a uniform permutation. On positive ranks this makes the conditional mean at most that of a positive binomial, \(6c/[1-(1-c)^6]\). To see it directly, clear denominators and pair ranks \(i\le j\) against decreasing weights \(a_i\ge a_j\), using \(ia_i+ja_j\le ia_j+ja_i\). This gives the first inequality below, including the case \(\Pr(K>0)=0\). The second uses the union bound at the reference activity.
\[
 P_t(v)/c+a\sum_{u\sim v}P_t(u)\le1,\qquad
 (7/3)Q(v)+\sum_{u\sim v}Q(u)\ge1.
\]
Let \(C=1/(1/c+6a)\), \(D=3/25\). Sum the first constraint multiplied by \(C\) and subtract the second multiplied by \(D\). Consequently the total increase \(\sum_v(P_t(v)-Q(v))\) is at most the sum, over degrees \(d_v=d\), of
\[
 C-D+[1-C(1/c+ad)]P_t(v)-[1-D(7/3+d)]Q(v).                 \tag{1}
\]
Both bracket coefficients are nonnegative. Bounding the positive marginal and negative marginal independently loses their common local graph.

**Coupled odds.** At a vertex of activity \(s\), the occupation odds are \(s\prod_i(1+R_i)^{-1}\) where the child graph deletes that vertex and the earlier neighbors in one fixed order. Use exactly the same deletions at both activities, including any collisions. A forward pair stores a lower bound at \(3/4\) and an upper bound at \(t\). A reverse pair exchanges the activities. Each child must use the opposite kind of pair. At remaining depth zero use zero and the appropriate upper activity. With scale \(M=512\), the successive scaled partial products obey
\[
 (x,y)\longmapsto
 \left(\left\lfloor xM/(M+b)\right\rfloor,
       \left\lceil yM/(M+a')\right\rceil\right)
\]
for child bounds \((a',b)\). Start each product with its two scaled activities. Keep products with zero through five children on each of 23 levels, and separately all seven possible degrees at the root on level 24. A pair with smaller first and larger second coordinate dominates one it contains for subsequent bounds. This is the containment operation checked in [PrismAttachedPath.product_contains](../lean/PrismAttachedPath.lean). Mapping \((x,y)\) to \(x/(M+x),y/(M+y)\) bounds the two terms of (1) in the required directions.

The [finite integer certificate](../experiments/check_the_pressure_bound_for_every_degree_six_attachment.py) maximizes (1) on these pairs. It checks upper bounds divided by 1,000 at the indicated right endpoints.

| \(32t\) | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Upper numerator | 124 | 132 | 139 | 147 | 155 | 163 | 170 | 177 |

Integrate the **total** increase, which is monotone even though individual marginals may not be. Using \(\log(1+1/i)\le1/i\) for the eight subintervals gives a log remainder per site at most
\[
 \frac{3222702893}{73628100000}<.045-\frac{.045^2}2
 \le \log(209/200).
\]
This proves the stated enclosure. No assumption of correlation decay at unit activity was made.

## Computing the reference and certifying lengths

**Reference calculation.** Reuse the [ordered vacancy recursion](reading-independent-set-laws-from-numbered-prism-measurements.md) at the reduced activity \(s=3/4\). In potential \(\operatorname{arsinh}\sqrt R\) an absolute child derivative is \(\sqrt{R/(1+R)}\sqrt{R_i/(1+R_i)}\). Put \(x=(\prod_i(1+R_i)^{-1})^{1/d}\). By Cauchy and the arithmetic-geometric mean inequality the square of the sum of these derivatives is at most
\[
 \frac{d^2 R(1-x)}{1+R},\qquad R=(3/4)x^d .
\]
At an interior node \(1\le d\le5\), the excess of the numerator over \(R\) is at most
\((3/4)(d-1)((d-1)/d)^d\le .984\)
by differentiating in \(x\). The squared derivative bound is therefore at most \(1-.016/(1+3/4)<(249/250)^2\). A leaf has no dependence. Allow factor six at the root and three on converting back to odds. At depth 4096 the true unrounded interval, starting from leaf odds in \([0,3/4]\), has width at most \(18(249/250)^{4095}<1/10000\). The implementation rounds out once per node at scale \(2^{4h+24}\) for a run to depth \(h\). In ordinary odds each partial derivative is at most one, so the two roundoff contributions sum to at most \(2\sum_{i=0}^h 6^i/2^{4h+24}<1/10000\). At the full graph order only rounding remains. Thus the adaptive depth doubling reaches the required odds width \(1/2000\) by the earlier of these two caps. This explicit depth is a polynomial-time bound with a very large constant.

Multiply \(1+R_i\) for sequential deletions to enclose \(Z(3/4)\). Separately enclose \(S\) by summing \(R_i/(1+R_i)\) with **every** ratio on the original graph. Each log factor or marginal has uncertainty at most \(1/2000\). Use the floor of the lower sum and ceiling of the upper sum for the exponents of \(4/3\). Multiply the upper count by \((209/200)^m\). These are rational products with polynomial bit lengths. The per-run branching is bounded by six and the depth is capped even on the arbitrary exterior. All graph recognition, fan counting, integer Fibonacci evaluation, affine tests and named input processing have polynomial cost on the registered image.

**One interval independent of renaming.** Set \(\eta=.00065m+.3\). Since \(\log(4/3)<.3\), every lower estimate for the front is at least \(W X e^{-\eta}\), and every upper estimate is at most \(V X e^{\eta+.045m}\), with the exponential written here in natural units. The same \(X\) works irrespective of the deletion order used for any particular file. The ratio of these extremes has log at most
\[
 2\eta+.045m+\log 2 < .0465m+1.3 .
\]
The ground rate is the convex combination of the two terminal laws on the front and the exact back rate, with weights \(A\) and \(B_j\). Evaluate the interval by taking both endpoints of the front mass and rate ranges. When \(B_j\) is outside the common count interval, the front's normalized weight is known to be above or below \(1/2\). Even just the parent bounds \(.60253<p_{\rm front}<.60254\), \(.10231<p_{\rm back}<.10232\) then give width less than .251. Use any computed interval of width at most .499. The midpoint rounded down to 16 bits, a fresh fair first name, and the checked upper bound \(1/4000\) on the positive-gap correction cost at most \(.499/2+2^{-16}+1/4000<1/4\). Here the parent thermal bound is the number of feasible logical words times the single-gap penalty. The first-name lift is exact conditional on a ground word. The test refuses unsupported signs or lift structure.

At most \(k\) calibration indices lie in the common count interval, where for \(k\ge2\)
\[
 .47(k-2)\le \log(B_{j+k-1}/B_j)< .0465m+1.3
\]
with \(j\) the first such index. Indeed \(B_{j+s}/B_j\ge F_{s+1}\ge\varphi^{s-1}\) for \(s\ge1\), with \(\varphi=(1+\sqrt{5})/2\) and \(\log\varphi>.47\). Hence \(20k<2n+1\), also for \(k\le1\). This proves the guarantee for every \(m\). All constants are conservative. The algorithm does not need to sweep the other files to certify the one it receives.

For example take the Cartesian product of a long square torus and a triangle, deleting one edge for the contact. It is connected, has a growing grid minor and has all but two vertices of degree six. The [exceptional-vertex reader](conditioning-on-exceptional-vertices-in-the-numbered-prism-law.md) would have to delete at least \((m-2)/7\) sites just to bring the exterior down to degree five. The marked ground rates still differ by more than one half even using exact individual rates, so a single common estimate ignoring the weights fails. The eight-layer control does not apply. The present test covers more than nineteen in twenty lengths here with no bound on the width of the exterior. It addresses only the two-name request. The earlier finite-width and single-shore samplers remain applicable on their own classes.

## Why a vanishing exceptional fraction suffices for the conditional goal

Fix a front and any valid compiler choices. Suppose a proposed reader, run with fresh randomness, has XOR error at most \(1/4\) on all but \(s\) of its \(J+1=2n+1\) indices. For a quantum pair draw use contraction of total variation under XOR. On good indices where \(A/B_j\ge2^{16}\) or \(A/B_j\le2^{-16}\), the sign of the estimated mean relative to the parent midpoint is correct with margin at least \(a/2\), \(a=21/200000\). This includes the true thermal shift and the quarter error, by the [parent arithmetic](../lean/PrismAttachedPath.lean). Use the parent's one-sided Hoeffding budget \(2\log((J+1)/\rho)/a^2\) rounded up for failure \(\rho\) over all separated good comparisons.

Count **how many** empirical comparisons are high, regardless of their order. The count differs from \(|\{j:B_j\le A\}|\) by at most \(s+60\). Indeed within the transition band the ratio of extreme \(B\)'s is at most \(2^{32}\), and the Fibonacci bound above gives fewer than 60 indices there. Outside the band there are at most \(s\) adversarial reports. Use the count minus one clamped to \([0,J]\) as the index of \(\widehat A\). Since \(B_0\le A\le B_J\) and successive ratios are at most two,
\[
 |\log(\widehat A/A)|\le(s+61)\log 2 .
\]
Using the last accepted index instead can fail from a single distant error.

In particular take the actual front with a path of \(r\) copies of an input \(H\) on \(d\) vertices, with no extra leaves and any fixed \(r\ge1\), even the parent's \(r=24000\). There is no need to know the root vacancy accurately for this weaker count approximation. The all-vacant path contributes \(VZ(H)^r\). Allowing all path subsets gives the upper bound \(V2^rZ(H)^r\). The estimate \((\widehat A/V)^{1/r}\) has absolute log error at most
\[
 \left(1+\frac{s+61}{r}\right)\log 2 ,
 \qquad n=976562+r(d+1).
\]
An integer root rounded with constant log error suffices. Thus \(s=o(J+1)\) uniformly in the input gives log error \(o(d)\). A fixed exceptional fraction \(\delta\) gives log error at most \((2\delta\log 2+o(1))d\).

A connected six-regular component may lose one edge to obtain a spare root. Its count increases by at most a factor of two by erasing one endpoint. Simplify parallel edges and remove loop-forced vacancies. Multiply component counts, enumerating components up to \(\lfloor\log_2 d\rfloor\) vertices exactly and splitting the failure budget. Larger components have growing order and contribute only \(o(d)\) total additive overhead in log. This produces the required guarantee on arbitrary degree-six inputs. Apply the existing [vacancy-census transfer](one-bounded-vacancy-census-at-the-degree-six-prism-threshold.md), using the strong exponential gap of [Sly and Sun, Theorem 1 and p. 2](https://arxiv.org/pdf/1203.2602#page=2) at unit activity. For their fixed \(c>0\), \(2\delta\log 2<c\) suffices. The randomized reduction and these polynomially many bounded-error comparisons compose in BQP. The result concerns a per-graph fraction of individually accurate conditional output laws. Accuracy of one law averaged over \(j\) alone is a different promise.

## Adverse inputs and tests

The [graph tests](../experiments/check_calibrated_seven_layer_prism_weights.py) include a declaration of uncertainty on an actual reduction. For a path with 256 singleton copies and no extra leaves, \(j=942731\), the returned interval is about \([.102319,.602528]\). The reader declines. The earlier exact tree recurrence can handle this exterior. On a graph with \(K_7\) minus one edge attached through a path vertex, the full graph inputs had 976,570 and 195,312 vertices at \(j=0\). The estimated interval \([.6025324333\ldots,.6025324708\ldots]\) gave the pair 11. The seven and eight layers here were materialized as graphs. The full repeated SAT clauses for graphs of this size were not built.

A local control uses a circular ladder of four rungs with straight or crossed closing edges, rooted at one vertex. The two counts \(Z,Z(G-u)\) are \(35,26\) and \(33,25\). Every rooted radius-one neighborhood has the same shape at the corresponding rung, including local root markings after choosing the appropriate lane order. Attach 768 copies to the same path. In every term of the path partition sum the ratio of front weights is at least \((26/25)^{768}>2^{40}\). Calibration \(j=948433\) puts the back count at least \(2^{16}\) times above the smaller and at least \(2^{16}\) times below the larger. This uses both actual marker counts including the blocked terminal. The two resulting laws demand opposite quarter decisions, though the complete local radius-one histograms in each recovered graph agree. The graph checker compares paired rung balls through radius four, using longer ladders for larger radii. These examples remain easy for a global small-width computation. Numeric IDs and the relative closing edges are not hidden from the actual reader.

For the smaller count, changing only the final high/low decision from the true threshold moved the largest positive index by 1,018,539. The [count estimator](../experiments/calibrated_seven_layer_prism_weights.py) moved by one. An additional 53,248 enumerated binary tests cover every length-twelve output string against each positive prefix length, including a clamped endpoint.

The [numbered replay](../experiments/check_the_attached_edge_coin_on_numbered_prisms.py) holds both earlier file hashes fixed, uses the original 943-fold temperature weight on the packed base, and reduces the marker degree to one and heights to two and one. This finite test checks reception and normalization, separate from the full-graph gap. The bare file has 1,689,480 base clauses and requests names 925401 and 838931. The decorated file has 2,223,000 and requests 1133587 and 1152379. The two graphs, their roles, the exterior counts and the calibration length are withheld. The six matchings per layout use the same pins and requested names. The receiver identifies the ordered graph masses up to the stated bounds and checks the signs, offsets, contact and fairness. The audit then independently counts the old logical bins for each physical XOR.

| Rooted attachment | Extra leaf | Pair equations | Common scalar | Exact odd probability | New dyadic probability | Draw on both |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Degree-six star with two leaves joined | 0 | 2489 | 81 | 2127/3938 | 35373/65536 | 01 |
| Same | 1 | 2549 | 27 | 2715/4967 | 35565/65536 | 10 |
| Straight three-rung ladder | 0 | 2549 | 81 | 1590/2987 | 17467/32768 | 00 |
| Same | 1 | 2819 | 3 | 873/1630 | 35063/65536 | 01 |
| Crossed three-rung ladder | 0 | 2549 | 81 | 1621/3042 | 8739/16384 | 01 |
| Same | 1 | 2819 | 3 | 1801/3357 | 8773/16384 | 00 |

The earlier depth-twelve common-interval forecast passed on all these reduced markers too. These tests evaluate the sampled pairs only. The pressure check independently covers 1,664 graph laws and 9,336 neighborhoods. The reference count enclosure covers all 209 atlas graphs through order six, \(K_7\) and \(K_{6,6}\). [Lean 4.19 at trust zero](../lean/CalibratedPrismPressure.lean) checks the ordered rank sign, interior derivative maxima, depth factor, summation of the eight supplied caps, length budget, ladder ratio and rounding slack. Only the rank and length proofs use propext and Quot.sound. The other five declarations use no axioms. The eight caps themselves are an exact Python computation. The graph and complexity transfers are mathematical arguments.

What remains is an estimate on the uncertain lengths for general graphs. Keeping just local counts can discard the direction of the comparison. Any refinement must also pay for the graph operation that retains that information.
