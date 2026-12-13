# How far must the two connected prism graphs agree at a marked edge?

Family 947. Working reduction and finite bound. Use the [two marked shores](one-edge-in-both-degree-six-prism-shores.md) at 880bda59. Impose **connectedness on each recovered graph** and agreement near the readout. At quarter error the split is between seven and eight layers.

## Precise promise

The input has the registered homogeneous numbered clauses, frame pins, disjoint pair observations and two distinct exterior names outside those observations and pins. Use the [signed occupation recovery](parity-of-correlated-occupations-on-a-numbered-prism.md) at 200d9730. Require both old ground shores to survive. On each, the recovered simple graph is connected, has maximum degree six and unit activities, and the physical XOR reads the parity of an edge's two occupations with **zero** affine offset. For the joint draw require that appending a zero pin on the first name leaves the logical equations unchanged and halves the named lift count. This checks fairness on every logical fiber.

Let the ball of radius \(h\) be induced on vertices at distance at most \(h\) from **either** marked endpoint. Mark the endpoints as a set. Compare the balls up to a mark-preserving graph isomorphism. No individual ID match, ordering, external degree stubs on the last layer or record of implementing services is required. This is a promise about the graphs recovered after resolving signs, merging coincident factors and charging every scalar. It need not be a local symmetry of the SAT clauses.

* For \(h\ge8\) a classical polynomial-time reader uses 16 random bits for the XOR and one further bit for the pair. Total variation from the true conditional law is less than \(1/4\).
* For \(0\le h\le7\), sampling to \(1/4\) and relative approximation of degree-six independent-set counts reduce to each other with randomized polynomial oracle calls. This holds for the XOR and for the joint output. The general-graph quantum acquisition question is equivalent to \(\mathrm{NP}\subseteq\mathrm{BQP}\). With the external premise \(\mathrm P=\mathrm{BQP}\) this is equivalent to \(\mathrm P=\mathrm{NP}\). Existence of that acquisition procedure is open.
* Restricting all recovered graphs to be bipartite gives the separate #BIS comparison through radius seven. The eight-layer reader does not use bipartiteness.

These statements classify a promised sampling problem. A sampler is charged for preparing the conditional law on every promised input, with fresh randomness on each call. A rare observation may not be postselected for free. The results do not separate complexity classes. The graph in the count reduction can have arbitrarily large width. Some controls below have very small width and already admit earlier exact or approximate readers.

## Eight layers suffice

Delete both ends of the marked edge. In the remaining uniform independent set let \(x,y\) be the probabilities that the external neighbors of each respective end are vacant. The weights for 00, 10, 01 are proportional to \(1,x,y\), even with shared neighbors. Thus
\[
 p=\frac{x+y}{1+x+y}.
\]
Equivalently, \(x\) is the occupation odds at the first end after deleting only the opposite end. Use the analogous deletion for \(y\).

For odds at a remaining vertex \(v\), remove \(v\) and order its surviving neighbors \(w_1,\ldots,w_d\). If \(R_j\) is the odds at \(w_j\) after also deleting \(w_1,\ldots,w_{j-1}\), the odds at \(v\) are \(\prod_j(1+R_j)^{-1}\) by successive conditioning on vacancy. Each call carries its actual deleted set. A vertex visited in different branches need not have the same odds there. A triangle, a chord to an ancestor, and an intersection between paths therefore need no independence hypothesis.

Both roots and all descendants have at most five surviving neighbors, since the opposite endpoint or the parent has been removed. At depth eight use the interval \([1/32,1]\), valid by erasing subsets of the surviving neighbors. This ignores any apparent lack of onward edges at the boundary. All incident edges needed before this cutoff, and all coincidences with earlier deletions, are visible in the induced ball. Take *one* order, by the received IDs of the first graph. A marked isomorphism transports that order at every call to the second graph, possibly exchanging the two roots. By induction the two computations give the same enclosing sum of odds. The program only needs to test isomorphism and run the first order. The ball has at most \(2\sum_{i=0}^8 5^i=976562\) vertices, a fixed and very large bound. Even exhaustive isomorphism on this ball has a constant size parameter.

Use units \(1/D\), \(D=4096\). Start a partial product at \((D,D)\). A new child interval \((l,u)\) updates the current bounds \((a,b)\) to
\[
 \left(\left\lfloor\frac{aD}{D+u}\right\rfloor,
       \left\lceil\frac{bD}{D+l}\right\rceil\right).
\]
The following [integer enumeration](../experiments/check_seven_or_eight_matched_layers_at_a_prism_edge.py) covers all ordered trees. Start with the single leaf interval \((128,4096)\). At each of eight levels take the union of all partial products of lengths zero through five from the previous level. After each multiplication and each union, discard intervals contained in others. For equal lower ends retain the greatest upper end, then scan in increasing lower end and retain strict upper records. Containment propagates under the update, so every possible result is enclosed by a retained interval. This uses the [existing interval scan](../experiments/check_correlated_parity_intervals_on_degree_six_graphs.py). No assumption that the two endpoint trees have the same shape is needed.

There are 704 final intervals. For **all 495,616 ordered pairs** \((l,u),(m,v)\), the width in probability is bounded by
\[
 \frac{u+v}{D+u+v}-\frac{l+m}{D+l+m}
 =\frac{D(u+v-l-m)}{(D+l+m)(D+u+v)}
 \le\frac{5885952}{11803207}.
\]
The largest rounded width uses \((239,3113)\) twice. This is an envelope calculation. No graph attaining both extremes at once is needed. In a relabeled twelve-vertex control with collisions the two *separate* numeric orders gave \([2709/4757,339/595]\) and \([5417/9513,339/595]\) around the same true \(45/79\). Transporting one order avoids an unjustified identification of rounded intervals.

Any mixture of the two ground laws is in the common interval. Let \(F\) be the number of feasible logical strings and \(N\) the number of logical sites. The named lift counts agree. With the registered single-gap penalty \(q=(524643/134217728)^{2N+31}\), contamination is at most \(Fq\le2^N q<2^{-7(2N+31)+N}\). The [eight-layer reader](../experiments/seven_or_eight_matched_layers_at_a_prism_edge.py) only needs \(Fq\le1/4000\). Round the midpoint down to a multiple of \(2^{-16}\). Sample that XOR and, for a pair, an independent first fair name. At the floor the XOR is fixed conditional on logical spins, so this lift adds no error. Arbitrary above-floor behavior costs at most the contamination. The total is bounded by
\[
 \frac{5885952}{2\cdot11803207}+\frac1{4000}+\frac1{65536}<\frac14.
\]
The earlier depth-twelve ordered odds procedure can also use this certificate after aligning the orders on the common ball. Its exact intervals below depth eight remain within the same leaf bounds. The new operation is the finite common bound with the two endpoint sums and a checked order.

## Connected markers with a single attachment

In each construction join two roots by the marked edge. The only exterior contact is one edge at a specified deepest leaf on one root's side. Conditional on an arbitrary feasible exterior configuration the leaf is free or forced vacant. The two bounds for these cases survive every nonnegative weighting by the two exterior counts. No independence between the marker and the attached graph is assumed.

For a small radius-one test, give each root five children. On the low side stop there. On the high side give every child five private leaves. With a free or blocked terminal, respectively, the exact edge rates are

| Marker | Free | Blocked |
| --- | ---: | ---: |
| Low | \(1/17\) | \(3/35\) |
| High | \(67108864/106244257\) | \(1124073472/1789375153\) |

The induced radius-one balls agree. Use \(L=3/35\) and \(H=5/8\) as upper and lower guarantees, respectively. The slack \(a=(H-L)/2-1/4=11/560\) allows a wrong-shore probability \(2^{-8}<a/4\).

For seven matched layers, take a complete five-ary tree on each side of the marked edge, with height seven for the low graph and eight for the high graph. The two graphs agree through radius seven, including all edges within the last visible layer. In each marker let \((A,B)\) be vacant and occupied counts at the ordinary root and \((C,E)\) at the root whose subtree contains the contact. Start with \(A=B=C=1\) and \(E=1\) or \(0\) according as the terminal is free or blocked. The update for one additional level is
\[
 (A',B',C',E')=((A+B)^5,A^5,(C+E)(A+B)^4,CA^4).
\]
The edge has total \(AC+AE+BC\) and odd count \(AE+BC\). Integer evaluation gives these rates truncated to twelve places.

| Height | Vertices | Free | Blocked |
| --- | ---: | ---: | ---: |
| 7 | 195,312 | .102315306533 | .102315572167 |
| 8 | 976,562 | .602532470720 | .602532433376 |

Hence \(L=10232/100000,\ H=60253/100000,\ a=21/200000\) work even at the worse contact in each graph. Now \(2^{-16}<a/4\). The older approach of taking one interval over the two individual probabilities fails here. Even their exact difference exceeds one half. A direct sampler may still use the *relative* weights.

## Inverting the connected counts

Let \(G\) be connected and nonempty, of order \(n\) and maximum degree six, with a specified root \(u\) of degree at most five. Write
\[
 Z=Z(G),\qquad t=Z(G-u)/Z(G)\in[1/2,1]
\]
for its independent-set count and the root vacancy probability. Deleting the root from occupied sets proves the lower bound.

Attach a path \(x_1,\ldots,x_r\) to the high marker by the edge from the contact to \(x_1\). At every position attach a fresh copy of \(G\) by one edge from \(x_i\) to its root. Make two probes \(k=0,1\), adding \(k\) private leaves to each \(x_i\). All path degrees are at most four, including the end beside the marker. The root degree is at most six. This preserves connectedness and preserves bipartiteness whenever available. On the low side use a path of \(j\ge0\) vertices with no other attachments, starting at the chosen contact.

Write \(V,W\) for the high marker's total counts with free and blocked contact. Put
\[
 \Phi_r(z)=\sum_{I\in\mathcal I(P_r)}
 z^{|I|} V^{[1\notin I]} W^{[1\in I]},
 \qquad A_k=(2^k Z)^r\,\Phi_r(t/2^k).
\]
Here \(\mathcal I(P_r)\) consists of the independent sets of the path on \(r\) vertices. The factor at a vacant path vertex is \(2^k Z\), and at an occupied one it is \(Z(G-u)\). Thus \(A_k\) is the actual high graph count. The recursion for \(\Phi_r\) starts at \((V,Wz)\) and replaces \((s,t')\) by \((s+t',zs)\). On the low marker with analogous counts \(V_L,W_L\) the calibration counts satisfy
\[
 B_0=V_L,\quad B_1=V_L+W_L,\quad B_{j+2}=B_{j+1}+B_j .
\]
Successive ratios lie in \([3/2,2]\) by \(V_L/2\le W_L\le V_L\) and induction. The high marker extends the low one, so \(B_0\le A_k\). If \(n_k\) is the high graph order, then \(B_{2n_k}\ge 2^{n_k}B_0\ge A_k\).

### One numbered query

The [connected comparison](../experiments/connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods.py) calls the [two-layer compiler](../experiments/one_edge_in_both_degree_six_prism_shores.py) with vertices 0 and 1 at the two marker roots of both graphs. The only data given to the pair sampler are clauses, frame pins, measured pairs and the two requested names. Grant the received NAND and source-chain identities of [the preceding test](one-edge-in-both-degree-six-prism-shores.md). Equalize the two lists of edge services by repeating service 01 on the shorter list, then equalize the number of source slots by extending a chain at vertex zero. Each active occurrence contributes exactly one filling on an allowed edge assignment and none on 11. Repetition has no further multiplicity. Inactive contacts contribute one. The \(\ell\) unused old edges give a factor \(3^\ell\) on both shores. All vertices have an incident edge, so no isolated primary can disappear into a constant.

Use the same ordered pair of physical names on both shores. The first two source slots in both orientations represent 0 and 1. The four free 30-name bundles at their B positions use 56 internal comparisons and three joins with the first join correcting all four signed offsets. At fixed logical spins, choosing one dangling end and the 56 internal free bits fixes the other names in this path. Its contribution is \(2^{57}\), independent of the spins. The two inactive B positions vanish, so XOR of the untouched ends reads the required edge in either active graph. Every other contacted logical pair uses 30 disjoint measured pairs as before. The total named multiplicity is common on the feasible logical fibers. In particular the ground comparison is exactly
\[
          3^\ell A_k \quad\hbox{against}\quad 3^\ell B_j .
\]
The padding and alphabet may change between queries. There is no cancellation of scalars between different files. The construction uses \(O(n_k+j+|E_{\rm high}|+|E_{\rm low}|)\) old edges, since each edge copy needs two sockets and each active chain consumes two sockets per link. Numbering, disjoint observations and the registered \(2N+31\) repetitions cost polynomial time. These are asymptotic resource statements, with large fixed constants even for small requested accuracies.

### Noisy comparisons and their precision

Use \(b=8\) for the radius-one test and \(b=16\) for radius seven, with the respective \(L,H,a\) above. Compare the mean observed XOR against \(M=(H+L)/2\). If \(A_k\ge2^b B_j\), the wrong sector weighs at most \(2^{-b}<a/4\). The true finite-temperature shift costs at most \(2^Nq<a/4\). Even allowing a quarter error in the output law, the mean is above \(M+a/2\). If \(B_j\ge2^b A_k\) it is below \(M-a/2\). No other ordering is assumed. The same proof applies when the sampler itself emits only XOR.

Set \(J=\max_k 2n_k\). For failure probability \(\rho\) across the two probes, at least \(2\ln(2(J+1)/\rho)/a^2\) fresh trials per comparison suffice by the one-sided bounded-mean inequality and a union bound. The implementation rounds up using bit length. For each probe use its own range \(0\le j\le2n_k\), keeping the greatest accepted \(j\) or zero if none. Let \(\widehat A_k\) be the count \(B_j\) at that position. On success it is at most \(2^b A_k\). If there is a next index, it was rejected and has \(B_{j+1}>2^{-b}A_k\). The factor-two step then bounds the underestimate. If there is no next index the endpoint already reaches \(A_k\). Thus
\[
 |\log\widehat A_k-\log A_k|\le (b+1)\log 2\le17
\]
in natural logarithms, even for adversarial decisions in the middle band.

### Why the two measurements suffice

Under the weights defining \(\Phi_r(z)\), logarithmic differentiation of this finite sum gives
\[
 \frac{d\log\Phi_r}{d\log z}=\mathbb E|I|,\qquad
 \frac{d\mathbb E|I|}{d\log z}=\operatorname{Var}|I|.
\]
For \(1/4\le z\le1\) the first activity is \(zW/V\le1\). All others are \(z\). Condition on the odd positions. An even position whose neighbors are vacant is independent of the other even choices, with conditional variance \(z/(1+z)^2\ge4/25\). This eligibility occurs with probability at least \(1/4\) by erasing at most two neighbors of activity at most one. There are at least \(r/3\) even positions for \(r\ge2\). Expected conditional variance therefore gives \(\operatorname{Var}|I|\ge r/75\). In particular the slope of
\[
 \log\!\left(\frac{\Phi_r(t)}{\Phi_r(t/2)}\right)
 \quad\text{in }\log t
\]
is at least \(r\log(2)/75\ge r/150\) on \([1/2,1]\). This uniform bound includes the contact perturbation.

Invert against \(2^r\widehat A_0/\widehat A_1\). Project to the image of the interval and round \(t\) up on the grid of spacing \(1/(2r)\). The two log errors sum to at most 34. Projection cannot increase that distance, and the grid costs at most \(1/r\) in log. Hence \(|\log(\widehat t/t)|\le5101/r\). Next take
\[
 \left(\widehat A_0/\Phi_r(\widehat t)\right)^{1/r}
\]
clipped above at \(2^n\). The absolute log error is at most \(5118/r\) since \(\mathbb E|I|\le r\). With \(r=\lceil12000/\epsilon\rceil\), \(0<\epsilon<1\), the unrounded estimate is above one by \(Z\ge2\). Rounding down on the \(1/r\) grid adds at most \(2/r\) in log. The final bound \(5120/r<\epsilon/2\) implies relative error below \(\epsilon\). Both inversions are integer comparisons by bisection. Path polynomial evaluations on the grids take polynomial bit lengths, bounded by \(O(n_k+r\log r)\) with the fixed markers included.

For a general graph multiply over connected components. If every vertex of a connected component has degree six, delete one vertex \(v\) and use \(Z(G-v)+Z(G-N[v])\) on that component. Every remaining nonempty component lost at least one incident edge and has a root of degree at most five. Use one for an empty product. Across the whole \(n\)-vertex input at most \(2n\) rooted estimates are needed. Relative error \(\epsilon/(8n)\) and failure \(\rho/(2n)\) per estimate suffice. Products add absolute log errors and positive sums preserve the worst multiplicative range. Every oracle file still contains two connected recovered graphs.

The converse follows already from [the two-edge count reader](one-edge-in-both-degree-six-prism-shores.md). At quarter error it suffices to get relative counts on each recovered graph \(G\) and \(G-\{0,1\}\) (using its actual marked endpoints), multiply by the appropriate recovered scalar, and normalize. The latter graph counts XOR zero. Relative accuracy \(1/100\) per count with joint failure at most \(1/100\), the thermal bound and dyadic rounding give more than the needed slack. Grant the degree-six transfer of the [earlier vacancy census](one-bounded-vacancy-census-at-the-degree-six-prism-threshold.md) at 15097aa8 using [Sly and Sun, Theorem 1 and §4](https://arxiv.org/pdf/1203.2602) and the converse by [NP-assisted counts](independent-sets-in-two-binary-features-of-one-planar-sat-edge.md). The [bipartite comparison](bipartite-counts-from-two-occupied-shores-of-a-measured-sat-prism.md) at 67159db1 uses [Cai et al., Corollary 3](https://arxiv.org/pdf/1311.4451v4#page=4). The reduction here preserves that promise by attaching all copies with bridges. No graph count is assumed available in the eight-layer algorithm.

## What was run

* The [connected checks](../experiments/check_connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods.py) include 150 exact path checks, 180 count inversions and 32 adverse pairs of threshold choices. For 64 triangles, severing the contacts between the path and the copies changes the nominal mass by a factor of about 128.875. The two-measurement inversion prices those contacts. With two triangles and the full radius-one markers, both leaf settings and calibration lengths 0, 80, 99 were contracted from the measured logical tables. On each shore the primary affine support, connectivity and multiplicity were checked against the independent three-filling calculation with frozen slots substituted. The first and last lengths put the mixture above .63 and below .067 respectively.
* The [seven/eight checks](../experiments/check_seven_or_eight_matched_layers_at_a_prism_edge.py) perform the interval scan, relabeling, four exact full-height counts and integer inversion for two attached triangles. The height-eight masses have 817,630 and 817,631 bits in the two triangle probes. Trees were explicitly built through height four. Two smaller logical checks recovered both graphs and their masses. The spare-root split was tested on \(K_7\), \(K_{6,6}\) and a disconnected control. **No complete clause file for the height-seven or height-eight tree was materialized.**
* [Lean 4.19 at trust zero](../lean/PrismAttachedPath.lean) checks the Bernoulli variance inequality, path step, both terminal cases of the exact height-seven and height-eight count comparisons, nonnegative weighting, interval update containment and the two arithmetic margins. The height comparisons, weighting and margin declarations use no axioms. The variance and path identities use propext and Quot.sound. The rounding declaration also uses Classical.choice. The 495,616-pair computation is an integer Python certificate. The graph argument, oracle complexity and physical compilation remain mathematical arguments.

### Two received layouts

The [numbered test](../experiments/two_attached_triangle_counts_in_one_numbered_prism.py) uses a packed base file, the original 943-fold weight and direct rescoring of every repeated clause on both layouts. The same two unused names are \((925401,838931)\) on bare and \((1133587,1152379)\) on decorated across all three choices of measured matching. The base clauses and pins stay fixed within a layout. The pair observations change.

For the two inversion probes use one child and one high leaf at each end, giving the same induced four-vertex path around the edge. Attach two triangles and use a 13-site calibration path. Both native receivers recover the following counts. Bins list the ground counts for XOR zero and XOR one in logical units.

| Extra leaves per path site | Measured pairs | Common scalar | Front bins | Calibration bins | Ground mixture |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 2,579 | 27 | (8748, 11340) | (53298, 59589) | \(2627/4925\) |
| 1 | 2,639 | 9 | (8424, 11016) | (17766, 19863) | \(3431/6341\) |

After dividing out each file's own scalar the high counts are 744 and 2,160. Both calibration counts are 4,181. The exact grid inversion gives \(t=3/4,\ Z=4\). These small markers do **not** separate quarter-error reports. They test the acquisition of the graphs, offsets, unequal scalars, contact effect and inversion on the same physical addresses. The earlier common-interval forecasts are \(5469/10013\) and \(5303/9690\). The earlier exceptional-vertex sampler also works here. Two of its complete words cost 4,210,646 and 4,323,806 on 858,645,720 bare clauses. The corresponding decorated costs are 4,136,046 and 4,154,906 on 1,129,797,000 clauses. All pins and observed pairs hold. At 1,506,396 pivots the strict cutoff is 4,236,738.75. Three of these four draws pass. The pair guarantee does not require every lift to pass.

The third matching has 2,099 pairs. The marked edge has a shared neighbor followed by a diamond with a common continuation. Only the larger graph has a vertex at distance nine. The received graphs have orders 11 and 12, with respective bins \((4782969,7085880)\) and \((7735419,11455506)\). The exact ground mixture is \(157/263\). The eight-layer midpoint is \(7703305/12905737\), within .000069 before rounding. The returned physical pairs were 00 on bare and 10 on decorated. This checks the direct pair request with a real unseen vertex. A complete exterior was not requested for this third matching.

The unresolved direction is a uniform acquisition theorem through seven layers on general inputs, or a proof excluding one under the project's target premise. Treating the sector weights as interchangeable would bypass exactly the count tested above.
