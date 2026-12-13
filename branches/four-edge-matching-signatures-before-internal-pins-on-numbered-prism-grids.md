# Four-edge matching signatures before internal pins on numbered prism grids

**Family 947.** The [receiver](../experiments/unranking_four_edge_prism_matchings_before_private_edge_pins.py) can sample a measured instance in which fixing either value of a particular internal matching edge destroys every signed four-terminal identity for its region. It first draws all edges outside the recovered interiors. It then draws the remaining parity labels **jointly**, before filling any interior. A connected cubic family below has no nontrivial cut of size at most three. Its global [attained parity rank](attained-parity-rank-on-numbered-planar-prism-matchings.md) grows without bound even at one fixed boundary, while this calculation uses two parity bits at a time.

Grant the registered homogeneous prism with surviving logical floor, [original names and observed pairs](deciding-sat-from-two-unobserved-physical-names-of-a-planar-prism.md), and [matching extraction with extra parity observations](planar-matchings-with-parities-on-reused-prism-ports.md). Grant also the [supplied four-terminal identities, signed correction for exceptional pieces and sampling order](planar-source-gluing.md#testing-finite-temperature-pieces), and the planar matchgate realization of [Cai and Gorenstein, §5](https://theoryofcomputing.org/articles/v010a007/v010a007.pdf#page=18). The new test finds the regions and the supported equations in the measured input, checks **all** signed tables before the first draw, and restores the joint law under the unsplit measurements. One character can have zero total or negative entries.

On each unexcluded shore require the following recognition to succeed within budget \(B\). The sampler draws the named exterior and in particular the requested pair exactly in expected \(2^B\operatorname{poly}(|I|)\) bit time. This is polynomial at the default logarithmic budget. The test only has to find one passing layer on each surviving shore. It can decline other instances.

## Acquisition and price

Start from the numbered ternaries, fixed frame and disjoint measurements. The previous reader recovers the two old phases, the three-choice services, a simple matching graph \(G\), an independent set of equations \(Lx=b\) over the binary field modulo the degrees \(Dx=\mathbf1\), and a known common multiplicity for each matching on that shore. Here \(x\) is an edge indicator vector. Exclude contradictions and graphs without a perfect matching. For this test require connected simple cubic \(G\), and exclude cuts of size one or two and nonsingleton splits of size three by the [fundamental cycle columns](recovering-three-edge-attachments-of-numbered-prism-matchings.md#recognition-before-contraction).

Mark every edge on a four-cycle by testing for adjacent distinct other neighbors of its ends. Group the connected components of the marked edges by their order. In each even order keep the components with four crossing edges having eight distinct ends. Check planarity inside the component with a new apex adjacent to its four contacts. Use the rotation at that vertex for the terminal order. A candidate layer uses the successful groups of a single order. Interiors are vertex-disjoint. A connector can run directly between two of them.

For a component \(i\), find a basis of combinations \(\lambda L+wD\) supported on edges incident to it, by eliminating all other columns. Carry the right side \(\lambda b+w\mathbf1\). Keep independent \(\lambda\)'s as they enter, then complete with original equations, as in the [two-edge receiver](many-matching-attachments-from-the-measured-prism-rows.md). This argument uses independence of the selected combinations, so a common connector causes no difficulty. Discard groups assigned no equations. Let \(p_i\) count the private equations retained for group \(i\) and \(h\) the remaining shared equations. Require a nonempty layer and
\[
                            h+\max_i p_i\le B .
\]
Try the eligible layers in increasing price, preferring more groups and then smaller order. There are at most \(|V(G)|\) of them. Check the identities below and planarity of each required replacement network. All structural and binary elimination work is polynomial. No vertex order, partition or label list from the generator is supplied.

## Signed sums before any internal choices

For each shared character \(z\in\mathbb F_2^h\), each component and even four-bit mask \(s\) compute \(W_z(s)\). The mask gives the selected crossing edges in cyclic order, with bit zero first. Delete their endpoints inside the component. XOR their private tags into its private target. Sum the remaining internal perfect matchings satisfying this target, weighting each by the sign of its **internal** shared label against \(z\). For an even component an odd mask has no filling. The private test costs \(2^{p_i}\) planar sums per character by Walsh inversion, multiplying by the adjusted target signs and dividing by \(2^{p_i}\). Calibrate each Pfaffian at all unit weights, giving zero throughout if there is no matching. The exterior pays each crossing edge's shared sign once.

For each table \(W\) require
\[
             \Delta(W)=W_0W_{15}-W_3W_{12}+W_5W_{10}-W_6W_9=0 .
\]
An identically zero table kills this character for every exterior restriction. Otherwise choose an even mask \(j\) with \(p=W_j\ne0\). The following integer network has common scale \(p^3\), including when \(p<0\).

* Give each external edge its own stub. Join stub \(a\) to inner vertex \(a\) by weight \(p\) for a zero pivot bit, and via one extra vertex with weights \(1,p\) for a set bit. The inner vertices left for pairing are precisely \(s\oplus j\). Each of the other legs contributes \(p\).
* Between consecutive inner vertices \(a,b\) put weight \(pW_{j\oplus 2^a\oplus 2^b}\). For opposite pairs implement the same product using two end weights \(W_{j\oplus 5},p\) and \(W_{j\oplus 10},p\), respectively. At their intersection put cyclic contacts \(a,b,c,d\) with two interior vertices \(u,v\). Give \(au,bu,cv,dv,ad,bc\) weight one and \(uv\) weight minus one. The interior sum after selected contacts are removed is one for no contacts or either opposite pair, minus one for all contacts and zero otherwise, by enumeration.
* With no inner pair the total is \(p^4\). With one it is \(p^2\cdot pW_s\). With two it is \(p^2\) times the signed sum of three pairings after translating the indices by \(j\). The latter sum is \(pW_s\) by the identity. [Lean](../lean/PrismFourLegPivot.lean) checks the translation at all eight even pivots and this pairing equality. The network and sampling arguments here are separate.

Every exterior edge goes to its original endpoints or their corresponding stubs. Sum the planar network, divide by the product of the signed cubic scales, multiply by the shared target sign and average over \(z\). Exact divisibility before averaging follows by fixing every connector and expanding each replacement. The final average counts actual matchings. Never take absolute values of the character sums. Integer bit lengths are polynomial since each internal sum is bounded by the number of edge subsets, the product scales have additive bit lengths, and Pfaffian minors of polynomial order with these entries have polynomial bit lengths.

## Joint sampling after the exterior

For disjoint required and forbidden sets of exterior edges, return zero on a conflict at a vertex. Otherwise zero the forbidden weights and all competitors at either endpoint of every required edge in the replacement network. Every perfect matching of nonzero weight then uses the required edges. This gives the exact count for every partial exterior assignment with the original tables. Visit the exterior edges in order, dividing a uniform matching index into the two successive intervals for omission and inclusion.

At the end let \(s_i\) be each fixed connector pattern and \(d\) the shared target XOR the labels of the chosen exterior edges. Invert \(z\mapsto W_{i,z}(s_i)\) to obtain the nonnegative integers \(N_i(l)\) counting internal fillings with label \(l\). Also invert the pointwise products for each suffix to obtain \(R_i(l)\), the counts for its total label. The empty suffix has weight one at zero only. Thus the first suffix at \(d\) has exactly the remaining index range. For component \(i\) take successive lengths
\[
                         N_i(l)R_{i+1}(d\oplus l).
\]
Skip zero lengths. Within the chosen interval divide by the positive suffix factor to obtain the local index and carry the remainder to the next suffix with target \(d\oplus l\). Unrank in the **original** punctured component using its private target and this internal shared label together by the existing signed planar algorithm. No four-terminal identity is needed after the exterior has been drawn. The transforms use the fast Walsh algorithm, so the suffix work costs \(2^h\operatorname{poly}(|I|)\), including the choice among labels.

The resulting matching unranking is bijective. Restore the service choices, constant-multiplicity fillings and named affine fibers as in the [original two-use calculation](signed-two-use-prism-ports-as-general-perfect-matchings.md). Include all multiplicities in both shore masses. With \(g\) surviving floor fillings, \(A\) feasible logical words and per-gap factor \(q\), the exact race uses weights \(g,Aq\). In the second branch draw a uniform feasible logical word, reject floor words, and accept gap \(d>0\) with probability \(q^{d-1}\). This restores the whole thermal law with at most two expected iterations when \(Aq\le g\). Every count and one complete index traversal use only polynomially many calls at the displayed budget.

## A pin changes the identity

Number the \(2\times4\) ladder rails \(0,1,2,3\) and \(4,5,6,7\), with four rungs. Use compass corners \(0,3,7,4\). Take private bit \(y=x_{01}\oplus x_{37}\oplus x_{56}\) and shared contribution \(x_{04}\). [Enumerating the fifteen fillings with their boundary masks](../experiments/check_four_edge_identities_on_punctured_prism_service_grids.py) gives the following signed sums.

| Required \(y\) | Character | 0 | 3 | 5 | 6 | 9 | 10 | 12 | 15 | \(\Delta\) if \(26\) absent | \(\Delta\) if \(26\) present |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 3 | 1 | 0 | 1 | 2 | 0 | 1 | 1 | −1 | 1 |
| 0 | 1 | −1 | 1 | 0 | −1 | 2 | 0 | 1 | 1 | −1 | 1 |
| 1 | 0 | 2 | 0 | 0 | 2 | 1 | 0 | 0 | 1 | 1 | −1 |
| 1 | 1 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 1 | 1 | −1 |

Each unpinned row has \(\Delta=0\). By comparison the square with a private parity on three of its four edges has absolute defect one on either target even before a pin. At empty boundary on the ladder all four pairs \((y,x_{04})\) occur. For \(y=0\) even just the empty-boundary fillings together use every internal edge. An eligibility screen cannot dismiss the pin.

## Many simultaneous failures at fixed cost

For even \(t\ge6\) use a \(t\times t\) square grid with one link per adjacency and pair consecutive free ports on each of its four outside sides. Expand each grid site into a compass square, except for sites \((1,j)\), \(1\le j\le t-2\), with zero-based indices. Expand those into the above ladders instead. This simple plane cubic graph has \(4t^2+4(t-2)\) vertices.

**Cuts.** The contracted degree-four multigraph has minimum cut four. Its cuts are even. In the bare grid a cut of size at most two has at most one mixed row and one mixed column, since if one direction has no mix a nonconstant cut already costs \(t\) in the other. Thus all except their intersection agree, and an exceptional vertex of degree two must be a corner. The extra links preclude such a cut. Removing any one site leaves a connected bridgeless graph. A partition there with at most one crossing would require at least three links from **each** part to the removed vertex.

Splitting two expanded sites costs at least four edges by their internal cycles. Splitting one site with both sides represented elsewhere costs at least two inside and two elsewhere. Finally if the smaller region consists of \(k\ge2\) vertices of one site, the induced edges number at most \((3k-4)/2\). Across two occupied rails there are at most \(k-2\) rail edges and \(k/2\) rungs, and on one rail at most \(k-1\) edges. This also covers a square as a two-column ladder. The cubic boundary is at least four. Hence the earlier two-edge and [three-edge attachment](recovering-three-edge-attachments-of-numbered-prism-matchings.md) rules have no proper split here.

**Recovery.** Every ladder is a component of the edges on four-cycles. A crossing four-cycle needs two links between the same sites, since the links form a matching. There are no such pairs at a marked ladder. The common face of its four corners has their stated order up to rotation and reflection, as seen on the two rails with their rungs. Perimeter pieces of the same order with no private equations can be discarded.

Use a private parity \(y\) per ladder, target zero except on the first where it is the old phase \(x\) XOR an observed sign \(d\). Require the XOR of the shared contributions to be zero. With no links selected there are ordinary square fillings and all independent choices of the pair of labels on each ladder. Thus even at this fixed exterior the unconditioned attained rank is \(t-1\). In particular a row supported on a single ladder and its links can include neither the shared direction nor any other ladder's private coordinate. A perimeter group with no ladder has none. The recovery price is \(1+1\).

Changing degree representatives cannot invalidate the test. For two representatives of the same private row supported on a ladder and its links, the degree potential is constant on the connected exterior. Its exterior contribution reduces to the parity of the exterior order and selected link count, both even. The remaining correction is exactly the shift by the degrees inside. A shared representative can also add private rows and degrees. On each table these multiply the internal signs by a constant and separate signs on the links after using the private constraints. Every complementary product therefore acquires the same multiplier. Rotating or reversing the cyclic order preserves the identity as well. This argument applies to the two-ladder example below.

With links absent each ladder can use \(01,45,26,37\). Then \(y=0,x_{04}=0\), and the internal edge \(26\) is present. This realizes \(t-2\) simultaneous violations of the initial four-terminal identities after fixing those bits. A method paying a factor of two per such exception would be superpolynomial. This demonstrates an order dependence of this representation. It gives no lower bound on all possible representations or sampling orders.

**Comparison to the original syndrome widths.** The bottom \(t-2\) rows still contain an intact square grid. Mark a vertex per intact square in a \((t-2)\times(t-2)\) subsquare. A balanced division of these markers cuts \(\Omega(t)\) neighboring pairs along any binary join tree at some edge, by the [mixed row or column count](planar-matchings-with-parities-on-reused-prism-ports.md#one-long-equation-on-a-growing-connected-graph). At each such pair choose a mixed square cycle if available. For two oppositely colored whole squares take a grid face containing their link and its octagon of links and square sides. Select \(\Omega(t)\) cycles on disjoint sets of squares by bounded overlap. Starting with links absent, independently choose the opposite-edge filling on each square that makes its designated cycle alternating. Toggle any subset of the cycles. The measured ladder labels stay fixed. Each cycle has a crossing comparison whose partial value changes only on its own toggle. Thus there are \(2^{\Omega(t)}\) distinct completable partial syndromes for the original service comparisons even though the recovered calculation costs two bits. This concerns these particular syndrome keys.

## Actual observations and checks

Use the [numbered implementation](../experiments/check_boundary_first_sampling_on_measured_prism_ladders.py). Give each service vertex an old mixed interior. Round up the old prism edge count to a multiple of six. Each unused interior contributes three fillings. In the active half use offsets \(3,5,6\) for the three incidences A,B,C, placing \(01,37,56,04\) at A on rows \(1,7,5,4\), respectively. The duplicate of each such A at offset 4 is available for its measurement. In the dormant half A is one and B,C zero. In an incidence comparison between A and another port add the old-end offset 0 or 1 of that A service that is zero on activation and one when dormant. This gives equality on the active ports and a satisfied comparison otherwise. Use fresh offsets with the opposite old phase for the other half. Each measurement uses both duplicates of its nominated site across the two phases and subtracts the known dormant contribution. Put one old phase site in the first private measurement and reserve a second site of the same color for the two-name readout. For each measured logical XOR pair 28 names per bundle internally and join the remaining two per bundle cyclically, absorbing sign offsets. In the probe leave its final two names unpaired. The construction uses disjoint physical observations.

An independent row sweep with the actual perimeter identifications gave the same paired-character sum as the recovered planar calculation on these logical rows.

| \(t\) | Services | Measured rank | Price | First phase mass | Second phase mass |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 6 | 160 | 5 | 2 | 112154551505352 | 68697199973790 |
| 8 | 280 | 7 | 2 | 676825269524328855357792 | 420645432755618983396368 |

Changing \(d\) exchanges the masses. These two sizes alone give no uniform lower bound on the probability separation.

For a compact physical test connect two ladders by linking corner \(j\) of the first to corner \(j+1\) modulo four of the second. Reflect the second for the plane drawing. Fix both private bits at zero. Put \(x_{04}\) of each ladder, link \(3\) to \(15\), and the old phase into one shared XOR with changed target. Use the duplicate on row 3 for the link. Two unused old interiors multiply every count by nine. The direct full-rank reader and the new receiver agree as sets on all matchings of both shores. The global price is three, while the layer uses two. The original trellis independently gives the same masses.

There are 2,159 disjoint pairs. The requested names are (468265,469062) bare and (555401,557546) decorated. One sign change exchanges 99 and 45 between shores and takes the requested ground probability from \(5/16\) to \(11/16\). The registered positive-gap correction is below \(2^{-1000}\). Fifteen **additional** pairs can fix the free A duplicate of service 6 in the first phase. On that phase the duplicate reads \(26\), and on the other it always reads one. For answers zero and one the total logical floor masses are 81 and 63 at the first sign, 18 and 126 at the second. This physical conditioning check is separate from the internal unranking step.

After checking the 844,740 and 1,111,500 unit-repeat ternaries, restore 487 copies with fresh private names. The signed archive at 647be3a6 gave these complete word costs.

| Layout | Original clauses | First draw | Second draw |
| --- | ---: | ---: | ---: |
| Bare | 221,906,700 | 1,073,244 | 1,101,977 |
| Decorated | 291,982,500 | 1,044,563 | 1,103,490 |

The cutoff is 1,094,934.375. Only the first draw passes in each file. [Independent small tables](../experiments/check_four_port_pivots_and_restored_internal_label_sums.py) check all \(3^8\) even tuples over \(\{-1,0,2\}\), including 5,274 failures, the all-zero case and 1,286 nonzero successes across all pivots. Ten relabelings with changed equation bases check 80 targets, all 6,480 exterior restrictions and 410 complete matching indices. Both live and zero conditional internal labels occur.

The unresolved step for the conditional objective is an algorithm on the unrestricted measured input. These identities impose structure at the acquired graph and equation levels. Even exact sampling on the admitted layers supplies no unrestricted implication from \(\mathrm P=\mathrm{BQP}\).
