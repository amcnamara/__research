# Which source cuts fit the nine-bit junction budget?

On a growing connected family of bounded-occurrence five-row sources, every cut of complete source tables affordable at \(9s\) bits leaves a graph of treewidth \(\Omega(s)\). Here \(s\) is the number of source clauses. The two signings have identical distinct scopes, identical aggregated fields and pair coefficients, and respective source minima \(0\) and exactly \(3s/32\). Their actual native log partitions differ by more than \(23.24s\) bits. A four-entry sign test and the Walsh matrix give a polynomial-time count estimate on this family. The obstruction concerns direct enumeration of the surviving named bits.

There is also a polynomial count on near-planar sources after a supplied cut. For example a cut of at most \(s/32\) original clauses that leaves a planar source graph suffices. This statement keeps every surviving three-bit table, handles arbitrary signs and includes the native auxiliaries. [Native table and decision reduction](sat-loss-at-five-row-private-junctions.md) · [Exact planar bands and signed source counts](counting-planar-source-triples-at-five-row-junctions.md)

## What one cut costs

In the bare and decorated encodings at \(t=2^{-256}\), let \(H_j>0\) be the literal table for \(j\) true literals in a source clause. Its exact log range \(\Delta=\log_2(H_3/H_0)\) lies strictly between 256 and 257 bits. The respective values are about \(256.360590\) and \(256.923184\). Complete physical mass is \(2^{s+1}\sum_x\prod_C H_{k_C(x)}\).

Suppose a supplied set of whole scopes removes \(d\) original clauses. Multiply coincident removed tables before computing their max/min ratio, and let \(W_0\) be the product of these ratios. The original source names are kept, including bits occurring only in the cut. If the remaining primal graph of triangles is planar, cut the cheapest further breadth-first boundary modulo \(L\) in each component and sum the remaining bands. Distinct cuts use disjoint clauses. Each residual triangle crosses at most one of the \(L\) boundary choices. Thus the ratio of the two native partition bounds is at most
\[
                W_0\,2^{257(s-d)/L}, \qquad W_0\le 2^{257d}.
\]
The explicit bound uses the actual table ranges in both cuts. If \(d\le s/32\), take \(L=26\). Half the log width plus the \(1/32\)-bit midpoint rounding is at most
\[
 \frac{257s}{2}\left(\frac1{32}+\frac{31}{32\cdot26}\right)+\frac1{32}<9s.
\]
Any fixed cut fraction strictly below \(18/257\) admits a fixed sufficiently large \(L\) for all sufficiently large \(s\). The realized ratio may permit larger cuts. The layered planar decomposition gives at most \(3L\) sites in a band bag, and exact integer sum-product includes all free-spin multiplicities. [Supplied cuts and exact band sums](../experiments/planar_counts_at_five_row_junctions.py)

Both promises allow genuinely nonplanar inputs here. On each edge of a growing square grid use the signed octahedron tile of the preceding construction with nine two-scope parity gadgets. It has 82 clauses and minimum zero or nine at either compatible endpoint pair. At its first grid endpoint attach a \(K_{3,3}\), identifying just this endpoint with one of its vertices. Give each bipartite edge \(ab\) one ordinary positive clause \((a,b,z_{ab})\) with a distinct fresh third site. These nine clauses can all be satisfied for every assignment to their first two sites. The resulting source has \(s=91E\) clauses for \(E\) grid edges and minimum zero or \(9E\ge3s/32\). Every face of the octahedron retains its single cubic. Each copy of \(K_{3,3}\) requires at least one source clause to be cut for primal planarity. Cutting one of its nine edges' clauses suffices, with the remaining triangle ears embedded along their edges. Thus \(d=E\) is attainable and necessary on these inputs. On a 91-clause tile the specified cut gave width five and certified the correct promise for both native encodings.

## A bounded-degree source with 2,048 distinct clauses per base edge

Take a connected simple six-regular graph \(G\) on \(n\) sites with second largest adjacency eigenvalue at most \(9/2\). Such graphs exist at arbitrarily large even \(n\), for example from the six-regular Ramanujan family. The supplied finite graphs can be checked by rational positive-semidefinite elimination on \(9nI-2nA+12\mathbf1\mathbf1^\top\). [Base family and exact spectral check](affordable-cuts-on-an-expander-order-of-cold-triangles.md#an-interleaving-with-three-visits-per-triangle) · [Friedman's fixed-degree eigenvalue theorem](https://arxiv.org/abs/cs/0405020)

Give each base vertex 32 source bits labeled \((i,a)\) for \(i\in\mathbb F_2^4\) and \(a\in\{0,1\}\). Give each base edge two fresh source bits indexed by \(c\in\{0,1\}\). Order an edge's ends as \(u,v\). For all \(i,j,a,b,c\), print one proper source clause on \(u_{i,a},v_{j,b},e_c\). In the two signings \(\epsilon=0,1\), its forbidden three-bit assignment is
\[
                      (b,\ c,\ a+\epsilon\, i\cdot j),
\]
with binary addition. There are \(2,048\) scopes per edge. The full source has \(s=6,144n\) clauses and \(q=38n\) named source bits. Core bit occurrence is 384 and edge bit occurrence is 1,024. All scopes are distinct. Every clause has a nonzero cubic coefficient in its log table.

Write \(X_{i,a},Y_{j,b},Z_c\in\{-1,1\}\) for the source spins on an edge, with Boolean zero represented by \(+1\). Expanding eight times the clause-failure indicator gives a product of three factors \(1+\sigma X\), one per literal. Every single and pair coefficient cancels on every edge in both signings. For instance the \(XY\) term sums to zero over \(c\), the \(XZ\) term over \(b\), and the \(YZ\) term over \(a\). The same cancellations hold for the log table because a degree-\(d\) term there has the same literal sign times the fixed Walsh coefficient \(\theta_d\).

Put \(P_i=X_{i,0}-X_{i,1}\), \(Q_j=Y_{j,0}-Y_{j,1}\), and \(T=Z_0-Z_1\). On this edge the exact source loss satisfies
\[
                  8V_e=2048+T\sum_{ij}P_iQ_j(-1)^{\epsilon i\cdot j}.
\]
At \(\epsilon=0\) take every core spin to be \((-1)^a\) and every edge spin to be \(-(-1)^c\), giving zero everywhere. At \(\epsilon=1\) the \(16\times16\) Walsh matrix \(B\) satisfies \(BB^\top=16I\). Since \(\|P\|_2,\|Q\|_2\le8\) and \(|T|\le2\), \(8V_e\ge2048-512\). Equality holds simultaneously at every edge. Set
\[
    f_i=(-1)^{i_1 i_2+i_3 i_4},\qquad
    X_{i,a}=(-1)^a f_i,\qquad Z_c=-(-1)^c
\]
at every base vertex and edge, respectively. Summing each pair of binary coordinates gives \(Bf=4f\). The second signing therefore has minimum 192 per edge, or \(3s/32\) overall. The minimizing source assignments lift to microscopic assignments of the same loss by selecting a true literal on each satisfiable retained path. At a false clause use zero differences and pay the closing edge. [Literal edge printer, assignments and sign test](../experiments/affordable_source_cuts_on_walsh_expanders.py)

## Every affordable cut leaves a large minor

On these distinct scopes, removing \(D\) complete tables and charging each half its exact range costs \(D\Delta/2\) bits. Even if the entire \(9s\) allowance is spent on the cut, \(D\le18s/\Delta<9s/128\).

For each base vertex select one of its 32 source bits uniformly and independently. For each edge select one of its two edge bits. Its three selected bits specify one of its 2,048 clauses uniformly. The expected number of base edges whose selected clause was erased is \(D/2048\), regardless of which scopes were chosen for deletion. Hence some choice loses at most \(D/2048<27n/128\) base edges. It can be found by successively minimizing the conditional expectation. The code chooses the vertex representatives first, then a surviving edge bit whenever one exists. Every retained selected clause gives the base adjacency in the source primal graph. In the source incidence graph it gives a distinct two-edge path through that clause. Thus a subdivision of the same surviving base appears there. [Constructive representative selection](../experiments/affordable_source_cuts_on_walsh_expanders.py)

For any \(S\) with \(n/3\le |S|\le2n/3\), the centered-indicator Rayleigh bound gives
\[
 |\partial_G S|\ge(6-9/2)|S|(1-|S|/n)\ge n/3 .
\]
After the representative losses at least \(47n/384\) edges still cross every such cut. A graph of treewidth \(k\) has a bag of size at most \(k+1\) whose removal leaves components of size at most \(n/2\). This follows by assigning each vertex to a bag that contains it and taking a weighted centroid of the decomposition tree. If the bag has size below \(n/3\), select a union of remaining components of size between \(n/3\) and \(2n/3\), taking one component if large enough and otherwise accumulating smaller ones. Every surviving crossing edge touches the bag. Its degree bound is six, so
\[
                         k+1\ge 47n/2304 .
\]
The same conclusion is immediate for a larger bag. Minor monotonicity gives the bound for both the remaining source primal graph and its factor incidence graph, on either signing. More generally, pinning \(p\) arbitrary source bits before pricing cuts can make at most \(1024p\) extra original clauses cheap. Discard all of those incident clauses for this lower bound. The representative argument then leaves at least \(47n/384-p/2\) edges on every balanced base cut, giving linear width for \(p=o(n)\).

A binary contraction tree with the named factors at its leaves and at most \(w\) common source bits across each tree edge gives a primal tree decomposition. At an internal node use the union of its three boundaries. Each included name occurs on at least two of them, so the bag size is at most \(3w/2\). The leaf bags are the factor scopes. A name traces the connected subtree between all its occurrence leaves, proving the running intersection condition. Hence \(k+1\le\max(3,3w/2)\). Because all tables are strictly positive, every boundary assignment extends with positive weight. Explicitly storing these assignments takes \(2^{\Omega(n)}\) entries across some cut, even if the original deletion was selected with full sign information.

## What the original signed clauses still reveal

Let \(R_0=H_0H_1^3H_2^3H_3\), \(R_3=H_0H_2^3/(H_1^3H_3)\). The exact table has \(2^{-256}<R_3<2^{-248}\). Since all first and second scores vanish, the sum of the signed cubic characters at word \(x\) is \(8V(x)-s\). Consequently
\[
  Z=2^{s+1}(R_0/R_3)^{s/8}\sum_x R_3^{V(x)} .
\]
The even and odd Walsh multipliers in this formula come from the true \(H_k\), so it also covers the decorated microscopic model. Both inputs have identical unsigned triples, fields, pair coefficients and absolute cubic coefficients. Their native log difference is at least \((3s/32)\log_2(1/R_3)-q>23.24s\). Thus any algorithm using only those data returns the same value or output distribution on two disjoint \(9s\)-accuracy intervals. It cannot succeed with probability greater than one half on both.

On the promise of these two families the signs give a different polynomial procedure. An edge port has the distinct occurrence count 1,024. At such a port use the product of the three literal signs of each incident clause, arranged in its \(32\)-by-\(32\) bipartite neighborhood. In the first family every two-by-two rectangle has positive product. In the second some rectangle has negative product, from the corresponding Walsh submatrix. A fixed reference row and column suffice to test this condition. A site gauge multiplies rows and columns of the slice by signs and may multiply the entire slice by a sign. Every rectangle product survives, as do permutations of site names, clause order and the two shores. This classifies the inputs without a supplied choice of gauges. The minimizing values proved above place the last sum between \(R_3^{V_{\min}}\) and \(2^qR_3^{V_{\min}}\). Its log midpoint therefore has error at most \(q/2\). Using dyadic lower log bounds on the four \(H_k\) to precision \(1/256\) costs at most another \(s/256\) in interval width. At \(n=8\) the certified width was 496 bits on 49,152 source clauses, whose \(9s\) allowance is 442,368 bits.

The exact normalized field-and-pair proposal on the satisfiable signing is uniform. Even allowing it to choose the edge bits freely after drawing its uniform core does not give frequent source passage. Write \(S_u=\sum_i(X_{i,0}-X_{i,1})\). Since \(|T_e|\le2\),
\[
              8V\ge2048|E|-6\sum_u S_u^2.
\]
To pass the source cutoff \(V<3s/32\) the average of \(S_u^2\) must exceed 256. On the uniform core these variables are independent, have mean 32 and lie in \([0,1024]\). Hoeffding bounds passing by \(\exp(-49n/512)\). This bound refers to the source verifier used in the reduction.

There is also a full-law lower bound after informed repairs. A vertex is strong if \(|S_u|\ge16\). Its exact fair probability is \(15033173/2147483648<1/16\). If half the vertices are weak, they touch at least \(3n/2\) edges and each such edge costs at least 128. On the true YES law the chance of at most half strong is at most \(2^{38n}R_3^{192n}<2^{-47578n}\), since a zero-loss word exists. On a fair core the chance of at least \(3n/8\) strong is at most \(2^n(1/16)^{3n/8}=2^{-n/2}\). At most \(n/8\) core bit edits can increase the strong count by at most \(n/8\). Selecting and editing one of \(J\) fair-core candidate words, with arbitrary dependence between the candidates and arbitrary final microscopic completion, therefore incurs
\[
 C(P,Q)\ \ge\ (1-2^{-47578n})^2 2^{n/2}/J .
\]
This follows by Cauchy–Schwarz on the observed strong-count event after projecting to the source bits.

## Reproduction

The checker scored 135,168 original source clauses over the two signed loss identities, and 180,224 bare or decorated printed rows at the extremal lifts. The eight-vertex base has 304 source bits and minima zero and 4,608. The rectangle classifier passed after independent gauges and a complete relabeling. Twenty-seven original cut sets produced 1,020 surviving representative incidences. Across three spectral bases, 240,592 balanced shores were checked against their exact worst loss of crossing edges. A further 3,267 magnitude and edge-phase combinations checked the native passage bounds. Four 91-clause near-planar comparisons independently integrated the \(K_{3,3}\) spins and confirmed the certified decision. [Checker](../experiments/check_affordable_source_cuts_on_walsh_expanders.py)

    python3 -B experiments/check_affordable_source_cuts_on_walsh_expanders.py
    python3 -B experiments/check_planar_counts_at_five_row_junctions.py

The unrestricted \(9s\)-bit junction estimate and the project's conditional complexity objective remain open.
