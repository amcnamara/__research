# Vertex covers in pinned four-row matching explanations

For any nonempty simple graph \(G=(V,E)\) without isolated vertices, write \(n=|V|\) and \(s=|E|\). A connected tripartite four-row lift with \(28s\) signed ternary clauses and maximum occurrence six realizes the following quantities.

| Quantity on the received lift | Exact value |
|---|---|
| Least dimension of a nonadaptive space of difference queries leaving each odd quartet at most two attainable addresses per answer | Minimum vertex-cover size of \(G\) |
| Realizable error lists before pins | \(2^n\) |
| Realizable error lists after fixing three ordinary raw bits per edge | Number of vertex covers of \(G\) |
| Raw words per realizable list, before pins | \(2^{5s+n+2}\) |
| Raw words per realizable list, after pins | \(2^{3s+n+2}\) |

The correspondence uses the actual discrepancy indices of the received rows. It recovers a vertex cover from any raw explanation that obeys the pins. Choosing every vertex gives a cover on every graph, so the pinned set always has positive mass. These are counts of words with site-disjoint parity errors. The input also has a perfect ordinary assignment. [Matching equations for a received quartet](matching-and-global-lift-constraints-for-four-row-fibers.md)

## A bounded-degree source with fresh ports

Take one module for each graph vertex and one root module. Orient each edge \(ij\) from its lower to its higher numbered endpoint. It will have three distinct exported fibers, one on shore \(A\) in module \(i\), one on \(B\) in module \(j\), and one on \(C\) in the root module.

For a module with \(t\) exported ports make a spine
\[
 b_0,p_1,b_1,p_2,\ldots,p_t,b_t .
\]
In a vertex module all \(b_l\) lie on shore \(C\). In the root they lie on shore \(A\). Join each consecutive pair by a clean base triple, adding one fresh private fiber of the missing shore. Each spine then has \(4t+1\) fibers and \(2t\) clean triples. The \(p_l\) are the exports. Add one odd triple per graph edge using its three ports. The root touches every edge, so the base stays connected even if \(G\) is disconnected. Base triples share at most one fiber. A port occurs three times in the base and all other fibers occur at most twice.

Use the four even lift patterns on every triple. All literals are negative except that the first one in each odd triple's \(000\) row is positive. Thus the right sides \(b=1+\#\{\text{negative literals}\}\pmod 2\) are zero except on these marked rows. The zero assignment satisfies every ordinary clause, with three true literals off the marked rows and two on them. The marked rows use disjoint physical sites. Each physical site occurs twice over each base triple that uses its fiber. With \(\sum t=3s\) the resulting source has \(6s\) clean and \(s\) odd quartets, and maximum physical occurrence six.

The designated twin pairs are recognizable from identical open primal neighborhoods. Distinct base shores cannot share an open neighborhood since every triple includes all three shores. Two distinct degree-one base fibers on the same shore cannot share both neighbors because the base is linear. Each remaining base fiber lies on a spine and has a private slack neighbor in a clean triple. That slack has only one neighbor on the given fiber's shore. These facts distinguish all the base neighborhoods, so arbitrary site names and row/literal permutations are allowed.

## Each list encodes a subset

On each fiber \(f\) write the two raw bits as \(a_f,a_f+d_f\). The clean equations on one even quartet say that its three differences agree and its three \(a\) bits sum to zero. Consequently each module has a common difference \(d_i\), with root difference \(d_*\). The high bits on its spine can be chosen arbitrarily because every clean equation determines its private slack bit. Let \(w_i=d_i+d_*\). Each \(w\in\mathbb F_2^n\) is attainable with two choices of all module differences.

In the odd quartet of oriented edge \(ij\), the address of its single error is
\[
       (w_j,w_i,w_i+w_j).
\]
Indeed, the error address is \(000\) at zero difference, and its coordinate at each port changes by the sum of the other two differences. Thus every list determines the vector \(w\), including on disconnected graphs, since each vertex occurs on some edge. Evaluating the corrected right side at \(000\), the required XOR of the three port reference bits is
\[
       1+{\bf1}_{\{w_i=w_j=0\}}=w_i\lor w_j .
\]
All \(3s\) port reference bits are distinct independent spine coordinates. With free ports, every \(w\) extends and each edge uses one independent linear equation in the high bits. Fixing those three physical reference-site bits to \((0,0,1)\), in endpoint, endpoint, root order, enforces \(w_i\lor w_j=1\) on exactly that edge. All these ordinary coordinate conditions together select exactly the vertex covers. The selected address on the second port of an edge directly supplies the first endpoint's bit, and the first supplies the second.

There are \(6s+n+1\) independent spine high bits across the modules. For fixed \(w\), imposing \(s\) independent edge equations without pins leaves \(5s+n+1\) free high bits. With all the pins fixed, there are \(3s+n+1\) for every cover. The two choices of \(d_*\) supply one more bit in either count. All remaining raw bits are uniquely reconstructed by the clean equations. In particular, uniform sampling of either pinned raw words or pinned lists induces the uniform measure on vertex covers.

## Optimal dimension of the difference queries

Consider the unpinned local difference space. As functionals on that space, \(w_1,\dots,w_n\) are independent. At edge \(ij\) the two-dimensional address space in the dual is \(P_{ij}=\operatorname{span}(w_i,w_j)\). A subspace \(H\) of queried parities reduces the address image on every answer to dimension at most one exactly when \(H\cap P_{ij}\ne0\). All local differences extend on this input, so the condition also tests the globally attainable unpinned addresses on every answer. The raw set in a successful linear branch is affine: per quartet impose zero error on the disallowed rows; oddness forces exactly one error in the remaining one or two rows. Conversely a projection of an affine set of physical words onto the four literal discrepancy indicators is affine. An affine set of unit vectors can contain at most two such vectors.

If \(S\subseteq V\) is a vertex cover, querying its \(w_i\) meets every edge plane. For the converse, take the quotient of \(\operatorname{span}(w_i)\) by its intersection with \(H\) and remove from \(G\) all vertices whose label is zero in this quotient. An edge between two surviving vertices has equal quotient labels, because \(H\) contains one of \(w_i,w_j,w_i+w_j\). Thus the codimension of the intersection is at most the number of remaining connected components. One vertex from each component is an independent set of \(G\), so this number is at most \(\alpha(G)\). It follows that \(\dim H\ge n-\alpha(G)\), the minimum vertex-cover size. Auxiliary parities involving the independent root bit give the same lower bound. This optimum concerns linear difference queries on the unpinned source.

## Reproduction

Run `python3 -B experiments/check_vertex_covers_in_four_row_explanations.py`. The checker constructs all simple labelled graphs on two through four vertices without isolated vertices, a nine-leaf star and a nine-cycle. For each of the 48 graphs it enumerates the graph covers independently, then compares the raw count, list count and minimum query rank against the affine-chart implementation on scrambled physical names and clauses. It checks every raw atom of the one-edge example under both pin conditions, with literal error extraction and reconstruction of the subset of vertices. The full run checked 3,184 raw atoms and 4,984 signed input rows. [Graph printer, ordinary pins and exact comparisons](../experiments/check_vertex_covers_in_four_row_explanations.py) · [Affine-chart counting and unranking](../experiments/affine_evidence_on_four_lift_explanations.py)
