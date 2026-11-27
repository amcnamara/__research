# Forest rounding on a native projection verifier

A four-label projection game has a zero-loss point of the basic local-consistency LP whose forest-rounding loss is exactly binomial on every spanning tree. The specified LP solution maximizes the sum of residual edge-table entropies among solutions of minimum fractional loss. The example survives one-way functional propagation. A deterministic factorization of the remaining labels recovers a satisfying assignment from the predicate tables. Attaching the example to any bounded-degree, perfect-completeness projection verifier gives an explicit postcomposition on which this rounding rule fails with exponentially high probability on **every YES output**, at the inherited soundness threshold. [Functional propagation baseline](soft-clause-sampling.md#propagating-labels-through-one-way-constraints)

## A projection game on two paths

Take two Hamilton paths on the same set of \(n\) roots. Each root has a four-symbol alphabet identified locally with independent bits \(a_v,b_v\). The symbols may be permuted independently at every vertex. An edge \(uv\) on the first path asks for \(a_u\oplus a_v=s_e\). The second path uses \(b\) in the same way. All sign choices are feasible, since each layer is a path.

For a native projection game introduce one binary sink per path edge. One endpoint projects its designated bit to that sink and the other projects its designated bit XOR the edge sign. There are \(2(n-1)\) sinks and \(4(n-1)\) separately scored projection tests. Root degree is at most four and sink degree is two. A sink with disagreeing projections incurs at least one failed test. Setting it to either incident projection incurs **exactly** one in that case and zero otherwise. Thus the residual path-disagreement count equals the native failure count on this lift, pointwise. One-way functional propagation selects one of these two endpoint maps for every sink. The resulting residual agreement tables each have eight allowed pairs and are nonfunctional in both directions.

For unbounded width take \(n=q^2\), \(q\ge3\), and traverse a \(q\times q\) grid in row-major and column-major order. The jumps between successive rows and between successive columns give two Hamilton paths with no common undirected edge. Their union contains the entire square grid. The raw projection graph subdivides every path edge once.

## The LP point and the exact distribution of failures

The basic LP has a marginal distribution at each variable and a joint distribution at each residual test, with consistent endpoint marginals. First minimize total fractional loss. On its optimum face maximize the sum of Shannon entropies of the **edge tables**. On these controls the first minimum is zero. Each joint table therefore has entropy at most \(\log 8\), attained only at the uniform law on its eight allowed pairs. All of these uniform tables have uniform four-label marginals, so their optima are attained simultaneously. This identifies the selected point exactly. An integral optimal LP point supported on a satisfying word would behave differently.

Choose a spanning forest of the labelled residual multigraph before generating the word. Independently sample a root label in each tree from its marginal and follow each parent-to-child edge using its LP conditional. On a forest with \(s\) selected edges the resulting law is uniform on the words satisfying just those \(s\) tests. Each tree root takes four equally likely values, and the parent fixes one of two child coordinates, leaving exactly two equally likely child labels. The support has size \(2^{2n-s}\).

The initial bit on each path and the \(2(n-1)\) path-error bits form a bijection to all root words. Starting at either path's first vertex, its signs and error bits determine every next bit. Conditioning on the forest sets its \(s\) error bits to zero and leaves the others independent and fair. On a spanning tree, the native lifted loss \(V\) therefore satisfies

\[
                 V\sim\operatorname{Binomial}(n-1,1/2).
\]

With fewer selected edges the number of fair trials is \(2(n-1)-s\). For a strict budget \(B\), the exact success probability is the binomial lower tail through \(\lceil B\rceil-1\). A mixture over forests chosen from the full input gives the same distribution for spanning trees. This calculation also applies to forest rounding **before** eliminating sinks if one uses the uniform tables on the four allowed pairs of each native projection. In a spanning tree of the subdivided graph the sinks with both legs present contract to a tree on the roots. Every remaining sink is a leaf and copies the projection from its one present endpoint. It adds precisely the corresponding omitted path test's error.

The conclusion is stable under additive \(o(n)\) error in the entropy tie-break on the zero-loss face. In natural logarithms let \(d_e=\log 8-H(P_e)\) and \(d=\sum_e d_e\) for the control's residual tables. For each allowed atom its mass differs from \(1/8\) by at most \(z_e=\sqrt{2d_e}\). Indeed the Hessian of \(\sum_i p_i\log p_i\) on the probability simplex has diagonal entries at least one, giving \(d_e\ge\tfrac12\sum_i(p_i-1/8)^2\) by continuity at zero. If \(z_e\le1/32\), a parent row has mass at least \(1/4-2z_e\). The ratio of its child conditional to the uniform allowed conditional is at most \((1+8z_e)/(1-8z_e)\le\exp(20z_e)\). On other edges that ratio is at most two. There are at most \(2048d\) such edges, and the tree-root density ratio is at most four. Cauchy–Schwarz thus bounds the density relative to the exact tree proposal by \(4\exp(20\sqrt{2(n-1)d}+2048d\log2)\). For \(d=o(n)\) this factor is \(\exp(o(n))\), preserving an exponentially small lower tail at fixed fractional slack. The claim concerns an optimum face with zero fractional violation on these edges.

## An explicit postcomposition with the original soundness budget

Start with any bounded-degree native projection verifier having \(m\ge1\) unweighted tests, perfect completeness and at least \(\gamma m\) failed tests on every NO assignment, for a fixed \(0<\gamma\le1\). Choose \(q=\lceil\sqrt{8m+1}\rceil\), append the two-path game of size \(n=q^2\), and retain every original test. If a connected output is desired for a connected input, add a fresh singleton sink and two constant projections to it, one from an old left variable and one from a gadget root. These have zero loss on every assignment. Remove the singleton and tautological tests before residual LP rounding, keeping both tests in the raw denominator. The maximum left degree increases by at most one and the enlarged alphabet bound is constant whenever the original bound was constant.

Here \(8m+1\le n\le16m\). Both variants have at most \(65m\) native tests and every NO still fails at least \(\gamma m\), or at least a \(\gamma/65\) fraction of all tests. A YES has a perfect native word. The residual control is a separate component after tautology removal. On any YES the zero-loss LP face contains a product of a feasible old point and the control's uniform tables, so the edge-entropy objective forces those tables on the control regardless of the old residual. A spanning forest of the full residual restricts to a spanning tree on the control.

Any word beating even the **full inherited raw budget** \(\gamma m\) must have \(V<\gamma m\le(n-1)/8\) on the control alone. The binomial tail gives

\[
 \Pr[\text{total failed native tests}<\gamma m]
 \ \le\ 2^{-(n-1)(1-H_2(1/8))},
\]

where \(H_2\) is binary entropy. This also bounds the probability of beating the possibly smaller budget obtained by multiplying the enlarged test count by \(\gamma/65\). Polynomially many independent trials still have exponentially small success in \(m\). This is an obstruction for a specified postcomposition and LP selection rule. Coverage of the original reduction image remains open.

## A deterministic test for independent local coordinates

The control can be recognized without the two paths, choices of signs, or local symbol identifications. For each residual hard predicate \(R_e\subseteq D_u\times D_v\), partition the labels at \(u\) by equality of their rows of \(R_e\), and the labels at \(v\) by equality of their columns. Check for exactly two classes at each side and that the induced two-by-two predicate is a permutation. At each vertex collect its distinct incident bipartitions, identifying a partition with its reversal. Assign binary names to the two parts in each coordinate. Tabulate the map from a local label to its list of coordinate bits and check its image contains all bit strings of that length. When the number of possible strings exceeds the alphabet size the test fails immediately, so the check takes polynomial time on explicit tables. Record one preimage of every realized list.

Each residual predicate is now a signed equality between one bit at each endpoint. Surjectivity ensures every assignment of coordinate bits simultaneously lifts to labels. All predicate scores are preserved in both directions, and the native sink lift preserves the original test budget. Signed graph propagation finds a perfect assignment or detects an inconsistent parity cycle. On the control every vertex has exactly two independent bipartitions. Once split, the graph consists of the two paths and propagation solves it. A recognized and disconnected feasible component can therefore be filled with zero loss before spending any soundness budget on the rest of the verifier.

Complete enumeration on four and six roots checked the binomial law on 33 and 431 forests, respectively, including 12 and 100 spanning trees. The four-root fixture also checked all 16,384 raw root-and-sink labelings. Both fixtures independently permute each root alphabet before recovering the partitions. [Finite checker](../experiments/native_forest_proposals.py)
