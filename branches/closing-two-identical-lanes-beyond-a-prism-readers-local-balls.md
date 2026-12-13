# Closing two identical lanes beyond a prism reader's local balls

Family 947. Working proof for the [seven-layer pressure test](estimating-a-seven-layer-prism-edge-with-an-arbitrary-attachment.md). The information in **all** local balls of the recovered graphs changes at radius of order \(n/\log n\). Here \(n\) counts recovered vertices on both shores, including all calibration vertices. The number of printed clauses is a different size parameter.

## Information and decision

Grant the [connected construction and the eight-layer control](connected-unit-counts-from-a-prism-edge-with-equal-neighborhoods.md) at 92bd2e2f. The two recovered unit independent-set graphs have maximum degree six. Each is connected. The XOR of the physical names on either shore reads the occupations of the two endpoints of its marked edge with zero offset. At ground energy one name is fair at each logical word. Retain the actual two nonzero sector scalars, including any common affine multiplicity. Each graph carries its own mark, and the two edge neighborhoods through seven layers agree.

Supply separately for each shore the histogram with multiplicities of **rooted induced radius \(R\) balls about every vertex**. Marks of included vertices are visible. Even the external degrees may be supplied. Isomorphisms need only preserve marks and the center. There are no global vertex identifiers joining information across balls.

* For an infinite family, even with \(R=\Omega(n/\log n)\), two different inputs have identical summaries. Their actual marker probabilities differ by more than \(1/2\). No rule using only that summary can draw the XOR or the pair to total variation \(1/4\) on both. This survives supplying the true contact, the common path length and the scalar data of the construction.
* Conversely, \(R=\lceil 2n/\log_2 n\rceil\) suffices for all sufficiently large \(n\). Use the whole graph at bounded small sizes. This is an information bound, with no efficient contraction claim.

The negative inputs are different original numbered instances. Their **wiring** is informative. On this family the full recovered graphs admit an exact polynomial-time count by a bounded-width calculation described below. The eight-layer theorem already gives a polynomial reader when the two edge neighborhoods agree one layer farther. The present comparison concerns seven matched layers and a separate histogram on each shore.

## A fixed finite block

Use the published hard-core result in [Cai et al., arXiv:1311.4451v4, Definitions 6–7 and Lemma 8](https://arxiv.org/pdf/1311.4451v4#page=7) and their [§7.2 discussion of Sly at \((1,0,1,6)\)](https://arxiv.org/pdf/1311.4451v4#page=19). The cited version is September 21, 2015, [published in JCSS 82 (2016)](https://doi.org/10.1016/j.jcss.2015.11.009). This is an external theorem. The application at hard-core uses the explicit Sly case plus balancing, since the positive-parameter wording of Lemma 9 excludes a zero parameter.

There are \(0<q_-<q_+<1\) such that for any fixed terminal count \(t\) per side and accuracy \(\epsilon>0\), a finite bipartite graph of maximum degree six has the following properties. The two sets of terminals have degree at most five. Under a uniform independent set the two phases have probabilities within \((1\pm\epsilon)/2\). Given a phase, each joint terminal pattern has probability within \(1\pm\epsilon\) times its independent product probability, with occupation probabilities \(q_+,q_-\) on positive and negative terminals respectively for phase zero and interchanged for phase one.

Thus each joint atom of phase and terminals lies between \(l=(1-\epsilon)^2\) and \(h=(1+\epsilon)^2\) times its ideal probability with fair phase. Set \(D=h/l\). Choose \(\epsilon\) small enough that \(3(h-1)<(q_+-q_-)^2/4\). In the ideal law any two distinct terminals have covariance of absolute value \((q_+-q_-)^2/4\), with sign depending on their sides. The absolute change is at most \(3(h-1)\) by bounding the joint probability and both marginals. Different connected components would have zero covariance, so all terminals belong to one component. Keep that component as the block. Its terminal marginal is unchanged. Retain the phase through its conditional distribution given the terminals, which suffices even if a discarded component influenced it. Merge parallel edges without changing the independent sets.

Use the constants
\[
 g=(1-q_+q_-)^2,\quad b=(1-q_+^2)(1-q_-^2),\quad
 \rho=b/g<1
\]
since \(g-b=(q_+-q_-)^2\). Choose fixed positive integers \(k,m\), in that order, with
\[
 a=4 D^4\rho^{2k}\le 1/12,\qquad
 \delta=D^2\rho^m(1-q_+)^{-16k}\le \rho^{8k}.
 \tag{1}
\]
Provision \(t=m+4k+1\) terminals per side. **All these numbers are independent of the length and width.** No estimate for convergence with a growing number of deleted edges in [Sly–Sun, Proposition 4.2](https://arxiv.org/pdf/1203.2602#page=19) is needed. There is no feasible size estimate for this block here. One may fix a single finite witness forever. Strict inequalities with slack permit a finite search by enumerating graphs, phases and rational product-law parameters, using exact counts, if the block is to be found rather than fixed.

## Two closures

Take \(L\ge4\) columns around a cylinder and \(w=\lceil\log_2 L\rceil+24\) rows with open ends. In each cell put two identical copies of the block in lanes 0 and 1. Assign disjoint ports by direction, identically in both copies.

1. The rung between copies in a cell uses \(m\) positive-positive edges and \(m\) negative-negative edges. It favors **opposite** phases. Call a cell defective when its phases coincide.
2. Each neighboring pair of cells \(u,v\) has a bit \(p_{uv}\). Lane \(i\) at \(u\) is joined to lane \(i\oplus p_{uv}\) at \(v\), by \(k\) positive-negative and \(k\) negative-positive edges. These favor **equal** phases. The plain closure has all bits zero. The twisted one has ones exactly on the horizontal edges from column \(L-1\) to column 0.
3. Reserve a terminal in lane zero of the top cell in column 0 as the root. There is space for one exterior edge there. Every terminal is used at most once. The resulting simple graphs are connected and have maximum degree six.

The comparisons with and without a twist can use the same exterior attached at that root. A walk of length \(R\) starting in a column \(i\) stays in the column interval \([i-R,i+R]\) modulo \(L\), with the exterior assigned to column 0. If \(2R+1<L\), this interval induces no cycle of columns. Along it choose cell swaps of the two lanes, constant across each column, whose differences are the seam bits. Choose no swap at column 0 if present. This gives an isomorphism on the whole interval, fixing the exterior. It identifies the two induced balls, including any contacts with the exterior. For each center column use the same swaps for all centers there. The center map is therefore a bijection. The proof allows coordinates of cells and local terminal indices as colors, provided the two copies at a cell are interchangeable. The resulting graph isomorphisms on intervals need not be compatible globally.

## A path comparison that only pays for blocks it touches

First compare the two counts **before** attaching any exterior. For any wiring \(p\), write its count divided by the common product of block counts as a sum over phase arrays of masses \(M_p(\omega)\). At fixed phases sum the product of the true joint laws over terminal patterns satisfying all new edges, including the rungs. Under the ideal product laws a paired contact with its preferred phases contributes \(g\), and a disfavored one \(b\). This follows by multiplying the two independent edge success probabilities. Disjoint terminal use matters.

For any wiring, the conditional chance a cell is defective is at most \(\delta\) given any feasible configuration of all other cells and phases. To see this, replace just its two block laws by ideal ones, paying at most \(D^2\) in the bad-to-good ratio. The two classes have equal prior weight. Their rung factors have ratio \(\rho^m\). The remaining contacts cost at most one in the numerator and permit at least the event that all at most \(16k\) outgoing terminals are vacant in the denominator. These are separate from the rung. This proves the claim and its version under partial exterior conditioning by averaging. In particular, for any fixed set \(S\), \(B\) its number of defective cells and \(z\ge1\),
\[
 \mathbb E_p z^B\le [1+\delta(z-1)]^{|S|}.
 \tag{2}
\]
Indeed the joint probability of defects on any specified subset of size \(j\) is at most \(\delta^j\) by successive conditioning. Expand the product of \(1+(z-1)\mathbf1_{\rm defect}\).

Now start with twisted wiring \(p\). At each cell put \(\sigma_v\) equal to its lane-zero phase, whether defective or not. Select the primal edges with
\[
 \sigma_u\oplus\sigma_v\oplus p_{uv}=1 .
\]
Each elementary face sees an even number of selected edges. Each horizontal row sees odd parity, including the top and bottom. In the dual, use one exterior vertex at each end of the cylinder. Exactly those two vertices have odd degree, so selected dual edges contain a simple top-to-bottom path \(P\) of length \(s\ge w\).

For a fixed such path, toggle the \(s\) primal wiring bits it crosses to obtain \(p'\). All face parities are still even and the parity on the top cycle is now even. Thus \(p'\) consists of vertex differences. Assign swaps along the top cycle then propagate down the vertical bonds, using face parity for every remaining horizontal bond. Swapping entire copies at the assigned cells carries \(p'\) to plain wiring **exactly**, including the nonideal block laws.

Let \(S\) be the cells incident to those \(s\) bonds, so \(|S|\le2s\). Compare the two masses at the same phase array for which all path edges were selected. Replace block laws by ideal laws on \(S\) on both sides, costing at most \(D^{2|S|}\) in the ratio. The path factors now separate from all other constraints, even if every terminal off \(S\) has its true dependent law. This is because both ends of each toggled contact are in \(S\), the phases are fixed and those terminals are single-use. The remaining summand is identical in numerator and denominator.

On a toggled edge with two nondefective cells, both lane contacts are disfavored before and preferred after. The ratio is \(\rho^{2k}\). If at least one cell is defective, changing the pairing leaves the multiset of phase pairs unchanged. Each defect touches at most four edges, so
\[
 M_p(\omega)\le D^{4s}\rho^{2ks}(\rho^{-8k})^B M_{p'}(\omega).
\]
Sum over these arrays and drop the selection requirement on the right. Apply (2) under \(p'\) with \(z=\rho^{-8k}\). By (1) the moment costs at most \(2^{2s}\). Thus this path contributes at most \(a^s\) times the plain count. In particular no factor exponential in the entire area was charged for phase approximation.

There are at most \(L3^{s-1}\) simple paths of length \(s\), since each face leaves at most three choices after arrival. Consequently
\[
 \frac{Z_{\rm twist}}{Z_{\rm plain}}\le
 \frac{L(3a)^w}{3(1-3a)}\le \frac{4L}{9\cdot4^w}<2^{-40}.
 \tag{3}
\]
The vertex count is \(2Lw\) times the **fixed** block order.

## Returning to the two named outputs

Take the parent height-eight front fan with a single path vertex between its contact and the cylinder root \(u\). Write \(V,W\) for the free and blocked fan counts, \(V_1,W_1\) for their odd counts. With \(Z_0=Z(G-u)\) the exact front mass and numerator are
\[
 A=VZ+WZ_0,\qquad A_1=V_1Z+W_1Z_0.
\]
In particular \(VZ\le A\le 2VZ\), so (3) implies \(A_{\rm plain}>2^{39} A_{\rm twist}\). This step allows arbitrary disagreement of the two root vacancy probabilities. The root was never pinned while moving the seam.

The back has height seven with a calibration path of \(j\) vertices and masses \(B_j=F_{j+1}V_L+F_j W_L\) in the notation of the parent. The same recursion with odd counts gives its numerator. Consecutive ratios lie in \([3/2,2]\), and the range from \(0\) through twice the front order brackets both front masses. Choose the first \(j\) with \(B_j\ge2^{16} A_{\rm twist}\). Its predecessor exists and \(B_j<2^{17} A_{\rm twist}<2^{-16}A_{\rm plain}\). Use this **same** \(j\) for both files. Thus \(n=O(L\log L)\) and \(R=\lfloor(L-2)/2\rfloor=\Omega(n/\log n)\) works in the paired histogram test. These lengths cover a growing family even with just one copy of the cylinder.

Apply the [numbered compiler](../experiments/connected_unit_counts_from_a_prism_edge_with_equal_neighborhoods.py) of the connected test. Repeating the marked edge for padding has one active filling on each allowed state. Extending source chains at endpoint zero adds no logical choice. Counts of edges, the degree lists on corresponding vertices and the marked degrees agree between closures. Thus the same amount of padding, source extension and unused old edges can be used. The ground weights are \(3^\ell A,3^\ell B_j\) times the common named multiplicity. In particular the four-bundle path with 56 internal measured pairs and three joins has \(2^{57}\) fillings, split equally by the first requested name. In either file the wrong shore weighs at most \(2^{-16}\). The registered \(N\)-spin hot fraction is at most \(2^N(524643/134217728)^{2N+31}<2^{-16}\). The parent's free and blocked bounds apply to the **whole** attached mixture, so the normalized XOR probabilities satisfy
\[
 p_{\rm plain}-p_{\rm twist}
 >.60253-.10232-4\cdot2^{-16}>1/2 .
\]
Taking XOR cannot increase total variation. The two eligible pair laws therefore also have disjoint quarter-balls. The receiver's restricted summary hides the difference even if it knows both input sizes. This statement does not identify the numbered clauses of the two instances with one another.

For the explicit growing inputs one can compute the calibration by sweeping the cylinder columns while retaining a boundary column for the final join. With block size fixed there are \(2^{O(w)}\) states and even enumerating all pairs costs polynomial time in \(L\). Forbid the root once to compute \(Z_0\). All counts have \(O(n)\) bits. This also gives a reader with the wiring and column assignment.

Even without the assignment each graph constructed here has treewidth \(O(w)\) by the column sweep and the tree attachments. The [treewidth approximation of Bodlaender et al.](https://arxiv.org/abs/1304.6321) (April 23, 2013, [published version](https://epubs.siam.org/doi/10.1137/130947374)) at parameter \(k\) either correctly rejects width at most \(k\) or returns a decomposition of width at most \(5k+4\) in \(2^{O(k)}n\) time. Double \(k\) until success. Counting by assignments on bags costs \(2^{O(w)}\operatorname{poly}(n)\), also after deleting vertices. This supplies a full-graph comparison in the same polynomial cost class without printed coordinates.

## The reverse bound by empty layers

Consider a vertex \(v\) in any unit graph with at most \(n\) vertices. Compare its vacancy in the whole graph with its vacancy in the induced radius \(R\) ball. Expose the outer shells inwards. At distance \(i\), write \(s_i\) for the size of that shell. Under either law, given any feasible exterior history, the chance that the shell is entirely vacant is at least \(2^{-s_i}\). Erasing the whole shell preserves all constraints and every erased configuration has at most \(2^{s_i}\) preimages. Couple the two conditional laws to empty this shell simultaneously with at least that probability. Once it empties in both, the interiors have identical laws and can be coupled exactly. The root error is bounded by
\[
 \prod_{i=1}^R(1-2^{-s_i})\ \le\
 \exp(-\textstyle\sum_i 2^{-s_i})\ \le\
 E=\exp(-R\,2^{-n/R}).
 \tag{4}
\]
An empty shell gives exact agreement. The last inequality uses convexity and \(\sum_i s_i\le n\).

For a fixed vertex order, the product of successive vacancy probabilities after all earlier vertices were made vacant is \(1/Z\). These are ordinary vacancy probabilities on the induced suffixes. Replace each by its value in the corresponding suffix ball. All quantities are at least \(1/2\), so the error in the sum of negative logarithms is at most \(2E\) per vertex. Average over uniform orders. The expected local term at each center uses only its original rooted ball. Draw a uniform order there, delete earlier vertices and recompute distances up to \(R\) inside what remains. Every surviving path of length at most \(R\) was contained in the original ball. Linearity needs no consistent ordering across balls. This constructs log-count estimates from the histograms with total error at most \(2nE\).

Include the given scalars when forming log odds. The derivative of the logistic map is at most \(1/4\), so a sector probability changes by at most \(nE/2\). Within each shore the edge XOR probability is the sum of its two endpoint occupation probabilities, since both cannot be occupied. Reading their marked balls incurs error at most \(2E\). Clip into \([0,1]\), mix and add the thermal allowance. For the stated radius \(E\le\exp(-2\sqrt n/\log_2 n)\), so \((n/2+2)E=o(1)\). Enumeration, rational approximation to the logarithms and rounding the output coin to total additional error below \(1/32\) suffice for large \(n\). For small \(n\) use full balls and the exact ground counts. An independent fair first name lifts the XOR. This bound permits expensive processing, including enumeration of all local orders.

## Finite evidence and limits

* [Direct count and neighborhood checks](../experiments/local_ball_counts_on_calibrated_prism_attachments.py), f340a1a4. Replace the abstract block by \(K_{5,5}\) with one terminal of each kind for each direction and for the rung. Across lengths 4, 6, 10, 16 and widths 1, 2, 3 the explicit center bijections passed every induced-edge check on 4,476 centers including the attachment path. At length four and width one, a nine-state transfer gives \((Z,Z_0)=(47035809195521,34993870419857)\) plain and \((46961639204353,34938437107601)\) twisted. For this small example use the parent's path of 16,384 copies. Both the vacant and occupied path weights have ratio exceeding \(2^{36}\) after taking this power. The exact recursion at \(j=2027761\) gives ground XOR rates .6025322724 and .1023228839 rounded down to ten places. This is an integer count of the eligible graphs and their named ratios. The large numbered files were not materialized. This particular finite block has no asserted asymptotic phase guarantee.
* [Path and erasure checks](../experiments/check_the_switched_cylinder_at_the_seven_layer_prism_edge.py), b2e4c6e2. On 37,136 first-lane patterns, recover a simple dual path and check every repaired wiring bit. On the \(4\times2\) cylinder compare all 65,536 phase arrays with the actual swaps, including all defective rungs. The synthetic product model with phase bias \(20:21\), terminal probabilities \(1/5,1/2\), \(k=20,m=2200\) has exact ratio below .000330 against a path envelope below .04120. It tests the cost accounting. Separate exact comparisons check (4)'s product bound on 7,854 vacancy queries through six vertices, including disconnected suffixes.
* [Lean arithmetic](../lean/PrismCylinderDefects.lean), b2e4c6e2, Lean 4.19.0 at trust zero. Six lemmas check switching, both lane permutations, the charge to defective cells, width, calibration and the strict gap. The phase theorem, path existence, probabilistic comparison, shell coupling and numbered reduction are mathematical arguments outside Lean.
