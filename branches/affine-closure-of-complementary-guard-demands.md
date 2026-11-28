# Certified active parities from complementary guard demands

On the free-\(D\) template with matching \(BC\) work graph, fix \(D=+\) and compute each \(BCD\) demand's zero-one failure table \(f_c(a)\) on the greatest right completion. Each table has bounded guard scope \(S_c\) at bounded occurrence. The zero set of \(\sum_c f_c\) consists exactly of the perfectly extendible active words, and is closed under simultaneous reversal when \(D\) is pointwise free. The constant reversal symmetry need only hold for the projected perfect relation. The individual tables may be asymmetric. [Reachability construction](predicting-active-signs-from-the-projected-implication-loss.md)

## Affine restrictions from the printed demand tables

Let \(P\) be the projected perfect relation on \(n\) active bits. Store a global affine domain \(L\) over \(\mathbb F_2\), starting with the whole cube. Since a perfect word and its complement both extend, every \(a\in P\) satisfies the local restriction
\[
 T_c=\{s\in\{0,1\}^{S_c}: f_c(s)=f_c(\bar s)=0\}.
\]
In fact \(P\) is the intersection of these restrictions: if every restriction holds, all demands of the original word pass. When complementary extendibility has not been established, the same procedure computes consequences for the subset of words for which both orientations extend.

For each scope project the current \(L\) onto \(S_c\) by Gaussian elimination and retain \(U_c=(L|_{S_c})\cap T_c\). An empty local set proves \(P=\varnothing\). Otherwise append the equations for \({\rm aff}_{\mathbb F_2}(U_c)\) in their original guard variables to the global system. For example, take a base record and span the differences from it; the orthogonal complement gives every parity constant on the retained records. Recompute the global domain and repeat while its dimension falls. Every resulting equation is sound for every projected perfect word by induction. All equations can be generated in polynomial time for bounded scopes; at most \(n\) nonempty dimension reductions are possible.

A supplied parity on active coordinates is certified as soon as its coefficient vector annihilates the direction space of the current nonempty \(L\); its predicted sign is its value on any affine base point. This does not require the remaining table restrictions to hold everywhere on \(L\). If every projected local record on \(L\) belongs to its table, then **\(P=L\)**, and any affine point gives an actual perfect word by the reachability completion. If this last test fails at a fixed point, further non-affine restrictions remain. The method gives no universal frequency of marked masks on which it succeeds. [Earlier affine inference on Boolean site neighborhoods](affine-decoding-of-rigid-nae-with-spurious-spectral-modes.md)

## A two-round separation on a four-guard cell

The cell has four \(A\)-guards. Its work rows, in the order of class identifiers \((A,B,C)\), and its full three-face equality packets are given below. Right site names \(b_i,c_j\) belong to different classes. Give each packet its own \(D\) site.

| Type | Triples |
| --- | --- |
| Positive work | \((a_1,b_0,c_0),(a_3,b_1,c_1),(a_2,b_2,c_2),(a_3,b_3,c_3)\) |
| Full equality packet | \((a_2,b_4,c_1),(a_0,b_1,c_3),(a_0,b_2,c_4),(a_1,b_2,c_2),(a_1,b_3,c_0)\) |

All \(D\) spins are pointwise free, work edges are disjoint, and all scopes are distinct. In little-endian mask order \(a_0+2a_1+4a_2+8a_3\) the computed demand counts are
\[
            F=(3,2,2,0,1,1,1,2,1,2,1,1,0,2,1,4).
\]
The first simultaneous pass through the individual complementary tables leaves the four masks \(3,4,11,12\). The second leaves precisely \(3,12\), and every residual table then passes. Thus the algorithm computes, among other parities, \(a_0=a_1\), \(a_2=a_3\), \(a_0\ne a_2\). Neither constant \(A\) assignment extends.

No switching makes this \(F\) submodular: the mixed difference on guards \(0,1\) takes both signs. For \(F(a)+F(\bar a)\), the mixed differences on \(02,03,23\) each require opposite switches for a submodular orientation. That triangle precludes one. The two-round calculation therefore recovers the exact active relation where both mixed-difference tests fail. This example separates the projected algorithms on the same physical rows. It makes no claim that the perfect relation itself lacks a different submodular description.

Copies of the cell can share guards, with all right and \(D\) sites private. The two-round inference contains every cell's two-round equations, since any additional restrictions only shrink its local feasible sets and their affine hulls. Their joint solution set is precisely the global perfect relation. For example, identifying the last guard of one cell with the first of the next gives connected, bounded-occurrence inputs of any length. No two cells share a guard pair, so each cell retains its mixed-difference obstruction in the global profile. [Exact controls](../experiments/affine_closure_of_complementary_guard_demands.py)
