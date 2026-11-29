# How many input gates remove the grid decision-rank obstruction?

Take an open \(m\times m\) grid of \(N=m^2\) sites, two input bits \(x_v,y_v\) per site, and the ordinary indicator of the binary equations
\[
 y_v=x_v+\mathbf1_{v\text{ black}}\sum_{u\sim v}x_u .
\]
Addition is modulo two. The input representation can be changed by a reversible circuit of \(g\) two-bit gates. The variable order is chosen after the circuit is known. At each prefix, form the matrix of the recoded decision predicate on the prefix and suffix assignments. Take the maximum base-two log rank and minimize over the gate circuit and the variable order. Denote the result by \(w_g\). Over **every field**,
\[
  1+w_g=\Theta\!\left(1+\frac{N}{m+g}\right).
\]
The same estimates hold if the maximum is taken only over cuts between positions \(\lfloor2N/3\rfloor\) and \(\lceil4N/3\rceil\). The constants are absolute. The additive one covers the range where the whole table can be made a product of unary predicates.

In particular **\(\Theta(N/\log N)\) reversible input gates are necessary and sufficient to obtain a polynomial-size ordered binary decision diagram** on this family. The lower constant can depend on the chosen polynomial exponent. Nearest-neighbor CNOT gates attain the upper bound in at most four parallel layers. The other direction even allows one arbitrary permutation that can read the entire input and write a chosen set of coordinates. Its cost in this model is the number of writable coordinates, fixed across inputs. The conclusion concerns the ordered decision representation. The equations themselves already have a linear-size Boolean circuit. [Checker](../experiments/check_gate_budget_for_grid_decision_ranks.py)

## A projection certificate that survives input-dependent permutations

For a binary affine code \(C\) on a set of coordinates split into \(L,R\), put \(\lambda=\dim\pi_L C+\dim\pi_R C-\dim C\), using affine dimensions. The indicator matrix has rank \(2^\lambda\) over every field. Indeed the valid left words split into cosets of the subspace of left-only changes of a codeword. Each coset pairs with exactly one right coset, and the full Cartesian product of those two cosets belongs to the code. There are \(2^\lambda\) such nonempty rectangles, with disjoint row sets and disjoint column sets. Deleting a single observed coordinate decreases \(\lambda\) by at most one, as follows directly from the dimensions of the projections. The relationship between this exponent, code trellis width and matroid pathwidth is classical. [Kashyap, *Matroid Pathwidth and Code Trellis Complexity*](https://arxiv.org/abs/0705.1384)

Suppose an arbitrary function on the full coordinates has nonzero support whose projection onto some observed coordinates is exactly \(C\). Select one left/right pair in each of the disjoint rectangles, then choose any complete supported extension of each pair. Use the resulting full left and right assignments as the row and column indices of a submatrix. Every diagonal entry is nonzero. Each off-diagonal entry projects to a forbidden pair, hence is zero. The full matrix has rank at least \(2^\lambda\). This proof also works when different diagonal entries have different weights and in characteristic two.

Let \(S\) be the set of writable coordinates of an input bijection and let \(s=|S|\). Its accepted support projects onto any subset disjoint from \(S\) exactly as before the bijection. Surjectivity gives the extension of every original projected word, even when the bijection acting on \(S\) is selected using all the other input bits. A two-bit gate circuit has \(s\le 2g\). Free initial or final coordinate permutations can be absorbed into the ordering and conjugation of gates.

## A tile crossed during the middle third

Choose an integer \(\ell\ge4\) with \(\ell\le m\) and \(\ell\le N/[8{,}000{,}000(s+1)]\). Partition each axis into \(\lfloor m/\ell\rfloor\) intervals of lengths from \(\ell\) to \(2\ell\). Each rectangular tile has at most \(8\ell^2\) named coordinates. For each tile observe all its named bits and the neighboring exterior \(x\)-bits within one grid step. Each coordinate occurs in at most five such tests. Call a tile good if it has at most \(\ell/16{,}000\) writable observed bits. All other tiles together account for at most \(640{,}000s\ell\) positions in the global order, counting only their own named bits.

The middle time window contains at least \(2N/3\) positions. Over \(N/2\) of them belong to good tiles. There are at most \(N/\ell^2\) tiles, so one good tile supplies at least \(\ell^2/2\) middle positions. Cut the order at the middle of these positions. Each side contains at least \(\ell^2/5\) of that tile's named bits.

First retain all the observed coordinates of this tile. Its projected code, after setting the exterior \(x\)-bits to zero, is precisely the same system on the rectangular tile. All choices of its inner \(x\)-bits extend to the grid by setting other \(x\)'s to zero and computing the whole \(y\). Fixed exterior bits only select a submatrix, so the unpinned tile projection has rank at least that of the rectangle.

On the rectangle write \(M\) for the map \(x\mapsto y\). The cut exponent is
\[
 \lambda=\operatorname{rank}_2 M[Y_R,X_L]+\operatorname{rank}_2 M[Y_L,X_R],
\]
since the left projection has dimension \(|X_L|+\operatorname{rank}_2 M[Y_L,X_R]\), and similarly on the right. The bipartite graph of nonzero entries of \(M\) is an ordinary grid with one pendant edge at each site. Its grid vertex is \(y_v\) at black sites and \(x_v\) at white sites. Its maximum degree is five. For either crossing submatrix with binary rank \(r\), basis rows cover every nonzero column and touch at most \(5r\) columns. These contain at most \(25r\) nonzero entries altogether.

If at least \(\ell/80\) pendant edges cross the cut, the rectangle exponent is at least \(\ell/2000\). Otherwise each side contains at least \(\ell^2/12\) grid vertices, since it contains at least \(\ell^2/5\) names and fewer than \(\ell/80\) pairs are split. If at least \(\ell/30\) grid rows contain vertices on both sides, they supply that many distinct crossing edges. Fewer mixed rows cover less than \(\ell^2/15\) sites. There must then be a row entirely on each side, giving a crossing in every column. This again gives \(\lambda\ge\ell/2000\).

Delete the writable coordinates among the observations. By goodness and the deletion bound the residual exponent is at least \(7\ell/16000\). The recoded support has exactly this original affine projection on the remaining coordinates. The diagonal submatrix above proves the lower bound on the full recoded matrix at the chosen central cut. Choose the largest allowed \(\ell\). When this is below four, \(N/(m+s)\) is bounded by an absolute constant, already covered by \(1+w_g\).

## Matching upper bound and the polynomial width threshold

Make \(q=\min(m,1+\lfloor g/m\rfloor)\) consecutive vertical strips of widths at most \(h=\lceil m/q\rceil\). Each edge across a strip boundary represents exactly one term from a white \(x\) to a black \(y\). Apply that CNOT once to remove the term. This uses \((q-1)m\le g\) gates. The directional matchings schedule them in four layers, independent of \(m\).

Process strips successively. Within a strip process sites by rows, keeping each pair contiguous and reading its grid vertex first. At any prefix at most \(h\) vertical grid edges, one horizontal grid edge, and one pendant edge cross. The crossing matrices therefore have total binary rank at most \(h+2\). Since \(h=O(1+N/(m+g))\), this proves the claimed full-prefix upper bound.

On a fixed order, a deterministic ordered binary decision diagram of width \(W\) gives at most \(W\) distinct suffix functions at a cut when evaluated in layers, counting terminal states. For an arbitrary polynomial-size diagram the number is at most its total number of nodes plus the terminals, including paths that skip queried variables. Ordinary flattening rank is at most the number of distinct rows. Conversely an affine indicator with cut exponent at most \(w\) has at most \(2^w+1\) distinct suffix functions by the disjoint rectangles. Merging equal residual functions yields at most \(O(N(2^w+1))\) nodes. This construction is efficient on the strips using binary row reduction to identify a residual affine system. Choosing strip width \(\lceil\log_2 N\rceil\) gives the polynomial upper bound, and the projection theorem forces \(g=\Omega(N/\log N)\) for any fixed polynomial size bound as \(N\) grows.

The argument needs a range of prefixes. When \(m\) is even, removing one straight seam with \(m\) gates already makes the two half-grid factors independent at their single exactly halfway cut. A gate-count lower bound for arbitrary polynomial Boolean circuits would require controlling much more than a polynomial decision diagram after reversible input preprocessing.

## Finite controls

Independent literal flattenings over the fields of two and three elements matched all 8,192 predicted ranks on the translated two-by-two predicates. A subset dynamic program minimizing the maximum across every prefix found exponents 1 and 2 for strip widths 1 and 2 on the two-by-two grid. On the three-by-three grid the exponents were 1, 2 and 3 for widths 1, 2 and 3. There were 1,568 whole-word strip checks. On the three-by-three grid, 73 input-dependent reversible maps on two or three named writable coordinates supplied 3,650 lifted identity matrices. All 1,257,836 tested entries had the claimed support, including cases with even numbers of extensions of each diagonal projection. [Executable checks](../experiments/check_gate_budget_for_grid_decision_ranks.py)
