# Reweighting NAE clauses to recover consistent opposite pairs

Positive replication of whole signed ternary NAE clauses preserves the set of perfect words. A linear program can select replications that cancel enough opposing pair interactions to read off those words by signed graph propagation. A partial version exposes forced pairs in subfamilies without supplying the subfamilies. Both algorithms use the original occurrences. In a connected family of distinct scopes and occurrence twelve, the unit-weight signed graph has linearly many unavoidable edge violations, while the program recovers the two complementary perfect words. Pair-linear inputs give an exact obstruction to this certificate.

## A linear program for consistent pair choices

Write the literal on site \(i\) in row \(c\) as \(s_{ci}x_i\), with signs in \(\{\pm1\}\). On an unordered site pair \(e=ij\) of that triple put \(a_{ce}=s_{ci}s_{cj}\), taking it zero outside the row. The three evaluated literal products sum to \(-1\) on a passing row and to \(3\) on a failure. For nonnegative rational weights choose
\[
 W=\sum_cw_c,\qquad J_e=\sum_cw_ca_{ce},\qquad
 K=\sum_e |J_e|-W.
\]
A nonzero edge prefers \(x_ix_j=-\operatorname{sgn}J_e\). For every word, if \(F_w(x)\) is the sum of \(|J_e|\) on violated edge preferences, then
\[
 4\sum_c w_c 1[\text{row }c\text{ fails on }x]=-K+2F_w(x).
\]
All arithmetic can use rationals. A common positive denominator turns the row weights into integer copy counts without expanding the input.

Seek \(w_c\ge1\) with \(K\le0\) by a rational feasibility LP. Give each edge a variable \(t_e\ge\pm J_e\) and require \(\sum_e t_e\le W\). If feasible, compute the *actual* \(K\). A negative value certifies unsatisfiability. At zero, integrate the preferred signs along a spanning forest and check the remaining edges. An inconsistent cycle certifies unsatisfiability. Otherwise the full solution set consists exactly of one free phase per connected component of the nonzero edges, including isolated sites. Recover a word by choosing the phases and return any opposite literal pair in each tested row. The linear program need not receive an assignment or a prospective edge signing. Failure of LP feasibility leaves general satisfiability open.

For partial extraction, allow \(w_c\ge0\) and request \(w_d\ge1\) for a named row \(d\). Run this test for every row and sum the successful weight vectors. The triangle inequality preserves \(K\le0\) and the resulting support contains every row attainable by such a certificate. The previous proof applies to the positive-weight subformula. A strict inequality or an inconsistent preferred cycle rejects the entire instance. Otherwise substitute signed copies along its preferred edges. The supported rows are now true on every remaining assignment. In an unsupported row an opposite repeated literal makes the row tautological, while two identical literals against a single third literal give a binary pair constraint. If all three literals coincide the residual is impossible. Integrate the binary constraints, discard tautologies and repeat on proper surviving triples. Each productive round removes at least one row. All substitutions lift and preserve every original perfect word.

There is a dual description of the scope of a single round on a satisfiable input. In the pair box \([-1,1]^E\) write \(z_c(y)=1+\sum_e a_{ce}y_e\) and impose \(z_c(y)\le0\) for every row. Every perfect word supplies a feasible point with all scores zero. A row \(d\) admits a partial certificate exactly when \(z_d\) vanishes everywhere on this polytope. Indeed the minimum of \(\sum w_c z_c\) on the full box is \(-K\), so a positive weight on \(d\) forces equality there. Conversely, if the minimum of \(z_d\) on the polytope is zero, finite rational LP duality gives multipliers \(\lambda_c\ge0\) for which the box minimum of \(z_d+\sum_c\lambda_c z_c\) is zero. Take \(w=1_d+\lambda\). This characterizes which rows the test can use even when their projected spins are unknown.

## Positive slack and the number of violated edges

For any computed strictly positive weights with \(K>0\), a perfect word must have \(F_w=K/2\). Order the nonzero edge magnitudes increasingly. Let \(k\) be the largest prefix length whose weight is at most \(K/2\), allowing zero length. A perfect word violates at most \(k\) nonzero edges. This prefix test can be stronger than division by the smallest magnitude. For a supplied logarithmic cap on \(k\) the following procedure decides satisfiability and constructs a word in polynomial time.

First seek any deletion of at most \(k\) edges making the signed graph balanced. Process one edge at a time, maintaining a balancing set of size at most \(k\). Adding the new edge to that set gives a balancing set \(D\) of size at most \(k+1\). Gauge the graph outside \(D\) to equality edges. Enumerate all assignments to the at most \(2(k+1)\) endpoints of \(D\). Their violations in \(D\) are fixed. A minimum cut between the two pinned phase classes minimizes the number of violated equality edges outside \(D\). Keep the best trial, and stop with rejection if its count exceeds \(k\). This is the signed, unit-cost iterative compression argument for edge bipartization. [Guo, Gramm, Hüffner, Niedermeier and Wernicke (2006)](https://doi.org/10.1016/j.jcss.2006.02.001)

After the last edge, repeat this endpoint enumeration on the final balancing set with capacities \(|J_e|\) on **all** edges and a min-cut only on the gauged exterior. This computes the exact weighted optimum even when its minimizing word violates more edges than the unweighted minimizer. Check the returned word on the original clauses. Total time is \(4^{k+1}\operatorname{poly}(N)\), including the rational bit cost for polynomial-size weights. A different sufficient certificate is any supplied balancing set of logarithmic size, regardless of \(K\). The LP deciding \(K\le0\) above is uniform. For the positive-slack result the prefix bound is evaluated on the weights actually obtained, for example on unit weights or on a returned solution of a bounded rational LP minimizing \(K\). Optimizing that discrete prefix length over all positive reweightings is a separate problem.

## A bounded-occurrence family with linearly many unit-weight conflicts

On five sites numbered \(0,\dots,4\) use their ten distinct triples in lexicographic order. In each row index its three unordered pairs in lexicographic order starting at zero. Give the indexed pair positive literals, and its third site a negative literal. Use these designated pair indices and a certifying weight vector
\[
 q=(2,2,0,0,1,0,0,1,2,1),\qquad
 w=(1,2,1,2,3,3,1,2,1,3).
\]
In lexicographic pair order the unit aggregate and the reweighted one are respectively
\[
 (-1,-1,-1,-1,1,-1,-1,-3,-1,-1),\qquad
 (-2,-2,-1,-1,0,0,0,-6,-2,-5).
\]
The preferred equality edges of either vector connect all five sites. The one positive coefficient at unit weights therefore frustrates a cycle. The constant word violates just this preference, so the smallest number of unit-graph edge violations is one. The reweighted graph is balanced, \(W=19=\sum |J_e|\), and only the two constant words pass every original triple.

Take any connected simple five-regular graph. Its edges are the native variables, and the five incident edge sites at each vertex receive one block in any local order. Two distinct blocks share at most one site, so their clause scopes and their underlying pairs are disjoint across blocks (individual sites can be shared). Every native site has occurrence twelve. Arbitrary site switches, whole-row complements, and permutations conceal the constant witness and the block labels without changing the conclusions. On \(b\) blocks every word violates at least \(b\) unit-weight edge preferences, and the switched constant word attains \(b\). The explicitly weighted preferences instead synchronize every block internally and the whole graph by shared sites. Thus *any* full feasible LP certificate recovers the two words, even without the block partition. Five-regular expanders give growing treewidth. For instance the native primal graph is the line graph of the base, and a tree decomposition of that line graph with bags of size at most \(t\) gives a decomposition of the base with bags of size at most \(2t\) by taking edge endpoints. The bags of incident edges at any base vertex form intersecting subtrees, so the required connectedness holds.

At the opposite extreme, if every pair belongs to at most one proper row, \(\sum |J_e|=3W\) for *every* nonnegative weighting. No nonempty partial certificate is possible. For any strictly positive weights a perfect word violates exactly one pair preference in each row. These preferences lie on disjoint edges, so the unweighted balancing number on a satisfiable instance is exactly the number of rows. This family distinguishes an obstruction to whole-clause reweighting from an obstruction to finding actual opposite pairs. [Matched-row word construction](selecting-opposite-pairs-by-clause-matching.md) · [Finite controls](../experiments/reweighting_clauses_to_recover_consistent_pairs.py)
