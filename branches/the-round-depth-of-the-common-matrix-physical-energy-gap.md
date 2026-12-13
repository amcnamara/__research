# The round depth of the common-matrix physical energy gap

On the common-matrix layouts of e078972a, **zero named reference seeds suffice**. At a sufficiently large fixed variable width, the distinguishing depth of the two physical clause/literal graphs is \(\Theta(\log\log N)\), where \(N\) is their number of microscopic clauses. An input-derived scalar distinguishes the promises and estimates the Gibbs mean failure fraction at \(t=2^{-256}\) to additive error below \(2^{-26}\) for either original printer. At unrestricted depth the old signed companions on this same XOR matrix still agree at counting width \(\Omega(m)\). The layout hypothesis includes the specified half-row-invariant greedy port routing on the third-shore wires. [Common matrix, shallow lower bound and energy gap](growing-physical-rounds-on-a-single-counting-equivalent-xor-matrix.md)

## Reading one address from the third wire

Recall the numbered construction before arbitrary renaming. With \(s=32\) and \(D=6s^2\), each of the three shores of the original matrix has \(h=m/D\) sites. Each row \(e\) yields the eight lifted equations on the three addressed ports
\[
 (A_i^r,\ B_j^{r\oplus u\oplus d_e},\ C_\ell^v),
 \qquad \text{right side }c=u\oplus v .
\]
Each lifted equation gives four old clauses, each forbidding one incorrect corner. Its ordinary clauses all have number of positive literals congruent to \(c\bmod 2\). Indeed the three negative-literal indicators form the forbidden corner, whose parity is \(1\oplus c\).

The received physical gate circuit identifies the third old operand of every old clause. Of the two inputs at its final product, one is the output of the first product, and one is the third false-literal indicator. A direct old wire on that input gives a negative literal. An inverter gives its unique old operand and a positive literal. All three signs are recoverable by this rule on the corresponding indicators. In this family each old wire appears on just one shore. Each gate in a clause's program has a unique final owner, since all intermediate definitions are private to the clause. These facts associate each occurrence on a third wire with its clause and its charge \(c\). The signed old interpretation uses fixed width and \(O(\log\log N)\) rounds, including wire reachability on the physical expanders. [Received gate and incidence relations](ordered-pair-colors-read-the-anonymous-cover-energy.md) · [Round bound for wire equivalence](round-bounds-for-the-anonymous-reference-inverter-test.md#general-round-upper-bounds)

Each \(C_\ell^v\) has a square grid of side \(12s=384\). For fixed \(u,v\), the named site occurs in \(6s\) batches. In each batch it occurs on \(s\) rows on each of the two sheets. Each such lifted equation uses its third old wire six times, twice for each of the two positive literals and once for each negative literal. A batch fills exactly \(12s\) consecutive hubs, or one whole grid row. Thus at every third site the \(u=0\) occurrences occupy the first half of its grid and the \(u=1\) occurrences the second half. Every hub is occupied. The grid dimensions and the following local test stay fixed as the original matrix grows.

For a hub \(H\), take the twin fibers it shares with distinct neighboring hubs. Mark \(H\) if it has seven such fibers with exactly nine unordered adjacent pairs, or six with exactly six adjacent pairs. Adjacency of two fibers here means that a raw clean triple contains a member of each. This definition is intrinsic. In the recovered raw graph an interior hub site has clean degree 48, an inter-hub seam site degree 96 and a gate attachment degree 64. The two twins of a hub fiber have identical neighborhoods inside that hub. These counts identify the shared fibers, their adjacency, and the one attached gate module in bounded width. Equivalently one may quantify over the at most eight neighboring hubs and test their shared raw sites pairwise. The hub itself has bounded size. [Raw hub membership and seam reconstruction](../experiments/word_maps_for_anonymous_robust_reprints.py)

The exact finite routing calculation is

| Side | Shared fibers | Adjacent pairs | Marked in first half | Marked in second half |
|---:|---:|---:|---:|---:|
| 384 | 7 | 9 | 0 | 140 |
| 384 | 6 | 6 | 0 | 66 |
| 12, finite control | 7 | 9 | 0 | 6 |
| 12, finite control | 6 | 6 | 0 | 0 |

Here is an integer algorithm for the certificate. Enumerate the four forward MGG shears on \((\mathbb Z/q)^2\), omitting loops. Identify unordered edges under translation \(T(x,y)=(x,y+q/2)\). Visit the lexicographically least edge of each orbit in increasing order. Give its orbit the least of the fifteen colors unused at either endpoint. Record the incident color mask at every hub. Color \(c\) occupies shore \(\lfloor c/6\rfloor\) and coordinate \(c\bmod 6\) of its side-thirteen module. Its triples are \((a,b,2b-a\bmod13)\) on the three shores for \(a\ne b\). Thus two seam colors are adjacent precisely when their shores and their coordinates both differ. Count these pairs on each mask and sum by row half. The reproducer compares the production routing with an independent orbit implementation at all 147,456 hub positions. It also derives all 105 color-pair comparisons by enumerating the actual clean triples. [Selected physical routing](../experiments/stable_signed_colors_on_robust_reprints.py) · [Integer certificate](../experiments/check_third_shore_marks_on_the_common_matrix.py)

Every marked occurrence of a given third wire therefore returns the same bit
```math
                  v=1\oplus(\#\text{positive literals of its clause}\bmod2).
```
At least one marked occurrence exists on each third wire. The same predicate recovers all third values simultaneously with zero individualizing parameters.

## Signed equations on the remaining two shores

For every old clause, add an edge on its other two old variables \(a,b\) with required difference \(c\oplus v\). Keep multiplicity. All four edges from one lifted equation give exactly its residual after the third pin. Consequently, for any assignment to the two remaining shores, the number of failed edges is **four times** its old clause loss with the third pins in place.

On the homogeneous side the addressed low-variable values \(A_i^a=a,\ B_j^b=b\) satisfy every edge. On the charged side every old word incurs at least \(15M/128\) failed clauses, where \(M=32m\) is the old clause count. Hence at least \(15M/32\) of the \(M\) signed edges fail under every assignment to their endpoints.

In a signed multigraph this far from consistency some closed walk of length \(O(\log M)\) has odd sign. For completeness, in a remaining component grow a ball until its outgoing edge count is at most \(1/16\) times its volume. Each unsuccessful test increases volume by a factor exceeding \(17/16\), and total volume is at most \(2M\). The stopping radius is at most \(L=16\lceil\log_2(2M+2)\rceil\). Remove that ball and repeat, ignoring isolated vertices. The sum of the deleted crossing edges is at most \(2M/16\) by disjointness. Without any odd-sign walk of length at most \(2L+1\), the signs along a breadth-first tree assign vertex values satisfying every internal edge, since a conflicting chord gives such a walk. Combining the assignments violates at most \(M/8\) constraints, contrary to the far bound. [Previous short-walk argument on the two-matrix control](logarithmically-growing-neighborhoods-on-opposite-four-corner-prints.md#a-matching-upper-bound-on-the-same-family)

Double the signed edge relation on \((a,\sigma)\), with \(\sigma\in\mathbb F_2\), including identities. After \(\lceil\log_2(2L+1)\rceil\) relational squarings, test whether any \((a,0)\) reaches \((a,1)\). This is a fixed-width \(O(\log\log N)\)-round test on the received graphs. Its rules, threshold functions and stopping cap are uniform. On YES an ordinary deterministic traversal can also choose an origin per low component in received labels, extend its values, and verify the resulting word on every original clause. The scalar has the bounded-round guarantee. The named witness uses the traversal's choice of origins.

Finally evaluate the established microscopic energy interval with old minimum \(0\) on YES and between \(\lceil15M/128\rceil\) and \(\lfloor M/8\rfloor\) on NO. The upper bound on the old minimum follows by a fair old assignment. The gate count is \(G=7M/2\), and \(N\ge76\cdot4240G\). The larger interval radius is bounded by
\[
 \frac{1/128+7/(6\cdot497)}{76\cdot4240\cdot7/2}
       +2^{-123}/152+4096\,2^{-256}<2^{-26}.
\]
Its midpoint gives the promised physical estimate. The corresponding YES and NO physical means are more than \(2\cdot2^{-26}\) apart. The existing \(\Omega(\log\log N)\) lower bound against arbitrary numerical use of fixed-width round histograms now gives the matching order. [Physical normalization and upper and lower endpoints](the-reference-hub-test-on-a-counting-logic-gap-pair.md#constructive-control) · [Input-only implementation](../experiments/third_shore_marks_on_the_common_matrix.py)

## Numerical reference addresses as a control

The type of the gate at each individual numbered reference position is the same on both common-matrix prints. Reordering the second address according to \(d_e\) preserves the lifted charge sequence, the four clause corners and the position of every reference inverter. The old numerical-order inverter statistic therefore agrees even before summing. On the 576-clause control all 5,184 positions agreed. Giving the two specific reference occurrence addresses 1 and 217 does expose B operands \((7,7)\) on the perfect print and \((7,8)\) on the far print. Those two numbers use the fixture's matrix and address order. The uniform decoder above uses the third-wire marks throughout.

The 576-clause control scored old minima zero and 72 and enclosed both original microscopic means at the stated accuracy. A smaller complete two-packet control permutes the side-four third-wire colors, yielding identifying marks at sites 5 and 7. Its two charges have old minima zero and one out of eight. The checker feeds 10,967,104 signed bare clauses and 14,430,400 decorated clauses per promise directly to the decoder after renaming and permutation. These finite side-four prints check the microscopic input interface. The side-384 calculation certifies the published growing layout. A scalar estimator on every allowed SAT print remains open. [Reproducer](../experiments/check_third_shore_marks_on_the_common_matrix.py)

    python3.13 -B experiments/check_third_shore_marks_on_the_common_matrix.py
    python3.13 -B experiments/check_third_shore_marks_on_the_common_matrix.py --microscopic both
