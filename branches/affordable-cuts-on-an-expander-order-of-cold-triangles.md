# Affordable cuts in an expander ordering of cold triangle clauses

Every affordable deletion of whole packets can leave a linear number of named difference bits across some cut of **every** binary contraction tree. This happens on connected proper formulas of both original promises. On the very same inputs, summing each triangle first gives a deterministic estimate inside the original decision tolerance, and a private-state heat bath gives exact complete native samples in expected polynomial time. The sampler works for every order of the marked edges and every subset of deleted packets in the family below. [Earlier fixed-cut algorithms and native parametrization](joint-parity-messages-for-ordered-cold-windows.md)

## An interleaving with three visits per triangle

Take an even number \(n\ge12\) of oriented triangles joined in an articulation path. On each geometric edge \(u\to v\) print the two proper clauses charging the \(1\to0\) corner with a fresh complementary pad. Their total loss on a triangle is zero on the difference record \(000\) and one on each of \(011,101,110\). Every triangle record lifts independently, with a common free spin and all pads free.

Let \(G\) be a connected loopless six-regular graph on these \(n\) triangle names with second largest adjacency eigenvalue at most \(9/2\). The \(3n\) successive departure vertices of an Euler tour visit each name three times. On its three visits use the three distinct geometric edges of that triangle. Every edge of \(G\), including the last step of the tour, now joins two consecutive private positions. The six-regular Ramanujan construction supplies an infinite family with nontrivial eigenvalues of absolute value at most \(2\sqrt5<9/2\). Its bipartite members, or connected bipartite doubles of its nonbipartite members, have even size. For any supplied graph the matrix \(9n I-2nA+12\mathbf1\mathbf1^\top\) is positive semidefinite exactly when the stated upper eigenvalue bound holds on the constant-orthogonal subspace. Rational elimination provides an independent input check. [Lubotzky, Phillips and Sarnak, *Ramanujan graphs*](https://doi.org/10.1007/BF02126799)

Use the thirteen-row packet at each position. If its preferred endpoint states are \((a_i,c_i)\), its geometric difference is \(b_i\), and its private bits are \(h_i,h_{i+1},z_i\), the literal loss is
\[
 (1+b_i)\bigl([h_i\ne a_i]+[h_{i+1}\ne c_i]\bigr)
 +[h_i=h_{i+1}=z_i=0].
\]
There are \(m=45n\) proper clauses and \(11n+1\) named Boolean variables. Using \(A=(0,1)\) and \(B=(1,0)\) in alternating tour order gives a satisfying word. Using the same Euler tour with type word \(A^{3n/2}B^{3n/2}\) gives minimum \(3n-2\ge m/16\). Every position where the previous right preference and the next left preference differ costs at least one. A constant core, a preferred state at each shared site, and all helpers one attain that count. Both type matrices genuinely depend on the marked edge. At clause activity zero their two preferred entries are at \(01\) and \(10\), so their two orders have different products. For the two-run and alternating words the trace at zero also differs. The width proof below is independent of these signs. [Literal packet printer and original signed-type proof](counting-signed-edge-types-around-a-private-clause-cycle.md)

## What remains after every affordable deletion

The rule \(128D\le6m\) allows at most \(r=\lfloor135n/832\rfloor\) deleted positions, each costing thirteen clauses. Every \(1/3\)-balanced set \(S\) of triangle names has at least \(n/3\) crossing edges in \(G\). Indeed, applying \(6I-A\) to the centered indicator gives
\[
 |\partial_G S|\ge(6-9/2)|S|(1-|S|/n)\ge n/3.
\]
Deletion destroys at most two adjacencies per position. In the surviving private windows at least
\[
 n/3-2r\ \ge\ (11/1248)n
\]
of these original crossing adjacencies still have both ends in the same window. This includes a surviving cyclic window when no cut is required.

Form the incidence multigraph with a vertex for each triangle and each window, and one edge for each live mark. Each surviving adjacency above gives a two-edge walk from one triangle to the other through their common window. For any placement of the window vertices on the two sides, that walk uses at least one crossing incidence. Each incidence participates in at most two such walks. Consequently every split balanced on triangles has at least \(11n/2496\) crossing mark bits. Parallel incidences count as distinct original geometric bits. If a cut exposes \(k\) marks on a particular triangle, exactly \(2^{\min(k,2)}\) projected records extend to even triangle parity. The triangle records are independent in support and all native thermal weights are positive. Thus at least \(2^{11n/3744}\) distinct complete boundary records extend on this split.

A binary contraction tree whose leaves are the entire named vertex factors has an edge splitting the triangle leaves in the interval \([n/3,2n/3]\). Starting at its root, descend to the larger child while its triangle count exceeds \(2n/3\). The first child below that threshold has more than \(n/3\) leaves counted this way. Direct enumeration of the live named marks therefore takes exponential space or work on some cut, including when inconsistent parity records are discarded. The argument applies even when arbitrary surviving run lengths are allowed. With the stipulated run limit of 42, every forest routing of the earlier algorithm also has a vertex carrying at least \(11n/2496-42\) chord routes. To see this, contract a forest bottom-up, combining each group of finished child subtrees at its parent one at a time. Any crossing incidence is then a forest edge at that parent or a chord whose unique forest path passes through it. There are at most 42 incident forest edges. Connected components can be combined with zero new incidences. Binary refinement gives the same balanced-cut bound. For the uncut private-state sweep, any prefix of exactly half the triangle blocks also has at least \(3n/8\) exposed private sites directly from the spectral estimate.

Affordable cuts exist. Divide the circular position list into groups of at most 42, deleting the last position of each group. There are \(\lceil n/14\rceil\) deletions, within the bound for even \(n\ge12\), and all surviving runs have length at most 41. To see the order dependence, keep each signed packet on its own named geometric edge and print the three visits to each triangle together. Apply the same rule with groups of at most fourteen whole triangles. Each triangle now belongs to just one open window and direct enumeration uses at most 41 mark bits per window. The uncut sweep in this grouped order has union width at most three and gives exact full native samples.

## Summing the marked differences before the private states

Set \(t=2^{-256}\). At a fixed private word \(h\), let \(K_i^b(s,s')\) be the actual positive two-by-two literal matrix, summed over the helpers. Define the entrywise ratio \(r_i=K_i^1/K_i^0\). The algorithm checks three conditions in the printed decomposition.

1. Every retained biconnected edge block is a triangle with all three pairs marked. The weight of each nonzero even record divided by the all-zero weight is \(0<c_{ij}\le t\), where \(i,j\) name its two ones.
2. Every entry of every \(r_i\) lies in \((0,1]\).
3. The cross odds \(K_{00}K_{11}/(K_{01}K_{10})\) of each base matrix \(K_i^0\) lie between \(1/2\) and 2.

All thirteen-row signed packets satisfy the two matrix conditions. So do both registered five-row types, with arbitrary mixtures of these packets on the indicated core. After deleting a packet with \(d\) private helpers, its two matrices become the all-ones matrix times \(2^d\). This retains every original bit.

Write \(r_i(h)=r_i(h_i,h_{i+1})\). Integrating a triangle \(B\) gives the positive local factor
\[
 F_B(h)=1+\sum_{\{i,j\}\subset B}c_{ij} r_i(h)r_j(h),
 \qquad 1\le F_B\le1+3t .
\]
The full weight of the private word is
\[
 W(h)=S\prod_i K_i^0(h_i,h_{i+1})\prod_B F_B(h).
\]
Here \(S\) includes the all-zero geometric weights, free orientations and original pads. In particular \(Z_0=S\operatorname{tr}\prod_i K_i^0\) is exactly computable in printed order, and
\[
 Z_0\le Z\le (1+3t)^n Z_0 .
\]
Even the lower endpoint has base-two log error at most \(n\log_2(1+3t)<6m\) on the uncut original formulas. The same interval describes the cut partition after changing its deleted matrices. Arbitrary exterior pins on private **state** bits preserve the wordwise inequality. The proof uses the dominant zero triangle record, which is checked under the specified retained weights.

## Exact heat-bath updates with a finite backward history

Each \(h_i\) enters its two neighboring base matrices and at most two triangle factors. Each triangle sees at most six private sites. For fixed immediate neighbors let \(p_0\) be the base-chain conditional probability that \(h_i=1\). Changing either neighbor alters the base odds by a factor in \([1/2,2]\), by the checked cross odds. Over the four possible neighbor pairs the largest base odds differ from the smallest by at most a factor four. The range of \(p_0\) is therefore at most \((\sqrt4-1)/(\sqrt4+1)=1/3\). This bound allows arbitrary unary fields.

For each immediate-neighbor pair with unnormalized base weights \((a,b)\) for \(h_i=(0,1)\), the full conditional \(p\) lies in the rational band
```math
 \left[\frac{b}{d a+b},\frac{d b}{a+d b}\right],
 \qquad d=(1+3t)^{\#\{B\ni h_i\}}\le(1+3t)^2 .
```
Both endpoints lie within \(3t\) of \(p_0\), since multiplying odds by \(d\) changes a Bernoulli probability by at most \((\sqrt d-1)/(\sqrt d+1)\). Split a uniform update threshold at the endpoints of the four bands. Below or above all bands the output is fixed. In a gap between bands, the two immediate neighbors determine the outcome. Inside any band read all other sites in the at most two incident triangles, at most ten in total. These static read sets depend only on the chosen threshold interval. Its exact update compares the threshold with the true conditional from \(W\). The code draws the rational interval first and realizes its residual Bernoulli after the named parents have been recovered.

The union of bands has length at most \(24t\). The span of all bands is at most \(1/3+6t\). The expected number of parent queries from any update is at most \(2(1/3+6t)+10(24t)<3/4\). Use a deterministic cyclic schedule extending into the past. A read of a neighbor refers to its most recent strictly earlier update. Starting at the latest updates of all sites, explore the indicated ancestors, sharing each site-time between all of its descendants. Along each directed path the updates use fresh independent randomness. The expected number of paths of depth \(d\) from one site is at most \((3/4)^d\), so the probability that any final site needs more than \(d\) generations is at most \(3n(3/4)^d\). The entire finite history has expected size at most \(12n\). Compute its bits in chronological order. Each heat bath preserves the target, and after this common history the output is independent of every possible earlier word. Starting the coupled histories from stationarity proves that the resulting private state law is exact. Pinning any subset of private sites simply terminates their parent queries. All table sizes are constant, and all rational bit lengths and the expected work are polynomial in the printed size.

At the sampled private word draw each triangle's four patterns with the four weights displayed in \(F_B\). Their independent choices lift to core spins using one orientation per component and all free retained pads. At the actual endpoints and private states draw each native helper using its own printed rows. This gives the whole cold clause word, including free helpers of deleted packets. The full native order-two importance moment of this procedure is one. [Implementation and exact local update interface](../experiments/thermal_triangle_states_on_euler_orders.py)

## The cost of drawing the bare core first

On the thirteen-row Euler family, suppose a proposal first draws the exact retained triangle records alone. Grant it arbitrary completion of all other native bits. Its probability that a specified triangle has a nonzero record is \(q=3t/(1+3t)\), independently across triangles.

Fix all the other triangle records in the native target, and compare one nonzero record with \(000\). Changing the two geometric ones multiplies the private weight by \(t^L\), where \(L\) counts violated endpoint preferences of the two marks. With both differences zero, select an endpoint of one of these marks. Even conditional on all other private states, the odds that it misses its stated preference are at least \(t^4/4\). Flipping that site changes its two endpoint penalties by at most four and changes each of the two summed helper weights by a factor at most two. Hence
\[
 \mathbb E[t^L]\le1-\delta,\quad
 \delta=(1-t)t^4/(4+t^4),\qquad
 P(B\ne000\mid\text{other records})\le p_*=
 \frac{3t(1-\delta)}{1+3t(1-\delta)}<q.
\]
The same bound holds after revealing any prefix of these records. The chain rule for relative entropy and the binary Pinsker inequality give \(D(P\Vert Q)\ge2n(q-p_*)^2\) in natural units, already on the projected records. Jensen's inequality applied to \(\mathbb E_P(P/Q)\), followed by marginalization, yields
\[
 C_{\rm native}\ge \exp\{2n(q-p_*)^2\}.
\]
The exponent has a positive fixed coefficient at the registered temperature. This applies to the actual bare-core first draw under either signed promise, even with an exact subsequent private conditional. The neighboring-state sampler above uses the triangle factors when choosing its private word.

The finite width checker compared 154,378 balanced splits over 993 affordable cuts, verified the eigenvalue certificate on five graphs of 8 through 44 triangles, and tested the original proper clauses on both promises. The thermal checker summed all 32,768 literal assignments across its smallest cut and uncut fixtures, verified 1,536 exact rational update mixtures including interior remote thresholds, and produced complete words under sixteen private pins. It also evaluated the bare-core second moment on 16 and 256 geometric records and drew native words on expander orders of 12, 28 and 44 triangles. These algorithms use the stated triangle and matrix inequalities. The complete conditional complexity objective remains open. [Width and original clause checker](../experiments/check_budgeted_cuts_on_euler_clause_orders.py) · [Thermal sums and complete sampling checker](../experiments/check_thermal_triangle_states_on_euler_orders.py)
