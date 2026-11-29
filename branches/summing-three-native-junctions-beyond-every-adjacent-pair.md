# Summing three native junctions when every adjacent pair fails

Two internal source bits per path of three source scopes suffice for exact expected-polynomial sampling of the full cold five-row law on a connected family of unbounded width. Both printers and both source promises admit the same path partition. A polynomial mixture of winding proposals limited to single scopes and adjacent pairs has exponential reverse importance moment on each input, even when each component chooses its own matching after reading all the signs. The distinction concerns which named bits the proposal sums before its exterior draw. [Four-bit predecessor](winding-after-summing-a-shared-source-bit.md)

## Winding on five exposed bits

For a nonnegative table \(G\) on five Boolean inputs, fix the disagreeing set \(S\) of two words and their common values elsewhere. Each class formed by \(x\) and \(x\oplus S\) has complementary product \(p_{[x]}=G(x)G(x\oplus S)\). Windability asks for nonnegative contributions indexed by partitions of \(S\) into pairs and singletons, invariant under flipping any block in both words. Merging two singletons in a fixed order retains the required invariance, so each contributing partition may have at most one singleton. [McQuillan, Definition 2](https://arxiv.org/pdf/1301.2880)

Up to two disagreements every row admits such a decomposition. At three disagreements each partition gives an edge of \(K_4\) on the four complementary classes. At four disagreements the two parity sectors each give a \(K_4\). A nonnegative edge weighting of \(K_4\) with prescribed degrees \(p_j\) exists exactly when \(2\max p_j\le\sum p_j\). These are forty tests at three disagreements and twenty tests at four disagreements, counting all common pins. [Degree criterion and constructive decomposition](winding-after-summing-a-shared-source-bit.md)

At five disagreements index the sixteen complementary classes by \(\min(x,31-x)\). There are fifteen partitions into two pairs and a singleton. Each induces four orbits, each containing four complementary classes. For a fixed partition the product contribution is constant on each orbit. Conversely a nonnegative weight on an orbit gives a valid contribution to precisely its four classes. Thus with \(A\) the sixteen-by-sixty matrix of orbit indicators, the remaining necessary and sufficient test is
\[
                         p=A\lambda,\qquad \lambda\ge0.
\]
For an explicit column set, choose a singleton \(i\), pair the least remaining index with each possible mate, and let \(a,b\) be the two pair masks. Within this partition use the four distinct sets of classes of \(x,x\oplus a,x\oplus b,x\oplus a\oplus b\), in lexicographic order. The checker builds the same sixty columns independently by permuting all five coordinates and flipping all eight subsets of the three blocks. The exact phase-I simplex uses Bland's rule and returns either nonnegative weights or a functional \(y\) with \(yA\le0<yp\).

The five-disagreement test is necessary even for strictly positive tables passing every proper pin strictly. Assign weight five at words 0 and 31, two elsewhere. In each proper test at most one complementary product is ten and the others are four. In the full test each orbit contributing to class zero also contributes to three other classes. The necessary inequality \(3p_0\le\sum_{j\ne0}p_j\) reads \(75\le60\). [Exact cone and separator code](../experiments/three_junction_winding_on_five_external_bits.py)

## A native three-scope table

Use the ordinary and decorated five-row printers at \(t=2^{-256}\). At fixed source bits the exact private path sum of a clause with \(j\) true literals is \(H_j>0\), apart from the common anchor and closing pads. A triple with multiplicities \(a_z\) for its eight forbidden corners has weight \(\prod_z H_{|x\oplus z|}^{a_z}\). At fixed source word the least attainable printed loss equals the ordinary clause loss. We use the original source verifier, which reads the named source bits and requires loss strictly below \(3s/32\) on \(s\) ordinary clauses. [Literal printers, partition and verifier](sat-loss-at-five-row-private-junctions.md)

On each triple include the three clauses forbidding the weight-one corners. The resulting four entries by Hamming weight are
\[
        (f_0,f_1,f_2,f_3)=(H_1^3,H_0H_2^2,H_1^2H_3,H_2^3).
\]
A group of four clauses forbidding all corners with one specified coordinate equal to one contributes a unary proportional to \((1,\rho)\), where \(\rho=H_0H_1/(H_2H_3)\). Use scopes \((a,b,u),(u,c,v),(v,d,e)\). Add three such groups favoring \(u=0\) on the left and three favoring \(v=0\) on the right. This gives \(15,3,15\) base clauses. Repeating the base \(g\) times and summing both \(u,v\) gives, up to a positive common scale,
\[
 G_g(a,b,c,d,e)=\sum_{u,v=0}^1
       \rho^{3g(u+v)}f_{a+b+u}^{\,g}f_{u+c+v}^{\,g}f_{v+d+e}^{\,g}.
\]

The following are exact base-two floors of the largest normalized violating deficit \((2\max p-\sum p)/(\sum_x F(x))^2\) for the indicated **failing** singletons and pairs. Strip positive boundary unaries before computing these floors. An exterior pair sums its shared bit with equal weights. An internal pair uses the two weights \(1,\rho^{3g}\).

| Printer | \(g\) | Single triple | Exterior pair | Internal pair |
|---|---:|---:|---:|---:|
| Ordinary | 1 | −7 | −14 | −776 |
| Ordinary | 9 | −39 | −92 | −6975 |
| Decorated | 1 | −7 | −14 | −779 |
| Decorated | 9 | −39 | −90 | −7001 |

In all four cases \(G_g\) passes all sixty proper tests strictly. Its full sixteen products are positive combinations of the same sixteen independent columns, whose indices in the zero-based ordering above are
\[
          0,1,2,3,4,5,8,9,12,14,16,20,24,26,36,48 .
\]
These finite certificates use integer entries proportional to the four \(H_j\). The checker verifies all sixteen degree equations independently of the simplex tableau. The determinant of their sixteen selected orbit columns is 256. For every exterior coordinate pair, some pin of the other three gives a nonzero conditional determinant. Pinning \(u\) splits off a binary end and leaves the ternary table proportional to \(\sum_v\rho^{3gv}f_{u+c+v}^{\,g}f_{v+d+e}^{\,g}\). Both pins pass the ternary test in both printers at both powers. Reflection gives the other end. Pinning both internal bits leaves two binary factors and a unary. A product on disjoint coordinates inherits winding by taking the union of its block partitions. Exterior pins inherit the same certificate. [Four exact native tables and pin checks](../experiments/check_three_junction_winding_on_five_external_bits.py)

## Opposite promises and their complete physical draws

For even side \(l\ge6\), take the square torus on \(V=l^2\) sites and add the perfect matching joining \((i,j)\) to \((i+l/2,j)\). Split each site into the three-scope path above. The west and south edges meet its left end, the east and north edges its right end, and the antipodal matching meets its middle. The resulting simple cubic scope graph has \(3V\) vertices and \(9V/2\) source bits, including \(2V\) internal bits. Contracting each path gives back a graph containing the square torus. The connected unions of a row and a column pairwise meet, and any set of fewer than \(l\) vertices misses one such union. The torus, and hence the cubic source, has treewidth at least \(l-1\). Both literal prints are connected through their common anchor.

At each path on YES repeat all 33 base clauses nine times. On NO start with their single copy and, at each original scope, append one batch of all eight forbidden corners for each base clause on that scope. A batch fails exactly one clause at every word and contributes the constant \(H_0H_1^3H_2^3H_3\) to its exact table. Thus YES and NO have identical scopes with identical counts \(135,27,135\) and \(s=297V\). All zero attains zero source loss on YES and \(33V=s/9\) on NO. The latter lower bound holds for every source word. The native minima agree by the explicit private lift. The positive winding table uses \(g=9\) on YES and \(g=1\) on NO. Unsigned multiplicities recognize the partition directly even after row or port reordering. An edge joins unequal multiplicities exactly when it is internal. Each middle has two such edges and each end has one. Consistent source-bit switches permute the entries and preserve the certificates.

Given the path partition, first sum its two internal bits in each table. Each free exterior bit touches at most two resulting tables. A one-bit flip in one table changes at most \(B_*=135\) original clauses in every summand. Every consecutive \(H\) ratio and reciprocal is at most \(2^{256}\). The same flip bound \(2^\lambda\), with \(\lambda=256B_*\), holds after summing and after any compatible pins. Repairing two specified half-edge disagreements therefore gives \(Z_2/Z_0\le\binom n2 2^{2\lambda}\) on \(n\) free exterior variables. The half-edge weight range is at most \(2^{2n\lambda}\). The winding mixing theorem, sequential pinning estimator and finite-chain exact correction now give randomized relative partition estimates and exact draws in expected polynomial time for these fixed multiplicities. The correction enumerates coherent endpoint counts at cost \(2^n\operatorname{poly}(s)\) with probability \(2^{-n-4}\). The fixed constants in this runtime are large. [Winding mixing theorem](https://arxiv.org/pdf/1301.2880) · [Finite-chain correction and estimator](winding-sampling-for-signed-five-row-source-triples.md)

Given the exterior, different paths' internal pairs are independent. Draw each pair from its four original summands divided by their sum, observing any supplied pins. Restore the anchor, closing pads, path spins, private helpers and decorations by their exact native conditionals. The partition includes the original table scales and \(2^{s+1}\) for the free pads and anchor. The resulting proposal equals the target on every named microscopic word, so its full reverse second moment is one. On YES the source verifier passes with probability greater than \(1-2^{-18s}\). On NO every source word fails. The implementation also validates a supplied path partition and runs the winding test on each actual table under the supplied source pins. [Complete sampler and relative counter](../experiments/three_junction_winding_on_five_external_bits.py)

## Any mixture of singleton and adjacent-pair charts

For either promise let \(\pi\) be the normalized law on all named printed bits. A chart may read the entire input, choose a matching of adjacent scopes and sum the named bit on each matched edge. On the remaining exposed edges it uses one windable factor on each resulting singleton or pair, with arbitrary nonnegative entries and unaries. Alternatively their joint law may be the terminal function of a windable circuit with each such bit a separate dangling terminal. A chart may fill in all other named bits in any way that preserves its exposed values. In a mixture the choice of matching, factors and completion may differ for every chart. [Windable terminal functions, Lemma 16](https://arxiv.org/pdf/1301.2880)

The cubic scope graph contains no triangles or four-cycles. A short simple cycle using an internal edge would project to an edge-distinct closed walk with at most three edges in the triangle-free simple base graph. The internal edges alone form disjoint paths. An external-only cycle cannot traverse a middle, whose external degree is one. In two steps through a right and a left end its position changes by \((1,-1)\) or \((-1,1)\). The incoming edge fixes the next distinct edge. Its length is \(2l\). Thus contracting an arbitrary matching produces a simple graph. Two parallel edges would have given a cycle of length at most four. There are at least \(3V/2\) coarse vertices, with maximum degree four. A radius-two neighborhood has at most seventeen vertices. Greedily mark \(k\ge3V/34\) vertices at pairwise distance at least three.

Project the target to this chart's exposed bits, summing all matched spins. Condition on the bits outside the marked vertices' incident edges. The true laws at the marks are independent. Each is the exact single or paired contraction above times a unary on each of its exposed coordinates. Indeed, coarse neighbors are distinct and each has only one free incident edge. A boundary unary from the mark's own fields has odds in either direction at most \(2^{256B_*}\), as does the unary from its neighbor, by the per-summand flip calculation. Rescale their product to have minimum one. Its maximum is at most \(2^{2\cdot256B_*}\). All complementary products of a fixed test acquire the same positive factor, at least one. The square of the normalizer increases by at most \(2^{2\cdot4\cdot2\cdot256B_*}\) on at most four coordinates. Thus every conditioned target mark retains normalized deficit at least
\[
         2^{-7001-552960}> \delta,\qquad \delta=2^{-560000}.
\]

For a specified violating product, the signed deficit is that product minus the other three. On probability tables its gradient has oscillation at most one. Its largest positive and negative magnitudes are masses of distinct atoms, and their sum is at most one. Integration along a segment of the probability simplex gives a 1-Lipschitz bound in total variation. Every conditional target mark is therefore at least \(\delta\) from every normalized windable table. After fixing the same exterior and any earlier marks, the chart's next marginal is windable. For local charts its neighbors supply only unaries. For circuits one pins exposed values and closes all future terminals with weight-one unaries. Prefixes of zero proposal mass contribute zero affinity.

The single-mark affinity is at most \(\sqrt{1-\delta^2}\). Iterating over the marks and summing over their exterior gives affinity at most \((1-\delta^2)^{k/2}\). The bound holds for each chart's projection, hence also before projection. For a mixture \(Q=\sum_i w_i Q_i\), subadditivity of square root costs \(\sum_i\sqrt{w_i}\). Finally Hölder gives \(C(\pi,Q)=\sum_x\pi(x)^2/Q(x)\ge(\sum_x\sqrt{\pi(x)Q(x)})^{-2}\). Consequently
\[
      C(\pi,Q)\ \ge\
        \frac{(1-2^{-1120000})^{-3V/34}}{(\sum_i\sqrt{w_i})^2}.
\]
This is exponential in \(V\) for a polynomial menu, on both promises and with arbitrary microscopic completion. Allowing \(o(V)\) informed edits of the source report also preserves exponential growth. For each fixed flip mask, complementation permutes local winding tests, and the same affinity estimate applies. An adaptively selected mask contributes at most the sum of the affinities over all allowed masks, whose number is \(\exp(o(V))\). [Projection, edits and affinity inequalities](three-forbidden-corners-at-nonplanar-native-junctions.md)

## Reproduction

The native checker verifies 240 proper-pin inequalities, all four complete sixteen-equation certificates, 704 individual restoration weights against literal signed source scores, and twelve partition sums against full source enumeration. It also checks twelve complete draws, including draws with internal pins. On one path the base-two floors of the full partition are \(1871,-6579\) on ordinary YES and NO, and \(2190,-6279\) on decorated YES and NO. The geometry checks cover 68,964 pairs of scope vertices and 45 matchings on sides 6, 8 and 10. The explicit native lifts score 940,896 printed rows. On the actual side-six NO instance the unpinned winding schedule has 90 exterior bits. A separate draw under 90 source pins restores all 107,083 named ordinary bits. The unpinned schedule's step count has 137,238 bits. [Executable checker](../experiments/check_three_junction_winding_on_five_external_bits.py)

    python3 -B experiments/check_three_junction_winding_on_five_external_bits.py
