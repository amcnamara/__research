# Cold counts for planar source triples at five-row junctions

Every signing of a source whose variable triples form a planar graph admits a deterministic polynomial-time estimate of the **complete native** log partition within \(9s\) bits, where \(s\) is the number of source clauses. The estimator uses the exact positive three-bit table of the signed five-row encoding at \(t=2^{-256}\), including its free anchor and pads. Fifteen consecutive breadth-first layers suffice. This covers arbitrary choices of the unpaired clause signs. A second algorithm uses a signed planar spin sum and can succeed when only the aggregated field and pair graph is planar. It is exact when the cubic coefficients cancel. [Five-row encoding, native partition and decision threshold](sat-loss-at-five-row-private-junctions.md)

On growing source grids the signed planar calculation meets \(9s\) with a positive density of uncanceled cubic terms and frustrated triangles on both promises. On a connected satisfiable chain, deleting the cubic term on each clause overestimates the **summed** partition by more than \(27s-1\) bits. Sampling the exact normalized field and pair model on that same chain incurs full reverse relative second moment above \(2^{56s-2}\), even with arbitrary native completion.

## Which signs survive multiplication on a source scope?

Write \(H_k\) for the rational native table of one clause at \(k\) true source literals. It sums the three edge differences of the closed retained path and all private choices except the free closing pad. In both the bare and NAE-decorated encodings the full mass is
\[
 Z=2^{s+1}\sum_x\prod_C H_{k_C(x)}.
\]
The four positive eighth powers of the multiplicative Walsh factors are
\[
\begin{split}
 R_0&=H_0H_1^3H_2^3H_3,& R_1&=H_0H_1/(H_2H_3),\\
 R_2&=H_0H_3/(H_1H_2),& R_3&=H_0H_2^3/(H_1^3H_3).
\end{split}
\]
Put \(r_d=R_d^{1/8}\), \(\theta_d=\log_2 r_d\). At the specified temperature \(2^{-32}<r_3<2^{-31}\) for both encodings. The bare \(\theta_3\) is about \(-31.51443\) bits and the decorated value about \(-31.58476\). The proofs and code use rational comparisons of eighth powers.

Order the names on a triple and let \(f\) be its three negative-literal flags. One copy contributes the integer \((-1)^{|f\cap S|}\) to \(a_S\) for each subset \(S\) of the three names. Sum these integers over the printed source clauses. For \(d=1,2,3\) put
\[
  A_d(x)=\sum_{|S|=d}a_S(-1)^{\sum_{v\in S}x_v},\qquad M_3=\sum_{|S|=3}|a_S|.
\]
Taking the Walsh expansion of \(\log_2 H_{|x+f|}\) on three bits proves \(\prod_C H_{k_C(x)}=r_0^s\prod_{d=1}^3 r_d^{A_d(x)}\). A complementary frame on the same scope cancels the odd contributions and doubles the even ones. Frames on different scopes can cancel fields at shared names. Every nonzero \(a_S\) on a triple is counted once in \(M_3\), after this aggregation.

## A planar histogram with a rational enclosure

Adjoin one fixed spin at site 0 for all surviving fields. Require the graph of nonzero pair terms and anchor edges to be planar. Count original words at every pair of scores \(A_1=u,\ A_2=v\). For \(w=\sum_{|S|=1}|a_S|\) the single integer \(u+(2w+1)v\) determines both scores. Give the corresponding signed integer coefficients to the planar difference-word histogram. Its positive integer edge weights pack all energy counts into one radix large enough to avoid carries. A planar dimer determinant recovers the weighted difference count. The packed score range is \(O(s^2)\), and all arithmetic has polynomial bit length. Difference assignments on distinct biconnected blocks combine independently at their common articulation. Their histograms convolve, followed by two orientations per unanchored connected component and two choices per unused source spin. This also handles bridges, disconnected graphs and exact cancellations. [Positive dimer histogram and spin lifts](planar-pair-histograms-for-the-cold-clause-readout.md)

For a bin \((u,v)\) try \(z\) between \(-M_3\) and \(M_3\) as the cubic score. If nonzero cubic coefficients have gcd \(d\), then \(z\equiv\sum_{|S|=3}a_S\bmod 2d\). When \(M_3=0\), try zero. The four counts of clauses at each truth level must be
\[
 (n_0,n_1,n_2,n_3)=\tfrac18
 (s+u+v+z,\quad3s+u-v-3z,\quad3s-u-v+3z,\quad s-u+v-z).
\]
These identities follow from the exponents of \(H_k\) in the four Walsh factors. Keep candidates for which these counts, and those for \((-u,v,-z)\), are nonnegative integers. For a valid triple write \(W(u,v,z)=\prod_k H_k^{n_k}\). For each candidate price the rational mean
\[
    D(u,v,z)=\bigl[W(u,v,z)+W(-u,v,-z)\bigr]/2.
\]
Complementing **every named source bit** pairs the two actual contributions. The sum over all words of their means is exactly the native source sum. Multiply the smallest and largest candidate means in each occupied bin by its multiplicity. Sum the lower and upper values separately and restore \(2^{s+1}\). This gives an interval \([Z_-,Z_+]\) for the physical partition on every accepted input. Every actual word supplies a feasible candidate, even when other candidates in its bin cannot be realized. For \(M_3=0\) both endpoints give the exact rational answer. No fractional powers are needed to run the algorithm. [Signed histogram, word pairing and interval](../experiments/planar_counts_at_five_row_junctions.py)

Keeping every field and pair gives the pointwise cubic allowance \(|\theta_3|M_3\) bits. The rational interval above also uses spin reversal. When \(A_1\) vanishes identically, the means at a pair bin have the form
\[
       r_0^s r_2^v\cosh((\ln 2)\theta_3 z).
\]
Thus \(Z_+/Z_-\le\cosh((\ln 2)|\theta_3|M_3)\). The log midpoint has error below \(16M_3\) bits when \(M_3>0\). This conclusion uses the symmetry of the whole sum and permits a raw pointwise error exceeding \(9s\). Fields of either sign are handled by the rational mean in the preceding paragraph. For any interval, computing \(\lfloor\log_2((Z_-Z_+)^8)\rfloor\) by integer comparison gives the log midpoint to within \(1/32\) bit. The code reports that finite-precision estimate.

A finite control has a \(K_{3,3}\) subgraph in the original source. For each of its nine edges \(uv\), use two triples on \(u,v\) with different fresh third sites. Print all four corners with equal \(u,v\) on one and all four with unequal \(u,v\) on the other. Their product is exactly \(R_0\) for every named word. Attach one additional signed clause at a graph vertex. The resulting 73-clause, 26-variable source has one nonzero cubic, four occupied planar bins and zero enclosure width for both native encodings. The independent value is \(2^{74+23} R_0^9(H_0+3H_1+3H_2+H_3)\).

## Keeping all ternary tables on a planar source

Build the simple primal graph by making each source scope a triangle. The table may have arbitrary fields and a nonzero cubic. Within each connected component take breadth-first levels. A clause either stays at one level or meets two consecutive levels. For a period \(L\) consider boundaries after levels of one residue modulo \(L\). Each clause crosses at most one of the \(L\) possible boundary choices. At least one choice cuts at most \(s/L\) clauses in total. In the implementation, clauses on a single scope are multiplied first, and the cut minimizes the product of the actual max/min table ratios. Its total log cost is at most that of the best clause-count choice.

For \(t=2^{-256}\) each \(H_k\) lies between \(H_0\) and \(H_3\), with \(H_3/H_0<2^{257}\). For example the exact nonnegative table expansion gives \(H_0\ge81t,\ H_3<128\) in the bare model and \(H_0\ge135t,\ H_3<257\) in the decorated model. Replace each cut table by its minimum for the lower partition and its maximum for the upper one. For both bounds keep every uncut table as printed. No variable is duplicated or pinned. Thus
\[
                        Z_+/Z_- \ \le\ 2^{257s/L}.
\]
The retained components lie in bands of at most \(L\) consecutive original levels. Triangulate the planar embedding while keeping the original BFS tree. Use the union of the three original root paths from each triangular face as its bag. The dual of the edges outside the tree indexes a tree decomposition. Each bag has at most three vertices at any one original level. Restrict the bags to one band, then eliminate sites in reverse order of their highest bag. Each ternary factor fits because its three variables form a clique. The rational sum-product takes \(2^{3L}\operatorname{poly}(s)\) bit operations with the fixed native table, including isolated spins. The fixed degree of the table denominators makes every intermediate numerator and denominator polynomial in bit length. [Dujmović, Morin and Wood, layered planar decompositions](https://arxiv.org/abs/1306.1595) · [Tree construction already used for native loss minimization](minimizing-native-fano-loss-on-planar-bands.md)

With \(L=15\) the error after rounding the midpoint is at most
\[
                       257s/30+1/32<9s \qquad(s\ge1).
\]
There is no requirement on the number of unpaired clauses or on the planarity of the graph after adding a field anchor for this band algorithm. Its planarity hypothesis concerns the **source variable triples**. The common retained anchor in the five-row encoding exists on every source and by itself gives no such certificate.

## The same growing scopes on both source promises

Take a square grid of growing side with \(E\) edges. At each edge \(uv\) use a fresh \(z\) and put the complementary frames forbidding \(000\) and \(111\) on \((u,v,z)\). The three retained pair couplings are all antiferromagnetic, since \(\theta_2<0\). This triangle is frustrated. One can always choose \(z\) to satisfy the two clauses at fixed \(u,v\).

At one end \(u\) of each edge attach an octahedron \(K_{2,2,2}\) by identifying one of its six vertices with \(u\). Index each of its three independent pairs by 0 and 1. On its face \((i,j,k)\) put one ordinary clause, all positive for even \(i+j+k\) and all negative for odd \(i+j+k\). Every site sees two positive and two negative signs, canceling its fields. All eight distinct faces retain cubic coefficient \(+1\) or \(-1\). Assign one independent pair zero and a second pair one to satisfy all eight clauses with either prescribed attachment value.

Add \(p\) gadgets per edge. For each gadget use fresh \(w,d_1,d_2\). On each triple \((u,w,d_i)\) print the four forbidden corners with a prescribed value of \(u\oplus w\). Exactly one clause is lost when that value holds, independently of \(d_i\). There is only a constant and a two-site term after multiplying the tables on that scope. Give the two scopes identical forbidden parities on YES and opposite ones on NO. The gadget admits zero loss on YES and always incurs exactly one failure on NO. Its two triangles fit as a diamond attached only at \(u\). All sites outside the specified attachments are private to their edge. The source is connected and planar, with bounded occurrence, no repeated signed clauses and no fields. The surviving pair graph contains the grid edges on both signings, and hence has unbounded treewidth. Gauging any source sites preserves the conclusions.

There are \(s=(10+8p)E\) clauses and \(M_3=8E\). With \(p=4\) the two signings have identical source scopes and minima \(0,4E\), with \(4E\ge3s/32\). Both bare and decorated encodings therefore meet the signed \(9s\)-bit certificate on both promises. The \(8E\) cubics are genuine single-clause faces. On the \(p=1\) YES control the simple pointwise allowance exceeds \(248E>9s\), while the complementary-word interval has half-width below \(128E<9s\).

For an independent count integrate the octahedron and each parity gadget given \(u\). The octahedron gives the same mass at either \(u\), by flipping all bits and exchanging the two vertices of a pair that omits \(u\). Only a two-spin table remains on each grid edge after summing \(z\). On the four-edge grid the two \(168\)-clause bare inputs had respectively 53 and 21 occupied signed score bins. Their normalized log midpoint estimates were \(5545/32\) and \(-107321/32\) bits, on opposite sides of \(-9s=-1512\). The normalization divides the native partition by \(2^{s+1}18^s\). Both rational enclosures contained the independently contracted original partition.

## An actual failure of deleting the cubic terms

Use the \(s\) ordinary positive clauses \((x_{i-1},x_i,y_i)\), \(1\le i\le s\), with \(x_0,\ldots,x_s\) distinct and all \(y_i\) private. The source is connected and outerplanar, so adding one field anchor preserves planarity. Let \(P\) be its true source marginal and let \(Q\) be the normalized projected law retaining exactly the constant, every field and every pair. For a clause of truth count \(k\), its unnormalized weight in this law is \(\widetilde H_k=H_k/r_3^{(-1)^k}\).

All \(x_i=1,\ y_i=0\) gives truth count two everywhere. The true source sum \(S\) is at most \(2^{2s+1}H_3^s\). The positive planar sum \(\widetilde S\) is at least \((H_2/r_3)^s\). Since \(4H_2>H_3\) and \(r_3<2^{-31}\),
\[
                       \widetilde S/S>2^{27s-1}.
\]
The native pad and anchor multiplier is identical in both quantities. Thus even exact planar summation of the truncated score misses the native budget on this family.

For reverse second moment \(C(P,Q)=\sum_xP(x)^2/Q(x)\), the second unnormalized tilted sum \(S'\) uses the local table \(H_k r_3^{(-1)^k}\). The all-one assignment gives \(S'\ge(H_3/r_3)^s\). Consequently
\[
           C(P,Q)=\frac{\widetilde S S'}{S^2}>2^{56s-2}.
\]
Projecting any completed native word to its named source bits proves the same lower bound for arbitrary microscopic completion of this \(Q\). At \(s=32\) a two-state transfer of the literal contracted tables certifies over 948 bits of log-partition error and over 1,920 bits of log reverse moment for **both** encodings. The budget is 288 bits. The fifteen-layer calculation cuts two tables, has elimination width three and encloses the correct native partition.

The checker also compares 128 single-clause signed Walsh identities, all 252 occupied signed bins on 36 small models, 108 band enclosures against literal source sums, and a planar \(K_4\) source with a nonplanar field anchor. On a twenty-column strip of 38 individually signed, unpaired clauses, an independent four-state sweep checks 608 literal contributions. The band estimate removes two clauses, uses width four and has log interval width below 513 bits, giving midpoint error below 257 bits against a budget of 342. The original native checker independently sums all 16,384 bare and 131,072 decorated assignments of a signed clause, including the auxiliary spins. [Exact tests and printed grid fixtures](../experiments/check_planar_counts_at_five_row_junctions.py) · [Microscopic regression](../experiments/check_sat_loss_at_five_row_junctions.py)

    python3 -B experiments/check_planar_counts_at_five_row_junctions.py
    python3 -B experiments/check_sat_loss_at_five_row_junctions.py

Planarity of the source is a restriction. The \(9s\)-bit estimator on the unrestricted images of the reduction, and either implication from the external premise \(\mathrm P=\mathrm{BQP}\), remain open.
