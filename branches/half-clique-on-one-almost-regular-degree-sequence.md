# Half-clique on one almost-regular degree sequence

**Theorem 1 (November 29, 2026).** When every vertex of the permission graph has the same known degree, fixed-host half-clique feasibility and a named witness can be found in polynomial time. Allowing a single unit of variation restores NP-completeness. At sides \(N=12n\) for even \(n\), prescribe **in label order** the missing degree two at the first \(N/4\) vertices and three at every other vertex. The decision problem on this one sequence per side is NP-complete. The sequence is shared by both answers and is recoverable from the side alone. All inputs are complete Boolean permissions on the original host. [Exact physical correspondence](clique-permissions-on-a-fixed-three-occurrence-exact-cover-print.md)

**Theorem 2.** Let all missing degrees be \(d-1\) or \(d\), \(d\ge2\), and let \(t,u\) count the vertices of the two respective degrees. There is a deterministic witness algorithm running in
\[
   2^{\,\min(\lfloor t/d\rfloor,\,\lfloor u/(d-1)\rfloor)}\operatorname{poly}(N).
\]
The exponent is an upper bound on the deficit of a bipartite matching computed from the input. Disjoint copies of \(K_{d-1,d}\) realize that deficit exactly. For any fixed \(\epsilon>0\), NP-completeness still holds on a prescribed sequence with only \(O(N^\epsilon)\) vertices of missing degree two. The algorithm is polynomial when the smaller normalized count in the exponent is \(O(\log N)\).

## Regularity and a fixed sequence with two degrees

Write \(H\) for the graph of missing permissions. A half-clique in the permission graph is an independent set of \(N/2\) in \(H\). If \(H\) is \(d\)-regular with \(d>0\), all \(dN/2\) incidences from such a set go to the other half. They exhaust the other half's entire degree sum, so \(H\) is bipartite. Conversely every connected component of a regular bipartite graph of positive degree has equally many vertices on both sides, by counting edges. Take one colour class in each component. For \(d=0\) take any half of the vertices. This gives a direct witness algorithm and also covers varying regular degrees across input lengths.

Start instead from an arbitrary simple cubic graph \(G\) on \(n\) vertices and the question \(\alpha(G)\ge k\). We may take \(0\le k\le n/2\) since no cubic graph has a larger independent set. The handshaking identity makes \(n\) even. Independent set on cubic graphs is NP-hard by Alimonti and Kann, *Some APX-completeness results for cubic graphs*, Theoretical Computer Science 237 (2000), §3. [Published cubic-graph reduction](https://par.cse.nsysu.edu.tw/resource/paper/2016/160607/Some%20APX-completeness%20results%20for%20cubic%20graphs.pdf)

Form \(H\) by adjoining \(n\) copies of \(K_{2,3}\) and \(n\) six-vertex cubic graphs. Take exactly \(k\) triangular prisms and use \(K_{3,3}\) for the remaining \(n-k\). The three padding independence numbers are \(3,2,3\) respectively. The prism has a triangle on each side and two nonadjacent vertices on opposite sides. The two complete bipartite graphs attain their larger side sizes. Hence
\[
       |V(H)|=12n,\qquad \alpha(H)=\alpha(G)+6n-k .
\]
Each \(K_{2,3}\) supplies precisely three vertices of degree two. Relabel all \(3n\) such vertices first, with every remaining vertex of degree three. The threshold \(N/2=6n\) now asks exactly the original question. From \(k\) independent source vertices, append the fixed maximum set of each padding component. Conversely any half set leaves at least \(k\) vertices in \(G\). The fixed permutation of labels gives both witness maps. Membership in NP follows by checking the proposed half set, including the prescribed degrees if malformed inputs are rejected.

To dilute the exceptions, take any fixed integer \(p\ge1\) and increase the side from \(M=12n\) to \(N=M^p\). On the added sites put a cubic bipartite graph with equally large parts. For \(N>M\), join each left site to the right sites with offsets zero, one and two modulo the part size. Its independence number is exactly \((N-M)/2\), by its perfect matching and its bipartition. This preserves the answer. At each of these sides the exceptional prefix has length \(M/4=N^{1/p}/4\). The output size remains polynomial for fixed \(p\). Taking \(1/p\le\epsilon\) proves the stated sparsity range.

## A witness algorithm with an input-dependent bound

For any graph \(J\), let \(\lambda(J)\) be its fractional vertex-cover optimum. Its bipartite double has a left and a right copy of every vertex and both directed copies of every undirected edge. The maximum matching size of the double equals \(2\lambda(J)\). A fractional cover of \(J\) can be copied to both sides, and a minimum integral bipartite cover gives a fractional cover of \(J\) by averaging the two values at each vertex. Bipartite matching–cover duality proves equality and gives a half-integral optimum.

Decide if a cover of size \(k=N/2\) exists and retain its vertices. At a residual graph choose a vertex \(v\) of positive degree. The two possibilities are to include \(v\), or to exclude it and include all of its neighbours. Delete the chosen vertices in the first case and delete the closed neighbourhood in the second. If a branch pays \(c\) vertices and leaves graph \(J'\), then \(2c+2\lambda(J')-2\lambda(J)\) is a nonnegative integer by extending the residual cover. If it is zero, the extension of a half-integral optimum is itself optimal and makes the branch's decisions integral.

Such decisions can be kept. For a half-integral optimum \(x\), call its zero, half and one classes \(Z,M,O\). For any minimum integral cover \(C\), replacing it by \(O\cup(C\cap M)\) still covers all edges because \(Z\) has neighbours only in \(O\). To bound its size, lower \(x\) by a half on \(O\setminus C\) and raise it by a half on \(Z\cap C\). Every zero neighbour of a lowered vertex lies in \(C\), and all other edges remain covered. Optimality of \(x\) gives \(|O\setminus C|\le|Z\cap C|\). The replaced cover is consequently optimal and respects all integral coordinates of \(x\).

Take any zero-debit branch alone when one exists. Otherwise both branches spend at least one unit of \(2(k-\lambda(J))\), and a negative remaining budget rejects. Each root-to-leaf path has polynomially many zero-debit changes, since each one removes at least one vertex. Thus the running time is \(2^{N-2\lambda(H)}\operatorname{poly}(N)\). On acceptance the complement of the returned cover contains the desired half, which also gives a complete physical word through the registered lift. This is the elementary branching and persistency argument for vertex cover above its LP. Stronger general above-LP algorithms are known. The estimate below is specific to the given degree sequence. [Lokshtanov et al., *Faster Parameterized Algorithms Using Linear Programming*](https://arxiv.org/abs/1203.0833)

By the deficiency form of Hall's theorem,
\[
        N-2\lambda(H)=\max_{S\subseteq V(H)}\bigl(|S|-|N_H(S)|\bigr),
\]
where neighbours are taken on the opposite side of the double. All incidences out of \(S\) land in \(N_H(S)\). Comparing degree sums using the baseline \(d\) gives \(d(|S|-|N_H(S)|)\le t\). Comparing with baseline \(d-1\) gives \((d-1)(|S|-|N_H(S)|)\le u\). For a copy of \(K_{d-1,d}\) the larger side has one fewer neighbour than vertices, and the double has a matching of size \(2(d-1)\), giving equality in both bounds. Use an even number of copies for an even side. This proves Theorem 2.

## Recovering absent permissions through positive tests

Fix vertex \(v\) with prescribed missing degree \(j\in\{2,3\}\). For edge \(e=vw\), take the AND, over all \(j\)-element subsets of the other neighbours' **addresses**, of the OR of their positive permission bits. It is one precisely when those addresses contain at most \(j-1\) missing edges. On the labelled promise this equals \(1-x_e\). The formula has polynomial size, is uniform from the side, and works for any fixed bounded missing degree. For \(j=0\) the desired complement is the constant zero.

An ordinary Boolean circuit on the slice can therefore be simulated by monotone gates on the same slice. Carry both truth values of each signal using De Morgan's laws and supply the complement input formulas just proved. A polynomial-size monotone circuit for this NP-complete slice would put NP in P/poly, while \(P=NP\) supplies a uniform polynomial-size monotone circuit on it. A superpolynomial lower bound on this specific slice would consequently imply \(P\ne NP\) unconditionally. The full-input monotone lower bounds have different promises. [Unrestricted-input linear witnesses](disabled-permissions-in-linear-witnesses-for-half-clique.md)

## Direct checks

The checker compared the algorithm with independent subsets on 3,416 labelled graphs of sides two, four and six having degree spread at most one. The 182 regular cases also passed the bipartite criterion. All 50,924 individual positive-only complement tests agreed with actual absent edges. The padding used 72 labelled cubic input fixtures, including all side-six cubic graphs, and tested 287 thresholds. The 226 direct positive lifts gave actual half sets. Independent LP searches visited 2,294 nodes with 297 positive-debit splitting nodes on selected padded instances. Returned choices passed 43,683 original first-stage equations. The exact deficit was attained on 21 disjoint-union controls, and the diluted example had side 2,304 with twelve exceptions.

Two side-eight inputs with the identical ordered missing degrees \((2,2,3,3,3,3,3,3)\) gave opposite answers with both graph search and Z3 on the physical print. The two decisions covered 1,456,672 numbered clauses. On the accepting input, the returned graph witness and the independent SAT assignment each passed all 728,336 rows. The general almost-regular problem remains NP-complete despite the local reconstruction of complements. [Algorithm and padding](../experiments/half_clique_on_an_almost_regular_degree_sequence.py) · [Independent and physical checks](../experiments/check_half_clique_on_an_almost_regular_degree_sequence.py)
