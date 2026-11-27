# Hamiltonian switches on a supplied two-page rim

Let a simple cubic plane graph \(G\) have a supplied Hamilton cycle \(C\). Its remaining edges are a perfect matching \(P\), called chords. Reading the labels of the chords incident with successive rim vertices gives a cyclic word \(w\) with each label used twice. Let \(B\) be the crossing graph on labels, with two labels adjacent when their occurrences alternate. The drawing supplies a bipartition into inside and outside chords. For a marked chord \(e=uv\), a Hamilton cycle through \(e\) is equivalent to a spanning \(u,v\)-path in \(G-e\). Each count below counts undirected physical edge sets once.

## Exact expansion over chord sets

Fix a nonempty set \(X\) of \(s\) chords proposed for use. Read their \(2s\) endpoints in cyclic order. Consecutive endpoints delimit a gap, with length measured in physical rim edges. At every inactive site both rim edges must be retained. A gap containing an internal inactive site must therefore be retained in full. At each active endpoint exactly one incident rim edge must be omitted. Consequently the omitted gaps form one of the two alternating phases \(h\), and all omitted gaps must have length one. Conversely these two tests give exactly the candidate spanning 2-factors with used chords \(X\).

For each permitted phase, form a multigraph \(K_{X,h}\) on the \(s\) chord labels in \(X\), adding an edge between the labels at the ends of each retained gap. This contracts each used chord and suppresses the inactive sites of the 2-factor. Connectivity is preserved. Every vertex has degree two, counting a loop twice. A connected such graph has \(s\) spanning trees, also for a doubled edge and for the singleton loop. The matrix-tree theorem gives the Hamiltonian indicator
\[
       \frac{1}{s}\det L^\circ(K_{X,h}),
\]
where the empty cofactor has value one. Summing over permitted phases and \(X\ni e\) counts exactly the cycles through the mark. The empty chord set adds the seed once when counting all cycles. One can multiply each summand by the product of weights of its used physical edges. The subset sum has exponential size in general. Its two tests expose precisely where the order of the original endpoints enters.

## Exact rank-width parameter on the native graph

Assume \(G\) is 3-connected. Write \(b=\operatorname{rw}(B)\) for the minimum, over subcubic trees with chord leaves, of the largest binary adjacency rank across a tree cut. Contract every chord of \(G\) to form the 4-regular plane multigraph \(H\). Then
\[
 \operatorname{cw}(H)=2(b+1),\qquad
 \frac{b-1}{2}\le \operatorname{tw}(G)\le 3b+2 .
\]
All the data for the upper bound are computable from the supplied rim in polynomial time. In particular the native marked cycle can be counted or constructed deterministically in \(2^{O(b)}|V(G)|^{O(1)}\) time.

**Proof.** The noncrossing inside chords partition the inside disk into regions. Their dual edges form a tree \(T\), by adding the chords one at a time. Each outside chord defines another edge between the inside regions at its two endpoints. Let \(L\) be this graph on inside regions, with edges labeled by all chords. The faces of \(H\) retain the inside and outside regions of \(G\), and each remaining rim edge separates one of each. The black-face Tait graph of \(H\), taking the inside regions as black faces, is exactly \(L\). At an inside chord its two black sectors are the two regions along the chord. At an outside chord they are the regions at its old endpoints. Consequently \(H\) is the medial graph of plane \(L\).

Put \(I=E(T)\), \(O=P\setminus I\), and \(A=B[I,O]\). The \(T\)-path for an outside edge passes through an inside edge exactly when the two original chords interlace. Hence \([\operatorname{Id}\mid A]\) represents the cycle matroid of \(L\) over \(\mathbb F_2\). For any \(S\subseteq P\),
\[
 r(S)=|I\cap S|+\operatorname{rank} A[I\setminus S,O\cap S].
\]
Adding the formula for the complement and subtracting \(|I|\) gives the cut rank of \(B\). Using the matroid branch-width convention with one added to this cut function, the matroid has branch-width \(b+1\). Every chord crosses at least one other chord. Otherwise the strict interval on one side of it consists of whole matched pairs and is separated by its two rim edges, with each open side nonempty by simplicity. Thus \(L\) has a cycle of length at least two. The graph/cycle-matroid equality of Hicks and McMurray applies. The medial carving-width identity of Seymour and Thomas and their constructive planar algorithm give the claimed carving with width \(d=2(b+1)\). [Hicks–McMurray](https://doi.org/10.1016/j.jctb.2006.12.007) · [Seymour–Thomas, §§7, 9](https://thomas.math.gatech.edu/PAP/ratcatch.pdf)

Use the carving tree itself for bags of physical sites. Each chord leaf receives its two own sites. Orient the old rim cyclically. For each directed rim edge, put its tail site in every bag on the path from its tail chord leaf to its head chord leaf. Each physical site occurs on a connected path, and each chord and rim edge is covered. A trivalent bag contains at most \(3d/2\) sites, because each passing edge uses two incident carving cuts. A leaf bag has at most four sites. Since \(b\ge1\), subtracting one from maximum bag size gives the upper bound. Conversely \(H\) is a minor of \(G\). From a width-\(t\) tree decomposition of \(H\), attach a leaf for each vertex at an owner bag containing it and use copies of bags to split all high degrees. For each cut of the resulting carving tree the crossing graph edges meet the separating bag, by the connected-subtree condition. There are at most \(4(t+1)\) such edges as \(H\) has maximum degree four. This yields the lower bound.

Apply deterministic single-exponential treewidth Hamiltonian counting to \(G\) and \(G-e\), using the same bags. Their difference counts cycles through \(e\). Repeating with edge deletions constructs a cycle whenever the count is positive. Thus \(b=O(\log |V(G)|)\) suffices. The lower bound applies to every choice of Hamilton seed on a given physical graph. [Bodlaender–Cygan–Kratsch–Nederlof](https://arxiv.org/abs/1211.1505)

For an infinite family take the cyclic word
\[
  A_1\ldots A_a\ B_1\ldots B_c\ A_a\ldots A_1\ B_c\ldots B_1,
  \qquad a,c\ge2 .
\]
Its labeled crossing graph is \(K_{a,c}\), with vertex cover \(\min(a,c)\) and rank-width one (separate the two parts first). The physical graph is simple, cubic and plane. Any cut of at most two edges would be exactly a circular interval closed under matching, because the rim already supplies two cut edges. This would disconnect the crossing graph. A simple cubic 3-edge-connected graph is 3-vertex-connected. Indeed, a two-vertex separator must leave two components each with three attaching edges to the separator, whose sites must be nonadjacent. At least two attachments from one separator site go to one component. Moving that site to the component side produces an edge cut of size at most two. The same edge bound excludes a cut vertex. This realizes bounded rank-width with unbounded crossing-cover size on the original polyhedra. [Earlier crossing-cover criterion](selecting-nonseparating-matchings.md)

## Same labeled crossing graph, opposite answer for a single marked chord

There are two 42-vertex simple cubic 3-connected plane graphs with supplied Hamilton rims whose chord crossing graphs coincide on the same labels and admit the same page colors. Chord 0 belongs to 32 of the 48 Hamilton cycles of the first graph and to none of the 16 cycles of the second graph. Thus even the complete labeled crossing matrix and page colors cannot decide this native marked question. The cyclic representation itself provided the extra information in the width algorithm.

Start with the following two six-chord words.
```
0 1 3 2 5 1 0 4 5 2 3 4
1 0 3 2 5 0 1 4 5 2 3 4
```
They interchange the two nonadjacent crossing-graph twins 0 and 1. The multisets of active-chord masks of all their Hamilton cycles, with bit zero corresponding to chord 0, are respectively
\[
 [0,15,29,39,53,63,63],\qquad [0,15,30,39,54,63,63].
\]
The exact expansion and independent physical matching enumeration both give these counts. After requiring chord 1 to be absent they leave three and one cycles, respectively, of which two and zero use chord 0.

Implement absence of chord 1 in the physical graph by replacing its first endpoint with a 31-site interval on the rim. Take the induced 15-site fragment on \(\{1,4,5,6,23,24,25,26,27,28,29,30,31,32,33\}\) in the cited Tutte graph numbering. Its terminals are \(1,6,23\). Exhausting the terminal paths that cover all sites gives counts \(4,2,0\) for terminal pairs \((1,6),(1,23),(6,23)\). Take two copies, join their 23 terminals, and join each 6 terminal to a new common site \(Q\). Attach the two old rim edges to the two 1 terminals, and attach old chord 1 to \(Q\). Any global Hamilton cycle uses exactly two cut edges at each 15-site copy, and its internal traversal is a spanning path. The local table forces both exterior rim legs. The 31-site cut must be crossed evenly, so chord 1 is absent. Both edges from \(Q\) to the 6 terminals must then be used, and the 23–23 edge is unused. There are exactly \(4^2=16\) replacements for each allowed old traversal. [Tutte graph edge data and numbering](https://networkx.org/documentation/stable/_modules/networkx/generators/small.html#tutte_graph)

Choose the same pair of traversals to expand the two supplied rims. Each new chord is wholly within the inserted interval, and the only old chord with an endpoint there is chord 1 at \(Q\). All crossing tests involving new labels therefore agree between the two words. The checker verifies the common crossing graph is bipartite and that deletion of any two sites of either grown diagram leaves a connected graph. Drawing each bipartition class on its own page gives both plane embeddings. Multiplying the allowed old counts by 16 gives the announced numbers.

Run `python3 experiments/solving_chord_switches.py`. The control enumerates perfect matching complements on both full diagrams. It also checks the activation determinants against physical counts, verifies the matroid identity on every subset for four smaller words, and computes both optimal widths by exhaustive subset decomposition.
