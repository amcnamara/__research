# Kempe reachability on pinned dodecahedron chains

On the numbered dodecahedron, eight of the ten edge-Kempe classes contain a coloring whose color-2 matching avoids the three disjoint edges \(01,23,4\!:\!17\). Glue \(r\) copies in the order below and prescribe the triple in every copy. The graph is planar, cubic and connected, has \(18r+2\) vertices and \(3r\) disjoint pins, and admits an explicit perfect completion. The fraction of starting classes from which **any** sequence of switches and global color permutations reaches a completion is exactly

\[
       p_r=\frac{(7r/2+1)2^r-1}{10^r}.
\]

Uniform named proper colorings have the same reachable fraction. A menu of \(T\) starts, each marginally uniform, succeeds with probability at most \(\min(1,Tp_r)\), including after inspecting all starts and choosing switches adaptively. Independent starts with an optimal within-class choice attain \(1-(1-p_r)^T\). A deterministic linear-time choice of coloring on the registered chain reaches a completion on every input in this family.

## The finite cell

Use the labels of NetworkX's dodecahedral graph. The left cap vertex is 12 with ordered neighbors \((11,13,16)\). The right cap vertex is 19 with ordered neighbors \((18,3,0)\). Normalize colors on the left cap to \(012\). There are ten proper colorings in this frame. The middle column reads the pins in the order \((0,1),(2,3),(4,17)\). The last column reads the right cap in its specified order. The edge digits in the first column use lexicographic order of the thirty edges.

| Complete coloring | Pin colors | Right cap |
| --- | --- | --- |
| 012120221100210210220112010120 | 000 | 012 |
| 012122001211020110220112021020 | 021 | 012 |
| 102022101120220112010212201010 | 122 | 012 |
| 102200121100221021020112210120 | 100 | 012 |
| 120021202120210210210212010101 | 112 | 120 |
| 120200112022102110210212020101 | 102 | 120 |
| 201011202211002101220112021020 | 211 | 021 |
| 201012110022102101220112020102 | 222 | 201 |
| 201100212021202112010212201010 | 202 | 021 |
| 201102010021221021020112210102 | 222 | 201 |

For an exhaustive finite verification, take the first uncolored edge in lexicographic order, branch on every color absent at both ends, and emit a word at an empty suffix. The three incident colors at each vertex must be distinct, so the recursion enumerates each proper word exactly once. Of the sixty words exactly the ten displayed satisfy the normalization. For every pair of colors in every displayed word, their edges form one cycle of length 20. Switching a connected bicolored cycle therefore interchanges the two colors throughout the graph. The six global permutations of each row comprise its entire Kempe class. The displayed pins use one, two and three colors in three, five and two classes respectively. Of all 2,540 disjoint unordered triples in this graph, 380 allow six classes to reach, 1,740 allow eight and 420 allow all ten. With at most two pins on any properly three-edge-colored cubic graph, one can always permute an unused pin color to 2.

## Switches at a three-edge join

Delete the right cap of copy \(i\) and the left cap of copy \(i+1\). Pair the exposed neighbors in the displayed orders. The three possible colors can be identified with the nonzero elements of \(\mathbb F_2^2\). They sum to zero at each vertex, hence the three cut edges have sum zero and receive distinct colors. Restoring either deleted star with these colors gives a unique local proper coloring. Conversely a local coloring in the incoming frame determines the outgoing frame. Choosing independent local rows and an initial permutation is a bijection onto all \(6\cdot10^r\) proper named colorings. Every permutation of a three-edge join can be embedded by rotating or reflecting a piece. The resulting graph admits a plane embedding.

An individual bicolored cycle uses zero or two cut edges. In the first case it switches one capped side and fixes the other. In the second case each side contains a path which the restored cap closes into a bicolored cycle. The switch therefore projects to one legal switch on each side. When each of the two capped bicolored graphs is Hamiltonian, removing their cap vertices produces two spanning paths and the two cut edges join them into a single Hamiltonian cycle. Induction shows that each class on the entire chain still consists of exactly six named colorings. The projection and multiplicativity of unrestricted Kempe classes are results of belcastro and Haas. The pin reachability calculation below adds the requirement of a common admissible color over the pieces. [belcastro and Haas, *Counting edge-Kempe-equivalence classes for 3-edge-colored cubic graphs*, Lemma 3.7 and Theorem 3.8](https://arxiv.org/pdf/1209.1730)

## Counting the common unused color

For a globally tracked color, let \(i\) be its incoming port index and \(j\) its outgoing port index. In the normalized table each color \(i\) has one such outgoing position. The matrices \(B,M,Q\) count all rows, rows avoiding \(i\) on their triple, and rows using only \(i\) there, respectively. Reading the ten displayed rows gives

\[
B=\begin{pmatrix}6&2&2\\2&4&4\\2&4&4\end{pmatrix},\quad
M=\begin{pmatrix}2&2&1\\0&1&3\\0&0&2\end{pmatrix},\quad
Q=\begin{pmatrix}1&0&0\\0&0&0\\2&0&0\end{pmatrix}.
\]

For any pattern of prescribed and unprescribed copies, let \(A\) be \(\mathbf1^T(\prod_i M_i)\mathbf1\) where \(M_i=M\) on prescribed copies and \(M_i=B\) elsewhere. Define \(D\) by using \(Q\) in place of \(M\). Each normalized class is counted in \(A\) once per missing color. Intersections for two missing colors require every prescribed edge to take the remaining color, so their total is \(D\). A nonempty pattern therefore has \(A-D\) reachable classes and \(2A\) initially passing named colorings. For an empty pattern, inclusion-exclusion adds \(10^r\) for the triple intersection.

With all \(r\ge1\) copies prescribed, the last two entries of \(M^r\mathbf1\) are \(3\cdot2^r-2\) and \(2^r\). The first is \((7r/2-3)2^r+4\), by the first-row recurrence. Hence \(A=(7r/2+1)2^r+2\). Since \(Q^2=Q\), \(D=3\). This proves the formula for \(p_r=\Theta(r5^{-r})\). Each row and each column of \(B\) sums to ten. If only \(t\) consecutive copies carry triples and all others are free, the fraction is exactly \(p_t\) for \(t\ge1\), for every chain length. In particular one fixed triple in one copy retains fraction \(4/5\).

## A native completion and an independently supplied failing reference

The first normalized row uses color 0 on all pins and maps its incoming frame identically to the next cap. Copying this row along the chain constructs a proper Tait word that respects every pin. Its edges of colors 0 and 1 give the required even factor \(F\). On each cycle orient the canonical traversal and select the starting vertex of every color-0 edge. This yields exactly half the vertices and avoids taking both ends of any edge of \(F\). The registered half-clique printer extends that half set to all original named fields in polynomial time in its output size. A different given proper start is reachable exactly when some color is absent on its pins. Scanning those pins and permuting that color to 2 returns a complete coloring whenever one exists in the starting class. [Native color/half-set equivalence](regular-half-clique-completion-inside-a-cubic-graph.md) · [Packed word printer](../experiments/packed_words_on_fixed_half_clique_permissions.py)

For a separate legal reference \(F_0\), take in each cell the complement of the matching

\[
 (0,19),(1,2),(3,4),(5,6),(7,8),(9,13),(10,11),(12,16),(14,15),(17,18).
\]

At each seam join the third pair of ports in the matching. Its complement is a spanning two-factor including every pin. The cycle \((0,1,8,9,10)\) stays intact in each cell. Thus \(F_0\) cannot accompany any perfect half set. The experiment prints both the perfect completion and a balanced half set with this failing legal reference at \(r=1,2,5,12\), scoring 743,598,944 numbered rows on each side. On a two-cube join it also checks 576 individual switches, including 144 moves confined to each side. Independent full-graph DFS agrees with all 660 named colorings at lengths one and two. [Generator and constructive coloring](../experiments/kempe_reachability_on_pinned_dodecahedron_chains.py) · [Independent checker](../experiments/check_kempe_reachability_on_pinned_dodecahedron_chains.py)

This bounds restarts drawn from the ordinary uniform proper-coloring law and subsequent Kempe moves. The explicit row choice gives certainty on the same connected family. The unrestricted pinned problem, and the implication from \(P=BQP\) to either conclusion about \(P\) and \(NP\), retain their previous status.
