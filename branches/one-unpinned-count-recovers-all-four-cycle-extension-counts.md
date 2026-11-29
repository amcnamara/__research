# One unpinned count recovers all four-cycle extension counts

Let a connected loopless plane near-triangulation have a simple outer quadrilateral, \(v\) vertices and \(f\) bounded triangular faces. For every proper coloring of that quadrilateral, its exact number of extensions to the named four colors can be recovered from **one integer**. The integer counts pairs of a legal permission completion and a perfect native word on one unpinned simple plane cubic graph. The graph has \(3(f+10h)\) vertices for \(h=2(v-4)+4\). Every count query admits a passing pair that can itself be supplied in polynomial time, whichever precoloring is being tested. The reduction has polynomial bit complexity including native printing. Obtaining the numerical count is the outstanding computational hypothesis. [Constant-pin decision reduction and original boundary problem](four-cycle-precoloring-extension-with-three-or-four-pins.md)

## The three integers visible at a boundary

Place a cubic vertex in each triangular face, with one edge crossing each interior side and one leg across each of the four outer sides. The nonzero edge differences in a coloring by \(\mathbb F_2^2\) form a proper three-edge-coloring. Integration recovers the vertex colors once the color at one boundary vertex is fixed. Write \(A,B,C,D\) for the number of dual extensions of a **specific** boundary difference word of the forms \(aaaa,aabb,abab,abba\), respectively, where \(a\ne b\) in the last three cases. The unpinned disk is invariant under every palette permutation. The planar two-color path exchange gives \(A+C=B+D\). Each integer lies between zero and \(b=4^{v-4}\). [Dual integration](four-cycle-precoloring-extension-with-three-or-four-pins.md) · [Planar exchange identity](boundary-color-relations-on-pinned-four-terminal-cubic-disks.md)

Regard a boundary word \(i,j,l,k\) as a transfer from the ordered pair \((i,j)\) to \((k,l)\). The three equal pairs give a block with diagonal \(A\) and off-diagonal \(B\). Each unordered pair of distinct colors gives a two-dimensional block on its two orders, with diagonal \(D\) and off-diagonal \(C\). Every other entry vanishes by the color sum. These matrices share the same three eigenspaces.

| Subspace | Dimension | Eigenvalue |
|---|---:|---|
| Constant on the three equal pairs | 1 | \(x=A+2B\) |
| Symmetric under reversing each distinct pair | 3 | \(y=C+D\) |
| Zero sum on equal pairs, together with antisymmetric vectors on distinct pairs | 5 | \(z=A-B=D-C\) |

Join position 3 of a disk to position 0 of the next and position 2 to position 1. This planar join multiplies the matrices. Closing the final two connections in a ring takes the trace, counting every named coloring on every interior and joining edge exactly once.

## A fixed ten-vertex section and a numerical decoder

Use the square and punctured cube from the earlier enumeration with all edges unpinned. The square has ports \(0,1,2,3\) around its rim. The cube piece has six vertices, ordered ports \(4,3,2,7\), and internal edges \(23,26,35,45,47,56,67\). Directly assigning the three distinct colors at each vertex gives the following per-word counts. [Primitive graphs and integer tables](../experiments/planar_four_terminal_coloring_relations.py)

| Disk | \(A,B,C,D\) | \(x,y,z\) |
|---|---|---|
| Square | \(2,1,0,1\) | \(4,1,1\) |
| Punctured cube | \(2,0,1,3\) | \(2,4,2\) |
| Square followed by the cube | \(4,2,1,3\) | \(8,4,2\) |

Place the input disk and \(h\) sections in a ring. Their trace equals
\[
                   T=x\,8^h+3y\,4^h+5z\,2^h .
\]
Let \(L=2^h=16b\). The signed residue of \(T/L\) modulo \(L\), represented between \(-L/2\) and \(L/2\), equals \(5z\) since \(|5z|\le5b\). Subtract this residue and divide by \(L\). The next least nonnegative residue gives \(3y\le6b\), and the remaining quotient gives \(x\). Recover the four counts by
\[
           B=(x-z)/3,\qquad A=B+z,\qquad
           C=(y-z)/2,\qquad D=C+z.
\]
All these integers and the initial trace have \(O(v)\) bits. An absolute estimate with error strictly below \(2^{h-1}\) also suffices by rounding to the nearest multiple of \(2^h\).

To obtain the original permission host, expand every cubic vertex to a triangle with one socket per old incidence. The three colors on the old edges determine the colors on the triangle opposite the corresponding sockets. Conversely the triangle forces those three old colors to be distinct. The graph becomes simple and connected, and the triangle cycles supply a legal failing reference. Even factors and their chosen alternating half sets give exactly the old Tait colorings. Each half set extends uniquely to the original printed perfect word for that completion. These bijections preserve the integer \(T\), including its normalization. [Native pairs on the cubic permission print](regular-half-clique-completion-inside-a-cubic-graph.md)

For a supplied passing pair, four-color the primal while leaving the boundary free. Parallel edges can be merged for this step and their differences then copied back. The established constructive Four Color Theorem gives a polynomial algorithm. The section permits every one of the 21 boundary words of zero color sum, with positive diagonal entries on every ordered pair. Use the first section to connect the source output pair to its required input pair. Use diagonal transitions on the remaining sections and choose their interiors by fixed tables. Triangle expansion and the native map now give the complete pair. This construction applies even when the specified precoloring has zero extensions. [Robertson, Sanders, Seymour and Thomas, *The Four-Colour Theorem* (1997)](https://thomas.math.gatech.edu/PAP/fc.pdf)

## How much relative precision can the one count require?

There are equal-size inputs with respectively zero and eight extensions of the same alternating two-color precoloring. Their integers \(T_0,T_1\) can be represented by a common estimate of relative error
\[
                 \frac{T_1-T_0}{T_1+T_0}
                 =\frac{15}{8\cdot4^h+24\cdot2^h-5}.
\]
This is the exact tolerance at which the two multiplicative intervals first meet. Thus knowing the size and an inverse-polynomial relative estimate of this one scalar does not decide this prescribed boundary.

Start with the eight-face primal obtained by taking the planar dual of the pentagonal prism and removing the dual of a rim edge. In the recorded cyclic order its counts are \(0,2,3,1\), with spectrum \(4,4,-2\). For the positive input join two copies in series along two consecutive boundary sides, identifying the three incident vertices in reverse boundary orientation. Integrating from the shared corner gives exactly the transfer multiplication on differences. The disk has sixteen triangular faces and spectrum \(16,16,4\). The two interiors have distinct private vertices. There is no diagonal across the joined two-edge arc, since both three-color boundary types occur in each disk, so this gluing produces a simple near-triangulation. For the negative input insert an octahedron with one face removed in a triangular face of one copy. Its three opposite partners can each use the boundary color opposite it or the spare color. The partners form a triangle, so at most one can use the spare color. This gives four extensions of each old coloring. Subdivide another triangular face by a new vertex joined to all three corners, whose color is forced. This disk also has sixteen faces, with spectrum \(16,16,-8\). Add \(m\) more such subdivisions on each side. Both inputs then have \(v=11+m\) and \(h=18+2m\), with spectra unchanged. Substitution gives
\[
        T_0=16\cdot8^h+48\cdot4^h-40\cdot2^h,\qquad
        T_1=16\cdot8^h+48\cdot4^h+20\cdot2^h.
\]
The bound concerns this chosen ring statistic. The instance graphs themselves, more general observations of them, and the exact complexity of four-cycle precoloring carry additional information.

## Reproduction

Integer contraction of the ordinary degree-three coloring tensor at every vertex of the final simple graphs computed all 21 test counts directly, across 7,524 vertices. The largest intermediate tensor had six legs. Five primal controls included a disk with parallel sides and one with a chord. The checker verified nine explicit integer eigenvectors and 1,467 digit recoveries. On the equal-size pairs with \(h=18,24,34\), direct contractions attained all three stated tolerance endpoints. On the first pair it built two complete words on side 588, with zero failures across 8,932,644,672 original numbered clauses. The colorings were found with free boundaries on both inputs. [Construction and exact decoder](../experiments/one_unpinned_count_for_a_four_cycle_precoloring.py) · [Physical contractions, primal controls and complete words](../experiments/check_one_unpinned_count_for_a_four_cycle_precoloring.py)
