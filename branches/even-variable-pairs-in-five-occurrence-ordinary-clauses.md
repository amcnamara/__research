# Even pair multiplicities at five occurrences

Let a nonempty connected ordinary formula have distinct unsigned triple supports and at most five old occurrences per variable. If every variable pair occurs an even number of times, **every signing admits a word losing strictly fewer than \(3s/32\) of the \(s\) clauses**. If every quadratic coefficient of its signed loss vanishes, **every signing in this class has a perfect word**. Both guarantees are deterministic. Enumerate at most 4,096 words per component and take its literal minimum. Both original native printers recover the old clauses from shuffled, renamed and site-switched rows and lift the word with exactly its old loss. [Native recovery and scoring](sat-loss-at-five-row-private-junctions.md)

## The surface forced by the clauses

Make the sites, pairs and unsigned triples the vertices, edges and triangles of a simplicial complex. The link at any vertex is a simple graph with at most five edges and all degrees even. A nonempty even graph is a union of edge-disjoint cycles. Two such cycles would require six edges. Thus the link is one simple cycle of length three, four or five. Every used pair occurs exactly twice and the complex is a connected closed triangulated surface. With \(n,e,s\) its vertex, edge and face counts,
\[
  2e=3s,\qquad 3s\le5n,\qquad \chi=n-s/2\ge n/6.
\]
A closed connected surface has \(\chi\le2\). At \(\chi=1\), simplicity gives \(3(n-1)=e\le n(n-1)/2\), forcing \(n=6\) and \(s=10\). At \(\chi=2\) it is a sphere on at most twelve vertices. These conclusions use the established classification of compact surfaces.

The sphere counts at vertex sizes 4 through 12 are \(1,1,2,2,2,1,1,0,1\). Below twelve some site has degree three or four. Remove a degree-three star, filling its triangle. If that triangle was already a face, the entire sphere was the tetrahedron. In degree four, fill the quadrilateral by a missing diagonal. At least one is missing since the four rim sites and the removed site would otherwise span a planar \(K_5\). The new degrees stay at most five. Invert these two operations from the tetrahedron. To identify duplicate supports, start at each ordered face, walk the adjacent faces with their sides in inherited cyclic order, number new sites in discovery order and minimize the sorted face list. An isomorphism carries ordered roots and walks to each other, and equality of lists exhibits an isomorphism.

At size twelve every degree equals five. A triangle separating two nonempty disks is impossible. In a triangulated disk bounded by three edges with \(j>0\) internal degree-five sites, Euler counting gives \(j\) edges from those sites to its boundary and \(2j\) internal edges. Simplicity and planarity require \(j\ge6\), too many on both sides of a triangle in twelve sites. Around one vertex the five rim sites consequently induce a pentagon. The opposite faces of the five rim edges have five distinct new tips. Equal tips on successive edges would leave their common rim site with degree four. Equal tips on nonsuccessive edges would form a triangle across the intervening rim edge, forcing equal successive tips since every triangle is facial. The degree-five rim sites force the tips into another pentagon. The twelfth vertex joins all five tips. This is the icosahedron.

## A passing word for arbitrary literal signs

For \(s\le10\), every proper formula of maximum occurrence five is satisfiable by the published eleven-clause minimum. For \(11\le s<16\) the fair-bit mean \(s/8<2\) gives a word losing at most one row. At \(s=16\) the mean is two and the loss is nonconstant, since the cubic coefficient of each distinct scope has magnitude one in eight times the loss. Some word therefore loses at most one row. The sphere enumeration excludes \(s=18\). [Zhang, Peitl and Szeider, SAT 2024, Table 1](https://doi.org/10.4230/LIPIcs.SAT.2024.31)

On the twenty-face icosahedron take three mutually nonadjacent sites. Optimize them after drawing all other bits fairly. No affected clause contains two of the chosen sites. At each root let \(H\) be the signed difference between the numbers of incident clauses critical under its two assignments. The expected improvement from choosing the better bit is \(\mathbb E|H|/2\). The outside literals form a five-cycle. Complement each rim bit so that its first incidence requires zero, and let \(g_j\) be the required value of the other end of edge \(j\). The five signs \(b_j\) are the root signs, up to a simultaneous reversal. The complete finite minimum is
\[
 \min_{g,b}2^{-5}\sum_{z\in\{0,1\}^5}
 \left|\sum_j(-1)^{b_j}{\bf1}\{z_j=0,\ z_{j+1}=g_j\}\right|=3/8 .
\]
The checker takes the minimum over 512 signed links. The corresponding three- and four-cycle minima are both \(1/4\). The icosahedral expected loss is at most \(20/8-3(3/8)/2=31/16<2\). A literal optimum passes.

## Perfect when the signed pairs cancel

The two triangles at each edge must have opposite relative literal signs there. The product of the three relative signs in each face is positive, so the number of edges must be even. This excludes the six-vertex projective plane and the odd-edge spheres. For one remaining sphere, site switches and whole-face literal reversals suffice to reach every signing from one relative signing. The difference of two relative signings agrees across each edge and sums to zero on every triangular boundary. On a sphere these boundaries span the binary cycle space, so the difference is a site coboundary. Equivalently, fix the first sign in every face and fix its relative signs along a primal spanning tree. The checker performs binary elimination, verifying a unique solution on each eligible sphere.

It remains to restore the independent face reversals. A fixed old word makes precisely \(s/4\) faces monochrome by the cancelled-pair identity. To make that word perfect, each of these faces specifies one reversal and every other face accepts either choice. Represent all reversal vectors by a bitset with \(2^s\) entries. Intersect the required stripes for each word and take the union over the words. On eligible sphere sizes \(4,6,8,10,12\) there are respectively \(1,2,2,1,1\) supports. The unions fill all \(16,256,4096,65536,1048576\) entries on **each** corresponding support, giving 1,122,832 orientation vectors. This last finite statement is checked by exhaustive integer operations. Actual witness construction tries the original at-most-twelve bits. [Enumeration and independent literal controls](../experiments/cancelled_pairs_on_small_triangle_surfaces.py)

## How many uncancelled pairs can remain

On any connected distinct-scope source of maximum occurrence five, let \(L>0\) count the pairs of odd multiplicity. Then \(n\le6+27L\). Let \(B\) consist of their endpoints. Away from \(B\) the links are cycles as above. Restrict each binary two-cycle to the triangles at each vertex of \(B\). It gives a one-cycle in the link, and this joint restriction is injective. A nonempty cycle in its kernel would contain every face around each of its sites by propagation around the regular links. Connectedness would eventually meet \(B\). A simple link graph with at most five edges has cycle-space dimension at most two. Hence \(\beta_2\le2|B|\le4L\). Now \(2e\le3s+L\), so
\[
    n/6-L/2\le n-e+s\le1+\beta_2\le1+4L.
\]
Each odd pair gives a nonzero signed quadratic coefficient. This gives a linear lower bound on the number of surviving pair terms on a growing connected distinct-scope source. Their signs and the cubic terms still matter to the general five-occurrence verifier.
