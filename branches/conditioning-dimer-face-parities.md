# Conditioning a planar perfect matching on boundary parities

Let an input specify a simple cubic polyhedron, a subset of its actual faces, and one prescribed bit per specified face. For each specified face count *both incidences*: its bit is the parity of the number of matched edges on its boundary. Deciding whether a perfect matching realizes these bits is NP-complete, and counting the realizations is #P-complete, even on polyhedra with one straight-ahead medial strand. The reduction below is parsimonious and uses pins only on faces of length at most 100. It asks for ordinary perfectness with no condition on the complement. This construction invokes the 2026 exact-cover theorem identified below. A second proof from the 1998 planar counting theorem attains length 98, retains a supplied matching and puts the SAT output on one unobserved pentagon. [Published-source reduction](polyhedral-dimer-completion.md)

A complete syndrome on these same one-strand inputs gives a unique binary edge word by linear algebra. Partial evidence can therefore encode a hard choice even when decoding a completed word is deterministic. [Complete-syndrome decoder](decoding-hamiltonian-face-parities.md)

## One square per four-occurrence variable

Use a planar 3-connected positive 1-in-3 formula in which every variable occurs exactly four times and every clause has three distinct variables. The decision and counting hardness of this source follow by composing Corollary 3.6, Theorem 6.6 and Proposition 7.4 of Döcker, Dorn, Van Santvliet and Willger, arXiv:2611.31145v1, 23 November 2026. This is an **EXTERNAL-PREPRINT** dependency. The authors give a counterexample to the older positive assertion with only even occurrence and identify a sufficient extra restriction on facial lengths in Proposition 7.2. [Primary result, §§6–7](https://arxiv.org/html/2611.31145) · [Dated version](https://arxiv.org/abs/2611.31145v1)

In the plane incidence graph truncate every variable to a cycle of four vertices, preserving its cyclic port order. Pin each resulting square to parity zero. The output is simple and cubic. Truncating a vertex of a polyhedron preserves 3-connectivity: after deleting two sites of a replacement cycle, each surviving interval exits to the connected original graph away from the replaced vertex. If at most one cycle site was deleted, the cycle remainder is connected, and deleting the old vertex and one exterior site leaves a connected graph. With two exterior deletions, contract the intact cycle and use original 3-connectivity. Apply this argument successively.

A square has either no internal matched edges or two opposite ones. In the first case all four exterior links are matched, representing true. In the second none are matched, representing false. At each old clause site perfectness is exactly the 1-in-3 test. Forbid one chosen internal edge of each square, leaving exactly one false filling. For the moment keep these as edge exclusions. The final construction implements every exclusion with parity pins alone.

## Joining every strand at a distinct old vertex

At an old vertex each of the three corners lies on a medial strand. Make a multigraph whose vertices are strands and whose edges correspond to pairs of distinct strands at a common old vertex. Color each such edge by its old vertex of origin. There is always a spanning tree with distinct colors. In particular every required merger can be made on an untouched site of the original graph.

For a partition into \(r\ge2\) strand classes, a mixed site has corners in multiple classes. For each class, mark every old edge whose two crossing strands consist of one in the class and one outside. The marking agrees at the two ends of an edge because the corner paths exchange sides there. At each site meeting this class and another class, two of its three edges are marked, by cycling around the three corners. Else none are marked. The marked graph is nonempty. If there were no mixed site for this class, its corner membership would propagate to every neighboring site, contradicting a proper partition and connectedness. Thus the marked graph is a union of cycles on a simple graph, meeting at least three mixed sites. Summing over the \(r\) classes counts each mixed site at most three times. At least \(r\) distinct site colors therefore cross each such partition.

For completeness, the graphic/partition matroid intersection min-max theorem now gives common independent size at least \(k-1\), where \(k\) is the strand count. For any subset \(D\) of possible joins, write \(r\) for the number of components on the \(k\) strands using \(D\). Its graphic rank is \(k-r\). If \(r>1\), the complementary joins contain at least \(r-1\) distinct colors across this partition. If \(r=1\) the graphic rank already suffices. The polynomial matroid intersection algorithm constructs the tree. Each join in tree order connects two currently distinct strands, since previously selected edges form a forest. This argument permits the two selected corners to be any two of the three at the site.

## A strand join preserving a neighboring parity constraint

At a chosen site insert a hexagonal prism with the top vertex in column 0 removed. Let the three ports be top 1, top 5, and bottom 0. Use square \(S_i\) for the face above rail interval \(i,i+1\pmod6\), top \(U\), and bottom \(D\). The old cap faces are \(U,S_0,S_5\). On the three private squares \((S_1,S_2,S_3)\) pin \((1,0,1)\).

The table lists every locally allowed port state. It counts only internal matching edges in the indicated parity word, ordered \((S_0,U,S_5,S_1,S_2,S_3,S_4,D)\) with the first coordinate least significant. An incoming old link keeps its two old face incidences.

| Matched exterior port | Number of internal fillings | Internal parity mask |
|---|---:|---:|
| top 1 | 1 | 43 |
| top 5 | 1 | 111 |
| bottom 0 | 1 | 175 |
| all three | 0 | — |

To verify the constant table, delete from the puncture the indicated matched ports and enumerate ordinary perfect matchings of what remains. The three singletons and the triple are exhaustive by parity. The induced internal corner paths are
\[
 (1,U)\leftrightarrow(5,U),\quad
 (1,S_0)\leftrightarrow(5,S_5),\quad
 (6,S_0)\leftrightarrow(6,S_5),
\]
where bottom 0 has physical label 6. These three paths cover all 33 corner incidences. Relative to the removed vertex, the \(U\) pairing is preserved, and the \(S_0,S_5\) pairings join into the alternative pairing. Accordingly we choose \(U\) as the corner outside the selected pair of strands. An original site meets at most one pinned face, its variable square if it has one. When it is the preserved corner, send that pinned face to \(U\). Otherwise reflect the piece if necessary to send it to \(S_0\). Both of those coordinates are 1 in all three allowed masks. Toggle the target of that physical face once at this replacement. This preserves the complete matching fiber and all of its physical old links. Carry out all original-site joins at distinct sites; later joins leave every earlier pole's private faces untouched. As the selected joins form a tree, the final graph has one strand.

## Eliminating the edge exclusions without changing any exterior syndrome

Use the following 10-site capped graph in the given plane embedding, with its faces numbered in order. The listed cycles determine every edge.
```
0   (0,1,4)          1   (1,0,3,2)       2   (5,3,0,4,7,6)
3   (7,4,1,2,8,9)    4   (3,2,8,5)       5   (6,5,8,9)       6   (6,7,9)
```
Delete site 4 and take the three ports in order \((0,1,7)\). Pin every private face, indices \(1,4,5,6\), to one. The only possible local fillings are a unique one for matched port 0 and a unique one for matched port 1. The forbidden port 7 and the all-three state have zero fillings. Both allowed fillings have internal mask \(114=2^1+2^4+2^5+2^6\), so they add zero to **every exterior face**. The strand paths pair \((0,0)\) with \((1,0)\), \((0,2)\) with \((7,2)\), and \((1,3)\) with \((7,3)\), using site/face labels. They cover all 27 corners. This exactly preserves the old boundary strand pairing.

At one endpoint of every excluded square edge, substitute this nine-site pole with its port 7 on the surviving representative of that edge. The selected edges have disjoint endpoints. Both this capped graph and the capped hexagonal prism are simple cubic polyhedra. Replacing a cubic site by a punctured cubic polyhedron preserves 3-connectivity: with both deleted sites inside one piece, every surviving component reaches a surviving terminal because the capped piece is 3-connected. With one deletion on each side, both punctured sides remain connected and at least one link survives. With both deletions outside use the first argument on the other side. The port orientations are realized by rotations and reflection. The old perfect matching problem with exclusions and the final face-only problem are now in bijection. Each selected square site stretched to at most five boundary sites in the first round. Each existing site stretches to at most five in the second round. Hence all tested faces have length at most \(4\cdot5\cdot5=100\), including the new private faces. Both rounds increase graph size only linearly in the incidence graph.

The final graph has odd spanning-tree count by its single strand. Existence is in NP, and the count is in #P by guessing an edge subset. Its unconstrained matching count is positive and computable by a planar Pfaffian. The probability of the observed face bits under a uniform matching therefore gives the #P-complete count after multiplication by this known denominator. On a nonempty fiber the uniform conditioned law projects to the uniform law of the formula's satisfying assignments. Even a constant-success procedure returning some checked matching in polynomial time on all nonempty fibers, with a polynomial timeout on empty ones, would put NP in RP. This concerns arbitrary partial observations; it gives no constructor for a Hamiltonian matching on unconditioned inputs. [Kasteleyn's planar count](https://doi.org/10.1063/1.1703953)

## Conditioning with a supplied matching on every query

A single instance with guaranteed positive evidence can distinguish SAT. Start with the Boolean circuit accepting either the unique dummy input \((t,x,y)=(0,0,0)\) or an input with \(t=1\), \(\phi(x)=1\) and arbitrary padding bits \(y\). There is a constructive parsimonious encoding by proper positive 1-in-3 clauses. First impose the three triples \((A,B,C),(A,B,D),(A,C,D)\): they force \(A=1\) and \(B=C=D=0\) uniquely. Supply each circuit bit with its complement by an exact-one triple with a fixed zero. In an AND gate with inputs \(x,y\), output \(z\), and fresh row indicators \(r_{00},r_{01},r_{10},r_{11}\), use
\[
 (x,r_{00},r_{01}),\quad (\bar x,r_{10},r_{11}),\quad
 (y,r_{00},r_{10}),\quad (\bar z,r_{11},B).
\]
The selected row is uniquely the input pair, and \(z=r_{11}\). NOT exchanges the two wire names. Force acceptance by putting the output in a triple with two distinct fixed zeros. Constants and gate wires can be given separate names when needed. The transformations of the cited preprint use explicit propagations and local extensions of each old assignment, so the known dummy lifts in polynomial time through those transformations and the displayed matching tables.

On NO there is only the supplied compatible matching. On YES at least half the uniform conditional mass belongs to other compatible matchings, and with \(q\) free padding bits this mass is at least \(2^q/(1+2^q)\). Thus a uniformly efficient conditional sampler, even when required to work only with nonempty evidence and a supplied compatible matching, yields a one-sided algorithm by checking whether its output is a distinct compatible matching. Polynomially many repetitions suffice for total variation error at most \(1-1/\operatorname{poly}(N)\) when \(q\) grows as the old input length and the final size \(N\) is polynomial in it. A classical such sampler puts NP in RP, and a quantum one puts NP in BQP.

Partial marginal inference alone is sufficient. Write \(F\) for the number of faces and let \(y^0\) be the dummy's face parities. On YES any nondummy matching disagrees with \(y^0\) on at least one unpinned face, by the single-strand inverse. Hence at least one face has conditional probability at least \(1/(2F)\) of differing from its dummy value. On NO every disagreement probability is zero. Query all individual face marginals to absolute error \(1/(5F)\) and compare their maximum disagreement with \(1/(4F)\). All queries have the same evidence and the supplied matching. A deterministic polynomial estimator gives P=NP; a quantum bounded-error estimator, amplified across the polynomially many queries, puts SAT in BQP. These implications require an estimator meeting the stated guarantee.

## Tractable observations

Any subset of pins on **triangular faces alone** admits exact planar dimer inference, including arbitrarily many such observations. Outside \(K_4\), two facial triangles in a cubic polyhedron are vertex-disjoint. A shared site would give a shared edge; the two other vertices of their diamond would separate its interior two vertices from the rest. At an odd-pinned triangle exactly one internal edge is matched, leaving exactly one matched exterior link. Contract it to an ordinary cubic site with a unique lift for each chosen link. At an even-pinned triangle all three exterior links must be matched. Process these as forced links, detect any endpoints forced twice, and remove the covered vertices. Equivalently, first delete all three internal edges at every even-pinned triangle and contract all odd-pinned triangles. The resulting planar graph has exactly the desired matchings with unique lifts. An unrestricted planar Pfaffian gives their number; edge self-reduction draws the conditional uniform law or recovers a witness. \(K_4\) has only three matchings. Square pins change the local relation to four-way equality, which enables the reduction.

For arbitrary observations one may also exploit the smaller of two binary dimensions. Relative to a fixed odd-degree edge word, let \(h\) be the binary rank of the observations on the cycle space of dimension \(d\). Reject inconsistent linear evidence. On the one hand enumerate the \(2^{d-h}\) odd-degree solutions and test physical perfectness. On the other hand keep a basis of \(h\) parity tests and expand their indicators in \(2^h\) signed dimer Pfaffians. Each character changes an edge weight's sign by its dot product with the edge's observed labels; signs are computed using the same planar orientation and reference sign. Each formula evaluates the exact conditional count in \(2^{\min(h,d-h)}\operatorname{poly}(n)\) time. Triangle contraction can be applied first, updating remaining evidence by the unique lifts' affine contributions. The bounded-length hardness above allows both parameters to be large.

The accompanying finite control verifies both capped polyhedra, each port filling and flag path, and a physical formula example. [Exact checker](../experiments/conditioning_dimer_face_parities.py)
