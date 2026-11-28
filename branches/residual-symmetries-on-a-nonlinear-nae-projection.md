# Residual symmetries on a nonlinear projection of signed NAE clauses

From the printed signed triples alone, the marked-clause symmetry rule finds a perfect word on a connected family of unbounded treewidth with **zero uncertified choices**. The projection on the shared logical sites contains the independent-set relation of the underlying graph as a coordinate slice. It takes exponentially many affine subspaces to cover this projection exactly. The construction admits arbitrary variable renaming, hidden bit flips, row reordering, and permutation or simultaneous complementation of literals within a row. The guarantee concerns native witness search at every size. [Original rule and affine control](orbit-certified-pairs-in-signed-nae-sources.md)

## The printed clauses

Let \(G=(L,R,E)\) be a connected simple four-regular bipartite graph with \(n\) vertices on each side. Use \(x_i^0,x_i^1\) and a reference bit \(r_i\) for every \(i\in L\). Order the references in any chain. For each consecutive pair \(a,b\) of references use fresh \(u,v\) and the three NAE rows
\[
              (a,u,v),\qquad (a,\neg b,\neg u),\qquad (a,\neg b,\neg v).
\]
These rows force \(a=b\). Otherwise both private bits have to equal \(a\), failing the first row. When \(a=b\), there are three private fillings. At each left vertex also print
\[
               (r_i,x_i^0,x_i^1),\qquad(\neg r_i,x_i^0,x_i^1).
\]
They require the two \(x\)'s to differ, with either orientation allowed.

For \(j\in R\) and each of the sixteen functions \(\sigma:N(j)\to\{0,1\}\), make two sites \(s_{j,\sigma},t_{j,\sigma}\). Print one row for each of the four neighbors,
\[
               (x_i^{\sigma(i)},s_{j,\sigma},t_{j,\sigma}),\qquad i\in N(j).       \tag{1}
\]
Both new sites occur at all four neighbors. The four rows reuse their common pair. There are \(69n-3\) proper native rows and \(138n-6\) ordinary OR clauses. A left \(x\) occurs 34 times, a right site four times, a wire site twice, and a reference at most seven times. Each right group connects to its left vertices. The wires and paired left rows make the whole incidence graph connected.

## Projection onto actual shared sites

Keep \(x_i=x_i^0\) for every left vertex and \(s_j=s_{j,0},t_j=t_{j,0}\) from the all-zero index at every right vertex. Their exact projected solution set is
\[
       {\cal R}_G=\{(x,s,t):\operatorname{NAE}(x_i,s_j,t_j)
                                     \text{ for every } ij\in E\}.                  \tag{2}
\]
The retained rows give necessity. For extension, set \(x_i^1=1-x_i\), choose equal references and fill their wires. Set the two sites of every other right group opposite. This satisfies all the discarded rows. All retained sites have native degree at least four.

On the slice \(t_j=0\) at every right vertex, the zeros of \((x,s)\) form exactly an independent set of \(G\). In particular the all-ones \((x,s)\) and its two single-site changes at the ends of an edge are feasible. Their ternary XOR has both endpoint bits zero and fails that row. This violates a necessary closure property of every affine relation over the two-element field. [Affine Boolean relations](https://www.dmg.tuwien.ac.at/pinsker/papers/schaefer/schaefer_bodpin.pdf)

In fact \(G\) has an induced matching of size \(m\ge |E|/(2\cdot 4^2)=n/8\). Greedily retain an edge and delete every edge incident to a neighbor of either endpoint, at most \(2\cdot4^2\) deletions including the retained edge. Fix all off-matching bits of \((x,s)\) to one. Exactly \(3^m\) assignments remain. The two-coordinate projection of any affine subspace contained in this slice has at most two points on each matched edge, since a nonempty affine set has power-of-two size and one pair is forbidden. Such a subspace contains at most \(2^m\) words. Intersecting an affine space with the fixed-bit slice preserves affinity whenever the intersection is nonempty. Thus any exact union of affine spaces representing (2) needs at least \((3/2)^m\) members. Hidden literal switches preserve this lower bound.

The incidence graph contains \(G\) as a minor already among the retained clauses. Use the paths from \(x_i\) to the row for \(ij\) to \(s_j\), whose internal row vertices are distinct. On even \(h\times h\) tori, \(h\ge4\), the treewidth grows at least as \(h-1\). In a tree decomposition the union of a torus row and column meets a connected subtree of bags. Every two such crosses intersect, so the subtrees share a common bag by the Helly property for subtrees of a tree. Fewer than \(h\) vertices miss an entire row and an entire column and cannot hit every cross. This width bound applies to the retained constraint graph.

## A schedule recovered from the input

Each decision uses the original rule. An already implied opposition can be committed, and an implied equality in a clause forces opposition to its third literal in any witness. With all three pairs parity-feasible, an actual symmetry of the signed residual moving one pair certifies that opposition. A witness opposes two of the three pairs, so no two distinct pairs can both be unextendible. A signed symmetry preserves extendibility. The procedure keeps every printed row and all earlier pair pins when checking the symmetry.

1. A wire's first row has two degree-two sites. Each of those leads to its unique companion. Process the first row, then the companion containing the private site just pinned, then the other. The private swap certifies the first opposition. The next row has two equal evaluated bits and imposes the reference equality. The final row has an already opposed pair. This establishes all reference parities under the hidden switches.

2. The rows containing two degree-34 sites come in pairs on the same three sites. Process either row and then its partner, doing this for every left vertex before any right group. Interchanging \(x_i^0,x_i^1\) extends to a symmetry. For every incident \(j\), exchange the right groups labeled by \(\sigma\) and \(\sigma\oplus{\bf1}_i\), carrying both of their sites. Earlier wire or left pins are fixed. The marked row therefore allows an opposition between its reference and one \(x\). Its companion has the opposite reference literal and forces the other \(x\) to the other value. At the end every \(x\) has a known parity to the same reference component, for either outcome of every certified tie. In the uniform perfect-word law each left choice has conditional probability exactly \(1/2\). The two \(x\)'s are opposite and the exchange pairs the two outcomes.

3. Each remaining row contains one degree-34 site and two degree-four sites. Group rows by their latter pair. The first row of a fresh group has a signed swap of its right sites, which fixes all earlier pins. It commits one site opposite to the first left literal. A subsequent left input has known parity to that first input. With the same value the stored opposition already satisfies the row. With the other value the stored site and new input agree, forcing the second site opposite to both. After this first disagreement both right sites are opposite. The argument uses the original all-positive coordinates of (1). Conjugating all parities by the printed switches gives the same deductions on the input.

Native degrees distinguish the fixed third site from the two exchanged sites at every orbit step. Thus both possible moved pairs give the stated result. A final traversal of the signed parity equations yields a word satisfying every original clause. There are \(18n-1\) certified orbit choices and \(51n-2\) parity choices. The number of guesses is zero on every run of the schedule.

The actual signed exchange at a left vertex is recoverable without a labeling of \(G\) or of the hidden \(\sigma\)'s. Key each right pair by the set of its four degree-34 neighbors. Replacing one left rail by its twin exchanges two lists of equal length. Match them bijectively, including when neighborhoods repeat. The two rails' relative signs are read from their common control row. For a matched pair of groups, use any one of their three unchanged left neighbors. At both rows containing it, multiply the sign of that common literal by the sign of the right site being exchanged. The product across the two rows gives the transported site's switch. The checker verifies the resulting signed permutation on the full row and pin multisets before it commits a pair. For ordinary wire and right swaps, only two mapped sites are required. All these operations are polynomial at the stated degree bound. The reference implementation rebuilds the incidence index at most once per row and permits quadratic total time.

## What the certified steps must accomplish

A successful guess-free run with \(q\) moved-pair steps gives an exact cover of the whole native witness set by at most \(2^q\) affine spaces. To see this, consider a current pair \(P\) and a residual symmetry \(g\) moving it to \(Q\ne P\). Let \(S'\) be the surviving witnesses after committing \(P\). Every previous witness opposes \(P\) or \(Q\), so the previous witness set is exactly \(S'\cup g(S')\). Parity-only steps preserve all witnesses. At the last step the complete witness set for that branch consists of all solutions to the accumulated signed pair equations, an affine space. Inducting backward gives the cover, since every signed permutation carries affine spaces to affine spaces. Coordinate projection preserves affinity. Hence **every** guess-free run on this family that uses these certificates requires \(q\ge (n/8)\log_2(3/2)\). Certificate steps that fix all retained coordinates pointwise could never by themselves account for a nonlinear projection.

As a counting control, the full number of perfect words on the lift is
\[
             2\,3^{n-1} 2^n\, (3^2 2^{14})^n.
\]
For any fixed left orientations, all sixteen patterns of the four input bits occur once at each right vertex. Two constant patterns give three choices of the right pair, and the other fourteen give two. A perfect source word passes the registered loss test. A full positive-temperature proposal needs a law on the other words as well.

The executable takes only a JSON array of signed integer triples with `--rows`. Its controls exhaust all 65,536 assignments to a smaller two-parent printed lift. The 864 full witnesses project to exactly 10 of the 16 assignments on the four retained sites. Six scrambled tori of side 4, 6 and 8 yielded a perfect word on every one of 7,986 native rows in total. An independent evaluation of the JSON word on another six-by-six input checked all 2,478 complementary OR clauses. [Constructor and finite checks](../experiments/nonlinear_nae_clause_orbits.py)

    python3 -B experiments/nonlinear_nae_clause_orbits.py
