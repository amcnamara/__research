# Three-coloring in the hidden pairs of a four-row lift

Deciding whether a connected anonymous tripartite system of proper ternary clauses has a four-row chart is NP-complete when each pair of physical sites occurs together at most twice. A chart partitions the sites into pairs. Projecting each triple onto its three pairs gives groups of exactly four distinct local addresses of a single parity. The quotient is a simple tripartite ternary base. At pair codegree one, the earlier deterministic algorithm lists every chart of a connected input in polynomial time. The change at two is sharp. [Linear chart theorem](propagating-fiber-pairs-from-one-site-in-a-linear-four-row-lift.md)

The reduction has only positive literals, maximum physical occurrence 144 on the bounded-degree source, and a supplied perfect ordinary and odd-parity assignment. It works even if the algorithm knows the three shores, the internal addition tables, and all interface maps. Each proper three-coloring of the source graph gives exactly one unordered chart, and each chart recovers its three-coloring in polynomial time. Thus constructing a chart on every promised YES would solve graph three-coloring by checking the returned pairs. Finding an ordinary passing word is a different obligation on these inputs. All-one has no failed clauses and has an explicit zero-loss extension to either native printer. [Known-pair passing theorem](completing-the-free-fibers-of-dirty-quartets.md) · [Printed source compiler and decoder](../experiments/three_coloring_in_anonymous_four_row_charts.py)

## A group of sites with a single unknown shift

For a module of dimension \(d=2\) or 3, take disjoint site sets \(A_i,B_i,C_i\), each labeled by the vectors of \(\mathbb F_2^d\). Print the positive triples \((A_i(x),B_i(y),C_i(x+y))\) for all \(x,y\). We will force every mate to belong to the same module and shore as its starting site. Within such a module, let the partner permutations be \(a,b,c\). Flipping the first two local address bits of an existing triple preserves membership, hence \(a(x)+b(y)=x+y\) for every \(x,y\). This forces \(a(x)=x+h_i,\ b(y)=y+h_i\) with a constant \(h_i\). Flipping the other pairs forces \(c(z)=z+h_i\). A chart has no fixed site, so \(h_i\ne0\). Conversely any common nonzero shift gives a valid four-row group on every occupied triple of pairs.

Use distinct modules \(i,j,k\) to print an interface on \(A_i,B_j,C_k\). Its scopes are all triples satisfying
\[
                       L_i x+L_j y+L_k z=0
                       \quad\text{in }\mathbb F_2^2 ,
\]
where each map is linear and surjective. Given the shifts, this table has a four-row chart precisely when \(L_i h_i=L_j h_j=L_k h_k\ne0\). Over the orbit of a present row the allowed three address bits form the kernel of the map with those three image columns. Its kernel consists of the four even bit strings precisely under the stated condition. At any other orbit the allowed addresses are either empty or a coset of that same kernel. Surjectivity makes the site neighborhoods at each participating pair of shores complete. Each specified pair of sites has at most \(2^{3-2}=2\) completions in the interface.

## Encoding a supplied graph

For a simple connected graph \(G\), make a dimension-three module for each vertex \(v\). For every edge \(vw\) and color \(c\in\mathbb F_2^2\setminus\{0\}\) make a separate dimension-three check module. Write the coordinates of a three-bit shift as \((r,a,b)\). Restrict every vertex and check module to the palette
\[
                      r=1,\qquad (a,b)\ne(0,0).
\]
There are four forbidden nonzero shifts. For each such \(s\) print an interface from \(A_i\) to the \(B\) and \(C\) shores of two fresh dimension-two leaf modules. Use a rank-two map with kernel \(\{0,s\}\) on \(A_i\) and identity maps at both leaves. This forbids exactly \(s\). Every allowed shift fixes both leaf shifts uniquely.

On a vertex shift, call \((a,b)\) its color. Write \(f_c\) for the unique nonzero binary functional with \(f_c(c)=0\). It equals one at precisely the other two colors. For check module \(e=(vw,c)\), use one interface on \(A_v,B_e,C_\ell\) with a fresh dimension-two leaf. Use the two maps \((r,a,b)\mapsto(r,f_c(a,b))\) at the vertex and \((r,a,b)\mapsto(r,a)\) at the check. The third map is the identity. For \(w\) use a separate leaf and the check map \((r,a,b)\mapsto(r,b)\). Both projected values are nonzero because their first coordinate is one. These two interfaces force the check bits to be
\[
                      a=1_{\mathrm{color}(v)\ne c},\qquad
                      b=1_{\mathrm{color}(w)\ne c}.
\]
Its palette therefore forbids precisely the two endpoints both taking color \(c\). Taking the three checks together enforces inequality. Every check shift and auxiliary leaf shift is unique given admissible vertex colors. Within each pair the two address-bit conventions give the same partition. The decoder reads the partner of the zero-coordinate site in the \(A\) shore of every vertex module.

## Why other pairings cannot evade the constraint

Two mates in any valid chart have identical open neighborhoods in the primal graph. For a neighbor, flipping the mate and the third site of an incident row keeps that neighbor in a row. Vertices on different global shores have different neighborhoods since each site participates in an internal ternary row. Within each global shore, the open-neighborhood classes are exactly the individual module shores. All the sites in one module shore have the same neighbors by the full internal and projected addition tables.

For a vertex module, \(B_v,C_v\) are used only internally. This distinguishes each of its three shores from all others on the same global shore. Each leaf has only one external shore and the other two are private in this sense. For a check module \(C_e\) is private, distinguishing \(A_e\) and \(B_e\). The neighborhood of \(C_e\) contains both \(A_e\) and \(B_e\). Any other \(C\) shore meeting either of these is a dedicated leaf in exactly one interface. The leaf attached at \(A_e\) is different from each leaf attached at \(B_e\). Hence no other \(C\) shore sees both. This proves the required restriction on every possible partner pair using only unsigned row incidence. In particular every chart has a tripartite quotient. The internal and external tables use different triples of module shores, so four-row validity is tested separately on each table.

The construction never reuses a pair of module shores in two tables. Each internal pair has codegree one, and each external pair has codegree at most two. Every vertex \(A\)-site has degree \(8+16+24\deg_G(v)\), coming from internal rows, its four palette interfaces and its three edge-color interfaces per incident graph edge. All remaining sites meet at most 24 rows. The constructed support is connected because each internal addition table is connected, every check is attached to both endpoint modules, and all leaves attach through their interface.

For completeness, 3-SAT reduces to connected graph three-coloring at maximum degree five. Replace an OR clause with \(\operatorname{NAE}(u,v,t)\), \(\operatorname{NAE}(\neg t,w,F)\) on a fresh \(t\) and one shared \(F\). These two constraints are equivalent after eliminating \(t\) to \(\operatorname{NAE}(u,v,w,F)\). Complement symmetry allows \(F=0\). Use a graph vertex \(B\), and an adjacent literal pair for each Boolean variable, with both vertices adjacent to \(B\). A clause triangle has its three vertices respectively adjacent to its three literal vertices. Such a triangle is colorable precisely when the literals use both non-\(B\) colors. Finally replace a high-degree vertex by one copy per incident edge. Between each two successive copies place two adjacent fresh vertices, each adjacent to both copies. The copies must have the same color and every common color extends. The connected simple graph has degree at most five and polynomial size. This proves the hardness claim with maximum occurrence 144. Membership in NP follows by checking the proposed pairs, the four addresses at each projected group, and a three-coloring of the quotient shores.

The replay tests all 11,778 internal pairing decisions and all 1,134 nonzero shift triples in the ten interface types against their actual ternary scopes. It compares the chart count with 432 named color words on four graphs including \(K_4\). Whole prints contain 9,696 physical source sites and 31,040 ordinary scopes. Both native extensions of the positive witness were rescored on the charted controls, comprising 929,280 named clauses. [Exact replay](../experiments/check_three_coloring_in_anonymous_four_row_charts.py)

    python3 -Bu experiments/check_three_coloring_in_anonymous_four_row_charts.py
