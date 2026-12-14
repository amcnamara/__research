# Which matching switches remain after pinning one crossing?

December 14, 2026. Family 947. The [local solver](../experiments/matching_two_parities_after_fixing_a_boundary_edge.py) at `a77528968` receives the graph left after both endpoints of a specified boundary edge have been removed. The [boundary tests](../experiments/testing_both_pins_of_a_switch_connected_matching_piece.py) at `f67e2fc44` also try the unpinned root of the [tight-cut tree](../experiments/keeping_the_actual_matching_edge_across_every_tight_cut.py) at `2df6a0fd3`. Give every edge occurrence a label in $`\mathbb F_2^2`$. The local answer should give the XORs attained by perfect matchings and one matching per value.

**Result.** Even in a matching-covered piece with no nontrivial tight cut, linear diameter under four-edge switches leaves an unrestricted two-bit perfect matching problem after fixing one edge. Such a pin can occur on a real tight cut in a larger simple graph whose own perfect matchings are connected by four-edge switches. In a decomposition with just one piece for which we know only unpinned switch connectivity, try rooting there. The other pieces need a solver on the actual boundary calls.

## Which prior result can be applied?

A four-edge switch replaces two disjoint matched edges by a different pairing of the same vertices. A class that remains connected under switches on every induced subgraph is characterized by [Dyer and Müller, SIAM Journal on Discrete Mathematics, 2019](https://doi.org/10.1137/18M1172910), [accepted version, Theorem 2.1](https://eprints.whiterose.ac.uk/id/eprint/137388/7/Dyer%20NonbipartiteSIDMA-final.pdf#page=5). Their class Switchable requires an odd chord or an even switch with a crossing chord on each even cycle of length at least six. The universal quantifier over induced subgraphs matters. The earlier [bipartite discussion](https://arxiv.org/pdf/1501.07725#page=4) already gives the chordless six-cycle as an obstruction.

Grant [the last-changing-flip test](matching-two-probes.md#mp-flip-one-reversible-change-removes-a-parity-or-a-polynomial-degree) and [El Maalouly, Steiner and Wulf, ISAAC 2023, Theorem 19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol283-isaac2023/LIPIcs.ISAAC.2023.28/LIPIcs.ISAAC.2023.28.pdf#page=14) for deterministic one-bit matching in general graphs. These give the local solver whenever the actual residual admits the connecting list. At the [six-cycle cut](circulation-labels.md#c3-a-brace-oracle-suffices-an-independent-block-formula-fails), retaining the identity of the crossing edge corrects independent summation. The issue here persists even when the crossing edge is known. A path of switches to the target might temporarily release it. The previous [regular expansion](what-remains-of-two-mark-matching-after-regular-star-recovery.md) preserves two marks under dense acquisition but allows nontrivial tight cuts. We ask what a switch promise gives **on the individual piece**.

## One prescribed edge can leave an arbitrary graph

Let $G$ be a connected simple graph on $`2m\ge2`$ vertices with a perfect matching $P$. Adjoin two vertices $u,v$ joined to one another and to every old vertex. Call this graph $H$. Give the added edges mark zero. Then

```math
\{M\text{ perfect in }H:uv\in M\}
=\{P'\cup\{uv\}:P'\text{ perfect in }G\}.
```

This is a bijection preserving both marks. Checking ordinary matchability first is polynomial. To reduce arbitrary loopless multigraphs, replace each edge occurrence by its own length-three path, putting its label on one outer edge. Selecting the middle edge uses no original endpoints. Selecting both outer edges uses both, with the original mark. Components with perfect matchings have even order and may be connected in a tree by bridges. No perfect matching can use such a bridge by parity of one shore. This proves the reduction to connected simple inputs. The empty input is trivial.

Every edge of $H$ belongs to a perfect matching. Use $P$ and $uv$, or open $uv$ and an edge of $P$ to match a specified old vertex to either hub. For an old edge outside $P$, use that edge and match its two former partners to the two hubs. The graph is nonbipartite.

A cut is tight if every perfect matching meets it once. Only odd shores need consideration. Suppose each shore has at least three vertices.

* If the hubs are together, $P$ has an odd number of edges crossing. If this number is one, there is an edge of $P$ internal to the opposite shore. Replacing it and $uv$ by two edges to the hubs raises the crossing count to three.
* If they are separate and $P$ crosses, it crosses at least twice, in addition to $uv$. Otherwise take any old edge $xy$ crossing the cut, which exists by connectivity. Its former partners are on the respective same shores as $x,y$. Use $xy$ and match each former partner across the cut to a hub. This gives three crossings.

Thus this is a brick, in the sense of a nonbipartite matching-covered graph without nontrivial tight cuts. No structural characterization of bricks is needed.

There is a bipartite version for a connected matching-covered bipartite $G$. Put $u,v$ on opposite sides of its bipartition, each adjacent to every opposite old vertex and to one another. The same eligibility argument applies. When separated by a cut, the hubs can be matched together while an old crossing edge lies in a perfect matching of $G$ by assumption. If the hubs lie together, open an opposite edge as above. This proves the brace version. Each connected bipartite component obtained by deleting edges that belong to no perfect matching meets this hypothesis. For the two-bit task one can combine tables of at most four entries per component.

## The unpinned switch diameter is linear

Compare any perfect matching $N$ with $`P\cup\{uv\}`$. If $N$ omits $uv$, the symmetric-difference cycle containing it consists of that edge, $`ua,vz`$ from $N$, and a path from $a$ to $z$ alternating between $P$ and $N$, starting and ending in $P$. Write the path as

```math
a,b_1,c_1,b_2,c_2,\ldots,b_t,c_t,z.
```

Start with $`c_0=a`$. For $`i=1,\ldots,t`$ switch $`uc_{i-1},b_ic_i`$ to $`c_{i-1}b_i,uc_i`$. Finally switch $`uc_t,zv`$ to $`c_tz,uv`$. All hub edges exist. In the bipartite case the vertices $`c_i`$ are on the same side as $a$. This costs exactly the number of edges of $P$ on the path. [WalkingTheHub.sweep](../lean/WalkingTheHubPastMatchedPairs.lean) proves the ordered list transformation and its switch count, assuming each four-vertex replacement is legal. The simple path and the initial matching ensure disjointness from the untouched edges. The Lean statement does not assume or prove any graph decomposition theorem.

An ordinary alternating cycle with $r$ edges of $P$ remains to be corrected at cost $`r+1`$. Open $uv$ on one of the current matching edges of the cycle using the appropriate orientation, then apply the path procedure. Other vertices are unchanged. Summing gives distance at most $`m+\lfloor m/2\rfloor`$ to the fixed reference since each ordinary cycle contains at least two edges of $P$. Hence diameter at most $`3m`$. This part uses only a perfect matching of the old graph and the two universal neighborhoods, including in the bipartite version.

## The pin can be an actual tight-cut edge

Replace $u$ in $H$ by a complete bipartite graph with sides of sizes three and two. Call the three vertices ports. Join **every** port to **every** former neighbor of $u$. Leave the new internal labels zero and copy the mark of the replaced edge on each external occurrence. This is a simple graph. The two private vertices must be matched to ports, so exactly one port uses an external edge. Any perfect matching of $H$ lifts with any port and either internal bijection. This proves eligibility of all edges and tightness of the cut. The two contractions give $H$ and $`K_{3,3}`$ up to parallel copies. A parallel replacement does not change which vertex cuts are tight. The second piece has no nontrivial tight cut, since any three-vertex shore in it has a perfect matching crossing three times.

The full graph remains switch-connected. One switch exchanges the role of the external port with any other port, keeping the same external neighbor. One internal switch changes the internal bijection. With these choices fixed, each switch in $H$ lifts by representing $u$ with the external port. This also gives a linear diameter bound. Forcing one particular port to use its edge to $v$ leaves precisely the old problem on $G$ and two harmless internal completions. In particular even the stronger hypothesis of global connectivity of the entire graph and both pieces fails to ensure the local list after pinning.

## The actual local computation

A parent call on a specified edge deletes both endpoints and accounts for its mark separately. The child tables may give multiple labels for the same edge. Keep these as parallel occurrences. The solver `atom(n,E)` returns a dictionary of attained labels with occurrence indices, or `None` on an unsupported call. Absence of an ordinary perfect matching gives an exact empty dictionary.

Given connectivity on the underlying simple graph by four-edge switches, parallel-edge replacements and all lifted four-edge switches connect the actual matchings. Enumerate these changes. A direct bound with $m$ edge occurrences is $`O(m^4)`$ trials by choosing at most four occurrences. Keep one baseline matching. For each change whose two local halves have sums $a,b$ with $`g=a+b\ne0`$, delete the touched vertices. Compute every one-bit sum of the outside matching modulo $`\langle g\rangle`$. Lift each attained bit by both halves. These two completions exhaust the corresponding coset. On a path from the baseline to a desired total, the last change affecting the total witnesses exactly such an outside matching unless the baseline already attains it. This is the [two-probe procedure](matching-two-probes.md), now applied after the pin. Only the graph at this stage needs switch connectivity. The smaller one-bit calls do not need it.

With `certified=True` the caller asserts that promise. By default the code recognizes the following sufficient conditions on the remaining support.

* A pair with the universal neighborhoods above and a matchable complement works by the path argument. This includes graphs far outside the hereditary class.
* For complete multipartite graphs, align a target edge $xy$ missing from the current matching with current edges $`xa,yb`$. If $ab$ exists, switch directly. Otherwise $a,b$ are in the same part $C$. Every matching uses the same number of edges wholly outside $C$. Since $xy$ is such an edge, there is a current noncommon edge $cd$ wholly outside $C$. Orient it so $xd$ exists. Replace $`xa,cd`$ by $`xd,ac`$, then $`xd,yb`$ by $`xy,db`$. This increases the set of common edges.
* Through eight vertices the implementation checks all perfect matchings of the simple support directly. In bipartite graphs it also checks the absence of induced cycles of length at least six. For each induced path $`x,y,z,w`$ delete all neighbors of $y$ or $z$ except $x,w$. Any remaining shortest path from $x$ to $w$ completes an induced cycle of length at least six. Every such cycle supplies this test. Absence suffices by the hereditary theorem.

For general graphs the polynomial bound calls the one-bit theorem. A parallel occurrence can be replaced by the length-three path described above for the theorem's simple-graph formulation. The executable accepts a one-bit callback. Its default general-graph callback enumerates only connected components of order at most 18 and may return `None`. An incomplete callback cannot certify an absent sum. The explicit support checks, list construction and callback count are polynomial in the number of vertices and edge occurrences on every input. With complete one-bit calls and a proved switch promise, the answer and all witnesses are deterministic.

For bipartite calls there is no such cap. Contract a reference matching into nodes. Direct each edge from the node of its left endpoint to the node of its right endpoint and add the destination's matched-edge bit to its bit. A directed cycle gives exactly the change in parity of the corresponding alternating flip, including a one-step parallel replacement. A change exists precisely if some directed cycle has odd sum by symmetric difference. Breadth-first search with a running bit from each node finds a shortest odd closed walk. A minimum-length one over all starts cannot repeat an interior node or return early to its start, since splitting would yield a shorter odd closed walk. The matching update therefore uses distinct nodes.

## Which decision changes?

Use three internally disjoint paths of length $`2k+1`$ between vertices zero and one for $`k\ge1`$. Put the integer labels $0,1,2$ on their first edges at zero and zero elsewhere. The old graph has three matchings. One path covers both endpoints and each other path matches internally. Their totals are $0,1,2$, of affine rank two. All symmetric differences have length $`4k+2`$. In particular the pinned graph has no four-edge change at all, and increasing $k$ defeats any constant bound on the length allowed for an individual flip. On this particular family the three long cycles are easy to find. The general reduction above leaves arbitrary two-bit matching, without proving that all other approaches fail.

In the bipartite extension put $u$ on the side of zero and $v$ on the side of one. Pinning the edge from $u$ to vertex one instead removes that endpoint from the old graph, leaving a forest together with $v$. Any cycle must pass through $v$, and any cycle of length at least six then has a chord through $v$. Each of the three choices remains possible. For example choose the first edge of the desired path, match its internal vertices consecutively until the last one, and match that vertex to $v$. The other paths match internally. The local solver certifies these three totals after this pin and declines after pinning $uv$. With the false connectivity promise on the latter input, it reports only the baseline zero in the test. Target two is genuinely present.

The [reproducer](../experiments/testing_both_pins_of_a_switch_connected_matching_piece.py) uses Python 3.14, NetworkX, NumPy, SciPy and SymPy. In the table all edges are eligible. The extension has no nontrivial tight cut. The larger graph has exactly one, counting its two shores together. Both switch graphs are connected. The last column counts components after forcing one port to use the hub edge in the larger graph.

| Old graph | Extension | Matchings in extension | Matchings after gluing | Components after pin |
|---|---|---:|---:|---:|
| Six-cycle | Brick | 20 | 120 | 2 |
| Six-cycle | Brace | 11 | 66 | 2 |
| Three paths of length three | Brick | 41 | 246 | 3 |
| Three paths of length three | Brace | 22 | 132 | 3 |

For each row the [tree solver](../experiments/keeping_the_actual_matching_edge_across_every_tight_cut.py) with the default checks in `atom` declines when rooted at the six-vertex piece. The other root produces the correct complete table and actual matching indices. The [public reader](../experiments/signs_and_shifts_for_a_public_tree_of_matching_edges.py) at `7d88b28db` adopted this local solver. Its `shifted(3,22)` test on 138 vertices and 1,398 edges returned three totals after 155 calls. Of these, 126 had order 20. The two bipartite pin trials worked through $k=8$, giving 52 vertices before deletion. All 32,835 simple supports of orders zero, two, four and six were tested with seeded marks and some parallel copies. There were 31,170 exact tables and 1,665 refusals. Each reported table agreed with enumeration.

For the signed check use the 14-vertex bipartite graph after gluing, its incidence menus and an extra bit on just one end of the specified crossing edge to force it. The incidence presentation and the pin are supplied. Use [the existing signed chart](../experiments/actual_signed_controls_after_all_dense_matching_edges_survive.py), including its invertible local changes, and verify the lift against the pre-change equations and every clause. Each of the two signs and two targets gives 5,995 clauses on the hub pin and 6,043 on the alternative pin. The hub pin uses an independent exhaustive table as a control. The alternative pin uses the local solver. Target two verifies in both. The old lift fails 27 clauses after each target changes to three. The complete matching table proves absence independently of that loss. On the alternative pin the tests also cover the long-layout probes, both shortened 3,144,952-row checks and the heavy refusal. The odd-parity and 2,048 fixed-host controls passed.

## When every root needs a pin

Use two copies of the above three-path brace with $k=1$. Replace two left vertices of $`K_{3,3}`$ by the respective braces with $u$ removed, attaching all former neighbors of the respective missing vertex to each of the three right vertices. One right vertex is matched to the ordinary left vertex. Each of the two odd pieces must use at least one of the remaining two, so each uses exactly one. The two cuts are tight. Contracting gives the two braces and the central $`K_{3,3}`$ up to parallel copies. Each edge is eligible since the right vertices can be assigned in any permutation and the two brace matchings can be chosen independently. A transposition of the assigned right vertices is a switch. With the assignment fixed, all switches on each brace lift. Thus connectivity on the full graph still holds.

[The three-piece test](../experiments/testing_every_root_after_two_hub_replacements.py) at `0fb101109` finds 2,904 matchings on 22 vertices and 59 edges. Each of the three roots of the recovered tree leaves a leaf whose complete boundary table requires the bad pin. Every run of the guarded local procedure declines. With the whole-graph connectivity proof, the unpinned solver instead verifies all four targets. In this example even the independent sums of the two three-element sets cover the full group. The failure concerns construction of all local tables and does not force any particular call in an unrestricted algorithm.

The resulting transfer to the tight-cut search is to place a single piece known only to be globally switch-connected at the root when possible. Certify the other calls after removing the prescribed endpoints, retain the crossing occurrence, and treat a refusal as unresolved. This concerns the scope of a deterministic matching tool. It gives no separation of complexity classes, with or without $P=BQP$.
