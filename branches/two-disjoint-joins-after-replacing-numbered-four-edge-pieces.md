# Two disjoint joins after four-port replacement

The [six closure decisions](four-edge-cuts-at-the-coupled-coloring-marker.md) still compose on the unpinned flow problem when the exterior already has free degree-four vertices. Lifting can require changing the interior of a piece that was restored earlier. The two joins in the residual question must be searched together and may use different pairings. A direct polynomial implementation covers every component of maximum degree four with at most eight odd vertices, regardless of the number of free junctions.

## Incidences and the return path

The [independent check](../experiments/check_four_port_decisions_with_free_junctions.py) solves the binary incidence equations twice. Each internal edge has one column, with its endpoints toggled. The right side toggles the terminal vertex separately for every nonzero boundary bit. This allows repeated terminal vertices. Retain an ordered pair of solutions if their union is every edge. All four specified boundary words use the nonzero letters 1 and 2. In order $1111,1122,1212,1221$ the counts are

| Shore | Counts |
| --- | --- |
| Generalized Petersen $H$ | 0, 1, 5, 6 |
| Equality $I$ | 2, 2, 0, 0 |
| Inequality $X$ | 0, 0, 2, 2 |
| One edge, two ports at each end | 0, 0, 1, 1 |
| Square with ports $0,2,1,3$ | 2, 0, 1, 1 |
| Four ends behind a bridge | 0, 0, 0, 0 |
| One free junction | 1, 1, 1, 1 |
| Two free junctions sharing two edges | 3, 3, 2, 2 |

The first six cases agree on all 36 cap decisions and all returned types. Testing all ordered pairs of the eight tables at all 24 permutations gives 1,144 positive joins in 1,536 comparisons. The decision stays the same after the first, second or both substitutions. Joining $I$ to $X$ gives zero in order and 24 after exchanging the middle positions.

At any junction a flow has an even number of incidences colored from any chosen two-letter set. Apply the functional killing the unused third color. Thus with all four ports in that set, a path from one leaf reaches another and their two-color switch preserves interior conservation, including at quartic vertices. At a constant boundary, add a second letter first. In either case exactly two port letters change and so does the type. The checker applies this to all 51 flows on the two free junctions with parallel edges. A path may have just one internal vertex at a repeated terminal. Prescribing a port value can prevent the switch.

One retained type per affirmative cap hits every affirmative pair of types. If all six caps succeed, at least three types have witnesses. Hence a missed type can always be changed to one that has a witness. In the two-type case both types necessarily occur among the witnesses. External paths can recolor a previously expanded piece since they pay for changes to each individual wire. They need not maintain an old boundary record. In the $H$ and square test the all-one flow on two free junctions switches first to $2211$. This permits inserting $H$ but fails at the square. Switching on the square side then changes **two internal edges of the restored $`H`$**, giving $1221$. Both original interiors extend, with all wire checks satisfied. The original total is 66 versus 21 after replacing both by free junctions. The distinction matters for counting even though either decision has the same sign.

## Linkage payment

For odd set $T$, complementing the two even supports gives two edge-disjoint $T$-joins and vice versa. A join decomposes into paths pairing its odd vertices, with cycles dispensable. Enumerating two pairings costs at most $`((|T|-1)!!)^2`$ for nonempty even $T$. Demand all $`|T|`$ paths simultaneously. Independent success on each half can be vacuous, for instance by taking the spokes of Petersen twice, yet this graph has no disjoint pair. On $`K_4`$ the complete count gives six ordered disjoint pairs. Each uses two different perfect matchings. Demanding the same pairing twice would therefore lose the positive instance.

The line graph reduction needs two distinct leaf edges at each odd vertex, one for each pairing. Every terminal vertex of the line graph is already used as an endpoint, so another path cannot steal its leaf. Each returned line path gives a connected edge set joining the required original endpoints. Selecting a simple original path in each set preserves disjointness. The sequence of line vertices itself need not trace a walk. On a wheel of four rim edges the sequence $10,03,02$ is such a line path between the two terminal edges at 1 and 2. Dropping $03$ allows passage through the hub. The other paths $34,14,23$ keep all their edges. No claim about a specific general linkage running time is needed in the following small-odd-set test.

## Eight odd vertices per component

Here use `solve(graph, kernel=eight_flow)`, with [the replacement code at `6c4d22d2`](../experiments/four_edge_cuts_at_the_coupled_coloring_marker.py) and [the lifting kernel at `e42064aa`](../experiments/lifting_two_disjoint_joins_through_four_port_replacements.py). The [archived cographic argument](critical-codes.md#the-graphic-and-cographic-cases) supplies related existence results. The splitting principle is classical, see [Kaiser and Raspaud, Lemma 12 on Fleischner splitting](https://iti.mff.cuni.cz/series/2006/320.pdf#page=7). We give the small-degree argument to retain all original wire identities.

A bridge bars a nowhere-zero flow by the cut equation. For each bridgeless component of maximum degree four, if all degrees are even assign one constant color. Otherwise discard loops, recording any nonzero color, and smooth degree-two vertices. For a degree-four vertex $v$ consider the three pairings of its incident half-edges. A pairing makes two edges in place of the four wires, and a flow lifts by giving each former pair its new color. At least two choices leave a connected bridgeless graph.

* If deleting $v$ leaves two components, each contains two of the four ends since the original graph was bridgeless. Use either crossing pairing. New edges come in parallel across the cut. An old bridge within one component separates its two ends, and the new route through the other component bypasses it.
* If the deletion leaves one component, the new edges cannot be bridges. An old bridge would have separated the four ends into nonempty sides. A one-against-three split is crossed by every pairing. All two-against-two splits give the same bipartition, since cuts of tree edges in the bridge tree are nested when oriented away from one port. Only the pairing internal to both sides can fail. Repeated ends are treated as distinct half-edges at the same vertex.

There are no other component counts. A loop created by smoothing again contributes zero to parity, so remove it and remember its color. Suppressing an ordinary two-valent vertex preserves connectivity and creates no bridge. Branching over the three trial pairings at a vertex requires only connectedness and bridge tests, after which one successful choice suffices.

The resulting bridgeless cubic multigraph has the original number of odd vertices. To see directly why at most eight suffice, take a least counterexample. A loop forces a bridge. A triple edge is trivial. Suppress two parallel edges and their two endpoints to one external edge, then lift by giving both former external edges its color and taking the other colors on the parallel pair. Contract a triangle if present and lift using the distinct incident colors. Both reductions preserve bridgelessness, since a surviving bridge would have been a bridge before reduction, and the new external edge in the parallel case has an alternate route. The least counterexample would therefore be simple and triangle-free.

A maximum matching in this last graph covers all vertices. Otherwise two unmatched vertices $x,y$ each have three neighbors on different matched edges by triangle-freeness and maximality. There are at most three matched edges. Different endpoints on any one of them give an augmenting path. Thus the unmatched vertices have the same three neighbors, each now saturated by its matched edge and the two unmatched neighbors. The other three endpoints would have to form a triangle. The perfect matching leaves cycles of length at least four. Two odd cycles would require at least ten vertices, and a lone odd cycle is impossible by parity. Alternating two colors finishes the proof. The code uses bounded exhaustive coloring here and reverses all recorded pairings. At ten odd vertices a bridge test alone no longer decides, as Petersen shows.

The checks include all 220 simple graph-atlas entries through seven vertices with degrees two to four, all edge parities and disjoint-join counts, a cube, Petersen, loops and parallel cables. In the earlier raw helper a single loop had collapsed under subdivision, producing a false refusal. Boundary wires in the top-level construction always joined distinct nodes, and `6c4d22d2` drops standalone loops as well. On $`K_5`$ with one $H$ and four $X$ pieces, the old two-odd-site implementation declines. The new kernel restores all 87 original edge colors at 58 vertices. This is a graph-level witness. It neither computes extension multiplicities in general nor resolves the unrestricted coupled marker.
