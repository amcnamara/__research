# When a dense choice sum can change both marks

December 14, 2026. Family 947. In each finite menu $`M_i`$ choose one binary vector so their XOR equals a given $y$. First reject empty menus. The input size counts all entries and their bit lengths. In one application only, a plane is given for taking the graphic quotient. None of the procedures here finds that plane.

* For triangles on a projected graph with minimum cut at least seven and two extra binary coordinates, there is a deterministic polynomial algorithm for one choice or exact exclusion **without knowing the projection**. Unless a single menu carries both extra dimensions by itself, every target in the translated difference span is attained. More generally constant menu size and sufficiently large cuts allow logarithmically many hidden coordinates.
* A different construction in [the dense controls](../experiments/dense_marked_choices_on_long_alternating_routes.py) at `0c4aef0fa` grows the sizes of the menus. A projected incidence sum can admit exactly three marks on this family even with highly connected projections. With the plane supplied, ordinary matching suffices on the indicated trials. This uses tight cuts and a direct check of the remaining labels.

## A basis with different menus

Put one element $`(i,a,b)`$ in the ground set for each unordered pair of different entries of menu $i$. Its vectors in two binary matroids are the unit at $i$ and the difference $`a+b`$. Use ordinary [Edmonds matroid intersection](https://doi.org/10.1016/S0167-5060(08)70817-3) to choose a maximum common independent set $I$. The [shortest path updates](https://page.math.tu-berlin.de/~felsner/Lehre/SemMatS/Literatur/Schrijver-41%3AMatIntersection.pdf#page=7), Theorems 41.2 and 41.3, are implemented by `common` at [the independent factor selection](../experiments/selecting_two_independent_families_of_hidden_triple_factors.py) in `df9dc63eb`. Write $V$ for the span of **all** differences, $`r=\dim V`$ and $`V_{-J}`$ for the span after deleting a set $J$ of whole menus. Define

```math
\delta(J)=r-\dim V_{-J}.
```

The partial transversal formula is

```math
r-|I|=\max_J\{\delta(J)-|J|\}.
```

For clarity, any selection can contribute at most one element per deleted menu and at most $`\dim V_{-J}`$ from the others. To see equality in the actual implementation, start with all unrepresented menus and close under the following step. Express every difference of a reached menu in the basis of $I$ and reach each represented menu whose selected element occurs. Such expressions always exist. In the exchange graph all elements of an unrepresented menu can start an augmentation. From a reachable unselected element one can reach every selected element in its fundamental circuit, then every unselected option from that selected menu by a partition exchange. An expression that failed to exist would finish an augmenting path. The selected element's own expression needs no new menu.

Take $J$ to be the unreached menus. Each has one selected element. The remaining selected elements span $`V_{-J}`$ by closure. This proves equality and constructs a maximizing set. When the full span is already reached, take $`J=\varnothing`$.

Fix an origin in every menu, using the first of the selected pair in each represented menu outside $J$. Subtract their XOR from the target, and similarly translate each menu by its own origin. Reject a translated target outside $V$. For $J$, accumulate attainable sums in $`V/V_{-J}`$ one menu at a time with a stored choice per sum. The target coset must be present. If so, subtract its recorded tuple, solve on the basis from the other menus, and use the second element of each selected pair with coefficient one. Unselected menus outside $J$ use their origins. This constructs the original tuple and is exact in both directions.

The [procedure](../experiments/spanning_dense_menu_differences_before_finding_the_projection.py) at `20cc0930b` stores at most $`2^{\delta(J)}`$ sums at any stage. It uses only polynomial work beyond this factor. On an off-promise input a fixed polynomial cap gives a decline on overflow. The default is the larger of four and the total number of entries. The general logarithmic result below can use a larger fixed polynomial.

**Prior comparison.** The [maximum deficiency core](affine-offsets.md#ao-core-a-polynomial-description-of-all-possible-bad-offsets-at-deficiency-one) already extends solutions by independent representatives. The [three-cut test](forced-triples-and-sparse-choice-paths-on-a-parity-quotient.md) already uses simultaneous linear selection to satisfy product rows on a compressed cube. Here one needs a basis of the sum space, and may leave many menus unused. Under the alternative terms hypergraphic rank, rainbow spanning tree and packing disjoint hypertrees, [How to see the forest despite the trees, 2026, Theorems 3.2 and 3.3](https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/jlms.70668) gives Whiteley's partition rank formula and the Frank–Király–Kriesell packing criterion. For menus of unit choices minus a common shift, treat the supports as hyperedges. With no marks the rank of their difference space is the number of vertices less the number of connected components. The partial transversal formula then gives exactly the hypergraphic rank. For a partition one may delete every crossing menu, and conversely use the partition left by any deletion. Disjoint spanning hypertrees can reserve ordinary incidence corrections. Neither partition formula controls the extra mark rank of the **actual lifted differences**. Moving all marks onto one menu below preserves every projected partition and changes the answer.

## Charge lost rank to projected cuts

Suppose some linear projection on $V$ loses at most $h$ dimensions. The distinct nonzero projected differences admit an injective linear representation by simple graph incidence columns. Each menu contributes at most $B$ distinct such edges. Every nonempty proper vertex cut in a nontrivial connected component has at least $`\lambda`$ edges within that component. The algorithm requires none of this data.

For the maximizing $J$ put $`t=|J|`$. Let $s$ be the rank lost by the projected span upon deleting $J$. Rank and nullity give $`\delta(J)\le s+h`$. If $`s\gt0`$, split each affected original component into the components remaining after the deletion, including isolated vertices. Rank loss counts the total increase in component count. At least $`s+1`$ resulting parts have a nontrivial cut in their original component. Every edge crossing the partition was deleted and contributes twice to the cut count. Thus

```math
2Bt\ge\lambda(s+1).
```

For two marks and $`\lambda\gt2B`$, this forces $`t\ge s+2`$ whenever $`s\gt0`$. If the common independent set is short of $r$, then $`\delta(J)\gt t`$. Necessarily $`s=0,\ t=1,\ \delta(J)=2`$. So only the image of one menu needs testing in a two-dimensional quotient. The test covers three-entry menus at $`\lambda\ge7`$ since $`B\le3`$. It also works under a direct partition condition that every deletion costing $s$ positive projected dimensions uses at least $`s+2`$ slots.

More generally, fix $`\gamma\lt1`$ with $`2B\le\gamma\lambda`$. At a positive deficiency,

```math
t\lt\delta(J)\le s+h\le\gamma t+h,\qquad
\delta(J)\le\frac{h}{1-\gamma}.
```

This gives polynomial time including a witness at $`h=O(\log N)`$ for input size $N$ and fixed constants in the promises. For example, at menu size at most three and cut at least seven one may use a cap of $`2^{7h}`$. No selection of independent changing cycles or explicit incidence drawing is necessary. Graph minimum **degree** alone would not imply the cut estimate.

## What to do on large menus with the plane given

The second procedure takes a two-dimensional kernel $K$ in the input coordinates. Use [graphic recognition](which-graphic-menu-differences-allow-an-actual-choice.md) on projected differences. Check that each menu has at least three distinct projected entries with no collisions. Translate it by one entry. If all its nonzero projected edges have a common center, identify the base entry with that unit and the others with the opposite units. Check that every used unit occurs exactly twice. Otherwise decline this procedure.

Build a matching graph with one vertex per menu. At a unit with two occurrences, join their two menu vertices, recording the two actual entries as endpoint labels. Compute the unit demands by applying the incidence map to the adjusted target and adding the unit of each chosen base. At an odd unit subdivide the edge by one new vertex with zero labels there, keeping each old endpoint label on its half. At even demand both entries are chosen or neither. At odd demand exactly one is chosen. Thus perfect matchings give exactly the projected choices with this demand. Weight each edge by the XOR of its two endpoint labels **before projection**. The total weight of a matching is exactly the tuple sum, so all possible totals differ by elements of $K$.

A cut is tight if every perfect matching uses exactly one of its edges. Use the singleton cuts and the following explicitly verified cuts. Group vertices with identical open neighborhoods. In a loopless graph such a class $U$ is independent. If its common neighborhood $S$ has $`|S|=|U|+1`$, the cut of $`U\cup S`$ is tight. Matching $U$ consumes all but one vertex of $S$, so the remaining vertex must match outside. Compare the [tight-cut discussion for exact matching](circulation-labels.md) and [Lu and Dong, May 2026, Theorem 1.1 and the preceding definitions](https://arxiv.org/pdf/2605.25695v1#page=2). The latter discusses the structure of tight cuts in matching-covered graphs. The elementary test here does not require every edge to occur in a perfect matching.

Try sets of at most a fixed number of the listed cuts, two in [the implementation](../experiments/choosing_both_marks_after_conditioning_on_a_tight_cut.py) at `deeb4e136`. Delete the union of their crossing edges and seek vertex potentials $`\pi_u`$ satisfying

```math
w_{uv}=\pi_u+\pi_v
```

on the remaining edges. Set one root to zero in each component and propagate, checking all edges. On success, guess the one edge used in each cut. Keep only consistent guesses. Let $F$ be the set of guessed edges, counting any shared edge once. Reject a guess if an edge of $F$ is forbidden by another cut. Delete all other edges on the cuts and test ordinary perfect matching. Tightness forces the guessed edges in every surviving matching. The total has the fixed value

```math
\sum_u\pi_u+\sum_{uv\in F}(w_{uv}+\pi_u+\pi_v).
```

One ordinary matching per guess suffices, and after witnessing a total further guesses giving that total may be skipped. Record the actual endpoints for back substitution. Failure to find such a cut family is inconclusive. This is a deterministic polynomial test with a fixed cap on the number of cuts, including when the individual cuts have unbounded size.

### Application to the supplied projection of the expanded routes

The generating graph in `simple(L,t)` has a cubic base with two distinguished vertices joined by three routes. Each route is a chain of $L$ copies of a complete four-vertex graph missing the edge between its two ports. Each old vertex is expanded to a complete bipartite graph with $`d=3t`$ ports and $`d-1`$ internal vertices. Each port has one external partner. The $t$ distinct external edges replacing an old edge use different ports at each end. The first connectors of the three routes have marks $`p,q,0`$ at the starting end. Every incidence at every vertex is a possible choice.

Use the actual plane and projected target zero, with arbitrary translations of menus and an invertible linear change of syndrome coordinates and corresponding target change allowed. The incidence construction recovers this same expanded graph up to permutation for $`t\ge2,\ L\ge1`$. Indeed it is simple. A cut splitting a bipartite block costs at least $`d-1`$ internal edges. To see this, if vertices on one shore occur on both sides, every vertex of the opposite shore sees a crossing edge. A cut between whole blocks costs at least $`2t`$ because the cubic base is bridgeless. Hence deleting any two edges preserves connectivity. The projected graph of differences is its line graph and stays connected after deletion of any two vertices.

Here is the needed labelled uniqueness argument. A vertex star in this line graph is a minimal nonzero row support, since deleting that vertex leaves a connected graph. The columns outside that star have connected cycle matroid, since the graph left after deletion remains connected on losing any further vertex. In any other simple labelled realization, after isolated vertices are dropped, the whole graph is connected by the same matroid argument. The star support must still be a bond. If both shores contained edges, the remaining matroid would split between them. Thus it is still a vertex star. There are exactly as many vertices in either realization by rank, so the labels are preserved up to renaming. Every local menu identifies the corresponding incident edges.

The class of internal vertices of the starting block supplies a tight cut as above. Every charged edge crosses that cut. On deleting it the original remaining edge sums vanish. Arbitrary shifts of the input menus add vertex potentials and a common linear change preserves the equations. A single cut therefore suffices. Contracting the blocks for the proof, each uses exactly one external edge in a perfect matching. Each unexpanded route has the same selected status on its two end connectors, by parity through each four-vertex piece. Both statuses extend, by matching the two nonports or by using a perfect matching of the piece. Hence any of the three routes can be selected, and precisely the marks $`0,p,q`$ occur before translations. High cut size does not by itself make every mark feasible.

For `complete_even(n)`, the complete graph at even $`n\ge6`$ has $p$ on edges 01 and 23 and $q$ on 02 and 13. The singleton cuts of vertices 0 and 3 work with the actual plane. Every edge of one nonzero mark meets every edge of the other, forbidding their simultaneous use. A single edge of either mark can be completed by matching the two remaining vertices among the first four to two outside vertices, and zero is possible by using 03 and 12. For other planes returned by recognition the test must be run again on their actual demands.

## Measurements and transfer

Use [the tests](../experiments/testing_recovered_marks_on_dense_triangles_and_tight_cuts.py) and [the arithmetic lemmas](../lean/DenseMenuRankLoss.lean) at `ac97313d9`. Set `CMR_GRAPHIC` to `cmr-graphic` at `0c42a44deb8262a1f2a400add5d6be80e90eda3c` following [the build notes](which-graphic-menu-differences-allow-an-actual-choice.md#reproduction-and-scope).

```sh
(cd lean && lean --trust=0 -DwarningAsError=true DenseMenuRankLoss.lean)
OPENBLAS_NUM_THREADS=1 uv run --no-project --with networkx --with sympy --with numpy --with scipy python -B experiments/testing_recovered_marks_on_dense_triangles_and_tight_cuts.py
```

On seven vertices use the ordered Fano triples 012, 034, 056, 135, 146, 236, 245 and lift patterns 030, 012, 010, 020, 000, 000, 000, with mark 3 denoting $`p+q`$. This is a failure of full independent selection only. Seven representatives fall short of rank eight. With a table cap of 256 every odd incidence target with every mark had a witness, confirmed by all $`3^7`$ choices. The 256 totals had between four and thirteen realizations each.

On the affine plane over seven elements repeat that construction on each of the 56 ordered lines of the [receiver's generator](../experiments/dense_marked_choices_on_long_alternating_routes.py). The 392 menus yield 1,176 differences of rank 50 and 50 independent representatives from different slots. Thus every even incidence target with all four marks succeeds. Removing all marks except two independent ones on the first triangle preserves projected rank 48 and total rank 50. The largest selection now has size 49. The quotient on the first menu gives exactly three attainable marks. Concentrating two new bits on each of two, three or four different menus gave quotient sizes 9, 27 and 81, checked on every bit pattern.

The triangle version of the routes replaces each base vertex by a three-clique with a menu on its three units. Across an oriented base edge of mark $c$, use for each pair of indices $`j,k`$ the menu of the units at $`j,j+1`$ cyclically in the first clique and the unit at $k$ in the second clique shifted by $c$. The simple projection has minimum cut at least nine. Splitting one clique already cuts two internal edges and at least three edges to each neighbor. A cut between whole cliques crosses an entire join. With one or three diamonds per route the 203 and 551 menus gave full independent sets of sizes 43 and 115. All four marks were checked at a common reachable incidence target after mixing. For odd slot count one cannot use the all-zero incidence target. An additional 10,240 comparisons against literal enumeration of small menus passed.

On the large-menu input `simple(1,3)` with 238 menus and 8,568 differences, one nine-edge cut sufficed. Both before and after translating and mixing it gave exactly three totals. The same conclusion held on `simple(1,2)` and `parallel(2,3)`. With the [acquired projection](../experiments/listing_dense_vertex_rows_by_packing_public_columns.py) of the unprinted complete examples the target with both bits set instead left just **one** attainable total in its projected class, different from the requested total.

All four mark targets ran on both signs of three original prints. For the seven triples the incidence target was the unit at vertex 0. For the complete examples it was zero in generating coordinates. They had respectively 3,076, 18,487 and 142,365 clauses per trial. The signed complete examples used the detector on the recovered public menus. On six vertices the mark-3 trial gave a one-element list. On eight vertices both signs gave three totals. The first sign required 189188820 and gave 38202100, 306604788, 457591508. Thus failure on that projected fiber needs a joint test even when checking the same target without mixing gave a single total. Both signs excluded the requested value. Every positive tuple passed the full inversion and signed clause tests. The Fano trial also used both original layout probes. Separately, the two 3,144,952-row shortened checks gave 270336 with 306240 and 306242. The heavy partner declined. The odd parity and 2,048 fixed-host controls passed.

The Lean file checks the loss inequalities given the cut count and the count giving one crossing. The matroid, graph and lifting arguments here remain mathematical proofs. The owner of the dense projection search used the independent selection to bypass projection on the triangle family and accepted the tight cuts after projection on the specified large menus. A general dense realization need not have any of those cut certificates. The [two-mark obstruction at degree four](when-both-matching-parities-survive-every-local-period.md) and the broader witness question remain.
