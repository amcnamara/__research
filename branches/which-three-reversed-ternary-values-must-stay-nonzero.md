# Which three reversed ternary values must stay nonzero

A single rare literal in a 720-clause print forces **all three** unavoidable reversals to carry the same nonzero deviation. This remains compulsory after attaching a growing switch network. The network permits both orders of the two outgoing values. The least number of active links between switches depends on the order. A different 720-clause print shows why testing only the first minimum switching gives a wrong diagnosis.

[Signed reader](../experiments/reading_three_unavoidable_reversals_on_a_ternary_chart.py) · [Core and both routing orders](../experiments/routing_an_unavoidable_equal_triple_through_switches.py) · [Original trials](../experiments/checking_all_minimum_triples_on_the_original_signs.py) · [Lean lemmas](../lean/ThreeOppositeTernaryReadings.lean)

## A simultaneous test

Recover a [faithful square chart](one-ternary-equation-per-square-in-a-signed-cover.md) from signed clauses using [vertex partitions and frames](when-two-square-partitions-give-different-ternary-choices.md). A rare literal requests one colour on an indexed exterior arc. Find a simultaneous centre by imposing both local equalities everywhere. Subtract it, leaving the following test over $`\mathbb F_3`$ at each vertex, in arrival, arrival, departure, departure order.

```math
x+y=z+t,\qquad x=y\quad\text{or}\quad z=t.
```

Here a negative link delivers the negative of its departure reading. Switching a vertex reverses all four local trits and toggles the signs at its incidences. This preserves both the equations and the set of arcs with value zero. As in the [two-link comparison](when-two-ternary-reversals-must-both-move.md), [Brewer Castano, McDonald and Nurse, preprint Theorem 2](https://arxiv.org/pdf/2306.04151v1#page=2) allows larger groups, of order at least six except seven. A nowhere-zero signed flow theorem would also have to account for the local alternative. The other links here can vanish.

Work on a connected chart of frustration three, meaning the least number of negative links under switching is three. In a fundamental cycle basis take the binary column of each indexed edge. The XOR for the current negative set identifies the full switching class. Equality of XORs suffices by eliminating the difference on the tree then checking each chord on its fundamental cycle. Rule out sets of size zero, one or two first. Look up each pair's required third column in a dictionary, retaining repeated columns. This enumerates all minimum triples in polynomial time and yields their switches by tree propagation.

For any such triple $`(g,h,k)`$, summing conservation cancels all other links and gives

```math
Y_g+Y_h+Y_k=0
```

for departure readings $Y$. Either these values are all equal or they are all distinct. Let $U$ be the union of the minimum triples. In any one representative, a fixed word has equal nonzero values on the negative triple in **every** minimum representative exactly when all of $U$ is nonzero. The values may change sign on changing representative. This test charges the union once.

If $`Y_k=0`$, exchange the two incoming positions of $g,h$ and make all signs positive. The arrivals are unchanged. A positive solution $X$ on the rejoined chart yields a signed one by $`Y_j=X_j-X_k`$ exactly under the first equation below. The second prescribes $`Y_e=v`$.

```math
X_g+X_h+X_k=0,\qquad X_e-X_k=v .
```

This includes all-zero triples. The other branch with equal nonzero readings cannot be handled by just trying more choices of $k$ if the union test succeeds on every hit.

For one explicit exact algorithm order the vertices and keep the readings on the exposed links of each prefix. One additional bit records whether every link of $U$ seen so far has been nonzero. Merge states with equal keys, adding their counts and retaining any representative word of each type. The local test has fifteen rows, so induction on prefixes proves exactness, including the two final counts under the requested literal. Prefer a word with a zero on $U$ and exhibit the corresponding switching when possible. With maximum boundary size $w$ the cost is $`3^w`$ times polynomial overhead, including counts and lifting. The default greedy order declines above ten. A terminal empty table proves absence. A decline leaves feasibility open. The counts are of exterior readings, without multiplying by possible interior lifts or choices of unused SAT sites.

## Two small controls

Number departures at vertex $i$ by $`2i,2i+1`$. The arrival list gives the two incoming arc names at each successive vertex. Use the following list with negative links $`4,6,8`$.

```math
(12,15,\ 10,13,\ 14,1,\ 2,5,\ 0,3,\ 6,9,\ 4,7,\ 8,11).
```

The simple eight-vertex graph has only trivial four-edge cuts. Over all 256 vertex switchings the displayed negative set is the only one of size at most three. A direct recursion tries the fifteen states at a vertex, retaining those agreeing on every previously assigned departure value after sign conversion. There are 21 complete words. Requiring $`Y_6=1`$ leaves exactly

```math
(0,0,0,0,1,2,1,1,1,2,0,1,0,0,0,0).
```

Both original requests `321` and `-28` at seeds 37 and 38 give this decision. The older opposite-pair, small-table, basis and cubic-probe routines also find words. The new observation concerns the indispensable branch. In contrast, adding a third reversal to the previously crossed pairs `3,4` on `MISS` and `22,5` on `CASE` gives 14 and 24 minimum classes respectively. In each class every arc can be made nonzero while leaving a zero somewhere on the union. Scaling gives either nonzero target. The direct recursion can stop as soon as every arc has such a witness.


For the second 720-clause control put arcs of steps two and one, in that order, on the directed cycle of length eight. Reverse `0,1,2` and request value one on arc zero. In both signings the first minimum triple of the recovered chart has values $`(1,1,1)`$ on the returned word. Another minimum triple of the **same word** has a zero and the two opposite values. There are four minimum triples with union of size nine. Both successful words have a zero somewhere on this union. At length seven the genuine requests `316` and `-138` have no word. Across the tested lengths

```math
7,8,10,11,13,31,32,50,127,128
```

the table gives zero words for length one modulo three and two for length two modulo three, all at width six. This finite check is separate from the proof cost of the unsplit problem. On any length at least seven the cyclic order keeps just six links across a prefix cut, at most one per unit of step at either end. The greedy order in the code also stays within six. Its first two vertices are neighbours, then a vertex with two visited neighbours completes a consecutive triple. From a longer interval with at least four positions left, only the adjacent positions have two visited neighbours. In a final gap of three, every pair is connected by a step of one or two. Any two vertices left after the next choice therefore have boundary six.

The [separated-head construction](generating-the-ternary-circulation-space-after-permuting-distant-heads.md) gives the complementary shortcut on a different growing family. On a rejoined positive chart choose two legal generators sharing at least one local equality at each vertex. Then their linear combinations are legal. Independence on the two displayed tests suffices. My replay of `18c756616` with `d1e213f8d` found distinct-tail hits after the width-ten table declined on both signs at 4,050, 6,480 and 36,450 clauses. The 6,480 requests are `-3358` and `1993`. A full span without compatibility would not justify taking the combination.

## Preserving the compulsory branch while routing

Use the first eight-vertex control. At vertex five cut both outgoing arcs `10,11`. Take an even $`d\ge4`$ and a directed torus of $`d\times d`$ switches, each sending east and south. Cut the two east arcs from column zero to column one at rows zero and $`d/2`$. Feed the two new inputs from vertex five and send the two new outputs to the old destinations in the corresponding rows. Replace each switch by the positive five-square wheel of [the switch calculation](one-late-colour-on-a-satisfiable-switch-prefix.md). Its exact relation preserves the unordered input pair, allowing both output orders.

The old two arcs have edge-disjoint paths in the expansion. Follow each corresponding row and use internal paths in separate wheels. Restrict any vertex switching to the old vertices. Each old link negative under that restriction requires at least one negative along its replacement path. The paths including all untouched links are pairwise edge-disjoint. Thus the minimum stays three. At equality the restricted triple must be the unique old one, and its three links are untouched. No negative can move to the torus.

Every legal full word sends the same multiset into and out of the inserted network, by summing the multiplicities of each colour over the wheels. Give the two original departures at vertex five the values that reach the corresponding old destinations. This preserves its local alternative and the request at arc six. The resulting old word must be the unique displayed one. Therefore all three negative deviations stay equal and nonzero. The interface uses zero and one in this frame.

Conversely, try each order of the two input readings, keeping the values at the old destinations fixed. With the four terminal links pinned, close the outside ends at a dummy vertex. Use the established unit-capacity circulation for the nonzero colour, with the other arcs carrying zero. A third colour in any completion could be merged with zero. The returned switch states are lifted by their local tables. If no order were specified, even arbitrary local pairings would suffice, routing backwards from the prescribed outputs to some ordering at the common sender. This argument also explains why a fixed exterior representative suffices for the reader when the two inputs share a sender and neither is the requested arc. The reversed drawing uses the same argument with directions reversed.

The input order affects the minimum number of **nonzero links between switches**. Starting at the nonzero input, a path carrying that colour must reach the nonzero exit. Indeed one can pair incidences of equal colour through each switch, and an open trail entering from the exterior cannot repeat a paired link. Its east step count is at least $`d-1`$ to reach column zero from column one. Changing row requires at least $`d/2`$ south steps. The respective minima

```math
d-1,\qquad d-1+d/2
```

are attained by moving south at column one if necessary and then east. Only that trail is needed. These are effective link counts, excluding the insides of the wheels. Both orders permit the same original request.

## What the original input supplies

The recovered incidence graph on squares is simple in the construction. A competing square using a link between cells would need two links between the same cells, since every vertex has only one external link. Thus the original square partition is recovered. Locate a wheel by a vertex with four neighbours forming a four-cycle and verify its full table on the actual incidences. Every rim vertex has an external neighbour isolated in its neighbourhood. Only centres qualify in the torus. In the old core each vertex other than vertex five touches a negative arc or has a neighbour outside the core or fails the cycle test, as can be checked on the eight listed rows. Vertex five itself has two external neighbours. The reader excludes candidate groups incident with a negative link, requires disjoint verified wheels and exactly two inputs and outputs to their union, and collapses at the common sender. The explicit frame check and lift also cover a reversal of direction and a common negation. Each step takes polynomial time, with constant remaining core on this family. The visible four-edge cuts around wheels matter to the construction.

At widths 4, 6, 8 and 10, the uncontracted width-ten reader declined on all eight signings. Both orders gave verified original words after contraction. For 45,720 clauses the requested literals `15418` and `1362` give support minima 9 and 14. The small controls also check the forced trials, loss of one under the incompatible trial, the probes, two shortened 3,144,952-row calls, the heavy refusal, parity controls and the 2,048-assignment host. Clean replay uses the two trial scripts linked above in the signed snapshot. Lean 4.19.0 with `--trust=0 -DwarningAsError=true` checked `ThreeReversals.support`, `equal`, `rejoin` and `rowCost` using only `propext` and `Quot.sound`. The graph reduction and witness algorithms use the written argument and executable checks.

The evidence rules out a universal reduction to a zero among three negative links. General charts may also lack a common centre, in which case the homogeneous support test needs a replacement. No class implication follows.
