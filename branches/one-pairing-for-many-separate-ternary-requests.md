# One pairing for many separate ternary requests

In every simple four-edge-connected chart tested exhaustively through ten cells, **each feasible exterior request has a paired answer**. One fixed pairing even suffices for all feasible requests on the same chart at six through nine cells. This stronger assertion fails at five and ten. On the ten-cell example below, any two separate requests can reuse a pairing. Three particular requests cannot.

There is an unbounded positive result. Expand each cell by the directed wheel specified below. Now any one minimum pairing on the original chart works on every individual link of the expansion. The solver recovers the pieces from signed clauses. The unrestricted case without a two-edge cut stays open.

## Requests and switches

Use the [centred ternary chart](when-four-reversed-ternary-links-cannot-be-paired.md). Each cell has two inputs and two outputs. Ordered pairs of departure indices at successive vertices are $`(2i,2i+1)`$. The list $A$ of arrivals specifies both head and incoming position. For a negative link the arrival negates its departure. The local test on readings in $`\mathbb F_3`$ is

```math
x+y=z+t,\qquad x=y\ \text{or}\ z=t .
```

Negating a vertex frame negates its four local readings and toggles the signs of its cut. A minimum frame here has exactly four negative links. Summing all the equations shows their departure readings sum to zero. A pairing asks for two disjoint pairs each summing to zero, so that the two negative heads of each pair may be [exchanged](when-two-ternary-reversals-must-both-move.md). There are three pairings per minimum frame. To test one, it suffices to check its first pair. The second sum follows.

A single request names a link and its departure reading. This concerns the links between squares. The word may vary with the request. The zero word and global negation reduce all requests to finding which links ever carry one. Switching preserves that set. A common frame fixes the negative set across requests. A common pairing additionally fixes the two exchanges. Neither property requires one word to meet several requests simultaneously.

[Wang, preprint version one, equation (2.1) and Lemma 2.4](https://arxiv.org/pdf/2612.03547v1#page=3) describe equal-cost cuts and the union of minimum signatures on critical graphs. These tests leave the choice of a compatible ternary word. [Brewer Castano, McDonald and Nurse, Theorem 2](https://arxiv.org/pdf/2306.04151v1#page=2) require a group of order at least six other than seven and address group connectivity. We also need the local alternative. On the [prior signed comparison](../experiments/checking_every_minimum_ternary_pairing_on_the_signed_request.py), replaying `MISS` with negatives $`0,2,4,12`$ and a one on link zero gives eleven answers. The seven minimum frames permit respectively $`0,8,5,7,9,8,9`$ of them to pair. Failure in one frame thus already has a control. The binary rank test there can choose a new frame per word.

## Exhaustive finite comparison

[Compile the enumeration](../experiments/a_single_pairing_for_all_small_ternary_arc_requests.cpp) with `c++ -std=c++20 -O3` and run with argument `10`. The columns count presentations. Different presentations may describe isomorphic objects.

| Cells | Directed graphs | Minimum classes | Minimum frames | Classes with a unique frame | Unattainable link positions | Classes without one common pairing |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 2 | 2 | 20 | 0 | 0 | 2 |
| 6 | 8 | 120 | 1,224 | 0 | 45 | 0 |
| 7 | 20 | 1,140 | 10,264 | 0 | 0 | 0 |
| 8 | 175 | 27,858 | 207,659 | 0 | 0 | 0 |
| 9 | 1,634 | 627,414 | 3,709,160 | 13,532 | 6 | 0 |
| 10 | 17,283 | 14,378,189 | 67,193,592 | 1,113,381 | 0 | 44 |

Every presentation through ten cells has a common minimum frame, including the 44 exceptions to the common-pairing property. Every presentation has a pairing for each feasible individual request. Here is why the census checks the claimed finite domain.

* Split each vertex into a tail copy and a head copy. The resulting bipartite graph is two-regular. Alternating round each cycle partitions its links into two permutations. Label the first by consecutive cycles in order of increasing length. Simplicity requires length at least three. Enumerate the second permutation, excluding loops, duplicates and reverse edges. Keep its least conjugate under independent rotations of the first cycles. Every graph still has a presentation.
* Enumerate switches by Gray order with one vertex fixed. Reject graphs with cuts of size below four. Among four-element negative masks keep the smallest mask in each switching class with minimum size four. A cut of size above eight cannot produce four or fewer negatives. Record the switches to the other tied masks.
* At each cell try the fifteen allowed local states, translating incoming signs to tail readings. Keep previously fixed incidences. Skip a first nonzero trit of two by negation. At each leaf add the active links to the total set and to the set for each pairing passing the switched sum test. The union across the three pairings tests one common frame. Stop early only once one pairing already covers all links.

At five cells the [direct comparison](../experiments/checking_a_pairing_on_every_ternary_wheel_request.py) uses arrivals $`(8,7,0,9,2,1,4,3,6,5)`$ and negatives $`0,1,2,6`$. Each of the thirty choices covers six of ten links. Their union covers all ten, verified on both 450-clause signs. On the older 810-clause input the direct check finds 133 exterior words and eight with a one on link fourteen. All eight fail in the unique minimum frame. The two-edge cut at cell two excludes this witness from the census. Both $`-91`$ and $7$ have actual lifts.

At ten cells the [independent enumeration](../experiments/three_separate_ternary_requests_with_no_common_pairing.py) uses

```math
 A=(4,11,0,17,2,9,18,1,6,3,8,7,10,19,12,5,14,13,16,15),
 \qquad N=\{5,10,12,16\}.
```

The ten minimum frames yield eight distinct sets of links missed by a pairing. They are

```math
\begin{gathered}
\{5,10,17,18\},\quad\{5,12,14,15\},\quad\{10,12,13,19\},\quad
\{13,14,16,17\},\quad\{15,16,18,19\},\\[0pt]
\{10,18\},\qquad\{10,19\},\qquad\{18,19\}.
\end{gathered}
```

Every set meets $`\{10,14,18\}`$ and no two-element set meets them all. The three one-requests have $`27,23,27`$ answers among 103 exterior words. The [earlier reader](../experiments/pairing_the_four_reversed_tails_on_actual_ternary_words.py) pairs each separately and lifts all six original 900-clause requests $`(-6,131,440)`$ and $`(-86,-305,-295)`$.

## An unbounded family with a fixed pairing

Start with any simple four-edge-connected directed chart with two arrivals and two departures per vertex. Use a minimum negative set $F$ of size four. Replace each vertex by a wheel of five positive cells. The local indices start at one. Assign arrivals and departures by the following rows, in that order.

```math
(7,4,2,3),\quad (1,10,4,5),\quad (11,8,6,7),\quad
(0,5,8,9),\quad (3,9,10,11).
```

Links zero and one enter, and six and two leave. The external signs stay on the old links. Use the [four-terminal classification and wheel recognition](one-late-colour-on-a-satisfiable-switch-prefix.md). The orientation here realizes every conserved quadruple. A further property matters. With zero boundary it realizes the reading

```math
(0,0,0,1,2,2,0,2,1,1,1,1)
```

in link order from zero. Thus **all eight internal links can be active together**. [Lean](../lean/EveryConservedWheelReading.lean) checks the explicit formulas for every conserved quadruple and the zero-boundary option scaled to prescribe any single internal link. Necessity of conservation follows by summing the rows.

The expanded graph remains simple. Splitting any wheel costs at least three edges inside it. The entire cut has even size by four-regularity. Cuts respecting every wheel inherit the original bound. The minimum number of negatives is unchanged. Replace each switch by its value at the hub throughout that wheel. Each changed rim vertex saves a negative spoke and can create at most one new external negative. No rim edge stays negative. Hence an optimal switch exists constant on each wheel.

Fix **any pairing** on the four original negatives. On every cut the positive links are at least as numerous as the negatives, by minimality. Thus deleting the negatives leaves at least two positive links on every cut. The following procedure works for every single request.

1. For an original negative link give it the required trit, its mate the opposite trit and the other pair zero. For an original positive link prescribe it directly and set all negatives to zero. In both cases the positive links still free contain a spanning tree.
2. Set the other free links outside this tree to zero. Starting at the leaves, choose each parent reading to clear the local imbalance. The root clears because the negatives sum to zero. Extend each conserved quadruple by the wheel formulas.
3. For a link internal to a wheel take all old links zero and use the displayed zero-boundary option in that wheel. Every pair cancels.

The [public implementation](../experiments/one_fixed_pairing_across_every_conserved_ternary_wheel.py) takes the clauses and one signed rare literal. It uses the preceding chart recovery. Simplicity rules out mixed four-cycles between distinct cells. The four neighbours of a wheel hub induce a four-cycle. At a rim vertex the external neighbour is isolated in the neighbourhood. Internal sign propagation and direct enumeration verify the 27 boundary choices and the active zero-boundary option. The code checks the contracted graph, uses the prior switching routine to find a minimum quartet and fixes the pairing by sorted order before consulting the requested trit. It switches the word back, lifts the square readings and verifies the original clauses. These operations take deterministic polynomial time in the explicit input length. On a failed recognition the reader declines. An internal wheel link still joins two different square cells.

For growth take the directed square torus sending east and south and negate the east link from column zero in the first four rows. Four disjoint negative row circuits certify the minimum. A cut splitting both a row and a column crosses at least four edges. If every row or every column is intact, a nontrivial cut crosses at least two links per perpendicular circuit. Contracting the wheels exhibits the grid minor. The unbounded width therefore coexists with visible four-edge cuts.

The direct checks exercise all 480 requests on the expanded side-four chart and three links per sign at sides four, five, seven and ten. At side five the three include a negative in the recovered minimum frame, a positive and an internal link. Both 45,000-clause signs give words for $`(16372,-12385,20179)`$ and $`(10739,3291,-2054)`$. The prior width-ten reader declines at the first request on each tested sign. The signed replay also covers the original probes, parity, 2,048 host assignments, both shortened 3,144,952 calls and the heavy refusal.

This resolves the common-pair choice on the wheel family. It leaves open whether one feasible exterior request can defeat all frame and pairing choices on an arbitrary simple four-edge-connected chart. There is no complexity-class conclusion.
