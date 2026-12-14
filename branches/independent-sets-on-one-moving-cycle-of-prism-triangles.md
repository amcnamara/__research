# Independent sets on one moving cycle of prism triangles

December 13 UTC. Family 947. [Receiver and construction](../experiments/one_fixed_singleton_per_triangle_in_the_measured_prism.py) · [Comparisons](../experiments/check_single_successors_on_the_received_prism_triangles.py) · [Original words](../experiments/check_both_taps_on_one_cycle_of_moving_prism_contacts.py) · [Lean](../lean/PermutedPrismFlags.lean)

## Decision

Restrict the [paired triangles](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md) to **exactly one self-opposite singleton per triangle**. Even if all other singleton contacts form a single permutation cycle, the recovered choices are uniform independent sets on a graph that can be any connected simple graph of minimum degree at least two. This answers the question of what remains without a viable two-way successor choice. Every color is still exchanged across a simple bipartite cubic contact graph.

The table gives achievable worst-case total variation errors for the two untouched physical names. Degrees are in the recovered graph after deleting forced zeros and merging duplicate exclusions. The last two rows allow **any** marker. A support of size one means a reading of one orbit, possibly complemented.

| Promise | Classical polynomial-time error |
| --- | ---: |
| At most one orbit in the marker | $1/4$ |
| Arbitrary degree and marker | $1/3$ |
| Maximum degree six | $1/4$ |
| Maximum degree seven | $`D_*=0.2953374448633902\ldots`$ |

For rows one, two and four, a uniform polynomial-time quantum sampler at **any smaller fixed positive error** on that class exists if and only if $`\mathrm{NP}\subseteq\mathrm{BQP}`$. This remains true for a single cycle on the moving contacts, and for the XOR alone. Row three is an upper bound. A sampler at quarter error for row four would prove $`\mathrm P=\mathrm{NP}`$ under the external premise $`\mathrm P=\mathrm{BQP}`$. Its existence is open.

## Acquisition and weight

Take the signed numbered program, the calibrated pins, disjoint observed pairs and two free names. Grant the [unordered receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md), [Latin cell identification](rotation-covers-for-prism-matchings-with-reciprocal-color-exchanges.md) and the [triangle equations](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md#exact-model-after-the-signed-read). They supply labelled triples, the marker index, its inversion bit and the common floor weight. The following step reads just the triples and the index. The promise concerns the measured three-cycle service representation. No claim about the full image of the guarded SAT translation is needed.

Index the left cells by flags. Each left cell has a pair of tied contacts and one singleton. Each right cell has two incoming pair contacts and one incoming singleton. Recover the two flags at the target of each singleton $i$ as $`R_i`$. Require these pairs to form triangles on the flags. There are as many pairs as flags. Checking each simple component is a triangle therefore also rules out any repeated pair here. Name the right vertex corresponding to each pair by the third, opposite flag. The singleton permutation $`\sigma(i)`$ is this opposite flag for $`R_i`$. The network is simple, so a singleton within its source triangle must have $`\sigma(i)=i`$. Require exactly one such $d$ in each triangle.

Let $`x_i=1`$ indicate use of the tied pair. For $`R_i`$ with elements $u,v$ the recovered constraints are
```math
  x_u+x_v\le 1,\qquad x_i\le x_u+x_v .
```
An inactive flag has a unique rotation, providing its singleton when its target is uncovered and otherwise using the silent choice. The right choices are likewise unique. The all-singleton word is a known default.

In a triangle $(d,a,b)$ the requirement for $d$ sets $`x_d=0`$, since $d$ conflicts with both candidates. Write $`\alpha`$ for the involution exchanging $a,b$ at every triangle. On the remaining flags $`\tau=\alpha\circ\sigma`$ is a permutation. The two requirements entering from other triangles have become $`x_i\le x_{\tau(i)}`$. Summing over all moving flags gives equality in each. Thus the $`\tau`$-orbits are Boolean vertices. Join the orbits of $a,b$ by one exclusion for every triangle. Any loop forces its vertex off, so remove that vertex and all its exclusions. Forget repeated exclusions. The independent sets on this **effective graph** are now in bijection with the labelled solutions, including the empty set. This graph and the original selected labels of any independent set are obtained in polynomial time.

A mark on the right choosing one contact reads the corresponding left mode. At a moving flag, pairing reads its orbit, the singleton reads absence of that orbit, and silence is impossible. At $d$, pairing is impossible, silence reads the union of the two endpoint occupations, and the singleton reads joint vacancy. Delete forced endpoints in these tests and keep the physical inversion separately. In particular a loop on the marked edge gives a constant. A forced endpoint elsewhere can leave just one live flag.

## Making all moving contacts one cycle

For each edge of a connected simple graph of minimum degree two take one triangle. Use its two moving flags as the two incidences of that edge. Order the incidences at each vertex cyclically and let $`\tau`$ advance along those lists. Use $`\sigma=\alpha\circ\tau`$ there and fix each $d$. Consecutive incidences are from different edges, so every moved singleton has a different triangle as target. The contact graph is simple, and connected since $`\alpha,\sigma`$ generate the same orbits as $`\alpha,\tau`$. The receiver recovers the starting graph with the specified edges. The paired contacts in one triangle form a connected six-cycle on its cells, and moving singleton contacts realize every intertriangle connection used in the orbit argument. Each independent set specifies exactly one selection.

There can be several cycles of moving singletons. If so, some pair $`a,b=\alpha(a)`$ is split between cycles by connectedness. Add one parallel copy of this graph edge with new flags $x,y$, inserting $x$ after $a$ and $y$ after $b$ in their respective vertex orders. The new singleton arcs are
```math
 a\longrightarrow y\longrightarrow \sigma(b),\qquad
 b\longrightarrow x\longrightarrow \sigma(a).
```
The two cycles merge. All other old arcs stay in place. The new triangle is distinct, so the cell graph remains simple. The unique extension has the new flags $x,y$ matching the occupancy of $a,b$, respectively. Thus the duplicate exclusion carries no factor. Both pairs are in the merged cycle and stay together at all later steps. No original edge needs more than one copy. Starting with $m$ edges we finish with $`m\le t\le2m`$ triangles in $O(m^2)$ time by repeated orbit scans. This condition is on the **singleton** permutation. The paired components remain triangles.

Mark the first edge by placing the first row of its fixed left cell first, with the default singleton first in the row and its silent rotation second. For a single endpoint, use its moving left cell and put the paired rotation second. The second slot directly and the inverted first slot both read the desired occupation event because the third slot cannot occur. All remaining rows retain their true default first. Numerical addresses and the order of the three classes determine the cyclic split.

Grant the [signed lift and size calculation](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md#from-a-flag-to-the-two-physical-names). For $B=6t$ cells there are $9B$ labels and $V=81B$ split variables. With $U$ spare old edges, $N=38(3+3V+U)/3$ and $L=2+4V$, each set contributes
```math
  2^V 3^{U+3}\cdot 2^{29(N-L)-14}
```
named floor words. The split is parsimonious before these factors. The XOR reads membership with the recovered inversion, and each name alone is fair even conditional on that XOR. Above-floor mass at registered strength is bounded by $`2^N(524643/134217728)^{2N+31}`$. This is below $`2^{-r}`$ for $r=12B+12$. The explicit file has $N(7(2N+31)/2+3)$ pivots. The constructor produces all observations and the default directly, for either sign. The requested sampling cost includes conditioning on those observations.

## Sampling and reverse implications

Write $n$ for the number of effective vertices. Use the [signed dyadic coin](../experiments/two_route_marker_odds_without_counting_prism_completions.py) to reverse the marker interval if necessary, take its midpoint, round down to $r$ binary places and draw the second bit relative to a fresh fair one. Rounding and heat together cost at most $`2^{1-r}`$ in total variation. The following bounds are for occupation before a possible complement.

* With empty support the event is false. For an isolated single vertex the probability is $1/2$. Otherwise a singleton witnesses occupation, and deleting the occupied vertex injects its sets into the vacant sets while missing a singleton neighbor. Thus the probability is in $`[2^{-n},1/2-2^{-n-1}]`$. Its midpoint leaves more than the required rounding and thermal margin at $1/4$.
* For two adjacent vertices there are at least two singleton witnesses. Each occupied class injects into the class avoiding both. The range $`[2^{1-n},2/3]`$ leaves enough at $1/3$. The receiver recognizes an isolated edge exactly. These are adaptations of the [paired-cell range rules](counting-independent-sets-through-one-silent-reciprocal-prism-rotation.md). After suppressing fixed flags there is no bound of two on the number of outgoing conflicts.
* If the maximum degree is six, use the [eight-layer interval](connected-unit-counts-from-a-prism-edge-with-equal-neighborhoods.md). Deleting the other endpoint and then the parent leaves at most five children per arithmetic update. The width bound $`5885952/11803207<0.499`$ gives the stated quarter bound. Neither missing neighbors nor components away from the marked edge increase this price.
* At degree seven use [the limiting error argument](locating-the-error-threshold-for-one-unit-rotation-under-seven-contacts.md) at `98d08a01`. For $`F(x)=(1+x)^{-6}`$ let $a$ be the fixed point of $`F\circ F`$ in $`[1/64,1/40]`$ and $b=F(a)$. Then
```math
 D_*=\frac12\left(\frac1{1+2a}-\frac1{1+2b}\right).
```

The [two-root interval](../experiments/the_error_threshold_at_seven_contacts_per_prism_flag.py) computes joint vacancy. Complement it for occupation. In either root tree six children suffice. The missing-slot argument uses only this maximum and the number of available vertices. It applies to simple components even if degrees fall to one. Use the first $j$ with $`6^j>n`$, and at most $32j+48$ levels, trying the earlier rational stopping test. There are $`O(n^{32})`$ visits and polynomial bit lengths. Here $`B\ge n`$ and $`r\ge16j+20`$, sufficient for the exact endpoint including the two extra charges. The event on a single surviving vertex already has the smaller quarter bound.

These are total polynomial algorithms on the promise. Implementations may reject any malformed prefix, incorrect frame or failed structural check. All recursion bounds and local arithmetic use the observed size.

**Lower comparison at seven.** Grant the [degree-seven calibrated graphs](testing-a-degree-seven-ceiling-on-the-entire-two-route-prism-conflict-graph.md) and their [extension below the limiting error](locating-the-error-threshold-for-one-unit-rotation-under-seven-contacts.md#every-smaller-fixed-error-transmits-a-count). Their comparison graphs are connected, simple, have degrees two through seven, and specify an edge for measuring joint vacancy. Each oracle call can instead encode that graph here with the tested edge first. Occupation becomes vacancy by complementing the measured XOR. At the floor every set still has the same weight. Their comparison budget includes a positive margin at every fixed error below $`D_*`$. The thermal bound is no larger here, since each edge becomes at least six Latin cells. At most twelve cells per original edge and the polynomial original file expansion preserve the count reduction. The earlier construction obtains a relative count at maximum degree six. The randomized reduction used there from [Sly and Sun, Theorem 1 and Section 4](https://arxiv.org/pdf/1203.2602#page=20) applies at activity one. Composing with amplified quantum calls gives $`\mathrm{NP}\subseteq\mathrm{BQP}`$.

On bipartite effective graphs the corresponding lower reduction is from relative approximation of $`\#\mathrm{BIS}`$ by the same earlier theorem, using its bipartite comparison graphs. Conversely take relative counts of the graph and the induced graph left by deleting the support. Their ratio gives vacancy, including for one vertex. Clip the estimated ratio, budget the approximation error and add the thermal allowance. For any fixed positive tolerance, bounded exceptional sizes with appreciable thermal allowance can be handled by exhaustive enumeration. This gives the same bipartite equivalence under randomized polynomial oracle reductions.

The degree here counts **distinct live neighbors**. Without joining the moving cycles the lower construction already has orbit lengths at most seven. With one moving cycle, each original edge is represented at most twice, giving orbit lengths at most fourteen. A bound of seven on those lengths simultaneously with one moving cycle is a separate requirement.

**Lower comparisons without a degree bound.** Use the [clone and bank construction](testing-the-both-absent-marker-on-two-routed-prism-colors.md#one-threshold-in-one-conditioned-graph). On an input graph with $h$ vertices and a size test $`1\le k\le h`$, put $s$ independent copies at each vertex for even $`s\ge4`$, with complete joins at conflicts. Add $s(k-1/2)$ independent bank vertices, all adjacent to all copies. Add either a marked edge or a single marked vertex, adjacent to all copies and to no bank vertices. For the single-vertex test use a graph edge starting at that vertex as the first triangle. Both graphs are connected of minimum degree at least two. For
```math
 Q=\sum_{I\ne\varnothing}(2^s-1)^{|I|},\qquad M=2^{s(k-1/2)},
```
where $I$ ranges over independent sets of the input, the exact unoccupied and occupied masses at the edge are $(Q+M,2M)$, and at the vertex $(Q+M,M)$. The copy phase forbids the bank and the marker simultaneously. With no copies occupied the marker has respectively three or two independent choices.

If the input optimum is below $k$, then $`Q/M\le2^{h-s/2}`$. Otherwise $`M/Q\le2^{-s/2}(1-2^{-s})^{-k}`$. Thus $s=2(h+c)$ for a sufficiently large fixed $c$ gives probabilities arbitrarily close to $2/3$ versus zero at the edge, and $1/2$ versus zero at the vertex. The files have polynomial size, with $O(h^4)$ graph edges, and their heat can be made negligible with this same padding. For any fixed positive error below half the relevant gap the sampler means have a constant separation, so repeated thresholding decides independent set.

For all three converse implications use the [weighted count argument on the explicit exterior](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md#from-a-flag-to-the-two-physical-names). Each eligible assignment with $v$ failures among $P$ parity factors receives $`524643^v134217728^{P-v}`$ witnesses by an integer range check. Two approximate counts at fixed relative accuracy with amplified NP calls give the marker odds to any fixed positive total variation tolerance, including heat. Under $`\mathrm{NP}\subseteq\mathrm{BQP}`$ the calls are uniform and polynomial. No general production procedure for these calls follows from the triangle identity.

## Controls and verification scope

The [comparison script](../experiments/check_single_successors_on_the_received_prism_triangles.py) at `3537aec0` checks every legal permutation of the moving flags on two and three triangles, 84 in total. All 76 connected simple graph-atlas inputs of minimum degree two through six vertices required 108 duplicates in total. The reduced independent-set counts agree with the earlier [triangle search](../experiments/reading_triangle_choices_at_a_numbered_prism_marker.py). On the next two examples the old private-color reader accepts a direct encoding of the effective graph and rejects the new triples because all colors move. The two graph intervals and direct counts agree on the required tolerance.

| Graph | Initial cycles | Triangles before and after | Longest orbit after | Occupied to vacant at first edge |
| --- | ---: | ---: | ---: | ---: |
| Complete on eight | 4 | 28 to 31 | 10 | 2 to 7 |
| Complete bipartite on seven per side | 7 | 49 to 55 | 13 | 128 to 127 |

With $h=k=2$ and $s=4$, the empty graph and the single edge give $Q=255,30$ at $M=64$. The two-orbit test gives $`319:128`$ and $`94:128`$ in physical XOR order. The one-orbit test gives $`319:64`$ and $`94:64`$. These use 87, 83, 72 and 76 triangles respectively, including repeated conflicts retained by the fixed-size older encoder. Counts were obtained on the recovered graphs. Both marker signs were checked after splitting. The large graph reductions are analytic.

### Three moved targets on identical signed clauses

Index the six moving flags on three triangles as $0,1$ then $2,3$ then $4,5$, and use these two image lists for $`\sigma`$.
```math
 (3,2,5,4,1,0),\qquad (4,2,5,1,3,0).
```
Each is a single cycle. A transposition of any two images would split a cycle, so three changed destinations are minimal. In the first, $`\tau`$ has the two orbits $(0,2,4)$ and $(1,3,5)$ with three parallel exclusions. In the second the orbits are $(0,5,1,3)$ and $(2,4)$. The first triangle now gives a loop forcing the first orbit off. The second orbit is free. The marker for occupation at the first triangle thus changes from $`1:2`$ to $`2:0`$. An analysis treating every orbit as live would retain a spurious choice.

Every one of the 324 shuffled marker positions was tested against direct rotation enumeration. The [unrestricted three-address join](../experiments/check_all_three_addresses_on_the_fixed_pair_prism_guard.py) needs at most 12 rows per table and 350 entries per Cartesian product on these two inputs. With the [decoded frame](../experiments/check_distant_marker_switch_with_the_measured_prism_bundles.py) the unordered receiver reads all 175034 comparisons, both tap interpretations and both programs. The common factors are $`2^{1458}3^6`$ and $`2^{1439720}`$. Ten exterior lifts, including both distinct zero-sector choices in the second program for both signs, satisfy every observation, give the correct two-name XOR and have zero excess energy. The earlier join is already fast on this finite case.

Independently, the [physical word checker](../experiments/check_both_taps_on_one_cycle_of_moving_prism_contacts.py) supplies the selections at the generator. Moving the three destinations changes 360 of 175034 pairs on the same signed file with the same 4993200 pins. Each sign keeps its tap fixed across the edit. The seven full assignments include a single default common to both programs and signs. Each sign then contributes a random and an aligned lift of the first marked selection, and a random lift of the second. The table gives original counts of unsatisfied literal clauses.

| Print | Clauses | Default | Direct | Inverted |
| --- | ---: | ---: | ---| --- |
| Bare | 205553400 | 561139 | 1018355, 520866, 1017119 | 1018732, 520863, 1016936 |
| Decorated | 270465000 | 559121 | 1017142, 518992, 1016376 | 1016414, 518998, 1016367 |

Only the default and aligned lifts pass at $16227900/16$. The registered grouped repetition calculation at $969857946900/16$ has the same pass pattern. The grouped bare direct losses there are $60833083495,5616281896,60695898619$. All 3332128800 one-repeat literal evaluations and both packed-word hashes replayed from `5e8d3e3c`. The larger scores use the repeated signed bank counts. This separates actual native passage from sampling the two names. The physical checker uses the supplied program and word. Testing the readout at every input address was done on shuffled labels, and the recovery of the disjoint observations used the decoded frame.

### Reproduction

Run the comparison script with Python 3, NetworkX and NumPy. Run the physical checker separately with arguments `0` and `1`. [PermutedPrismFlags](../lean/PermutedPrismFlags.lean) at `e36410c8` builds with `lean -t0 -DwarningAsError=true lean/PermutedPrismFlags.lean` under Lean 4.19.0. The clean archive build checked `localLaw`, `orbitSum`, `bounded`, `equalOnEdges` and `duplicate`. The first and last use `propext`, `Classical.choice` and `Quot.sound`. The other three use `propext` and `Quot.sound`. These verify the local implication rule, finite conservation and weight-one extension after duplicating an edge. The connectivity argument, acquisition, sampling bounds and external reductions are mathematical arguments outside Lean.
