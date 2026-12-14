# Testing the both-absent marker on two routed prism colors

Family 947. Use [the numbered three-cycle input](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md), including the original thermal strength, one selected old shore, disjoint measured pairs, frame and two unmeasured names. Restrict its recovered endpoint cells to simple $`K_{3,3}`$, each with one complete private color and two routed colors nominating **different** rotations. Test the local rotation in which neither nomination is selected. All activity weights below are one.

**Decision.** Even when the two marked flags are adjacent and have just four other neighbors each, a uniform polynomial-time quantum procedure sampling this single XOR to total variation $1/4$ on the whole class implies $`\mathrm{NP}\subseteq\mathrm{BQP}`$. The graph may have high degrees away from those endpoints. With three other neighbors each the known classical procedure suffices. This identifies a restricted acquisition problem. Its general sampler at four neighbors remains open. Under the external premise $`\mathrm P=\mathrm{BQP}`$ the missing procedure would imply $`\mathrm P=\mathrm{NP}`$.

The construction uses the calibrated linear three-cycle compiler with ordered triples and its explicit default. It makes its own independent-set encoding of a SAT instance. Membership in a narrower image of any particular upstream guarded-gate translator is not assumed or established.

## One unit interaction per cell

Grant the [two routed colors and their recovered multiplicities](joining-shared-color-parities-at-both-values-of-the-prism-marker.md) and [the earlier two-shore comparison](one-edge-in-both-degree-six-prism-shores.md). The latter allows two surviving old shores each carrying a different calibrated graph. Here a **single graph** must carry the comparison. The observed XOR can also have an inversion known from the numbered input.

[Unit construction](../experiments/unit_independent_sets_with_a_both_absent_prism_marker.py), `2dd393f7`. In a loopless conflict graph make one Latin cell for each edge, repeating edges as necessary until each participating vertex occurs at least twice. Put the distinguished ordered edge $X,Y$ first. The local color at $(a,b)$ is $a+b$ modulo three. The two nominations are $(0,1)$ for the first vertex and $(0,2)$ for the second. For each vertex cycle through **all** its occurrences, without separating left from right. Give a nominated corner the home color of the next nominated corner in its cycle. A shift from position 1 to position 2 is allowed. The receiving rule uses the two remaining locations of each home color to find the missing corner, independently of its ordinal.

Every routed color has two occurrences in one cell and one in a different cell. Each of the three row families is cubic. The two retained edges have distinct ends and the moved edge has two new ends, so no pair repeats. The only local choices compatible with the private color are rotations 0, 1 and 2, corresponding to neither vertex, just the first and just the second. The color equations enforce equality around the vertex cycles. Therefore the labelled solutions are in bijection with independent sets of this graph, with no activity adjustment, even with parallel contacts. The edge $(0,0)$ of the first cell is selected precisely when $X,Y$ are both absent.

Use the empty independent set as the inverted default, selecting rotation 0 in every cell. For ordinary polarity take the singleton $X$ instead. Within every row of each class list the true slot first. Put $(0,0)$ of the first cell in slot 1 (inverted) or 2 (ordinary), numbering slots from 1. Apply the [linear compiler](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md) in class order. At $c$ cells this gives $m=9c$ intermediate rows and $V=9m$ service variables. Every successor cycle advances through the three classes, with distinct rows. Each successor preserves default truth. The expanded service default and its fixed first edge fillings are independent of the graph at fixed size and polarity. With zero bundle offsets, placing the spin on the first physical name of each bundle gives the same compatible exterior, including the internal comparisons at the reserved tap as in the compiler. For the ordinary polarity and our inverted default the output XOR is zero in either case. At fixed size and polarity the same clauses, pins, targets and output names suffice. Only the source partners of the appropriate measurements vary.

## One threshold in one conditioned graph

We use the standard [vertex cloning identity for independent sets](https://arxiv.org/pdf/1007.1146#page=5), giving its elementary calculation here. Let $G$ be a simple graph on $n$ vertices and $`1\le k\le n`$. Choose an even $`s\ge4`$. Replace each vertex by $s$ mutually independent copies, and each edge by all cross conflicts between its copy sets. A nonempty support $I$ of occupied original vertices is an independent set. Each occupied vertex has $2^s-1$ choices of nonempty copy subsets. The number of nonempty clone selections and the competing weight are
```math
 Q=\sum_{\varnothing\ne I\text{ independent in }G}(2^s-1)^{|I|},
 \qquad B=2^{s(k-1/2)}.
```
Implement $B$ by $s(k-1/2)$ mutually independent vertices, each adjacent to every clone. If any clone is taken there is one bank configuration. Otherwise there are $B$. To make the file length independent of the graph, a missing original edge contributes $s^2$ repeats of one existing clone-bank conflict. Neither $Q$ nor a witness enters generation.

Start a new edge $X,Y$. In the **direct** version join both of them to every clone. In the **bounded** version add $`d\ge1`$ mutually independent common neighbors, each also joined to every clone. No other edges touch $X,Y$. This is a connected graph. Every vertex has at least two contacts, including the bank at $k=1$. No tying or isolated padding cell is used. The numbers of cells in the two versions are
```math
 1 + ns\cdot s(k-1/2)+\binom n2s^2+
 \begin{cases}
 2ns & \text{direct},\\[0pt]
 d(2+ns) & \text{bounded}.
 \end{cases}
```
In the direct version a nonempty clone choice prohibits both marked vertices. Otherwise the three alternatives are equipriced. In the bounded version a nonempty choice prohibits every common neighbor, leaving all three alternatives. With no clone selected and both marked flags absent there are $2^d$ choices of common neighbors, while either marked occupation forbids all of them. Thus in **marker membership** order the two pairs of solution counts are
```math
 (Z_0,Z_1)_{\rm direct}=(2B,B+Q),\qquad
 (Z_0,Z_1)_{\rm bounded}=(2B+2Q,2^dB+Q).
```
These are actual multiplicities. Multiply both by $`2^V3^{U+3}2^{29(N-T)-14}`$ for named floor counts, with $U$ spare edges, $N$ bundles and $T=2+4V$ whole links. Exchange the two coordinates for inverted polarity. The [restoration bound](joining-shared-color-parities-at-both-values-of-the-prism-marker.md#restoring-the-actual-two-name-law) changes the probability by at most $`2^N w^{2N+31}`$, with $`w<2^{-7}`$. This keeps the true temperature. There is no conditioning on a rare measurement outcome during the calculation.

### Error margin and complexity

For precision parameter $`a\ge1`$ use $s=2(n+d+a+2)$, taking $d=0$ in the direct formula for $s$. The direct marked degrees then grow with $ns$. If $`\alpha(G)\lt k`$ we have $`Q/B\le2^{n-s/2}`$. If $`\alpha(G)\ge k`$, then $`(1-2^{-s})^k\ge1-k2^{-s}\ge1/2`$, giving $`B/Q\le2^{1-s/2}`$. Before normalization the coefficient of $B$ in the total is 3 or $2^d+2$ and that of $Q$ is 1 or 3, respectively. Dividing the smaller phase by the dominant phase bounds its probability by $`2^{-a}`$ on either promise. Thus the floor probability of membership is within $`2^{-a}`$ of the following endpoints.

| Model | $`\alpha(G)\ge k`$ | $`\alpha(G)< k`$ |
|---|---:|---:|
| Direct | $1$ | $1/3$ |
| $d$ common neighbors | $1/3$ | $2^d/(2^d+2)$ |

For $d=4$ half the separation is $5/18$. Take $a=10$. Even after $1/4$ sampling error, $`2^{-10}`$ calibration error and the registered thermal tail below $`2^{-10}`$, the mean lies more than $1/40$ to the correct side of $11/18$, or $7/18$ after inversion. The direct case has still more room at its own midpoint. A majority of the decision statistic is unnecessary. Threshold the empirical mean of 2,048 fresh XORs at the appropriate midpoint. Hoeffding gives one-sided failure at most $`\exp(-2\cdot2048/40^2)<1/3`$. The same reduction accepts a two-name sampler by applying XOR. Conversely a fair first bit and an independent XOR restore both names by global complement symmetry.

For fixed $d,a$ the construction has $O(n^4)$ cells. The calibrated compiler uses linearly many bundles in this number and at most quadratic size after explicit repetitions. A uniform quantum sampler with the promised error therefore decides the independent-set threshold in BQP. For example, from a 3-CNF, use one vertex per literal occurrence, a clique in each clause and all edges between opposite literals, asking for as many vertices as clauses. Each independent selection at this threshold extends to a satisfying assignment and every satisfying assignment supplies a selection. This proves the stated implication. The known [positive-error converse using amplified NP queries](exact-cover-in-the-measured-ordinary-word-of-a-homogeneous-planar-sat-prism.md) applies to these inputs if $`\mathrm{NP}\subseteq\mathrm{BQP}`$.

More generally, with any fixed positive TV error strictly below half the tabulated separation, increase $a$ by a constant and use enough independent calls for the remaining gap. The direct comparison thus reaches every fixed error below $1/3$. For three common neighbors the half-separation is $7/30$, below the requested quarter. The [received interval reader](../experiments/two_route_marker_odds_without_counting_prism_completions.py), `77bff7d8`, already suffices at a quarter when each endpoint has at most three other neighbors. In the unit case, conditioned on absence of both endpoints, including either endpoint demands deletion of at most three neighbors, so each of the two occupied-to-absent ratios lies in $`[1/8,1]`$. This is the [old vacancy bound](one-bounded-vacancy-census-at-the-degree-six-prism-threshold.md). The both-absent probability lies in $`[1/3,4/5]`$, leaving slack for the temperature and rounding. Only the two marked degrees are bounded in the new lower comparison.

### Signed check of the strict margin

The [Lean theorem UnitConflictMarker.quarter](../lean/UnitConflictMarker.lean) in `0bfd5a96` starts at the two actual integer phase weights $`B>0,Q\ge0`$. With four common neighbors and inverted polarity the floor XOR has probability
```math
 p=\frac{2B+2Q}{(2B+2Q)+(16B+Q)}.
```
For $a=10,d=4$ the bounds above imply either $`Q\ge 2^{14}B`$ on a YES or $`B\ge2^{12}Q`$ on a NO. The theorem takes arbitrary real probabilities within $1/1024$ of this floor law and then within $1/4$ of that probability. It proves the two respective thresholds $7/18+119/4608$ and $7/18-119/4608$ and the strict margin $`119/4608>1/40`$. The annotation $119/4608$ includes both the calibration and temperature allowances since it is $5/18-1/4-2/1024$. The graph reduction, the raw weights and the repeated decision are proved here, outside Lean.

The [captured query](../metrics/lean-search-benchmark/captures/quarter-error-from-two-integer-prism-weights.json) led to `BalancedStar.strict_printed_margin` and `MeasuredCoverChoice.choose_surviving_half`, which check other denominators and thresholds. Use the pinned Lean 4.19.0 toolchain and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Run the following in the mathlib project, replacing the absolute path with the checked-out source.

    lake env lean --trust=0 -DwarningAsError=true /path/to/pnp/lean/UnitConflictMarker.lean

The clean signed archive emitted only `[propext, Classical.choice, Quot.sound]` for the theorem.

## Comparisons on the same instances

* The [calibration check](../experiments/check_both_absent_prism_colors_against_independent_set_thresholds.py) at `d9fb6199` priced all simple graphs through order four at $s=4$, with $k$ the smaller of two and the graph order. Compare the direct, three-neighbor and four-neighbor versions against the [weighted pruning solver](../experiments/rotations_of_two_routed_colors_at_ranked_prism_joins.py). It produced the predicted totals at all 189 accepted points. It declined 36 and all three additional five-cycle cases. The test also compares against the full labelled boundary table on small common-neighbor examples, and checks 1,080 graph-level power bounds. At $n=k=2,s=12$ insert or remove one edge. The two four-neighbor programs have 681 cells each with membership $20971519/55050237$ and $2101247/2371581$, a difference over $1/2$. Both admit pruning.
* The [unprunable control](../experiments/check_a_both_absent_marker_after_the_exact_prism_pruning_stops.py) at `19378a19` compares a five-cycle plus one isolated vertex with the same cycle plus a universal sixth vertex, at $k=3,s=16$. Read edges in first-class slot order using only the successor program. All four fail the exact pruning test. At three common neighbors (7,975 cells) the signed midpoint of `77bff7d8` has errors about 0.23212 and 0.23061. At four (8,073 cells), its XOR-one probability is about 0.38888889 on both, with floor errors **0.27518572 and 0.27597522**. The target probabilities are about 0.66407461 and 0.11291367. The algorithm uses the calibrated power only in a bound check, verified with the dyadic upper $`2^{-7(2N+31)}`$. The true temperature correction is smaller than $`2^{-2000}`$ here. These are ordered program computations. No large clause file is materialized for this case, and direct evaluation of the small six-vertex independence polynomials is available for comparison.
* The failed guarantee extends beyond small controls. One may always append a disjoint five-cycle to the threshold instance and increase $k$ by two. In the constructed conflict graph, choosing one clone per cycle vertex exhibits an induced five-cycle. This excludes a complete pendant and twin reduction by the hereditary characterization cited in the [parent proof](joining-shared-color-parities-at-both-values-of-the-prism-marker.md). Each marked neighbor has $ns$ other clone neighbors besides the two endpoints. The previous refined lower odds for that neighbor are exponentially small, so the refined signed midpoint tends to the same limiting midpoint on both signs. The true limits differ by $5/9$ at four neighbors. The conflict graph contains a triangle through the measured edge, precluding the [bipartite independent-set rule](bipartite-counts-from-two-occupied-shores-of-a-measured-sat-prism.md). The other vertices have unbounded degree. The [two-color rank argument](joining-shared-color-parities-at-both-values-of-the-prism-marker.md#prices-paid-by-earlier-operations) applies with zero ties and a connected set of routes, giving ranks $3c-1,2c,2c$. The complete rectangle of clone-bank conflicts also has growing explicit joint boundary width by the same representative-cell split argument. These limits concern specific acquisition rules. They do not rule out other simplifications on a particular input.
* For the sharp upper comparison on unit weights, [the two-route interval reader](when-a-two-route-prism-marker-needs-no-completion-count.md) of `60d5b2e5` handles the half-width itself, including finite coins and temperature. At $`d\ge2`$ its worst error bound is $`[1/(1+2^{1-d})-1/3]/2`$. Our lower test applies at every strictly smaller fixed positive tolerance. The unrestricted-degree endpoint for the direct version is $1/3$.

### Original numbered tests with a common word

[The full reader check](../experiments/check_unit_conflict_marker_on_the_numbered_prism.py), `fd257c54`, uses the packed emitter and receiver at `07cc6804`. Start with nine parallel $XY$ cells. In the second wiring keep the first cell, then use one $`XU_i`$ and one $`YU_i`$ for each of four common neighbors. Both use one inverted default. No cell exports more than two colors. Each invocation takes the same numbered file, pins and two output addresses in that layout, with the respective shuffled pair list. The receiver recovers the program and the marker sign. The ground membership counts are $(2,1)$ and $(2,16)$, giving **physical XOR-one probabilities $2/3$ and $`1/9`$** within an interval of width below $`2^{-2000}`$ at registered strength. The earlier exact solver succeeds on both. The midpoint gives $2/3$ and $11/36$ to rounding, both within a quarter. This is a check of the physical interface, distinct from the induced-cycle miss.

There are $N=27740$ free bundles, 2,496,600 pins, 87,554 observed pairs, $R=55511$ repetitions and $P=5389646210$ charged pivots. Direct literal scoring covers the one-layer file in full. For the registered score, repeat the actual variable pivot and private completions $R$ times and keep the fixed rows once, charging by multiplicity. The one common default per layout uses the recovered truth at the first slot, aligns the unmeasured bundles, then concentrates each linked parity on the least name in its bundle. One physical score verifies the same complete word against both lists. For each wiring also lift a choice in each marker sector and apply the [existing deterministic alignment](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) preserving the two tapped names. The repaired verifier controls do not sample the original thermal exterior.

| Layout | Clauses in file | Tap names | Common registered score | Parallel, bits 0 and 1 | Four neighbors, bits 0 and 1 |
|---|---:|---|---:|---|---|
| Bare | 102776700 | 57235887,57544087 | 2393869055 | 1098186804,1095244721 | 1095078188,1099463557 |
| Decorated | 135232500 | 71111110,72336789 | 2411410175 | 1095244365,1093856590 | 1095299876,1093967612 |

All ten scores pass the strict cutoff $45P/16=15158379965.625$. Neither membership recovery nor this deterministic passage requires finding a maximum independent set.

    python3 -B experiments/check_both_absent_prism_colors_against_independent_set_thresholds.py
    python3 -B experiments/check_a_both_absent_marker_after_the_exact_prism_pruning_stops.py
    python3 -B experiments/check_unit_conflict_marker_on_the_numbered_prism.py 0 4
    python3 -B experiments/check_unit_conflict_marker_on_the_numbered_prism.py 1 4
