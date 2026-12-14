# Cancelling common vacancies at one exceptional prism triangle

Family 947, December 13 UTC. Pilot 93ccbbcd. This is a working proof for the reciprocal three-cycle image.

**Result.** Suppose the three paths from one exceptional triangle meet at most four distinct surviving closed orbits. The simple residual graph may have arbitrarily many vertices, each with up to six distinct neighbors. If the marked label is decided by the path and boundary choices, a classical polynomial algorithm draws the two queried physical bits within $0.24923$ total variation of their thermal law. This includes taps at the exceptional flags. Repeated contacts, disabled orbits and exclusions between paths are allowed. The algorithm tests the decision condition. It can also accept more contacts if each comparison below changes at most four required vacancies.

[Five distinct roots](one-exceptional-triangle-at-the-degree-six-prism-marker.md) already suffice for the quarter-error implication to counting at degree six. Under the external premise $`\mathrm P=\mathrm{BQP}`$, an efficient quantum sampler for that entire class would imply $`\mathrm P=\mathrm{NP}`$. The present construction is unconditional within its promise. It does not supply that sampler, a sample of the whole word, or even a high-precision estimate of the marker.

## Which event crosses the join?

Use the [numbered receiver](../experiments/receiving_colored_prism_joins_from_numbered_measurements.py) on the original signed input with observations, pins and tap. [The computation](../experiments/four_closed_orbits_at_one_measured_prism_triangle.py) requires the earlier calibrated image, including its common lift factor and temperature. The [path decomposition](sampling-switch-positions-on-open-paths-of-prism-triangles.md) starts with only the labelled triples and marker. It recognizes paired triangles, exactly one without a fixed opposite singleton, and recovers the three returns (possibly direct), moving paths, closed orbits, exclusions and self-conflicts. Self-conflicting orbits are always vacant. Remove them and collapse parallel exclusions. The remaining graph $G$ carries unit activities.

Enumerate the four settings at the exceptional triangle, then up to three suffix lengths. Retain legal returns, full paths from selected sources and suffixes respecting all path conflicts. Call such a key $i$. The active positions forbid a set $`A_i`$ of surviving orbits. The completions are precisely the independent sets of $`G-A_i`$. Every completion identifies a unique labelled selection. In particular every legal key has a witness using the empty residual set.

To check the tap, pin the source and two targets successively to the five possible joint states $000,010,001,110,101$. These fix the rotation and hence membership of the marked label. For each key, a given state is feasible exactly when its pins respect the suffixes and boundary, its forced-on orbits are mutually independent, and none of these are forbidden, forced off or disabled. Choosing only the forced-on orbits proves sufficiency. If two feasible states on the key give opposite answers, refuse this method. Otherwise count the key once even if it was found through several states. This prevents weighting a physical setting by the number of witnesses for its local test.

Write $Z$ for the number of independent sets and $`m_b(A)`$ for the multiplicity of keys requiring vacancies $A$ and yielding bit $b$ before the receiver's orientation. The two masses, up to one common positive factor, are

```math
 W_b=\sum_A m_b(A)Z(G-A).
```

An empty sector is exact. The all-singleton default prevents both from vanishing. No equal-weight assumption about the different keys was used.

## One root at three layers

For any ordered list of neighbors $`u_i`$ of $v$, the occupied-to-vacant odds at $v$ equal the product of the vacancy probabilities at $`u_i`$ after deleting $v$ and all earlier neighbors. This follows by successive conditioning on absence. Recurse three edges, deleting the parent and its earlier neighbors each time. Roots have at most six children. Every other node has at most five. The same formulas hold after any earlier vertex deletions in the outer comparison.

This uses the ordered tree identity of [Weitz, STOC 2006](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf#page=12) and the [existing weighted rounding code](covering-degree-six-weighted-rotation-odds-at-the-two-name-prism-marker.md). Lemma 4.2 is a regular-tree comparison. The following short finite bound handles the distinct first layer and all the actual rounding steps.

Scale by $D=8192$. At the frontier a nonroot's odds belong to $`[1/32,1]`$, since each child vacancy is at least a half. Use $`[D/32,D]`$ there and allow a missing child with interval $`[0,0]`$. Start each product at $`[D,D]`$. A child odds interval $`[a,b]`$ updates the accumulated endpoints by

```math
 [l,u]\longmapsto
 \left[\left\lfloor\frac{lD}{D+b}\right\rfloor,
       \left\lceil\frac{uD}{D+a}\right\rceil\right].
```

After each child keep only intervals maximal under containment. The update preserves containment in both inputs. A discarded operand can therefore only widen its output when replaced by a retained one. Feed the five-slot family to the next layer and use a sixth slot for a possible root. The [integer check](../experiments/check_vacancy_ratios_at_four_prism_orbits.py) exhausts the following finite sets.

| Layers | Five slots | Six slots | Maximizing $`[l,u]`$ for six | Maximum $(D+u)/(D+l)$ |
| ---: | ---: | ---: | --- | --- |
| 1 | 6 | 7 | 128, 6814 | 7503/4160 |
| 2 | 42 | 50 | 198, 6814 | 7503/4195 |
| 3 | 339 | 411 | 198, 6291 | 14483/8390 |

Thus every required vacancy probability belongs to an interval of positive endpoints with ratio at most $R=14483/8390$.

## Charge only the differing requirements

Fix a key type $A$ with bit one and $B$ with bit zero. Start with $`G-(A\cap B)`$. Within that graph, deleting a set changes the partition by a ratio equal to the product of successive vacancy probabilities while deleting the vertices one by one. Form the numerator by deleting $`B`$'s remaining names and the denominator by deleting $`A`$'s. This gives an interval $`[l_{AB},u_{AB}]`$ with

```math
 0\lt l_{AB}\le \frac{Z(G-B)}{Z(G-A)}\le u_{AB},
 \qquad \frac{u_{AB}}{l_{AB}}\le R^{|A\triangle B|}\le R^4=:K<9 .
```

This explains the more general acceptance test. All endpoints must be positive. The two sets may overlap completely. That comparison costs no uncertainty.

For each $A$ sum the lower and upper endpoints with weights $`m_0(B)`$ to get $`L_A,U_A`$. This brackets $`W_0/Z(G-A)`$ and $`U_A\le K L_A`$. Now sum the reciprocals with the other multiplicities,

```math
 x=\sum_A\frac{m_1(A)}{U_A}
 \le \frac{W_1}{W_0}
 \le\sum_A\frac{m_1(A)}{L_A}=y\le Kx .
```

Thus one factor $K$ covers both sectors simultaneously. No compatible choices of endpoint independent sets are needed. Set $r=R^2$. Increasing $y$ to $r^2x$ and using $`(1-rx)^2\ge0`$ gives

```math
 \frac{y}{1+y}-\frac{x}{1+x}
 \le \frac{r-1}{r+1}
 < 0.497468 .
```

The [signed coin](../experiments/two_route_marker_odds_without_counting_prism_completions.py) swaps the endpoints under the required orientation by taking complements in reverse order. With $c$ Latin cells, use $b=12c+12$ bits to round the midpoint down. Return one independent fair physical bit and its XOR with that draw. The signed image has equal masses inside each XOR sector by simultaneous complementation of the tap. The calibrated receiver checks $`q<2^{-N-b}`$ at $N$ logical bundles. Nonground mass is then below $`2^{-b}`$ by the common lift and at least one default logical word. Therefore physical total variation is at most half the last width plus $2/4096$, below $0.24923$. This bound concerns the two original names. A witness drawn conditionally on an exact ground sector serves only as a check.

With $n$ flags the suffix scan costs $O(n^3)$ keys and at most $O(n)$ elementary contact tests per key after the polynomial parsing step. With four contacts there are at most 16 distinct masks. All local expansions have bounded depth and degree. Even for the more general symmetric-difference test there are at most $O(n^6)$ pairs of key types, with at most four root expansions apiece. The rational sums and reciprocals use polynomial bit length. Each ratio has bounded bit length, multiplicities are at most cubic, and there are two rounds of summation. The original receiver, ordered deletions, storage and final dyadic rounding have polynomial costs in the explicit input.

## Checks and scope

* The [checker](../experiments/check_vacancy_ratios_at_four_prism_orbits.py) verified 3,328 weighted sector comparisons by independent-set enumeration on graphs through six vertices. It used 48,291 vacancy intervals. On two labelled examples, one with the three cyclic returns and all four settings feasible, the two totals were 26 and 41. Among 972 possible marks, 588 accepted intervals were exact and 384 marks were refused for dependence on residual choices. The [earlier exact counter](counting-switch-positions-by-their-first-tight-prism-bounds.md) checked all the accepted results.
* In the five-root construction take four roots and two free positions. Give each root six children, every internal nonroot five children, and repeat each leaf edge to permit legal orbits. The simple residual trees of heights two and three have identical rooted induced balls of radius two. The activity-one bottom-up calculation, independently confirmed by the exact counter, gives marker probabilities $0.21052953$ and $0.73152277$. The difference exceeds $0.52$. Thus knowledge only of these rooted simple balls together with the path/return data cannot suffice for quarter error. This test withholds exterior degrees, graph order and parallel counts. The degree-five routine and the no-exception routine both refuse. The exact forest method works here.
* With the deeper four trees, use `X` touching every root and its first root twice, `Y` touching every root once. The otherwise free 15-position path `W` meets a disabled orbit. Keep the two-return transposition. The default key has unit weight after dividing by $Z(G)$. The two surviving nondefault settings both have weight $t=16Z(G-A)/Z(G)$ with the same four-element $A$. The activation probability is $`t/(1+2t)=0.48336858\ldots`$. Giving the two copies of $t$ separate ranges using the same three-layer bounds yields diameter $0.751136$. Cancelling gives $`[0.383054,0.483381]`$ with outward decimal rounding. For disjoint halves the returned interval was inside $`[0.239509,0.713702]`$. Five different roots in the [older obstruction](one-exceptional-triangle-at-the-degree-six-prism-marker.md) trigger refusal.
* To grow the cost of deleting to forests, connect consecutive six-cliques by one bridge per junction using distinct ports. Meet one interior vertex in each of four spaced cliques. Every cut to forests needs at least four vertices per clique. At 4, 16 and 64 cliques the existing cut heuristic found 16, 64 and 256 vertices. An independent two-state calculation using the supplied strip verified each returned interval. The last had 55,674 labels and probability $`0.6122137355\ldots`$ in $`[0.560996,0.624085]`$. A general strip reader can exploit that strip. The new bound needs no such information.
* The [physical check](../experiments/check_the_two_prism_names_touching_four_closed_orbits.py) starts from an already decoded carrier with $N=166288$ and 524,954 shuffled signed observations. Four isolated roots meet the first path. The second meets the first two and the third meets the last two. Default mass is 16. The three signal suffixes have mass one each. The competing setting contributes $4+2+1$. Thus the two sign conventions give labelled counts $(23,3)$ and $(3,23)$, both physical XOR probabilities $3/26$ at the floor. Taps were $(266249,266250)$ and $(264239,264240)$. Both signs and both exact sectors passed every measured pair, the actual energy and the two returned bits. The thermal and dyadic error allowance on these particular frames is below $`5\cdot10^{-199}`$. This run does not repeat microscopic print decoding.
* [SymmetricPrismVacancies.lean](../lean/SymmetricPrismVacancies.lean) verifies the reciprocal row, the two finite sums, probability diameter and constant budget. Multiplicity means repeating indices. Run `f="$PWD/lean/SymmetricPrismVacancies.lean"` then `cd ../math && lake env lean --trust=0 -DwarningAsError=true "$f"`. On Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`, `row`, `sectors`, `diameter` and `budget` each use `propext`, `Classical.choice` and `Quot.sound`. The local enumeration, path interpretation and thermal interface remain external to those declarations.
