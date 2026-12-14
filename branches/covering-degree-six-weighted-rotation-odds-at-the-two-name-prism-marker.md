# Weighted rotation odds at two unmeasured prism names

Family 947. The [degree-seven comparison](testing-a-degree-seven-ceiling-on-the-entire-two-route-prism-conflict-graph.md) at 92e1b665 treats the unit case. Here allow all the inactive multiplicities, repetitions, circuit identifications and forced flags recognized by the [two-route reader](when-a-two-route-prism-marker-needs-no-completion-count.md) at 60d5b2e5. Retain **one** acquired conflict graph. There is no unknown mixture between two old shores.

**Decision.** On this image, maximum degree six after identifications and forced deletions suffices for a polynomial classical draw of the two physical names, with total variation strictly below $1/4$. Count distinct positive neighbors. The result also holds for the XOR alone. For the difficult rotation, eight layers suffice, and if either marked endpoint has a positive nonunit activity, two suffice. The continuous calculation below works even for arbitrary real activities in $`[0,1]`$. The numbered source gives dyadic activities. It also supplies the sign needed to interpret the marker. The genuine guarded SAT compiler has a [separate obstruction to this local parser](reading-the-guarded-sat-marker-after-both-prism-splits.md). Neither unrestricted project objective follows.

## From the received file to the two required odds

Run [ReceivedJoin](../experiments/receiving_colored_prism_joins_from_numbered_measurements.py) on the numbered receiver, frame pins, disjoint measured pairs and two untouched names. Grant the [calibrated acquisition and elimination](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md). It recovers the labelled triples, the distinguished label, the inversion bit and the single surviving ground shore. At fixed logical choice the first requested name is fair. The second differs from it by membership of the distinguished label XOR the inversion bit. All logical choices at the minimum have equal lift mass.

Run [RotationFactors](../experiments/rotations_of_two_routed_colors_at_ranked_prism_joins.py) before the pruning test. On each admitted three-by-three projected cell with a private color the three rotations are the possible local answers. A shared missing color equates the nominated rotations around its circuit. Merge circuits nominating the same rotation, then apply the following rules from the earlier range test.

* A unary choice can have two rotations at zero and one at one. Its flag then gains a factor of $1/2$ in its occupied-to-vacant weight.
* Nominating different rotations with one identified flag forces that flag to zero. Deleting it and its incident exclusions is exact. No positive neighbor must be occupied as a result.
* Distinct remaining flags in a binary cell conflict. Each allowed state $00,10,01$ has one choice there. Repeated conflicts impose just one simple edge. After cancelling constants the weight of an independent set is the product of its flag activities.

Keep the actual local multiplicity of a marked rotation. Private, incompatible, merged, one-route and nominated cases use [the old certified coin](../experiments/two_route_marker_odds_without_counting_prism_completions.py) unchanged. In particular a forbidden rotation has no ground mass, and one of two inactive rotations gets only half the inactive mass. For $00$ with one endpoint forced, the event reduces to absence of the other flag, and both forced give probability one. The old bounds suffice here as well.

It remains to price $00$ on a **positive marked edge** $ij$. Write $a$ for the occupied-to-vacant ratio of $i$ after deleting $j$, and $b'$ for the analogous ratio of $j$ after deleting $i$. Both denominators count the same configurations, on the graph without either endpoint. Thus the probability is $1/(1+a+b')$.

At a vertex $v$ in the current induced graph, order the remaining neighbors $`u_1,\ldots,u_d`$. Delete $v$, and when computing the ratio $`R_k`$ at $`u_k`$ delete the earlier neighbors too. Then

```math
R_v=\lambda_v\prod_{k=1}^d(1+R_k)^{-1}.
```

This is a chain of conditional vacancy probabilities. It permits shared neighbors and cycles. No independence assumption between the two trees or between the children is needed. Each recursive call has lost the parent edge and thus has at most $b$ children at maximum degree $b+1$. At radius zero use the interval $`[\lambda_v2^{-b},\lambda_v]`$. At positive radius, if the children have intervals $`[l_k,u_k]`$, take $`l=\lambda_v/\prod(1+u_k)`$ and $`u=\lambda_v/\prod(1+l_k)`$. Only known weights out to the specified radius are used. The cap at a boundary vertex can be granted by the input promise or checked on the acquired graph.

## Sharp continuous bound

This step applies for all $`b\ge2`$ and every integer depth $`h\ge0`$. Let $`L=L_h,U=U_h`$ be the extreme ratios of the regular unit tree,

```math
L_0=2^{-b},\qquad U_0=1,\qquad
L_{h+1}=(1+U_h)^{-b},\quad U_{h+1}=(1+L_h)^{-b}.
```

They increase and decrease respectively, by induction, with $`0\lt L\le U`$. Set $r=L(1+U)/(U(1+L))$. It increases with depth, and $`4LU\le1`$ because $`L\le (1+U)^{-b}`$ and $`4U\le(1+U)^2`$.

The prior extremal comparison is [Weitz, *Counting independent sets up to the tree threshold*, STOC 2006, Lemma 4.2](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf#page=12). Both ratio inequalities matter. They give $`uL\le lU`$ and $`(1+u)(1+L)\le(1+l)(1+U)`$ on the full tree with variable activities. Missing children are zero activities. The truncation above can equivalently add a layer of unit descendants following each boundary vertex, with the next level fixed alternately free of occupations or all occupied so as to obtain the two extremal leaf inputs. For the common two-end slope below, the first ratio is useful below the regular lower endpoint and the second above it. The [unit enclosure](connected-unit-counts-from-a-prism-edge-with-equal-neighborhoods.md) at 92bd2e2f used finite rounded intervals. Here is a direct calculation with powers, including the exact convention for truncation. It needs no decay or uniqueness premise.

**Power inequality.** For each $`\theta\in[r,1]`$ the exact interval at this vertex satisfies

```math
u/U\le(l/L)^\theta.
```

At depth zero both normalized ends are the same activity in $`[0,1]`$. Suppose the assertion holds at depth $h$. Pad to $b$ children with activity zero. Write $`\theta'`$ for a permitted exponent one level higher, and $`\rho=r/\theta'\in(0,1]`$. Since $`\theta'\le1`$ we have $`\rho\ge r`$. Apply the induction hypothesis and twice use $`z^t\le1+t(z-1)`$ at $`0\lt t\le1,z\ge0`$. For each child,

```math
\begin{aligned}
\left(\frac{1+u}{1+U}\right)^{\theta'}
&\le 1+\theta'\frac{u-U}{1+U}\\[0pt]
&\le 1+\theta'\rho\frac{U}{1+U}\left(\frac lL-1\right)
=\frac{1+l}{1+L}.
\end{aligned}
```

Multiply and invert. The parent activity $`\lambda`$ on the left is at most $`\lambda^{\theta'}`$ on the right. This proves the induction, including a zero parent. The same calculation takes **any** common cap on child count by padding. If the root has a known smaller number $d$ of children, one can use $`A=(1+U)^{-d}, B=(1+L)^{-d}`$ there. The calculation permits every root exponent $`\theta'\in[r,1]`$ with $r$ referring to the child level.

**Two endpoints.** Take marked activities $x,y$, let $s=x+y$, and assume $`1\le s\le2`$. Compute both root intervals with root activity one, retaining all other activities. Restore $x,y$ as multipliers. For the resulting sums $`l_*,u_*`$ of the two lower and upper ratios respectively,

```math
\frac1{1+l_*}-\frac1{1+u_*}
\ \le\ \frac1{1+sL}-\frac1{1+sU}.
```

Indeed put $K=((1+sU)/(1+sL))^2$. This lies between $(1+U)/(1+L)$ and $U/L$. The first inequality uses $`s\ge1`$ and the second follows from $`(U-L)(1-s^2LU)\ge0`$. At each unit root take $`\theta=KL/U`$ and use the tangent at one again, obtaining $`u-U\le K(l-L)`$. This last line also follows immediately from the two Weitz inequalities by splitting on $`l\le L`$ or $`l\ge L`$. Multiply by the two marked activities and add. This gives $`u_*-sU\le K(l_*-sL)`$, which proves the displayed bound. To see this last implication without division by a variable of unknown sign, put $A=1+sL$, $B=1+sU$, $`a=1+l_*`$, $`c=1+u_*`$. Then

```math
B^2\big((B-A)ac-AB(c-a)\big)
=(B-A)A^2(c-B)^2
+\big((B-A)c+AB\big)\big(B^2(a-A)-A^2(c-B)\big)\ge0.
```

For $`s\le1`$ the original finite coarse lower endpoints already give strict width below one half on a positive edge. The right-hand side of the two-end bound is increasing in $`s\le2`$ since $`s^2LU\le1`$. In particular the regular **unit** tree maximizes the width at every depth, including over positive nonunit weights with $`s\ge1`$. For $`s<1`$ and arbitrary depth one can instead normalize the second root when applying the general tangent with the original cap $s=2$, padding the missing weight by the interval $`[0,0]`$. Indeed that interval satisfies $`0-U\le K(0-L)`$ by $`K\le U/L`$, so a convex combination preserves the same two-end upper bound.

For a fixed $`s\in[1,2]`$ these bounds are exact for information given by the induced weighted radius-$`h`$ graph at the edge. Use the two regular trees joined at their roots, with the prescribed root activities and all other activities one. Either stop with leaves at depth $h$ or extend every leaf one further full layer. The two actual values give opposite ends of the enclosure. Root-side realizations are simultaneous, because the only between-tree contact is the marked edge. This statement is about an induced ball with activities, excluding incident degrees outside its boundary and global file information. It does not restrict a reader that traverses the whole file.

## Consequence on the recovered graph

For $b=5$ the exact width at $s=2$ is between .50021716 and .50021717 at depth seven, and between .49609280 and .49609281 at depth eight. At $s=3/2$ it is between .51779583 and .51779584 at depth one and between .49903008 and .49903009 at depth two. These inequalities can be checked with rational denominators by iterating the two recursions and comparing positive cross-products. In particular **two layers suffice** if one marked endpoint is nonunit and neither is forced. This follows from the dyadic activity rule and monotonicity up to $s=2$. At $`s\le1`$ even the radius-zero box with both lower endpoints at least $1/32$ times activity has width at most $1-1/2-1/33$.

[The implemented eight-layer rule](../experiments/eight_layers_of_weighted_flags_at_the_two_route_prism_marker.py), b795c6f8, uses fixed grid $D=8192$. Start each product at $(D,D)$, append a child interval $(l,u)$ by
```math
(a,b)\longmapsto
\left(\left\lfloor\frac{Da}{D+u}\right\rfloor,
      \left\lceil\frac{Db}{D+l}\right\rceil\right),
```
then multiply by the current activity and round outward. At depth zero multiply $`[D/32,D]`$ by the activity and round outward. Take the reciprocal interval for $00$ from the sum of the two separate root intervals. Intersect with the old range. The actual traversal can also admit high degrees outside its truncated calls.

[Exact integer check](../experiments/check_the_continuous_weight_envelope_for_two_prism_flags.py). At each level take products of lengths zero through five in all orders, discarding contained intervals after each operation. A wider child or product preserves containment at every subsequent step. For a product $(a,b)$ after scaling by an arbitrary $`\lambda\in[0,1]`$, condition on $`j=\lfloor\lambda a\rfloor`$. When $`a>0`$, an upper end is $`\min(b,\lceil b(j+1)/a\rceil)`$ for $`0\le j\le a`$. When $a=0$ retain $(0,b)$. Take the union and discard contained intervals again. Thus a finite list covers even the continuum. At the initial leaf and eight consecutive levels the lists have sizes

```math
256,\ 1370,\ 1513,\ 1903,\ 1989,\ 2173,\ 2223,\ 2331,\ 2363.
```

All 5583769 ordered pairs have probability width at most $183936/369083$, with the largest using $(480,6228)$ twice. Every cross-product used by the maximization is at most $`18D^4<2^{63}`$. At grid 4096 this continuous envelope instead reaches $`740096/1478395>1/2`$. That is a loss of the particular rounding proof. At the smaller grid the dyadic-only calculation still gives $5890048/11807781$, and the unit calculation reproduces $5885952/11803207$. An independent check against direct ground sums covers 144 small graphs with repeated conflicts and additional rational weights.

Apply the measured inversion bit before rounding the midpoint down to $12k+12$ binary places for $k$ cells. The [earlier signed coin](../experiments/two_route_marker_odds_without_counting_prism_completions.py) checks $`0\lt q<2^{-(N+12k+12)}`$ for the single-gap penalty on $N$ logical spins. Thus all above-floor outcomes cost less than $`2^{-12k-12}`$ by the factor $2^N$, and rounding costs at most that again. For the new case the joint error is at most

```math
\frac{183936}{2\cdot369083}+2^{-23}<\frac14.
```

For the other cases use the old strict bounds. Generate the signed coin and an independent fair first bit, then use the coin to set their XOR. Acquisition uses [the numbered decoder](../experiments/packed_numbered_prism_three_cycle_inputs.py), including frame and observation checks. After acquisition at most $`2\sum_{i=0}^8 5^i=976562`$ odds calls suffice. Only the original weights, final inversion and error comparisons need more than constant precision. All activity exponents sum to at most $k$. Invalid structures can be rejected before this traversal, and a call with excessive branching can return outside the promise. The finite packed printer has its own machine address limit. The graph and the mathematical procedure use ordinary polynomial bit complexity.

## Five properly signed cells

The [numbered replay](../experiments/check_signed_weighted_rotations_on_the_two_numbered_prism_taps.py) constructs three five-cell programs. In each layout all use the same signed base file with 15428 logical spins and 1388520 pins, 48674 measured pairs and two untouched names. The receiver gets the original shuffled rows, pins, measurements and taps. It gets no cell labels, conflict graph, inversion or count. It first draws its two bits. A separate labelled count on the acquired triples and both extremes of the positive-temperature remainder test the **law** of that draw.

| Layout | Base clause rows | SHA-256 of the ordered signed file |
|---|---:|---|
| Bare | 57160740 | `ced3b812a09604c32e3a1cd1bf7359fb93d795d536e50032fee38d5b97c3fd0f` |
| Decorated | 75211500 | `604363c767675cd047fe57c90e795fa7a758528bcf60d9b340fb00b2443b1ba5` |

Each edge of the square is one binary cell. A unary nomination on an unmarked vertex gives it activity $1/2$. The ground counts omitting and including the marked $00$ label are $(7,5)$. The older interval $`[5/12,6/13]`$ contracts to $`[5/12,8192/19659]`$, of width $1/26212$. A triangle with a repeated marked conflict and one half-weight marked end gives $(3,4)$. A tied circuit also negotiating a separate conflict has activity zero. The marked $00$ rotation on its edge to a positive neighbor has $(2,2)$ and the forbidden nomination has $(4,0)$. All supported inversions gave the intended signed law, seven tests per layout. The earlier method already passes these small files.

For a direct lift control use the ordinary labelled selector in each sector on the square. Below are actual pairs and costs in order of **membership** zero, one. In the bare case the marked edge is uninverted, in the decorated case inverted. Each base cost comes from a full signed-clause scan. Each registered cost multiplies the variable part by 30887 and retains the fixed part, as specified in the receiver. The common threshold is $75054712950/16$.

| Layout | Pairs | Base costs | Registered costs | Registered after deterministic repair |
|---|---|---|---|---|
| Bare | 11, 10 | 282192, 282190 | 4692020022, 4691958248 | 342420021, 342172925 |
| Decorated | 01, 00 | 282301, 282172 | 4701007957, 4697023534 | 339485574, 338867834 |

Each unmodified word exceeds the threshold. The verifier repair preserves the taps, pins, measured links and spins, and both repaired words pass on each layout. The repair is a separate deterministic control. The marginal sampler does not require or perform it.

## Least sufficient radius with the marked degrees supplied

Fix the $00$ marker and the global cap six. Give a local rule the inversion bit, the two outside degrees $d,e$ at the marked flags and the induced weighted ball of radius $h$ around them, including all internal collisions. Give it the file size if desired. It sees no outside neighbors of a boundary vertex or other global wiring. This prices a summary **after** acquisition. It places no locality restriction on the acquisition algorithm.

The [exact interval reader and table check](../experiments/which_weighted_prism_flags_need_the_eighth_layer.py) at c37250dc give the full table for positive dyadic activities. Put the smaller activity $x$ first, and break a tie by putting the smaller degree first. Every row that needs a positive radius has second activity one. Every unlisted case needs radius zero.

| $x$ | $d$ | $e$ | Minimum radius | Width witnessed one level earlier, lower bound | Sufficient width, upper bound |
|---:|---:|---:|---:|---:|---:|
| 1 | 3 | 4 | 1 | .508771 | .484453 |
| 1 | 3 | 5 | 2 | .503751 | .471322 |
| 1 | 4 | 4 | 2 | .527666 | .494912 |
| 1 | 4 | 5 | 4 | .506658 | .492482 |
| 1 | 5 | 5 | 8 | .500217 | .496093 |
| 1/2 | 3 | 5 | 1 | .514284 | .482004 |
| 1/2 | 4 | 4 | 1 | .514284 | .484415 |
| 1/2 | 4 | 5 | 2 | .506296 | .484876 |
| 1/2 | 5 | 4 | 1 | .527535 | .495176 |
| 1/2 | 5 | 5 | 2 | .517795 | .499031 |
| 1/4 | 4 | 5 | 1 | .510778 | .474095 |
| 1/4 | 5 | 5 | 1 | .517960 | .479721 |

Here is the calculation for unequal outside degrees. At depth zero use the supplied degree in the leaf bound. For $`h\ge1`$ set $`L=L_{h-1},U=U_{h-1}`$. For $i=d,e$ write $`A_i=(1+U)^{-i}`$ and $`B_i=(1+L)^{-i}`$. At depth zero take instead $`A_i=2^{-i}, B_i=1`$. Put

```math
p=xA_d+A_e,\qquad q=xB_d+B_e,\qquad
K=\left(\frac{1+q}{1+p}\right)^2 .
```

For each positive sufficient radius and each tested positive predecessor the checker verifies $`r\le KA_i/B_i\le1`$ for both $i$, where $r$ is at the child level. Hence the same slope $K$ is valid on both ends by the root variant of the power inequality. The numerator comparison above with $A=1+p,B=1+q$ gives width at most $1/(1+p)-1/(1+q)$. For zero radius the formula follows directly. Outward rounding after each child-level update to multiples of $`10^{-24}`$ and rational inequalities suffice. The unlisted cases reduce to $`x\in\{1,1/2,1/4\}`$, the previously handled total activity at most one or the total at most $9/8$. At this last cap the crude bound is $256/265-8/17$, by monotonicity of $1/(1+s/32)-1/(1+s)$. All sufficient widths are below .4991. Exact recursion on the indicated ball uses rational products of polynomial bit length since it has bounded depth and branching. The same rounded coin and thermal correction fit the slack.

For sharpness use separate incident branches on each end. For positive predecessor radius make every nonroot internal site have five descendants. Stop at the boundary or continue all branches one level. At predecessor radius zero keep the supplied outside degrees, taking separate neighbors with activity one or $`2^{-20}`$ and no further neighbors. Thus the external inputs are **positive** even in the small-activity case. In all rows the witnessed difference exceeds .5001. The two thermal errors are each below $`2^{-24}`$, so a single prediction cannot be within $1/4$ of both laws. The projection from pairs to XOR preserves this obstruction.

These are actual two-route choices. Duplicate each edge contact for valid circuit lengths, insert the appropriate number of single-nomination cells per discounted vertex, and use the identity default with inverted $00$ tap. At each cell use the Latin square colored by row plus column mod three, routing the nominated corners in the first row to successive uses of the same flag. One or two nominated corners are distinct from the diagonal. The [earlier acquisition](joining-shared-color-parities-at-both-values-of-the-prism-marker.md) applies. Padding by no-route cells equalizes the number of cells in opposed continuations without affecting the normalized law. The physical comparison counts, file size and common temperature then agree. Twenty-four finite flag controls exercise every positive-depth branch. The sharpness checks for the largest regular trees use exact recurrences instead of generating the files.

## A growing miss for the earlier refined coin

The [weighted grid test](../experiments/testing_weighted_prism_markers_above_an_arbitrary_grid.py) gives two connected graphs with the same complete weighted radius-two ball, the same number of vertices and edges, the same activities and the same marker inversion. Use a square torus of side $`t\ge5`$. Join the marked adjacent flags to the same five mutually nonadjacent flags. Each of the five has four private children. Exactly one child has weight $1/2$ and a link to a fixed torus site. All other activities are one. Add 99 more vertices.

* In the first graph put four leaves on the half-weight child and five on each of the other 19 children.
* In the second make the 99 vertices a path, attaching it to a different torus site.

All positive degrees are at most six. There are $126+t^2$ vertices, $131+2t^2$ distinct edges and $263+4t^2$ cells after duplicating each edge and adding one unary choice. Both graphs contain an induced cycle of length at least five. The [exact leaf and twin routine](../experiments/rotations_of_two_routed_colors_at_ranked_prism_joins.py) cannot finish. Removing a leaf or isolate preserves the cycle. When a twin on the cycle is removed, its mate is outside the cycle, since the cycle has no twins. Substitute the mate.

Condition on the whole torus, and the attached path when present. For child $j$ of neighbor $i$, let $`a_{ij}`$ be the number of its private leaves and $`z_{ij}`$ its activity, reset to zero if the torus blocks it. Before either marked flag is active let

```math
R_i=\prod_j \frac{2^{a_{ij}}}{2^{a_{ij}}+z_{ij}},
\qquad A=\prod_{i=1}^5(1+R_i).
```

The $00$ rate is $A/(A+2)$, since either active endpoint forbids all five common neighbors. In the first graph each child vacancy is at least $32/33$, so the rate exceeds .92232. In the second four neighbors have $`R_i=1/16`$ and the fifth has at most $1/8$, so the rate is below .41755. Both statements survive arbitrary reweighting by compatible exteriors. In particular the two true XOR probabilities differ by more than one half even after charging heat.

For every instance the old refined interval for $00$ is $`[13/37,16/17]`$. The smallest neighborhood product at a common neighbor is $8(1+1/2)=12$, so both upper odds are $12/13$. The lower odds are $1/32$. Thus its inverted midpoint is approximately .353736089, missing the first graph by more than .27 even with thermal allowance. The signed comparison uses the ordinary recovered program order, with a rigorous upper bound on the single-gap penalty. The penalty check does not change the returned coin.

At sides 5, 8, 17 and 32 both earlier pruning runs declined and both earlier midpoints agreed. At side 32 both programs use 4359 cells, 39231 ordered triples and $N=13417040$ logical spins. The eight-layer rounded reader gives XOR .077477290 versus .589845428. The exact interval reader gives .077435329 versus .589865327. These runs use the actual ordered programs and the calibrated bound. Only the smaller controls above were physically printed. An algorithm with the global wiring can make different decisions from the local rule.

## Verification scope

[Lean checks](../lean/EightLayerPrismWeights.lean), 49ea9943, prove the child tangent, both slope bounds, the alternative use of the two prior ratios and the passage to reciprocal width. The first uses [Mathlib’s real Bernoulli inequality](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Convex/SpecificFunctions/Basic.lean#L160). All five declarations checked at trust zero with Lean 4.19.0 and mathlib c44e0c8e, with only propext, Classical.choice and Quot.sound. The tree induction, parser and table coverage are the arguments and checks above. The signed b33c5bc2 archive reproduced the 18-line numbered receipt byte for byte, including both base-file hashes and all eight full-word prices.
