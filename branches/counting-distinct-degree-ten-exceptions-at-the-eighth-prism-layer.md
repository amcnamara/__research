# Counting distinct degree-ten flags at the eighth prism layer

Family 947. Use [one recovered graph and the positive both-absent rotation](locating-the-last-degree-six-layer-at-one-measured-rotation.md) at the calibrated two-name prism tap. Keep the degree cap six at distances zero through seven from the nearer endpoint. Cap distance eight at ten, with no farther restriction. Count **distinct vertices of degree ten at distance eight** after all flag identifications, repeated-edge suppression and forced deletions. This count is denoted by $m$.

* With $`m\le750555`$ a polynomial-time classical draw of the two requested names has TV error strictly below $1/4$. This includes the recovered nonunit activities.
* At $m=750556$ a uniform quarter-error draw would give a randomized relative approximation of independent-set counts. The hard inputs use a single connected simple graph of unit flags, with one cell per conflict. Bipartite graphs give the separate $`\#\mathrm{BIS}`$ comparison. The converse from approximate counts and the conditional implications are as in [the count reduction](locating-the-last-degree-six-layer-at-one-measured-rotation.md#recovering-an-unknown-count).

These two implications locate the integer budget where a counting comparison becomes available. An unconditional computational lower bound would require a further argument. The new step beyond the uniform nine and ten tests at 626ac677 is to keep the number of distinct exceptions through a recursion in which one vertex can appear many times.

## What the receiver uses

Run [the numbered receiver](../experiments/receiving_colored_prism_joins_from_numbered_measurements.py) and the [flag extraction](../experiments/rotations_of_two_routed_colors_at_ranked_prism_joins.py) on the original pin and signed pair data. Grant the calibrated one-shore acquisition. It recovers the triple incidences, the actual marked rotation and its physical inversion. The surviving occupation weights are $`1,1/2,1/4,\ldots`$ and the empty choice always has positive mass. The marker membership probability at the floor is the reciprocal of one plus the sum of the two endpoint odds computed with the other endpoint deleted. Either output orientation at a fixed XOR is fair. Only the marker inversion changes the desired XOR.

[The new receiver](../experiments/distinct_terminal_degrees_in_the_numbered_prism_marker.py) checks the graph-distance caps and counts the actual exceptional vertices. Use the ordered vacancy recursion from [the preceding proof](locating-the-last-degree-six-layer-at-one-measured-rotation.md#a-finite-improvement-over-the-exact-width). The sole change to the interval calculation is to prefer a surviving unit neighbor of original degree at most six in the final upper bound. Specifically, at a terminal of activity $w$ with $d$ remaining neighbors start with $`[w2^{-d},w]`$. If a preferred neighbor survives, its conditional odds after deleting the terminal are at least $1/32$, so the upper endpoint is at most $32w/33$. The actual implementation may tighten further.

The analysis uses two five-child trees of depth eight. A child evaluates its odds after its parent and the parent's earlier neighbors are removed. Pad a missing child with zero odds and give its formal descendants any comparison labels prescribed below. Actual computation requires no calls for such a subtree. The proof uses all $`2\cdot5^8=781250`$ positions only as a denominator. It never tabulates them.

## A comparison interval for each separate branch

Write $`[l,u]`$ for a computed odds interval at a node. Construct comparison intervals $`[L,U]`$ above terminal pairs of the form $`[z,1]`$, for three possible $z$.
```math
z_{\rm ten}=1/512,\qquad z_{\rm nine}=1/256,\qquad z_{\rm short}=1/64 .
```
Use five children and unit activity throughout the comparison. Thus $`L=\prod_j(1+U_j)^{-1}`$ and $`U=\prod_j(1+L_j)^{-1}`$. The upper endpoints at even heights above the terminals are common to all comparison trees. At odd heights the lower endpoints are common.

We first show how comparison labels can give an upper bound on the final **width**, without requiring that every actual interval be contained in the comparison interval. At the roots $x,y$ put
```math
A=1+L_x+L_y,\qquad B=1+U_x+U_y,\qquad K=(B/A)^2.
```
Give each root exponent $`\theta=KL/U`$. Descend to a child with exponent
```math
\theta_{\rm child}
 = \frac{L_{\rm child}(1+U_{\rm child})}
 {U_{\rm child}(1+L_{\rm child})\theta_{\rm parent}} .
```
All exponents lie in $(0,1)$. Those one level above the terminals are in $(.208,.292)$. A terminal with the nine label has exponent below $1/25$. The [rational checker](../experiments/check_the_exact_terminal_budget_without_unfolding_the_prism_layer.py) encloses both coordinates at each level by iterating the two extreme terminal types and then encloses the exponents top down. Its outward grid is $`10^{-32}`$.

By [the child tangent at 0e891213](covering-degree-six-weighted-rotation-odds-at-the-two-name-prism-marker.md#sharp-continuous-bound), the assertion
```math
u/U\le(l/L)^\theta
```
propagates from children to parent. Indeed apply the tangent at one with exponent $`\theta_{\rm parent}`$ to $(1+u)/(1+U)$, then with the child exponent to $l/L$. The result for that child is bounded above by $(1+l)/(1+L)$. Multiply over children and invert. The parent's activity is at most its power. Zero padding satisfies the assertion directly. At the two roots the same tangent gives $`u-U\le K(l-L)`$ separately with the **same** slope. The [reciprocal width inequality](../lean/EightLayerPrismWeights.lean) bounds the final membership width by $1/A-1/B$. We are free to use unequal comparison trees.

### Terminal and last-parent rules

* A missing branch can take short labels throughout. Any terminal at actual distance less than eight can also use short, since its residual degree is at most five. A terminal of degree at most nine at distance eight can use nine. In each case the lower ratio $l/L$ is at least the activity and the upper ratio at most the activity. Ten is always allowed.
* If the path parent at depth seven has activity $`w\le1/2`$, assign short throughout its five children and prove the comparison at the parent directly. Here $L=1/32$, $U=(64/65)^5$, $`l\ge w/32`$, $`u\le w`$. Since $`\theta<1/2`$ and $`U>1/\sqrt2`$, the power inequality follows. This pays for all visits through a discounted parent.
* For a degree-ten terminal reached through a unit parent, check whether it has **another unit neighbor at distance seven**. If that neighbor was deleted then $`d\le8`$, and nine is valid. If it survives, $`l/L\ge w/2`$ with the nine label and $`u\le32w/33`$. This gives the required power inequality because $`(33/32)^{25}>2`$. Thus only a degree-ten terminal reached through its **sole** inward unit neighbor can need the ten label.

In particular a terminal with two inward contacts cannot be billed once for each parent. The surviving-neighbor argument alone would fail if the second parent were allowed an arbitrarily small activity.

### Earlier collisions

A path to a vertex at distance eight must increase the distance at every step. Consider the first point of such a path at an intermediate depth $i$ from one through seven where the vertex has two distinct neighbors at distance $i-1$. The parent uses one. Another uses one of the five child slots or leaves a padding slot if already deleted. Every terminal below that slot has distance less than eight or is missing. We can use short throughout this entire child subtree. If the node itself was handled by the discounted-parent rule this conclusion already holds.

That one child compensates for all four others. To see it let $`x_j,y_j,z_j`$ be the $j$-fold iterates of $`r\mapsto(1+r)^{-5}`$ from ten, nine and short respectively. At $j=7-i$, the checker verifies
```math
(1+z_j)(1+x_j)^4
\begin{cases}
> (1+y_j)^5 & j\text{ even},\\[0pt]
< (1+y_j)^5 & j\text{ odd}.
\end{cases}
```
It checks all $`0\le j\le7`$. These are the varying coordinates of the comparison child intervals. At even height smaller is more adverse and at odd height larger is more adverse. Consequently replacing the whole subtree by nine labels cannot decrease the final comparison width, even with all four remaining children initially as adverse as ten permits. This replacement is made in the bound on $1/A-1/B$, after the power comparison has already been proved.

Use the disjoint first such prefixes. All remaining ten labels lie on distance-increasing paths with unique inward predecessors through depth seven and a unique unit parent at the terminal. Each such terminal determines its entire path backwards, including its starting root. Thus at most $m$ ten labels remain. Change any remaining short labels to nine, which only enlarges the comparison width.

## The cost of placing at least 30,695 nine labels

When $`m\le750555`$ there are at least $`2\cdot5^8-m\ge30695`$ nine labels. We need a lower bound on the **sum** of the two comparison root lower endpoints. The upper endpoints remain fixed. It is enough to know the number of nine labels in a subtree, provided the lower bound allows all placements inside it.

At even height $i$ above the terminals, let $`g_i=5^{i/2}`$. Make a row of $`g_i+1`$ odds values $`v_{i,j}`$ indexed by $`0\le j\le g_i`$. Entry $j$ represents $`jg_i`$ nine labels. Start with $`v_{0,0}=1/512`$ and $`v_{0,1}=1/256`$. Given a row, compute the next row by
```math
a_j=(1+v_{i,j})^{-5},\qquad
v_{i+2,5j+r}=(1+a_j)^{-(5-r)}(1+a_{j+1})^{-r},
\qquad 0\le r<5 .
```
At the last index omit the exponent-zero factor. These values come from distributing five group indices as evenly as possible.

We claim the linear interpolation of $`\log(1+v_{i,j})`$ in the count $`jg_i`$ is a lower bound on the actual log denominator at even height $i$. At height eight we can also interpolate the **odds themselves**. Write $f$ for the current linear interpolation in log coordinates. All logs are natural. The following finite signs hold, checked by rational products without computing any logs.

1. The row increases and $`\log(1+v_{i,j})`$ has increasing differences. Indeed $`(1+v_{i,j})^2<(1+v_{i,j-1})(1+v_{i,j+1})`$. This also gives convexity of the odds row.
2. At each nonfinal row $`\log(1+a_j)`$ has decreasing differences, by the reverse product inequality.

For the induction, at a node two levels up, split the 25 grandchildren into five groups. Let $s$ be the number of nine labels in one group. Convexity of $f$ bounds the sum of that group's five log denominators below by $5f(s/5)$. The associated child vacancy is therefore at least
```math
V(5f(s/5)),\qquad V(x)=\frac{e^x}{1+e^x}.
```
The parent odds are the product of the five vacancies. On the intervals between successive group counts $`5jg_i`$, the function $5f(s/5)$ is affine and nonnegative. The map $V$ is concave there. At fixed other groups either the product, or the log of one plus the product, is concave as a function of this one group count. The [Lean check](../lean/DistinctPrismTerminals.lean) proves the two concavities.

Interpolate one group at a time. The answer is bounded below by a convex combination of values at corners of the five intervals. Their total counts average to the original total even though individual corners may have different totals. At a corner the group indices $`j_1,\ldots,j_5`$ are integers. The parent odds bound is $`1/\prod_t(1+a_{j_t})`$. At fixed sum of indices its minimum occurs with indices differing by at most one, by item 2. This is precisely the next row at the corresponding total count. Convexity in item 1 then allows averaging the corner bounds at the original count. This proves the induction including the odds version at the root.

Denote the last odds interpolation by $`f_8`$. Its grid spacing is 625. Applying convexity to the two roots gives
```math
L_x+L_y\ \ge\ 2f_8(30695/2)
=2\frac{555v_{8,24}+695v_{8,25}}{1250}.
```
The integer certificate uses rows of lengths 2, 6, 26, 126, 626. For upper endpoint $U$ equal to the eighth iterate from one it gives
```math
\frac{1}{1+2f_8(30695/2)}-\frac{1}{1+2U}
<0.499999999884 .
```
The physical draw rounds the inverted midpoint on the existing grid of $12k+12$ bits, where $k$ is the number of cells. Rounding and positive temperature together cost at most $`2^{-12k-11}`$. There must be at least two cells for the two routed nominations to have successors in distinct cells. Even at $k=2$ half this width plus the error is below .249999999971. Larger files have more slack. The algorithm and bit complexity follow the [finite-width orientation](locating-the-last-degree-six-layer-at-one-measured-rotation.md#a-finite-improvement-over-the-exact-width). The number of extra terminal contacts examined is bounded by nine per arrival.

## An attainable comparison with 750,556 exceptional flags

The upper calculation needs a convex lower bound at a half-integer. For the lower direction we use an actual placement. Give **each** arm 15,347 nine labels. Recursively at height $`i>0`$ and total $c$, split $c$ into groups of $`5^{\lfloor i/2\rfloor}`$. Distribute the whole groups as evenly as possible among the five children and put the remainder on the first child receiving the smaller number of groups. If all are equal, use the first child. This never exceeds the child's capacity because that capacity is a multiple of the group size. The number of ten labels is $2(5^8-15347)=750556$.

Use eight actual child leaves at each nine label and nine at each ten label. Thus every exceptional terminal is a **distinct** vertex of degree ten. Connect all 3,500,278 bank-facing leaves on the arm to that arm's own bank as in [the two-bank reduction](locating-the-last-degree-six-layer-at-one-measured-rotation.md#two-independent-banks-in-the-same-graph). The full graph and its unit contacts are constructed only when a sampler query is needed. The test uses the following integer compression. With bank empty the terminal pair of vacant and occupied counts is $(2^8,1)$ or $(2^9,1)$ respectively. Combine children by
```math
(u,v)=\left(\prod_i(u_i+v_i),\ \prod_i u_i\right).
```
Memoizing by height and remaining count uses 23 pairs for this placement. With bank occupied all these leaves are absent and the regular height-eight pair applies. The absolute difference of the two pure XOR probabilities lies strictly between .500000000153 and .500000000154. There is no extrapolation from rounded values in this comparison.

The [implemented profile](../experiments/distinct_terminal_degrees_in_the_numbered_prism_marker.py) plugs into [the original signed count comparison](../experiments/two_arms_before_an_unrestricted_prism_bank.py) using `lower_comparison().estimate`. The full query still supplies the clauses, pins, disjoint signed pairs and two names only. The vacant-count offset is 3,173,812. Slack $`s=2^{-34}`$ works after the quarter error. The ambiguity band is 39. As a compact control use the bipartite six-cycle with 1,600 copies on each arm. Bank sizes 3,175,643 and 3,175,723 give floor XOR probabilities .102532470567… and .602532470720…. The strict gap exceeds .500000000145. These inputs have over 22 trillion cells apiece. The same temperature allowance is smaller than $s/4$ on all reduction queries. For relative error $1/5$ and failure $1/100$ this example has at most 13 comparisons of $`22\cdot2^{68}`$ draws. This is an asymptotic reduction with large constants. No full-size probability experiment was attempted.

## Repeated physical names and the scope of the replay

The [shared-contact checker](../experiments/check_shared_terminal_contacts_at_a_numbered_prism_marker.py) uses the predecoded numbered prism frame. It withholds the flag graph, routes, activities, parent relations and terminal identities from `ReceivedJoin`. At 32 cells all four controls have $N=98572$, the same default, 311,114 signed comparisons and tap $(157319,157320)$. There are two paths through a common distance-six prefix. A separate vertex-deletion count prices each source. The two measured parities are recovered after the physical inversion.

| Distance-eight contacts | Exceptional names | Counts for XOR one, zero | Radius-eight coin error bound |
|---|---:|---:|---:|
| One ten shared by two parents, with one private padding cell | 1 | 131979, 138924 | .000097 |
| Same, with the second parent discounted by one unary cell instead | 1 | 69005, 72609 | .000104 |
| Separate ten and nine | 1 | 66015, 69489 | .000076 |
| Separate tens | 2 | 87806, 92427 | .000077 |

The direct count includes the three private choices in the first case and the two vacant-parent choices in the second. Both marker values on all four inputs lifted to full free names satisfying every measured pair at zero energy excess. Vertex deletion also checked all six mixtures on a smaller five-child bipartite comparison. The old pendant/twin reader and the original uniform six-contact traversal declined on all four numbered inputs. The older coarse coin returned one half and was already accurate enough on these small cases. The new guarantee is for the full budget. This replay starts after physical frame recognition. The [preceding two-layout control](locating-the-last-degree-six-layer-at-one-measured-rotation.md#same-two-names-on-both-physical-layouts) separately exercises receipt from signed clauses.

**Evidence.** The [grid inequalities](../experiments/check_the_exact_terminal_budget_without_unfolding_the_prism_layer.py) were signed at abecb051. [Lean](../lean/DistinctPrismTerminals.lean) at ed3ddbb5 checks `vac_deriv`, `vac_concave` and `two_levels`, using [Mathlib's derivative criterion](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Convex/Deriv.lean#L55). Lean 4.19.0 with mathlib c44e0c8e passed `lake env lean --trust=0 -DwarningAsError=true`, with only propext, Classical.choice and Quot.sound. The finite inequalities, path accounting and capture of the marker are checked separately as described above. A clean signed 6d05d4ad archive passed the grid test, the comparison and the `bundles` invocation, the prior uniform cap suite and all three Lean declarations. The 16-line bundle receipt and the prior uniform-cap receipt matched their original outputs byte for byte.
