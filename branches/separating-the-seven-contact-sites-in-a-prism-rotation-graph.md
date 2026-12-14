# Distance five suffices between seven-contact sites at one prism edge

Family 947. Use the [numbered three-cycle receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) with one surviving shore and a [two-route marker](when-a-two-route-prism-marker-needs-no-completion-count.md). Use graph distance in the acquired simple conflict graph on the positive flags. A seven-contact site has seven distinct neighbors. The two requested names are outside the supplied pair measurements.

* At maximum degree seven, if distinct seven-contact sites are at distance **at least five**, a classical polynomial-time algorithm samples the named pair within total variation $1/4$. The bound permits a seven at the marker itself. It permits all the recovered activities in $`[0,1]`$, including the forced cases.
* Change five to **four**. Already on simple connected unit graphs of minimum degree two with the positive both-absent marker, a uniform polynomial-time quantum quarter sampler exists if and only if $`\mathrm{NP}\subseteq\mathrm{BQP}`$. This holds for either physical sign and for the XOR alone. The forward implication uses a comparison on the full input. Separately, no fixed-radius rule on the acquired marked graph works even with its order and size supplied.

This is a threshold for the indicated guarantee and reduction. It does not separate complexity classes. Under the external premise $`\mathrm{P}=\mathrm{BQP}`$ a general quantum sampler for the second class would imply $`\mathrm{P}=\mathrm{NP}`$. Its existence remains open.

## What changes relative to the earlier tests

The [degree-six weighted proof](covering-degree-six-weighted-rotation-odds-at-the-two-name-prism-marker.md) bounds every branch by five children. The [degree-seven error threshold](locating-the-error-threshold-for-one-unit-rotation-under-seven-contacts.md) allows six children everywhere and certifies error about .29534. At depth 160 in ordinary five-child arms, beginning with $`[0,1]`$, the width at the pair is about .481736. Giving six children just to one root raises this to .496137. Giving them to both raises it to .511359. Recurring sevens require a different calculation.

[Sinclair, Srivastava, Štefankovič and Yin, Theorem 1.1](https://arxiv.org/pdf/1410.2595#page=4) requires activity strictly below the critical value for the connective constant bound. Even branching five gives $`5^5/4^6<1`$. The test therefore does not supply the required quarter error using that bound. The operation here uses a fixed width for **one** exposed edge. It allows the boundary influence to stay positive.

Run `ReceivedJoin` on the decoded numbered frame, pins, observations and tap. Its sign, triples, physical power and marked label are the inputs to the [new estimator](../experiments/five_steps_between_seven_contact_prism_flags.py). Use `RotationFactors` to identify the routes, consolidate repeated contacts, drop forced sites and read the activities. The established coin suffices on every other marker and when a marked site is forced. The remaining marker has two distinct positive adjacent endpoints $x,y$. Let $`R_x`$ be the occupation odds at $x$ after deleting $y$, and define $`R_y`$ symmetrically. Both ratios use the same denominator. The membership probability is
```math
p=1/(1+R_x+R_y).
```
The first name is fair and the second differs from it by membership XOR physical inversion. Conditional lift multiplicities are constant. Thus the absolute error in $p$ is the joint ground error.

## Local types in a graph with coincidences

In the current residual graph, order the children of $v$ deterministically. The chain rule for making its neighbors vacant gives
```math
R_v=\lambda_v\prod_i(1+R_i)^{-1},
```
where child $i$ deletes $v$ and its earlier siblings, retaining the inherited deletions. Compare [Weitz, Lemma 4.2 and the ordered tree](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf#page=12). This is an ordered computation, without a product-law assumption on the actual neighbors. The opposite root counts as the first deletion. Call an occurrence $H$ when it still has **six children**. At the cut count the children it would have. It must be a seven in the graph.

Every downward subtree of height two contains at most one $H$. Two different sites would be at distance at most four. A site cannot repeat along one path. Suppose instead that it occurs via two different first children. On the later path the earlier first child is deleted. If that child was the site, it cannot occur. Otherwise it was another neighbor of the site in addition to the later parent. The site has at most five children there. This last check is essential for shared grandchildren.

An ordinary occurrence with an $H$ child has type $A$. Type $B$ means ordinary with no $H$ child. Types $C,D$ require that the first downward $H$ be at distance at least three, four respectively, allowing none. The following lists bound the numbers of children. Missing entries cost one in a product.

| Parent | Allowed upper list |
|---|---|
| $H$ | six $D$ |
| $A$ | one $H$ and four $B$ |
| $B$ | five $B$, with at most one replaced by $A$ |
| $C$ | five $B$ |
| $D$ | five $C$ |

The first row uses distance five and deletion on a path. The middle rows use the two-level observation. At the top, if either root is $H$, the other has type $D$ since the high root is deleted there. Otherwise both are ordinary. Identifications may improve these lists.

## A rational width certificate

Let $`[l,u]`$ be the interval computed at a visit. Use $`[\lambda 2^{-d},\lambda]`$ at the cut with $d$ remaining children. Elsewhere take products with reversed endpoints. Take $Q=16$ and store for each type and $`0\le i\le Q`$ a number $`C_i\ge1`$ bounding
```math
(1+u)^{i/Q}/(1+l).
```
The crude cap at every depth is the larger of one and $`2^{i/Q}/(1+2^{-b})`$, with $b=6$ for $H$ and 5 otherwise. Indeed $`l\ge\lambda 2^{-b}`$ and $`u\le\lambda`$. For $`i\ge1`$ the positive term in the log derivative of the crude quotient in $`\lambda`$ is at least $1/32$ and the subtracted term at most $1/32$. At $i=0$ use one.

For $r=j/Q$ with $`0\lt j\lt Q`$, multiply child bounds $`C_j`$ using the table, taking the maximum over alternatives. The product $`D_j`$ bounds $u/l^r$ since the leftover activity factor is $`\lambda^{1-r}\le1`$. For $`\theta=i/Q>0`$ choose $`y>0`$ and set
```math
a=\theta r,\qquad x=\frac{ay}{1+(1-a)y},\qquad D_j x^r\le y.
```
Then $`u/y\le(l/x)^r`$ and $`\theta r y/(1+y)=x/(1+x)`$. The two power tangents in [child_tangent](../lean/EightLayerPrismWeights.lean) imply
```math
\left(\frac{1+u}{1+y}\right)^\theta\le\frac{1+l}{1+x}.
```
Thus $`(1+y)^\theta/(1+x)`$ is another cap. Minimize over the certified choices, retaining at least one. The checker uses grid $`2^{-28}`$ for $y$ up to two and for the outward caps. It searches for the first valid $y$ by the increasing product $`y^{Q-j}(1+(1-a)y)^j`$, checking powers by integer comparison. A skipped choice leaves the previous bound valid.

At the two roots fix $k=223/100$. Now use $x=ry/k^2$ and again require $`D_jx^r\le y`$. Concavity gives $`u\le k^2l+(1-r)y`$. Choose the least certified intercept at each root, allowing one as fallback. If the two intercepts sum to $I$, put
```math
a=1+l_x+l_y,\qquad c=1+u_x+u_y,\qquad
H_0=k^2-1-I.
```
Thus $`c\le k^2a-H_0`$. For positive $`H_0`$ the width is bounded by
```math
 1/a-1/c\le (k-1)^2/H_0,\qquad
 (k-1)^2ac-(k^2a-c)(c-a)=(c-ka)^2.
```
At depth 18 the verified bounds are $451240001536/903848211061$ for $H,D$ and $338430001152/692564260327$ for two ordinary roots, respectively below .499244 and .488663.

For the actual draw use outward grid $`2^{-80}`$, intersect with prior bounds and stop as soon as the certified coin permits. Each product rounds at most six divisions and one attenuation per endpoint. All partial derivatives of the product in individual nonnegative child odds have magnitude at most one. Thus add at most $`14V2^{-80}`$ to the width for $`V\le 2(6^{19}-1)/5`$ visits in the last pass. This keeps it below .49925. At $m$ cells the registered coin rounds the signed midpoint to $12m+12$ bits and allows a further unit for the positive-temperature tail, together at most $`2^{-23}`$. The two-bit error is strictly below a quarter. The constant-depth running time is polynomial with a very large worst-case constant.

## At distance four a five-step pattern survives

Use four construction types $H,A,B,C$, with the two marked roots $H,C$. At depth $i-1$, starting with $i=1$, use the following children.

| Type | Children |
|---|---|
| $H$ | six $C$ |
| $A$ | one $H$ and four $B$ |
| $B$ | five $A$ if $`i\bmod 5`$ is 1, 2 or 4, otherwise five $B$ |
| $C$ | five $B$ |

Only internal $H$ sites have degree seven. The minimum distances down to a seven for $A,B,C$ are bounded below by one, two and three. A seven has no descendant seven closer than four. Across different child branches, the closest possibilities are one plus three at $A$ and two plus two at $B$. Across the marker add the edge to the three at $C$. The graphs below have no shared interior vertices across copies.

Consider two coherent choices of terminal odds, one small and one large. Bound them from the inside by a pair $(l,u)$, meaning the small odds are at most $l$ and the large ones at least $u$. On each level swap the roles of the inputs, computing
```math
\left(\prod_i(1+u_i)^{-1},\ \prod_i(1+l_i)^{-1}\right)
```
with the first rounded up and the second down to multiples of $`10^{-24}`$. Both choices therefore remain realizable bounds. The order is restored after an even number of layers. The [periodic checker](../experiments/periodic_arms_with_four_steps_between_seven_contact_prism_flags.py) verifies the following two claims by integers.

1. Starting with $(.065,.73)$ at every type, twenty layers give upper and lower bounds on membership for the large and small terminals, respectively,
```math
p_{\rm lo}=\frac{5\cdot10^{23}}{1228642363112832159803043},\qquad
p_{\rm hi}=\frac{2\cdot10^{23}}{220406880769837487885587}.
```
Their difference exceeds .50045. Here a large terminal gives the smaller membership.
2. Starting at depth ten with the type-specific pairs below, in millionths, the ten-level result contains each respective interval. Repeating the ten levels preserves the separation.
```math
H:(36939,702214),\quad A:(66459,771861),\quad
B:(60512,738164),\quad C:(64955,754956).
```

For the second test use identical 41-vertex terminals with 60 edges. A center $L$ has five children $J$. Link each $J$ to a size-two-side vertex of its own $`K_{2,5}`$. That vertex has odds $2/33$ before its link, so each child has odds $33/35$ in the absence of $L$. The two ports are $L$ and one $J$. Their odds before the incoming edge are $(35/68)^5$ and $(33/35)/(1+(35/68)^4)$. They enclose every displayed interval. Either attachment keeps degrees between two and six in the terminal.

For any prescribed radius, take a larger multiple of ten for the common tree depth. The graphs have the same order, size and marked neighborhood, even with degrees and either common sign. Their membership difference is at least $`500000/550947-100000/245717>.50055`$. The calibrated thermal perturbation below leaves a difference greater than half. The triangle inequality rules out a common quarter prediction. This is a restriction on information about the recovered graph. A numbered clause or arbitrary occurrence address need not be local in that graph.

## A full-input count test at the same distance

The [previous seven-regular comparison](pricing-a-single-silent-rotation-on-exactly-seven-regular-conflicts.md) uses six-child amplification throughout, including next to high-degree sites. Here all tuning, amplification and source probes have degree at most six. Only the final twenty layers contain sevens. The [implementation](../experiments/degree_six_counts_from_prism_flags_four_steps_apart.py) uses the earlier [square comb and physical adapter](../experiments/unit_degree_seven_at_a_both_absent_prism_rotation.py) with changed degree and precision.

### Compare one vacancy

Start with a simple connected unit graph of degrees two through six. A specified site of degree at most five has vacancy probability $q$. Compare $q$ with $`z\in[1/2,1]`$ up to slack $`0<\tau\le1/8`$. Let $`f(x)=(1+x)^{-5}`$, with fixed point $`\xi\in[.285,.286]`$. Use bisection to approximate $`\xi`$ within $`\tau/64`$, retaining this bracket. Divide the approximation by $z$, then realize a rooted tree of blocks with ratio $T$ within $`\tau/32`$ of that target.

For the realization, a terminal square gives ratio $2/5$. Each preceding spine site has $j$ side squares and contributes the map $`g_j(x)=(5/7)^j/(1+x)`$. For $`0\le j\le4`$ the images of $`[1/6,5/6]`$ overlap successively and cover that interval. The first three cover $`[.285,.572]`$. Choose the first feasible inverse at each step. Lipschitz constant $36/49$ gives the desired precision after logarithmically many steps, with the final free argument set to $2/5$. The outer site has at most two side squares and two slots available, for the source bridge and the next parent. Every internal site has at most four side squares and two spine neighbors.

Join the source at the site of interest to the outer site. Its new odds before the parent link are $Tq$. The target and rounding imply $`|T-\xi/z|\le\tau/16`$. If $`q\le z-\tau`$ the odds are below $`\xi`$ by at least $`\tau/8`$. If $`q\ge z+\tau`$ they exceed it by at least that much. Every new ordinary parent of five disjoint copies applies $f$.

On $`[.283,.2874]`$ the slope magnitude exceeds $1.09$, and the two endpoints map strictly beyond opposite ends. Use the least even $d$ with $`(1.09)^d\tau/8>1/200`$. At or before that step the value leaves the interval, since its length is less than $1/200$. Once outside it stays outside, alternating sides. Eighty further levels take the two exteriors to at most .065 and at least .73. The checker uses inward rounding from the two endpoints, giving .063817 and .733908 as conservative bounds. Now install these copies at the terminals of the twenty-level pattern. A low vacancy yields membership at least $`p_{\rm hi}`$, and a high vacancy gives at most $`p_{\rm lo}`$.

The degree-six probe is a binary test with disjoint copies. It pays for all $`5^{d+80}`$ copies at each final terminal. This is polynomial in $`1/\tau`$ because $`d=O(\log(1/\tau))`$. The size can be prohibitive even at low target accuracy.

### Count by inserting edges

Take a simple six-regular graph, with components allowed. Orient an Euler circuit in each component. Split incoming from outgoing copies of every vertex. The resulting three-regular bipartite graph has a perfect matching by Hall's condition. The chosen edges form disjoint directed cycles covering all vertices, each of length at least three by simplicity and the orientation. Count the starting graph by multiplying the cycle counts, the Lucas numbers with initial terms 2 and 1. The empty source has count one.

Insert the remaining $m=2n$ edges one at a time. Just before inserting $uv$, both ends have a free slot. Let $q,r$ denote their respective vacancies and $s$ their joint vacancy. For a third probe attach a fresh square by a bridge to $v$ and read the vacancy $t$ at $u$. Each probe uses only the connected component of the site being read. The square has seven fillings when $v$ is vacant and five otherwise. Consequently
```math
 (5+2r)t=5q+2s,\qquad
 \frac{Z_{\rm after}}{Z_{\rm before}}=q+r-s.
```
The second equation counts all sets with at least one endpoint vacant. Both hold if the insertion joins two components. All three sources retain minimum degree two, and all three read sites have a spare contact. This avoids a degree-seven substitution for a leaf in a vertex-deletion sequence.

For relative error $`\epsilon`$ and failure $`\delta`$ in $(0,1)$ put
```math
\tau=\epsilon/(200m),\qquad T_0=3m\,\mathop{\mathrm{bitlength}}\nolimits(\lceil1/\tau\rceil).
```
Bisect each vacancy in $`[1/2,1]`$ to length at most $`\tau`$. At most $`T_0`$ threshold decisions are required. At each threshold take
```math
12{,}500{,}000\,\mathop{\mathrm{bitlength}}\nolimits(\lceil T_0/\delta\rceil)
```
fresh draws on the same signed query. Undo the physical inversion. If empirical membership is at least $`(p_{\rm hi}+p_{\rm lo})/2`$, lower the upper endpoint to the threshold. Otherwise raise the lower one. The margin off the band after quarter TV and thermal error below $`2^{-20}`$ exceeds $1/5000$. The one-sided Hoeffding bound costs at most $`\delta/T_0`$ conditional on the preceding history. Thus with probability at least $`1-\delta`$ no separated test errs. Arbitrary replies inside the band then leave the true vacancy within $`\tau`$ of its final interval, hence within $`2\tau`$ of the midpoint.

For inputs in the unit interval with errors bounded by $e$, the displayed expression for $s$ changes by at most $7e$, so the resulting ratio changes by at most $9e$. Clip to $`[1/2,1]`$, valid since vacancy alone has probability at least half. The accumulated log error is at most $`36m\tau<\epsilon/2`$. Exponentiation gives relative error at most $`\epsilon`$. Rational products, threshold choices and all comparisons have polynomial bit cost.

### Original size and complexity claim

Place the measured edge first and use [unit_contacts](../experiments/unit_independent_sets_with_a_both_absent_prism_marker.py). Each flag visits its incident cells cyclically, every cell has distinct nominations, and all weights equal one. The two defaults take either no flag or one marked endpoint. For $b$ edges this costs $V=81b$ service variables, $`M=6\lceil(3+3V)/6\rceil`$ old edges and $N=38M/3$ free bundles. Both common factors $`2^V3^{M-3V}`$ and $`2^{29N-29(2+4V)-14}`$ cancel. There are $90N$ frame pins, $30(2+4V)+14$ measured pairs and $(7(2N+31)+6)N/2$ pivots with 570 or 750 clauses each, as in the [ordered physical construction](locating-the-last-degree-six-layer-at-one-measured-rotation.md). At the calibrated power the positive-gap probability is bounded by $`2^{-13N-217}`$. The adapter materializes all registered clauses and gives the sampler the numbered rows, pins, measured pairs and two names. Only the sampler's XOR is used. No probability, field or hidden graph data are given to it.

At degree six and unit activity use [Sly and Sun, Theorem 1 and Section 4](https://arxiv.org/pdf/1203.2602#page=20), since $`1>5^5/4^6`$. Their cubic Max-Cut gap reduction uses copies of a fixed simple gadget with disjoint removed-edge ends. Filling each deficit once across adjacent copies gives a simple regular graph. The disjoint copies before joining have a computable count because the gadget is fixed. Amplifying and composing that reduction with the relative estimator above gives $`\mathrm{NP}\subseteq\mathrm{BQP}`$ from a uniform polynomial quantum sampler on the distance-four class. This uses the actual gap reduction. The reverse is the [existing affine-hash count estimate](testing-a-degree-seven-ceiling-on-the-entire-two-route-prism-conflict-graph.md#complexity-consequences-and-converse) for the graph and the graph without the two ends. It gives both names by the signed coin. The distinct [regular bipartite problem](pricing-two-bipartite-ports-at-an-exactly-seven-regular-prism-marker.md) is outside this claim.

## Checks and limits

* Signed `20ee997d` contains the power certificate, periodic arms and [received controls](../experiments/check_the_separated_prism_flags_from_numbered_comparisons.py). The 4,988 dyadic enclosures were compared with exact independent-set sums. The 24-cell dense control admits the earlier exact pruner. Two 18-vertex examples use wheels joined at the hubs by a five-edge path. Chords at the first wheel put a seven at the marked endpoint and change the second endpoint's degree. Both reject the pendant/twin solver and the uniform five-child test. The shortened path fails the spacing check as intended.
* Here are the error bounds for each sign on those two inputs. They are **certificates**, so exceeding a quarter does not imply the actual coin fails. The [general seven-contact implementation](../experiments/the_error_threshold_at_seven_contacts_per_prism_flag.py) already certifies the 32-cell example.

| Cells | Counts outside, inside | Old local | Seven-contact | Spaced | Visits through first passing depth |
|---:|---:|---:|---:|---:|---:|
|32|242, 1937|.263327|.047557|.048284|15|
|33|391, 1508|.271461|.288394|.104003|14|

The displayed errors are rounded up. The decoder recovered the original program, inversion and lift unit from shuffled comparisons. With 32 cells it read 311,114 pairs on 98,572 free bundles. The two XOR-one rates are $1937/2179$ at names 159329,159330 and $242/2179$ at 157319,157320. With 33 cells it read 320,834 pairs on 101,612 free bundles. The rates are $1508/1899$ at 164129,164130 and $391/1899$ at 162119,162120. These are floor rates. Both membership choices on each of the four inputs lifted to full exterior words satisfying all received pairs at zero spin excess. These replays begin with the recognized numbered frame. The [earlier microscopic parser replay](locating-the-last-degree-six-layer-at-one-measured-rotation.md) has a different size.

* Signed `f13b641c` has the count algorithm and [arithmetic and insertion checks](../experiments/check_counting_by_insertion_with_four_steps_between_prism_flags.py). Exact block counts verified 101 combs. Materialized reduced comparisons had 111, 617 and 15,742 edges. Both sign programs recovered all contacts in the first two. In the third there are 26 sevens and their minimum distance is four. The checks used $`K_7`$, $`K_{6,6}`$, two copies of $`K_7`$ and a six-regular ten-site sample. Counts were 8, 127, 64 and 30. All 86 insertions matched exact ratios. Directed evaluation of the repeated subtrees with synthetic bias of each sign gave 7,656 threshold responses. The estimates stayed within ten percent. One query at 170 amplification levels represents over $`10^{135}`$ cells. These tests use compact multiplicities, without materializing the full queries or presuming access to the sampler.
* Signed `53005aae` gives the [Lean inequalities](../lean/SpacedPrismFlags.lean). `intercept` and `spaced_width` bound the two endpoint lines and their implied width. `expansion` verifies the finite difference for five copies. `insertion` bounds perturbation of the ratio. All four reported only `propext`, `Classical.choice` and `Quot.sound` at trust zero. The graph arguments, integer certificates, bit complexity and published counting reduction are separate. All programs below passed from the corresponding signed archives.

```sh
export PYTHONPATH=experiments OPENBLAS_NUM_THREADS=1
python3 -B experiments/five_steps_between_seven_contact_prism_flags.py
python3 -B experiments/periodic_arms_with_four_steps_between_seven_contact_prism_flags.py
python3 -B experiments/check_the_separated_prism_flags_from_numbered_comparisons.py
python3 -B experiments/check_the_separated_prism_flags_from_numbered_comparisons.py numbered
python3 -B experiments/check_counting_by_insertion_with_four_steps_between_prism_flags.py
cd /Users/amcnamara/Workspace/math
PATH="$HOME/.elan/bin:$PATH" lake env lean --trust=0 -DwarningAsError=true /Users/amcnamara/Workspace/pnp/lean/SpacedPrismFlags.lean
```

Lean 4.19.0, mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The distinct next question replaces spacing by an activity discount on sevens alone.
