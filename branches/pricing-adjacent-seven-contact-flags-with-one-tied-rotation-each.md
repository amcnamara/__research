# Stop at the first discounted prism flag

Family 947. On the [two-route numbered image](when-a-two-route-prism-marker-needs-no-completion-count.md), keep one surviving shore and its recovered conflict graph. A positive flag has activity one or at most half. The latter case is a **discount**. For example one unary cell with two inactive rotations and one active rotation halves its activity. Count distinct neighbors after equality, forced deletions and duplicate removal.

**Result.** If every unit flag has degree at most six, there is a classical polynomial-time quarter-error sampler for the two untouched names, including their signs and the calibrated temperature. Discounted sites can be adjacent, can touch the marked edge, and have **no degree bound**. For example every seven in a graph of maximum degree seven may pay just one discount. This drops the [distance-five condition](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md) on those sites.

A more local promise suffices. After reaching a discount the odds calculation never looks at its neighbors. The degree restriction on units can be confined to those reached before such a stop, including the visits at the cut. Even there, having at most five residual children at every unit visit suffices. The first deletion at a marked root removes the other endpoint.

The radii in the next table are sharp for **induced weighted balls** of the two ends of a positive $00$ edge, with sign and overall sizes supplied and with degrees at the outer boundary beyond the ball withheld. For one unit end the other may have any recovered positive discount. The sharpness concerns the whole class allowing arbitrary discounted degrees.

| Unit ends | Sufficient radius | Bound on width of ground probability |
|---:|---:|---:|
|Two|8|.497081|
|One|9|.499285|

This tests a single marker. The algorithm does not acquire a count, a complete exterior draw, or the unrestricted conditional sampler.

## What information crosses the cut

Run [ReceivedJoin](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) on the numbered reader, pins, disjoint measurements and two output addresses. The recovered marker, inversion and triples suffice. Use [RotationFactors](../experiments/rotations_of_two_routed_colors_at_ranked_prism_joins.py) for the indicator constraints, inactive multiplicities and forced choices. The resulting positive flag law is the independent-set law with weight the product of occupied activities. As in the earlier receiver, at the floor all lifts have a common multiplicity. The first requested name is fair. The XOR of the two names equals membership of the marker label up to the recovered inversion. A signed Bernoulli estimate thus pays the same total variation as a joint pair draw made with a fresh first bit.

Use the earlier [range coin](../experiments/two_route_marker_odds_without_counting_prism_completions.py) on other rotations and forced cases. When both positive marked ends are discounted, each occupation odds is at most $1/2$. Hence the lower bound for neither being occupied is at least $1/2$. For $m$ cells each marked odds is at least $`2^{-2m}`$ since the exponent of the discount and the number of distinct neighbors are each at most $m$. The upper probability is therefore below one by at least $`2^{-2m}`$. The old coin pays the heat and rounding within this slack.

For the remaining $00$ case use ordered conditional vacancies as in the [degree-six calculation](covering-degree-six-weighted-rotation-odds-at-the-two-name-prism-marker.md). At a vertex, delete it and the neighbors earlier in the fixed order before calling the next child. The occupied odds are $`\lambda`$ times the product of the resulting child vacancies, each $`1/(1+R_i)`$. Thus intervals $`[l_i,u_i]`$ give the parent lower bound by inserting the upper ends and vice versa. These are conditional identities in graphs with cycles or shared sites. At the two roots, the denominator for either odds is the count with both roots removed. If their bounds sum to $`l_*,u_*`$ the target probability lies in
```math
 [1/(1+u_*),1/(1+l_*)].
```

The [reader](../experiments/stop_at_one_discount_on_the_measured_prism_flag_graph.py) uses $`[0,1/2]`$ immediately at a discounted site. At a unit boundary use $`[1/32,1]`$ since up to five children have odds at most one. Under the degree promise `local(..., promised=True)` needs no exterior degrees. The checked version validates the residual count and can use $`2^{-d}`$ for $d$ children. Both versions are bounded by the same calculation. The checked receiver first tries the old coin, then increasing depths and stops with the first passing certificate. An unpaid sixth child can make this version decline.

## A single exponent sequence for every placement of stops

[Weitz, STOC 2006, Lemma 4.2](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf#page=12) compares ratios to a uniform assignment. The [remark after its proof](https://www.drorweitz.com/ac/pubs/ind_from_tree.pdf#page=15) limits replacement by general larger assignments. Here every discounted child is allowed its entire possible range. We compare the resulting boundary contribution directly to one normalized factor, without propagating the uniform assignment through the hidden graph.

Use regular five-child endpoints
```math
L_0=1/32,\quad U_0=1,\qquad
L_i=(1+U_{i-1})^{-5},\qquad U_i=(1+L_{i-1})^{-5}.
```
At unit height $i$ prove $`u/U_i\le(l/L_i)^{t_i}`$. At height zero this follows from the terminal interval. For two unit ends take $h=8$, $`t_h=.370`$. For one take $h=9$, $`t_h=.369`$. Descend by
```math
 t_{i-1}=\frac{L_{i-1}(1+U_{i-1})}
 {U_{i-1}(1+L_{i-1})\,t_i}.
```
All the exponents are in $(0,1)$. For each child write $`L=L_{i-1}, U=U_{i-1}`$. The comparison needed at its parent is
```math
 \left(\frac{1+u}{1+U}\right)^{t_i}
 \le \frac{1+l}{1+L}.
```
For an ordinary child, use the induction statement and the two concave power tangents at one from [the previous proof](../lean/EightLayerPrismWeights.lean). The chosen exponents satisfy $`t_i t_{i-1} U/(1+U)=L/(1+L)`$, exactly the coefficient of $l/L-1$ needed on the right.

For a stopped child, the right side is at least $1/(1+L)$. It suffices to prove
```math
 (1+L)\left(\frac{3/2}{1+U}\right)^{t_i}\le1.
```
This also pays for padding a missing child by $`[0,0]`$. Multiply five comparisons and invert. This gives the asserted exponent bound at the parent. In particular the computation can cut a discounted endpoint itself at $`[0,1/2]`$ without using the power bound there.

The [rational certificate](../experiments/nine_layers_up_to_the_first_discounted_prism_flag.py) rounds intervals for $`L_i,U_i,t_i`$ outwards to multiples of $`10^{-12}`$. For lower integer thousandths $j$ of $`t_i`$, it tests the stronger inequality
```math
 (1+L_{\rm upper})^{1000}
 \le ((1+U_{\rm lower})/1.502)^j.
```
Here $`U_{\rm lower}>.502`$. The tested integer exponents, from the top down excluding the final leaf exponent, are

* 370, 337, 365, 313, 358, 271, 345, 189 at height eight.
* 369, 353, 353, 349, 328, 342, 284, 330, 198 at height nine.

Take $`K=t_h U_h/L_h`$. The power tangent at each unit end gives $`u\le K l+(1-t_h)U_h`$. For $s$ unit ends, the combined intercept is $`I=s(1-t_h)U_h+(2-s)/2`$. For the certified line use $`K_1=t_h U_{\rm upper}/L_{\rm lower}`$ and $`I_1=s(1-t_h)U_{\rm upper}+(2-s)/2`$. Both are upper bounds and $`l_*\ge0`$. This bounds the width by
```math
 \frac{(\sqrt{K_1}-1)^2}{K_1-1-I_1}
```
using [spaced_width](../lean/SpacedPrismFlags.lean). Round the square root upwards. This yields the two widths in the table.

At most $`2(1+5+\cdots+5^9)`$ visits are needed in the final pass, with a geometric sum of earlier costs. After the graph has been obtained, the stopped intervals and their exact products have bounded bit size at this fixed depth. Round the signed midpoint down to $12m+12$ bits. The old calibrated tail and rounding together cost at most $`2^{-23}`$. Thus the actual error in both cases is less than a quarter.

## Why the radii are needed

For $(d,w)$ write $F(x)=w/(1+x)^d$. An arm is a full $d$-ary tree of height $r$ with common activity $w$ and an incoming marked edge at its root. Use two completions. Either give each boundary vertex $d$ new leaves or put all $`d^{r+1}`$ new vertices on a single path from just one boundary vertex. Use activity $w$ throughout. The completion inside each arm has the same order and size in both cases. The path can alter one child term at each level. Start that exceptional terminal in $`[w/(1+w),w]`$, use $w$ at all other terminals and propagate by ordered products. With all leaves present the common terminal odds are $F(w)$.

For the numbered realization duplicate each binary contact once so that even leaf flags occur twice. At every half-weight flag add one unary cell. Cyclically route its nominations and use the [ordinary labelled construction](../experiments/check_two_route_marker_odds_without_counting_prism_completions.py). The duplicate tests the same exclusion, with no new fugacity. The all-inactive default and a default taking only the first marked flag give either sign. All edges remain in one connected graph. Contact and unary counts agree across each pair. Thus the total number of issued cells, the numbered sizes, the known sign, root degrees and the induced weighted radius-$`r`$ ball all agree.

| $r$ | Arms | Flags | Cells | Certified separation at the floor |
|---:|---|---:|---:|---:|
|7|$`(5,1)`$ twice|976,562|1,953,122|above .5002169|
|8|$`(5,1)`$ and $`(20,1/2)`$|538,949,809,827|1,616,846,988,073|above .5004743|

Use the leaf completion on both sides or the path completion on both sides. The first arm is attached to the second by the tested edge. Directed rational rounding on the same grid verifies the separations, leaving more than half after both thermal errors. Thus a common answer on the smaller balls cannot attain the guarantee. These statements concern induced balls, not the complexity of the full input. The examples use compact counts.

## One genuine miss on a growing family

Take a marked edge $xy$, five independent sites all adjacent to both ends, and two additional adjacent sites $a,b$ each joined to all five. Give $a,b$ activity $1/2$ with one unary cell apiece. Join both to every vertex of a graph $G$ on at least five vertices. Use unit activities elsewhere. A cycle of length at least five as $G$ suffices, with degrees growing at $a,b$. Any 4-regular $G$ still keeps every unit degree at most six. More generally even high-degree units inside $G$ are invisible to the stopped recursion. No cell has to indicate a distinguished high site.

Write $Z$ for the unit independent-set count of $G$. With $a,b$ absent there are $32Z$ fillings for neither marked site occupied, and $2Z$ for a single marked occupation. With one of $a,b$ occupied, the sum of their two activities equals one and all of $G$ and the middle sites are empty. The three marked states then have one unit of weight each. Multiplying everything by four restores the unary factors. The membership probability and the earlier refined midpoint before rounding are therefore
```math
 \frac{32Z+1}{34Z+3},\qquad
 \frac12\left(\frac{13}{31}+\frac{16}{17}\right).
```
Indeed the old avoidance test has lower odds $1/32$ at each marked end and upper odds $1/(1+4/9)$ from a common neighbor. The first quantity exceeds the second by more than .255 for $`Z\ge11`$. This defeats that actual coin on both signs, even allowing rounding and thermal error. The old pendant and twin routine also declines on the cycle family. The induced cycle of length at least five persists under removing other vertices. Its first removed vertex cannot be pendant or have a twin on the cycle. If removed as the twin of an outside vertex, substituting that twin preserves the same induced cycle. This argument does not exclude other exact solvers. The displayed ratio is strictly increasing, so an exact probability would recover $Z$.

For the specific degree-seven case change the five common sites to a five-cycle, take a single exterior vertex, attach it also to $y$, and discount $y$ once. The adjacent pair $a,b$ now have degree seven and $y$ has degree seven at distance two from each of them. With neither marked flag active the pre-scalar weight is $`11\cdot2+1=23`$. With just $x$ active it is $2+1=3$. With just $y$ active it is $(1+1)/2=1$. Restoring the common factor eight gives counts outside and inside of $32,184$. The old certified error is above .2586, though the actual miss here is only .14805. Both controls fail the [separation test](separating-the-seven-contact-sites-in-a-prism-rotation-graph.md) and the earlier degree-six test.

## Replays

At `11b2f34f` the [received tests](../experiments/check_unbounded_degrees_behind_a_discounted_prism_flag.py) use the recognized numbered frame and shuffled comparison pairs. Neither source graph nor discount sites are supplied to the algorithm. After the receiver extracted the signed contacts a second run withheld the adjacency lists of all discounted sites and all high-degree units from `local`. Exact enumeration of recovered choices verified the rates. The implementation passed on the first depth after the cut-only test, with 14 total visits for 39 cells and nine for 33 cells. Each control is replayed under both signs.

| Cells | Free bundles | Measured pairs | Names | Ground XOR-one | Old absolute miss | New error bound |
|---:|---:|---:|---|---:|---:|---:|
|39|120,080|379,154|193289,193290|$`353/377`$|.25607|.16854|
|39|120,080|379,154|191279,191280|$`24/377`$|.25607|.16854|
|33|101,612|320,834|164129,164130|$`23/27`$|.14805|.23840|
|33|101,612|320,834|162119,162120|$`4/27`$|.14805|.23840|

Both marker states lifted in each row. All eight complete named exteriors passed every observation and had zero spin excess. Additional small tests included duplicated contacts, maximum degrees up to 19, a hidden clique of high unit sites, and 2,490 comparisons with exact dyadic sums. The all-unit eight-clique fails the explicit sixth-child check. At eight layers the ordinary five-child regular interval has width .496093, the six-child half-weight interval .181306 and the alternating unit then half-weight interval .009907, all rounded upwards. The certificate covers irregular placements.

The power certificate at `ddfb64a7` supersedes the last slope rounding in `11b2f34f`. The final slope now rounds up, which preserves the upper line for nonnegative lower odds. The reader and physical controls are unchanged. Both widths remain strictly inside the reported bounds. The [Lean source](../lean/FirstDiscountedPrismFlag.lean) at `9937e98e` proves `child_or_stop`, `stop` and `parent` for the normalized product and `missed` for the growing family. All four use only `propext`, `Classical.choice`, `Quot.sound`. The graph arguments and finite integer inequalities are separate.

```sh
export PYTHONPATH=experiments OPENBLAS_NUM_THREADS=1
python3 -B experiments/nine_layers_up_to_the_first_discounted_prism_flag.py
python3 -B experiments/check_unbounded_degrees_behind_a_discounted_prism_flag.py
python3 -B experiments/check_unbounded_degrees_behind_a_discounted_prism_flag.py bundles
cd /Users/amcnamara/Workspace/math
PATH="$HOME/.elan/bin:$PATH" lake env lean --trust=0 -DwarningAsError=true /Users/amcnamara/Workspace/pnp/lean/FirstDiscountedPrismFlag.lean
```

The complete suite ran from the corrected signed archive. Lean 4.19.0 used mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Physical testing here starts after microscopic frame recognition. The adjacent-discount receiver retains the [same registered clause interface](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md). The operation left open is allowing even one unattenuated site with seven distinct contacts once other discounted degrees are arbitrary.
