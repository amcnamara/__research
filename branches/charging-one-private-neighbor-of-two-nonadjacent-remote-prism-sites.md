# Charging one private neighbor of two nonadjacent remote prism sites

Family 947. **A classical polynomial-time draw with total variation below $1/4$ still exists with one extra neighbor.** This extends the [independent twin result](conditioning-on-two-nonadjacent-remote-twins-at-the-prism-pair.md) at `4c9d507e`. Keep the [calibrated numbered prism](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md), one surviving shore, the supplied physical frame, pins, pair observations and two untouched names. The marker selects neither endpoint of a conflict between distinct active unit flags $x,y$. On the simple active graph all units have degree at most six except for two nonadjacent units $z,w$ of arbitrary degree, each at distance at least two from both endpoints. Require
```math
 N(w)=C,\qquad N(z)=C\cup\{p\},\qquad p\notin C.
```
Discounted sites of activity at most $1/2$ have arbitrary degree. The private site $p$ can be a unit or discounted and can even touch both endpoints. The result also covers fewer than two high units by the [single-site calculation](conditioning-on-a-remote-unit-site-of-unbounded-degree-at-the-prism-pair.md).

The [reader](../experiments/reading_one_extra_neighbor_of_nonadjacent_prism_hubs.py) uses `ReceivedJoin` and `RotationFactors` to obtain the colored triples, distinguished edge, sign and [integer weights](when-a-two-route-prism-marker-needs-no-completion-count.md). Equate the flags on the recovered circuits including any local equalities, remove incident edges of forced zeros and merge repeated conflicts. Local inactive multiplicities give the activities after cancelling a common scalar. Locate the two high units by degree, orient by inclusion and find $p$ by set difference. No graph or exception labels are supplied separately. Use the earlier interval whenever it already suffices.

## Keep the simultaneous occupation

Condition on an independent set away from $z,w$. Let $E$ denote vacancy of all common neighbors and $P$ vacancy of $p$. Summing over the two units multiplies its weight by
```math
 1+\mathbf{1}_E(1+2\mathbf{1}_P).
```
Only $w$ can occur on $E$ when $p$ is occupied. On $`E\cap P`$, either unit alone or both can occur. In the [adjacent case](testing-exclusive-occupation-of-two-remote-prism-hubs.md) the last option would be lost.

For the odds $`R_x`$ at $x$ delete $y$, and conversely. The probability needed before inversion is $`1/(1+R_x+R_y)`$. At each unit remove it and take the ordered product of child vacancy probabilities with earlier children deleted. Each individual factor is $1/(1+R)$ at the child. Stop discounts at odds $`[0,1/2]`$. For a unit use $`[1/32,1]`$ at height zero, justified by erasing occupied neighbors among at most five remaining sites. The high units themselves will never be ordinary children.

While both high units remain, leave to the end all unit children in $C$ as a group $D$, together with $p$ if it is a unit child. The other children come first, in increasing order. Thus every common unit and the private unit survive until this last group, even if a site already occurred in a different branch. A deletion in a recursive computation does not persist in its caller except for deletion of that particular child.

### A group containing the private unit

Work in the residual graph after removing the parent and its earlier children. Compute three conditional probabilities or bounds.

* $Y$ is vacancy of $p$ with **only $z$ deleted** of the two high units. To evaluate it recursively with $w$ present, put common unit children last. A final group with ordinary vacancy $A$ after removing $w$ has vacancy in $`[A,2A/(1+A)]`$ with $w$ restored, by the single-unit formula. Continue without either high unit inside this group.
* $B$ is vacancy of $D$ with both high units deleted and $p$ vacant. Evaluate by ordinary ordered deletion, taking one for an empty list.
* $q$ is the probability of $E$ under the conditions defining $B$ and given $D$ vacant. Only an upper bound $r$ is needed.

Write $T$ for total weight with $w$ restored alone, $`u_0`$ for weight with both units deleted and $p$ vacant, and $`u=u_0B`$. Then $`YT=u_0+uq`$, so $YBT=u(1+Bq)$. Restoring $z$ adds $2uq$ to $T$. The numerator for simultaneous vacancy of $D$ and $p$ is $u(1+3q)$. Consequently the group factor is
```math
 H(Y,B,q)=\frac{YB(1+3q)}{1+Bq+2qBY}.
```
It is increasing in all three arguments and at least $YB$. Use the lower product and the upper evaluation at $r$. For $D$ empty, this amounts to replacing the lower odds at $p$ by the same odds divided by $1+2r/(1+r)$.

### Only common units in the group

With both hubs deleted take $B$ to be vacancy of $D$, now without conditioning on $p$, and let $q$ be the remaining probability of $E$ given this vacancy. With $e$ the conditional vacancy of $p$ given $E$, the group factor becomes
```math
 G_{q(1+2e)}(B),\qquad G_s(B)=B\frac{1+s}{1+sB}.
```
Thus $1+2e$ is the sum of the three conditional contributions. Use $B$ below and upper inputs to $G$ above. When $p$ is a unit it still exists on this branch. If it has at most $k$ neighbors left after removing the high units and $D$, erasing occupied neighbors gives $`e\le1/(1+2^{-k})`$. The conditioning on all of $C$ can only decrease this degree bound. No monotonicity of the vacancy probability under conditioning is used.

If $p$ is discounted, use $`e\le1`$, also when it has already been set vacant. The identical-neighborhood interval code suffices with the private edge omitted **for this bound**. Indeed the private site is always stopped without inspecting its neighbors. The edge disappears in every subproblem that deletes both hubs, and when both remain the upper coefficient three is valid. The original graph still determines the initial interval. This explains why this case inherits the previous width below $.4998$ without an exact identification of the two laws.

In both group formulas bound $q$ by ignoring discounts and scanning at most ten surviving common units. Each has at most four remaining neighbors as both exceptional incidences are gone. Charge $16/17$ per unit, improved to $8/9$ when at most three neighbors remain. The product upper bound follows by successive vacancy conditioning and the same erasure calculation. If the final group is empty use a factor of one.

## Width for a private unit

### Two exponents for one group

Use the [earlier power calculation](conditioning-on-two-nonadjacent-remote-twins-at-the-prism-pair.md#finite-certificate-for-repeated-contacts). A row bounds $`U/L^{i/Q}`$ for an interval $`[L,U]`$ of vacancies or a product, at each $`1\le i\lt Q`$. In particular an odds interval $`[l,u]`$ contributes $`(1+u)^{i/Q}/(1+l)`$ to its parent. Caps may be raised to one. Multiply rows for products, use the ordinary parent conversion for a full child list and the existing tilt for $G$.

The [new integer certificate](../experiments/charging_a_private_contact_beside_common_prism_neighbors.py) must bound the upper mixed factor divided by the lower product to a fractional power. Denote upper endpoints by $B,Y$, lower endpoints by $`B_-,Y_-`$. For every $i$ choose $j$ with $`i\le j\lt Q`$, and set
```math
 \alpha=i/j,\qquad \theta=(1+2\alpha)/3,\qquad t=i/Q,\qquad v=BY^{2/3}.
```
Let $`C_j`$ bound $`B/B_-^{j/Q}`$ and $`P_s`$ bound $`Y/Y_-^{s/Q}`$. The identity $1+2h^3-3h^2=(1-h)^2(1+2h)$ at $`h=Y^{1/3}`$ implies
```math
 \frac{H(Y,B,r)}{(Y_- B_-)^t}
 \le C_j^\alpha P_{i/\theta}^{\theta}
        (1+3r)\frac{v^{1-\alpha}}{1+3rv}.
```
Indeed the two leftover powers of $B,Y$ are $`1-\alpha`$ and $`1-\theta`$. The last quotient is maximized on the closed interval at $`\min(1,(j-i)/(3ri))`$ with the zero exponent interpreted as giving one. This is [`WholePrismContacts.power_tilt`](../lean/WholePrismContacts.lean). Use a geometric interpolation of consecutive $`P_s`$ bounds at the possibly noninteger $`i/\theta=3ij/(j+2i)`$ between $i$ and $j$. It bounds the actual ratio because that ratio's logarithm is affine in $s$ for each fixed interval.

Raise to $3j$ to clear all exponents. In particular if $`3ij=(j+2i)\ell+d`$ with $`0\le d\lt j+2i`$, the two private caps get integer powers $j+2i-d$ and $d$. All accepted bounds, including those for the parent and final width, are verified with integer inequalities on the $`2^{-31}`$ cap grid. Floating point only selects witnesses. For the single private child with no common group members, use the special odds formula above and the parent conversion directly when child inputs are available. The private child has at most four other neighbors after removing its parent and $z$. Its lower odds then stay at least $1/32$ even after dividing by at most two. At height zero directly apply the tilt to the terminal interval.

### Which incidences have already been lost

Let $K$ count the common units. Use $Q=96$ at $K=1,2$ and $48$ elsewhere. For $`K<10`$, keep the number $m$ of common units still charged as having four ordinary neighbors. Call these fresh. The remaining $K-m$ are known to have lost at least one ordinary incidence. Keep a bit $f$ analogously for the private unit, meaning at most $4+f$ ordinary neighbors. These are upper bounds. The calculation can ignore additional losses.

Use a table for products of at most $`s\le5`$ ordinary children of height $h$ with initial state $(m,f)$. At height zero each slot allows either terminal unit or discount. An empty product costs one. For positive height suppose the first child is a unit with $i$ fresh and $j$ other common units among its children, and the private child present there with indicator $b$. Enumerate
```math
 0\le i\le m,\qquad 0\le j\le K-m,\qquad b\in\{0,1\},\qquad i+j+b\le5.
```
Deleting the unit changes the state to $(m-i,f(1-b))$ for its at most $5-i-j-b$ ordinary children at height $h-1$ **and** for the subsequent $s-1$ siblings at height $h$. This charges a later occurrence of the same vertex at the lower degree even though the site has survived. Stopped discounts can use the unchanged state.

For the final group the upper bound on $q$ is
```math
 r=(16/17)^{m-i}(8/9)^{K-m-j}.
```
Without either hub the $i$ common units have at most three child slots each and the $j$ others have at most two. Use their product and either $G$ with $k=4+f$ or $H$ with the private vacancy. The latter uses at most $3+f$ slots in the recursion retaining $w$. In that recursion every common group member still loses both exceptional incidences and its parent before using at most three slots. Enumerate every split between ordinary children and common group members there, charging $`G_1`$ once for that group. Where neither hub remains just apply the ordinary parent on up to five slots. Multiply the group and ordinary factors, perform the parent conversion, multiply by the later-sibling bound and maximize coordinatewise over the legal counts. Taking maxima earlier with the same following state is also safe.

At the roots let $(a,b,c)$ count common units seeing $x$ only, $y$ only, or both, and $v,w'$ indicate the two private incidences at the roots. Enumerate $`a+b+c\le K`$, $`a+c+v\le5`$, $`b+c+w'\le5`$, with $`v\ge w'`$ by swapping roots. For $x$ the ordinary list starts with $m=K-a-b-c$ and $f=(1-v)(1-w')$. Its direct group has $a$ members with three slots and $c$ with two, private bit $v$, and
```math
 r=(16/17)^{K-a-b-c}(8/9)^b .
```
Use $1-w'$ as the private fresh bit before deleting $x$. When the group consists of one common unit only, divide its lower odds by at most $`1+r(1+2/(1+2^{-k}))`$ in the parent conversion. This divisor is at most four and there are at most three other children. Swap the roles for the second arm.

When $`K\ge10`$ allow common units to stay fresh between siblings. With $d$ common units in a group use $`(16/17)^{10-d}`$ since at least $10-d$ remain. Count a unit seen from both roots only once in $d$, still giving it two ordinary slots. Keep the private bit in this case too.

### Numerical and thermal margins

At root height 23 the two lists start at height 22. Use the [two-intercept calculation](../lean/SpacedPrismFlags.lean) from the independent twin certificate. For the two arms take upper bounds $`A_1,A_2`$ on $`U-\kappa^2 L`$ at a common slope, for odds intervals $`[L,U]`$. With positive denominator this gives width at most
```math
 \frac{(\kappa-1)^2}{\kappa^2-1-A_1-A_2}.
```
Try $`\kappa=2.20,2.21,\ldots,2.31`$. Over all 1,386 patterns the largest certified upper bound occurs at $K=4$ and $(a,b,c,v,w')=(0,4,0,1,0)$, namely $102280351186944/204602767415119$.

The reader rounds both ends outwards on the $`2^{-96}`$ grid. Along a path each product and ordinary reciprocal has partial derivatives at most one in magnitude. The first $G$ or $H$ has partial derivatives in its vacancy inputs at most four, by differentiation, and at most one further $`G_1`$ can occur, of derivative at most two. The residual degree bounds do not use the rounded probabilities. Each visit rounds at most five children and the final multiplication per end. Thus 256 grid units per visit cover propagated errors in the width, including both ends and the final probability map. There are at most $`2(5^{24}-1)/4`$ visits at the final height. The width stays below $.499897204$. The reader intersects the initial bounds and successively deeper intervals, returning early when certified.

After the [signed midpoint and heat correction](../experiments/two_route_marker_odds_without_counting_prism_completions.py) costing at most $`2^{-23}`$ beyond half this width, the error is below $.249949$. Use the recovered inversion for the XOR and a fresh fair first bit to form the ordered pair. The calibrated lift gives the same conditional law at the floor. The traversal uses fixed depth and at most five children, scanning at most the acquired graph per visit. Bit lengths including the calibrated coin and input checks are polynomial. This is a large worst-case bound.

## Exact controls and limits

The [checker](../experiments/check_prism_hubs_with_one_extra_neighbor.py) recovers the graphs and signs from calibrated triples for both inversions. First take seven independent common neighbors and let each root see a different one. Connect $p$ to $x$ directly, or via one fresh unit, or instead to five of the common units including both named by the roots. Entries count (marker false, marker true), before inversion.

| Incidences of $p$ other than $z$ | Neither hub | Only $z$ | Only $w$ | Both | True | Repeating only-$`w`$ weight three times |
|---|---|---|---|---|---|---|
| Direct | (192,256) | (2,1) | (3,2) | (2,1) | $260/459$ | $262/463$ |
| One farther | (320,384) | (3,2) | (5,3) | (3,2) | $391/722$ | $393/728$ |
| Five contacts | (136,132) | (2,1) | (4,2) | (2,1) | $17/35$ | $69/143$ |

All three substitutions underestimate the probability. In the last case with both endpoints absent, private vacancy in the graph without hubs is $32/33$. Conditioning on common vacancy changes it to $1/2$. Restoring the hubs gives $131/136$. Using the unconditional vacancy as the conditional one would already give a wrong count here. The cheap earlier interval succeeds on all these small examples. Their purpose is to distinguish the formulas.

For a missed input use the [twelve shared switches](../experiments/two_remote_switches_at_a_numbered_prism_pair.py) with identical arms. Each root has five outside unit neighbors. Both hubs see all ten and twelve other shared discounted sites. Three further discounted sites each touch the ten units. All discounts are $1/2$. Remove one edge at $w$, either to the first unit of the $x$ arm or to one of the twelve discounts. The resulting program uses 84 binary cells and 15 unary cells. Conditioning on the two hubs, both roots and three further discounted sites leaves an edgeless graph. Multiplying the remaining live choice counts gives the following comparison at both signs.

| Private site | Probability before inversion | Earlier midpoint miss, rounded | New midpoint before inversion | New certified error below |
|---|---|---|---|---|
| Unit | $872805319/931403093$ | .28805450 | .72155817 | .219619 |
| Discounted | $161631449/172485771$ | .29178417 | .72048389 | .220693 |

Exact pendant and twin pruning stalls. The earlier independent-twin interval rejects the unequal neighborhoods. The new draw needs height two and 54 total visits. All four bit pairs occurred in 4,096 seeded draws for each of the four cases. The probability guarantee comes from the bounds. The special seven-site enumeration also solves these fixed examples exactly. The general guarantee allows arbitrary wiring beyond them. The new finite tests start from the recovered triple interface with the calibrated thermal bound. They do not repeat the earlier large measurement replay or expand the upstream clauses.

Separately the checker builds one graph for each of the 1,386 initial patterns, using thirteen common units in the top bin, extra common discounts, an ordinary cycle and repeated incidences. It counts exactly by conditioning on nine sites and including all four hub patterns. The intervals at heights 0, 1, 3 and 23 enclosed all true probabilities in 467,402 visits. This is a finite implementation check. The universal width uses the integer certificate.

## Verification

Signed `7cd512f1` allows two exponent grids in the prior code. Signed `34da0bc7` adds the integer certificate and [`PrivatePrismContact`](../lean/PrivatePrismContact.lean). Its `four_sectors`, `floor`, `envelope` and `cubic` check the stated local real identities and inequalities given their scalar hypotheses. At trust zero the reported axioms are `propext`, `Classical.choice` and `Quot.sound` only, on Lean 4.19.0 with mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The graph conditioning argument and integer computation are separate. Clean signed archives passed the new checks and reproduced the prior 336 independent and 504 exclusive incidence bounds. The traversal and signed controls are in `25224715`.

```sh
export PYTHONPATH=experiments OPENBLAS_NUM_THREADS=1
python3 -B experiments/bounding_contacts_repeated_below_independent_prism_twins.py
python3 -B experiments/exclusive_prism_hubs_covering_opposite_marker_arms.py
python3 -B experiments/charging_a_private_contact_beside_common_prism_neighbors.py
python3 -B experiments/check_prism_hubs_with_one_extra_neighbor.py
python3 -B experiments/check_quarter_draws_at_independent_prism_twins.py
cd /Users/amcnamara/Workspace/math
PATH="$HOME/.elan/bin:$PATH" lake env lean --trust=0 -DwarningAsError=true /Users/amcnamara/Workspace/pnp/lean/PrivatePrismContact.lean
```

The [unrestricted comparison](pricing-two-remote-units-with-overlapping-neighborhoods-at-the-prism-pair.md) still uses private contacts on both sides. This proof needs a single private **unit** vacancy with the other hub retained. The first different dependency would be a joint vacancy of two private units on opposite sides. No conclusion here covers that case, a general sampler or either project objective.
