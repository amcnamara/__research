# Two exclusive hubs covering opposite arms of a measured prism edge

Family 947. Use the [numbered one-shore prism](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) and [two-route acquisition](when-a-two-route-prism-marker-needs-no-completion-count.md). After removing forced zeros and merging duplicate conflicts the marker reads both ends $x,y$ of an edge absent, up to the recovered inversion. The ends are units, as are all vertices of weight one. Discounts of weight at most $1/2$ can have arbitrary degree. At most two units have degree above six. These exceptions are adjacent to one another and at distance at least two from each end. Throughout, adjacency and degree refer to the recovered positive graph.

**Result.** A classical polynomial-time draw of the two original names has total variation below $1/4$ under the following extra test. Assign the high units $z,w$ to $x,y$ in some order. Write $`D_x,D_y`$ for the outside neighbors of the two ends. They are all units. Every member of $`D_x`$ sees $z$ and every member of $`D_y`$ sees $w$. There is no restriction on overlap or crossings, on either high degree, or on the rest of the wiring within the stated caps.

This test decides the effect of adding just the hub edge to the [two-site transfer](pricing-two-remote-units-with-overlapping-neighborhoods-at-the-prism-pair.md), with every bank overlap, every source and every calibrated threshold. Without that edge a quantum quarter sampler there implies NP containment in BQP. The new upper bound uses the missing simultaneous occupation. [Identical outside neighborhoods](pricing-two-remote-units-with-overlapping-neighborhoods-at-the-prism-pair.md#identical-outside-neighborhoods) already allowed a classical quarter draw. The new assignment can hold with disjoint neighborhoods. Adjacency alone remains open.

## The same normalized weights at both endpoints

Delete $x,y$. Start in the graph also missing $z,w$, and write $`E_z,E_w`$ for vacancy of all remaining neighbors of the respective hubs. Their probabilities $A,B$ are the relative weights of putting back one occupied hub. The two hubs cannot both occur. In the graph with both restored put
```math
 s=\frac{A}{1+A+B},\qquad t=\frac{B}{1+A+B}.
```
Let $X$ be the vacancy of all of $`D_x`$ given $z$ absent, retaining $w$. Define $Y$ symmetrically. The simultaneous absence probability for the original roots is
```math
 p=\frac{1}{1+R_x+R_y},\qquad
 R_x=X+(1-X)s,\qquad R_y=Y+(1-Y)t .
```
A root can be inserted precisely when its outside neighbors are vacant. Whenever $z$ occurs this condition for $x$ is automatic.

In the starting graph let $C$ be vacancy of $`D_x`$ as an event. Since $`E_z`$ implies $C$,
```math
 (1+B)X=\Pr(C)+\Pr(C\cap E_w)
 \ \ge\ A+\max(0,A+B-1).
```
Dividing by the common partition ratio gives
```math
 s\le\frac{X}{1+X},\qquad (3+X)s+2t\le1+X.
```
Use both inequalities and their versions at $Y$. Charge $3/50$ of each second inequality to the sum of the root odds. In the first term with unknown $s$, the resulting coefficient is $(35-53X)/50$. Use $s=0$ or its separate upper bound according to the sign, and do the same with $t$. Thus
```math
 X+Y\le R_x+R_y\le f(X)+f(Y),\qquad
 f(X)=\max\left(\frac{3+53X}{50},\frac{3+91X}{50(1+X)}\right).
```
Both branches increase. The [Lean declarations](../lean/ExclusivePrismGuards.lean) `shared`, `both` and `tangent` check the normalized inequalities, the charge and the rational supporting line. The assignment implication and the graph calculation are mathematical premises of this arithmetic.

## Computing the two vacancies

[The reader](../experiments/reading_a_pair_behind_two_exclusive_prism_guards.py) gets the numbered frame, pins, measured pairs and tap. `ReceivedJoin` reads the unordered service rows, triples, marker and inversion. `RotationFactors` supplies the two origins of the marked event and the graph. Check both possible assignments. Keep an already successful marker bound, [one-site reader](conditioning-on-a-remote-unit-site-of-unbounded-degree-at-the-prism-pair.md) or twin answer where applicable.

To compute $X$ the roots and $z$ are absent. Use the [joint vacancy update](conditioning-on-two-nonadjacent-remote-twins-at-the-prism-pair.md#eliminate-the-whole-group-at-once) with just $w$ of activity one. At every product of child vacancies take ordinary children first. After a child's vacancy is charged, delete that child in later factors. Stop a discount at odds $`[0,1/2]`$. A unit child seeing $w$ is called a contact. Take all contact children last as a group. In the graph without $w$, let their joint vacancy be in $`[l,u]`$. Restoring $w$ gives a factor in
```math
 [l,\ G_q(u)],\qquad G_q(u)=u(1+q)/(1+qu).
```
Here $q$ bounds the chance, given the group vacant, that every other neighbor of $w$ is vacant. Each distinct surviving unit contact with at most four other neighbors earns a factor $16/17$ by [erasing its occupied neighbors](conditioning-on-a-remote-unit-site-of-unbounded-degree-at-the-prism-pair.md#which-neighbors-survive), also after previous vacancies. The reader takes up to ten. This group computation replaces every visit to $w$. Apply the same rule first to the product on $`D_x`$.

Write $`a=|D_x|`$, $`b=|D_y|`$, $`c=|D_x\cap N(w)|`$, $`d=|D_y\cap N(z)|`$ and $`e=|D_x\cap D_y|`$. Any shared name sees both hubs. Before the final group on $`D_x`$ there are $r=b+c-e$ reserved contacts coming from the two arms. Each has at most four neighbors besides $w$ because a root has gone. Every path that retains $w$ has all these contacts. The only vertices deleted on that path are ordinary children and their ordinary ancestors. At any group with $j$ reserved members we can therefore use $`q=(16/17)^{r-j}`$. In particular the final group on $`D_x`$ uses $`q=(16/17)^{b-e}`$. The actual scan can give a smaller bound.

### Width check

Use the [power certificate](conditioning-on-two-nonadjacent-remote-twins-at-the-prism-pair.md#finite-certificate-for-repeated-contacts) on exponents $i/48$, $`1\le i<48`$. At a vacancy interval $`[L,U]`$ store upper bounds on $`U/L^{i/48}`$, enlarged to one if needed. Multiply componentwise for products. The ordinary parent and group transformations, with integer witnesses, are unchanged. All unit leaves at the height cutoff have odds in $`[1/32,1]`$. A unit reached from a parent has at most five remaining neighbors, each of activity at most one.

The [integer checker](../experiments/exclusive_prism_hubs_covering_opposite_marker_arms.py) uses these counts.

* Without the remaining hub allow five ordinary slots recursively, including the option of a discount stop. In a group at an internal node each unreserved contact has at most four slots after losing its parent and $w$. A reserved contact has at most three because it also lost a root.
* For a unit with $k$ slots and the hub still present, maximize componentwise over $i$ unreserved and $j$ reserved contact children with $`i+j\le k`$ and $`j\le r`$. Take their group transform, multiply by $k-i-j$ ordinary bounds using the same $r$ one level down and apply the ordinary parent. Use $k=5$ internally and $k=4$ for a direct private child of $x$ since it lost $x$ and $z$.
* On $`D_x`$ take $a-c$ such private factors. The $c-e$ contacts unique to this root have at most three slots without $w$, and the $e$ common ones at most two. Apply the final group transform. For $Y$ exchange $a,b$ and $c,d$.

Use height 22 for the immediate children. For each arm bound $`f(U)-\kappa^2 L`$ with $`\kappa=56/25`$. On the rational branch take tangents at multiples of $1/20$ from zero to one. For any line $mU+b'$ and cap $`U\le C_j L^t`$ with $t=j/48$, an intercept is
```math
 m(1-t)y+b',\qquad y^{1-t}=C_j(mt/\kappa^2)^t .
```
This follows by maximizing on $`L>0`$. Round $y$ up and verify by integer powers. Take the minimum over exponents and tangents, then the maximum over branches. With intercepts $I,J$ the resulting [width bound](../lean/SpacedPrismFlags.lean) on $p$ is
```math
 \frac{(\kappa-1)^2}{\kappa^2-1-I-J}.
```
Indeed the upper sum of odds is at most $`\kappa^2`$ times the lower sum plus $I+J$.

The largest value in 504 cases up to exchange is $33019708571648/66467634598723$ at $(5,5,2,2,0)$. At $(5,5,0,0,0)$, charging the two sectors separately with $2X/(1+X)$ gives width .505325. The common denominator improves this to .495771. The two numbers measure the widths of the certificates.

On the $`2^{-88}`$ grid each ordinary product costs at most five roundings per endpoint. The joint update has derivative at most two, appears at most once per path and adds at most two roundings. The final increasing functions have slopes below two. The enclosing reciprocal has slope magnitude at most one. Thus 64 grid units per visit for both endpoints suffice, at most $`2(5^{24}-1)/4`$ visits. The rounded width is below .496779. At each depth intersect with all earlier intervals. [The signed coin](../experiments/two_route_marker_odds_without_counting_prism_completions.py) rounds the midpoint after inversion and adds a uniform first bit. Its thermal and dyadic overhead together are at most $`2^{-23}`$ on the calibrated input. The two-name variation distance is below $1/4$. The depth and branching factor are fixed and each group scan takes at most a traversal of the adjacency lists. Runtime is polynomial in the displayed input, with large constants.

## Comparisons and the missing implication

[The checker](../experiments/check_two_exclusive_prism_guards.py) contracts all 504 arm types with additional incidences and shared discounts. It also uses the [twelve-switch response](pricing-two-remote-units-with-overlapping-neighborhoods-at-the-prism-pair.md) at rounded terminals .065 and .73. For each of ten arm sites with $k$ hub incidences use three regular branches and $2-k$ discount branches at the same depths. In a sector suppress that site if it touches the active hub. Multiply its remaining $`1+\mathrm{odds}`$ factors on the two arms for the both-empty column and add the arm products for the other column. Weight the two exclusive sectors by their own switch vacancies and sum before dividing.

| Contact allocation | 12 and 12 switches | 12 and 7 switches |
|---|---:|---:|
| Opposite private arms | .486223 | .484170 |
| Two and three private contacts on the same arm, other arm untouched | .485374 | .483595 |

These differences are rounded diagnostics. Among all 3,136 pairs of four-type histograms at equal bank length the largest was .49005933 with three common contacts on just one arm. Some tested patterns have uncovered neighbors. The numerical sweep carries no general upper bound.

On the 91-cell input obtained by adding the edge to the full-overlap private case, the two ground counts are 294,766,534 and 4,365,914,851. The earlier coin misses by .28381345. The one-site and twin decoders reject the exceptional pair. The new decoder makes 50 visits through height one. The two signs return XOR probabilities .73965041 and .26034959 against .93675463 and .06324537 with certified error below .201527.

On the immutable archive both measured replays passed. Each sign used all 884,594 measured pairs over 280,136 bundles after frame recognition. The taps were (446009, 446010) and (443999, 444000). The decoder recovered both programs and common factors. The replay drew 4,096 pairs per sign. Separately it restored one complete exterior word in each of the three legal hub sectors at each marker value for each sign. All twelve words obeyed every comparison, the requested signed XOR and the ground-energy test. The replay starts at the recognized frame. It does not expand the upstream clause bank. These twelve words check support. Only the pair draw has a distributional guarantee.

**Failure without coverage.** Give both roots the same five independent children, with no hub touching them. Give the adjacent hubs six common sites of activity $1/16$. Join the first child to the first such site. The recovered graph is connected. With columns for one root occupied and neither occupied, and rows for the two hubs vacant and one occupied, the weights after clearing denominators are
```math
 \begin{pmatrix}
 2\cdot17^6 &16\cdot33\cdot17^5\\[0pt]
 4\cdot16^6 &64\cdot16^6
 \end{pmatrix}.
```
Here the substitution $`R_x=X+(1-X)s`$ fails even with exact $X,s$. It predicts .612094 instead of .940487. Both measured signs violate quarter accuracy under that substitution. The reader checks the assignment before using it. This counterexample leaves other estimators open. The missing term is the actual arm vacancy given the occupied hub.

Signed `f3ba88d4` carries the arithmetic and Lean proof. Lean 4.19.0 at mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` passed with trust zero and only `propext`, `Classical.choice` and `Quot.sound`. Signed `6c7dbd87` carries the receiver and controls. Reproduce with

```sh
export OPENBLAS_NUM_THREADS=1 PYTHONPATH=experiments
python3 -B experiments/exclusive_prism_hubs_covering_opposite_marker_arms.py
python3 -B experiments/check_two_exclusive_prism_guards.py
python3 -B experiments/check_two_exclusive_prism_guards.py bundles
cd /Users/amcnamara/Workspace/math
PATH="$HOME/.elan/bin:$PATH" lake env lean --trust=0 -DwarningAsError=true /Users/amcnamara/Workspace/pnp/lean/ExclusivePrismGuards.lean
```
