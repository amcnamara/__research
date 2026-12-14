# When a two-route prism marker needs no completion count

**Complementary comparison.** The [unit-activity transfer](testing-the-both-absent-marker-on-two-routed-prism-colors.md) at fea587af reaches the opposite side of this bound. For a $00$ marker with any fixed $`d\ge2`$ other neighbors per endpoint, a polynomial quantum procedure at any fixed positive error strictly below $`(1/(1+2^{1-d})-1/3)/2`$ on the whole subclass would give $`\mathrm{NP}\subseteq\mathrm{BQP}`$. Here the midpoint method meets the endpoint, including thermal cost. Thus at four other neighbors the missing quarter-accurate procedure already suffices for the conditional target under $`\mathrm P=\mathrm{BQP}`$. Neither result requires membership in the upstream guarded-gate image.

December 13 UTC, family 947. [Reader](../experiments/two_route_marker_odds_without_counting_prism_completions.py) · [Controls](../experiments/check_two_route_marker_odds_without_counting_prism_completions.py) · [Lean inequalities](../lean/TwoRoutePrismRange.lean)

## Scope and decision

Start at the [numbered three-cycle receiver](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) with its physical frame, shuffled disjoint observations, two untouched names and registered cold law. Use the [two-route recognition test](joining-shared-color-parities-at-both-values-of-the-prism-marker.md#acquiring-the-equality-circuits-and-their-weights) through circuit equality, before the graph pruning test. Call a cell a copy of $`K_{3,3}`$ in the first two row classes, retaining at least one private color. On every accepted program there is a polynomial classical sampler for the two names with total variation error strictly below $1/3$.

The following placements admit **strictly below $`1/4`$** with the same algorithm.

* Every private, single-route and coincident-route placement.
* Every distinguished rotation selecting one of two conflicting flags, at unrestricted degrees.
* The rotation selecting neither flag, denoted $00$, whenever the two marked flags have at most three **other** neighbors each after equality and deletion of zero-activity vertices. More generally the local weight test below suffices, including equality at its cutoff. The rest of the graph can have arbitrary degree, width and odd cycles.

These are marginal guarantees. The algorithm draws just the requested pair. The [exact counter and backtrace](joining-shared-color-parities-at-both-values-of-the-prism-marker.md) remain useful on their applicable graphs, in particular for full exterior sampling. A wider interval leaves a decision unresolved at quarter accuracy. The SAT compiler's general image is a separate domain question.

## Reading the event

Apply `ReceivedJoin` to the numbered data. It returns **labelled** triples, a marked label and an inversion bit $i$ from the measured signs and bundles. The other old shore was excluded by calibration. The physical XOR at the floor is marked-edge membership plus $i$ mod two. The prescribed default has membership $i$, hence physical XOR zero. Neither sign can be guessed from the target alone.

`RotationFactors` reads the three rotations of each cell and the edges nominated by its missing colors. In a rotation a nominated edge is selected exactly when its retained color is missing. Exactly one copy of that color globally therefore equates the decisions along its directed circuit. A shared rotation of two nominated edges further identifies their circuits. This is the acquisition and local-table part of the exact reader, extracted at 0143fc27. The following rules count all rotations containing the marked **edge**, including those inside an inactive class.

| Acquired choices in the marked cell | Membership probability at the floor |
|---|---|
| No route | $1/3$ |
| One nomination, or two in the same rotation | $p$ on that rotation and $(1-p)/2$ on either of the other rotations, with $p$ the resulting flag's marginal |
| Distinct nominations identified by equality elsewhere | Zero on both nominated rotations and one on the remaining rotation |
| Distinct nominations on different flags | One of the three marginal probabilities $`p_{10},p_{01},p_{00}`$ |

Every one-flag cell with two inactive choices supplies a factor $1/2$ to the active-to-inactive ratio of that flag. An identified conflict forces its flag inactive. Each two-flag cell requires an independent set on its two endpoints and supplies multiplicity one for each of $00,10,01$. On the simple graph of these conflicts, after dropping forced flags, weights are products of activities $`x_v=2^{-j_v}`$ with $`\sum j_v\le k`$ for $k$ cells. Equivalently keep a forced flag at activity zero and delete all its incident edges. Parallel conflicts have already been enforced once. Cells with no route and every common inactive factor cancel. The probabilities in the table include the *local* choice conditional on these flags. For instance two tied cells give marked counts $(4,1)$ on an active rotation and $(3,2)$ on either inactive one. Crediting every inactive edge the entire inactive weight would double its probability.

## Local odds and rounding

Remove the one or two marked vertices $S$. For each marked vertex $v$, the odds $`a_v`$ of that vertex alone active in $S$ versus all of $S$ inactive are $`x_v`$ times the probability, under the remaining graph, of avoiding $`N(v)\setminus S`$. In particular this equation allows arbitrary shared neighbors. For any vertex $v$, put
```math
 B_v=\frac{x_v}{\prod_{w\in N(v)\setminus S}(1+x_w)}.
```
Deleting the subset of occupied neighbors maps to the avoidance event. Given the remaining set, the sum of preimage weight ratios is at most the product in this display. Thus $`B_v\le a_v\le x_v`$ for marked vertices. For each unmarked neighbor $w$, the same argument gives occupied odds at least $`B_w`$ in the remaining graph. Avoidance implies absence of each such neighbor separately, giving
```math
 U_v=\frac{x_v}{1+\max_{w\in N(v)\setminus S} B_w},\qquad a_v\le U_v
```
with empty maximum zero. These products and comparisons use only the acquired activities and contacts. They have polynomial bit cost.

With one marked vertex use $a/(1+a)$ and the table. With two, write $x,y$ for their activities and $a,b$ for their odds. The three weights are $`1:a:b`$ in order $00,10,01$, since removing both marked flags leaves the same graph in the denominator. Take the two extremes of the relevant fraction on the box of odds. For example
```math
 p_{10}\in\left[\frac{B_x}{1+B_x+U_y},\frac{U_x}{1+U_x+B_y}\right],
\quad
 p_{00}\in\left[\frac{1}{1+U_x+U_y},\frac{1}{1+B_x+B_y}\right].
```
Use $x,y$ as subscripts for the respective vertices here. The coarser intervals replace $`U_x,U_y`$ by $x,y$. Every active-rotation interval lies in $`[0,1/2]`$, and a one-flag active interval lies in $`[0,1/3]`$. The $00$ interval lies in $`[1/3,1]`$. With $A=x+y$, $`\ell=B_x+B_y`$, the coarse $00$ interval has width at most $1/2$ exactly when
```math
 A-1\le (A+3)\ell .
```
In particular $`A\le1`$ suffices, as does **one** unit endpoint with at most two other neighbors, regardless of the other endpoint's degree.

## Why the endpoints survive temperature and finite coins

Use the refined interval, reverse and complement its endpoints if $i=1$, and round its midpoint down to $b=12k+12$ binary places. Draw the XOR by comparing $b$ fair bits to this integer cutoff, then draw a fair first name and force the second. By the named lift proof, both orientations are fair at every XOR at every energy. Thus the joint total variation distance equals the error on the XOR. Reading the calibrated program checks the cold condition $`2^N q<2^{-b}`$. In fact $`m=9k,\ N\ge38(9m+1)`$, and $`2^Nq<2^{-13N-217}`$. With $T$ links and logical factor $D$, floor masses are $`LDZ_{a\oplus i}`$ at XOR $a$ and additional mass at most $`L2^{N-T}q`$. Here $L$ counts the named lifts at each compatible logical word and cancels on normalization. The default gives at least one floor selection. Hence the total error is less than half the refined width plus $`2^{1-b}`$.

For a positive coarse width the refinement saves strictly more than this allowance even at equality. There are at most $2k$ vertices. Positive $`B_v`$ are at least $`2^{-3k}`$. For a positive port with a positive external neighbor, $`x_v-U_v\ge 2^{-4k-1}`$. In the $00$ lower endpoint a decrease of the summed upper odds by $s$ increases the probability by at least $s/9$. At an active marker, shrinking its own upper odds by $s$ decreases the upper endpoint by at least $s/9$. If only the other endpoint shrinks, the increase of the lower endpoint is at least $`B_x s/9`$. For a one-flag cell the analogous fraction has denominator product at most four, and an inactive choice may split its improvement in two. Whenever the coarse interval has positive width at least one of these changes applies. Its width therefore drops by at least $`2^{-7k-6}`$. A zero-width interval already has error below $`2^{1-b}`$. In particular a coarse width **equal** to $1/2$ is covered. No comparison of unknown partition functions occurs. After input recognition, products, searches over incident neighbors and rational comparisons are polynomial in the number of cells and the given precision. Invalid promises may be rejected. The implementation returns the actual coin together with an upper bound on its error, including in the wider cases.

## How wide can the intervals be?

Let $d$ bound the number of distinct positive neighbors outside the marked flags at **each** endpoint, with no global bound. Set $`t=2^{-d}`$. The coarse box lies in $`[tx,x]\times[ty,y]`$.

* For a marker on flag $x$ the width is at most
```math
 \frac{x}{1+x+ty}-\frac{tx}{1+tx+y}\le
 \frac{(1-t)x}{1+(1+t)x}\le\frac{1-t}{2+t}.
```
The first inequality follows on clearing the positive denominator product from the nonnegative residual $tx(1-t)(x-y)^2$. At unit activities, putting $d$ independent leaves on just one endpoint or just the other attains the two extremes. Repeated contacts give every circuit a valid length without changing the simple conflict graph.
* For $00$ the width is at most $`f_t(A)=1/(1+tA)-1/(1+A)`$. For $`d\ge2`$, its maximum over $`0\le A\le2`$ is
```math
 f_t(2)=\frac1{1+2t}-\frac13 .
```
The cleared residual is $`(2-A)(1-t)(1-2At)\ge0`$. The lower probability comes from an isolated unit edge. The upper comes from $d$ common independent neighbors outside that edge, all activities one. For $d=1$ the maximum is $6/35$ at $A=3/2$. Two activities that are zero or reciprocal powers of two sum to at most $5/4$ or at least $3/2$, excluding the interval $(4/3,3/2)$ on which the cleared sign $(3A-4)(2A-3)$ is negative. One unary factor on one endpoint realizes the half-activity. At $d=0$ the odds are known exactly.
* For a one-flag marker the width before any inactive split is at most $1/3-t/(2+t)$, by maximizing $x/(1+x)-tx/(1+tx)$ for $`0\le x\le1/2`$. Subtracting the two values at $1/2,x$ has the sign of $(1/2-x)(1-t)(1-tx/2)$.

In particular at $d=1,2,3,4$ the largest coarse half-widths among placements are $1/10,1/6,7/30,5/18$. The decision at three other neighbors is uniform over the remaining graph. This comparison is about range and a midpoint rule. The algorithm can sharpen the interval on particular inputs even at four or more neighbors.

The [Lean file](../lean/TwoRoutePrismRange.lean) checks the two odds-box inclusions, the half-width test on $00$, and the real inequalities above for two distinct flags, including the $d=1$ restriction as a hypothesis. The combinatorial reduction, temperature and precision estimates are the arguments here. Use Lean 4.19.0 with mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` and its `LEAN_PATH`, then `lean --trust=0 lean/TwoRoutePrismRange.lean`. All six axiom reports contain only propext, Classical.choice and Quot.sound.

## What a local midpoint misses

Use two distinct unit flags $X,Y$ on the marked cell and four common neighbors. Give the neighbors a further six common neighbors, with all contacts between the two sets and no other new edges. Compare with the same cell count using 24 additional copies of $XY$ instead. In each program route the nominated corners of each flag in a cycle, replacing the color of its nominated corner by the retained color of the next occurrence. Take the two different nominations $(0,1),(0,2)$ in a Latin square colored by the sum mod three. The identity rotation in each cell gives the common default. Tap the $00$ rotation with inversion. Both inputs have 33 cells, 297 final blocks and the same two positive activities, simple marked neighborhoods and neighbor activities. They differ in the wiring outside these local statistics, including the repeated incidences.

Given $00$, the first graph admits $2^4+2^6-1=79$ completions. Either active flag leaves $2^6$. The comparison gives $16,1,1$. Thus the two signed XOR-one probabilities at the floor are $128/207$ and $2/18$, differing by $`35/69>1/2`$. The temperature allowance preserves the strict gap. A common answer using only the displayed summary fails on one input. The exact pruning reader succeeds on both. On the first input even the refined interval $`[65/193,8/9]`$ for membership has width above half. This example concerns the specific information retained. It does not price arbitrary algorithms on these graphs. With $d$ neighbors and $h$ further common neighbors the membership probability is
```math
 \frac{2^d+2^h-1}{2^d+3\cdot2^h-1}.
```
Taking $h=2d$ versus $h=0$ with repeated $XY$ contacts for equal sizes shows why a uniform improvement below error $1/3$ cannot use just this summary. Both families are connected.

A separate [signed program check at 19378a19](../experiments/check_a_both_absent_marker_after_the_exact_prism_pruning_stops.py) defeats this implementation's **refined** midpoint even after the exact pruner declines. Its two 8,073-cell programs give the same coin probability $0.3888888889$ to ten places and respective floor errors $0.2751857218,0.2759752184$. At three other neighbors its 7,975-cell errors are $0.2321211937,0.2306149197$. Those data use the ordered program and the rigorous physical remainder bound.

For a check at the other endpoint, give one of the four neighbors two additional single-nomination cells. Its activity becomes $1/4$. Each marked flag now faces product $2^3(1+1/4)=10$. The exact counts are $(8,40)$ in membership order, with coarse interval $`[1/3,5/6]`$ of width exactly $1/2$. The neighbor test gives $`[1/2,5/6]`$.

## Growing comparison on a connected input

For $`g\ge 5`$ start with the crown graph $`K_{g,g}`$ minus the diagonal, add an edge between left sites 4 and 5, attach $X$ to right sites 1 through 3, $Y$ to left sites 1 through 3, and include $XY$. Realize each edge by a distinct Latin cell as above, with the marked $XY$ first. There are $k=g(g-1)+8$ cells. There is a triangle containing the added edge. Every degree is at least four, and no two sites are twins. Indeed two sites in one old class have different patterns on the other class, opposite old classes differ on old contacts outside the pair, and each new site has three old neighbors against at least four on the corresponding opposite class for an old site. Thus the exact pendant and twin algorithm stops at the start. The coarse membership interval $`[1/3,4/5]`$ suffices on this family and remains valid with arbitrary changes away from the marked flags that preserve their weights and degree bound.

The [explicit boundary argument](joining-shared-color-parities-at-both-values-of-the-prism-marker.md#prices-paid-by-earlier-operations) applies to the square formed by the first $`\lfloor g/2\rfloor`$ left sites and the last $`\lfloor g/2\rfloor`$ right sites. Place the old non-diagonal cells in row-major order. Each square line is consecutive on its circuit. A balanced split of its cell representatives forces linearly many split cells or linearly many mixed lines having no split cell, each with a crossing color on a consecutive pair. This rules out logarithmic explicit boundary as a general guarantee. It allows compressed tables. The same untied rank comparison applies since the graph is connected. The actual rank, component and three-export tests were run on all three projections where applicable.

There is also a cheap independent formula for these particular crowns. A mixed independent set of the old classes is just a diagonal pair. With $00$ the count is $`2^g+3\cdot2^{g-2}-1+g`$, and activating $X$ or $Y$ reduces the opposite side by its first three indices. For $X$ the count becomes $`2^{g-3}+3\cdot2^{g-2}-1+g-3`$, for $Y$ it becomes $`2^g+3\cdot2^{g-5}-1+g-3`$. The check exhausts independent flags at $g=5,8$. At $g=12$ the formula gives $7179/15259$ for $00$, and the measured projection ranks are $419,280,280$. The formula depends on this special core. The sampler does not.

## Reproduction and limits

From the repository root run

```sh
PYTHONPATH=experiments python3 experiments/check_two_route_marker_odds_without_counting_prism_completions.py --physical
```

The small tests compare 753 edge positions to the independent shared-color table. Endpoint checks use $`1\le d\le14`$. The four $d=3,4$ controls including the half-width and the 33-cell input use the predecoded spin frame, recovering the signed link data in both orientations. For those controls the code compares the exact named floor masses and bounds the true remainder by the registered rational weight. The larger crowns are tests on acquired triples.

The physical replay uses [both packed signed layouts](../experiments/packed_numbered_prism_three_cycle_inputs.py) of the two-cell controls. Test all four ordered choices of tied versus distinct nominations, all nine marked positions in the first cell, and both inversion bits. Exactly 12 of the 72 choices lack a compatible default, from the mixed cases forcing inactivity. The other 60 use an honest selection on the issuer side. The reader gets only the numbered clauses, frame, measured pairs and two taps. Each layout has $N=6232$, 560,880 frame pins, and 19,514 observations per program. The bare and decorated single layers have 23,089,560 and 30,381,000 rows. The code accounts for the calibrated layers at their full multiplicity. All 120 received trials recover the intended sign and pass the joint error test against the true thermal enclosure.

As separate cost controls, for each layout take the first applicable tied example with counts $(3,2)$, ordinary on bare and inverted on decorated. Lift a labelled selection in each nonempty **membership** sector, complete every private bit and pivot, then repeat after [the deterministic repair](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md#packed-original-rows-and-verifier-control) preserving all observations and both output names. At cutoff $12265183620/16$ the unmodified full bills in sector order are 766595911 and 768395191 on bare, 768820119 and 771456564 on decorated. The corresponding repaired bills are 56305141, 56030251, 57292344 and 57629709. Each repair passes strictly. The pair guarantee uses the original law before any repair.

The [degree-six marked edge](one-edge-in-both-degree-six-prism-shores.md) used the same deletion principle for a different adjacent-occupation task with two old shores. Here a single surviving calibrated shore carries a whole three-way rotation, with variable multiplicities, default-dependent sign and potentially unbounded degrees away from the mark. The result leaves the high-degree $00$ case outside the interval test and the general three-cycle SAT sampler open. No implication from $`\mathrm P=\mathrm{BQP}`$ is proved.
