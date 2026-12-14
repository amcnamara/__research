# Counting independent sets through one silent reciprocal prism rotation

Family 947, December 13 UTC. [Input and contact reader](rotation-covers-for-prism-matchings-with-reciprocal-color-exchanges.md) · [Contraction](../experiments/independent_sets_on_paired_rotation_contacts.py) · [Inverse compiler](../experiments/outdegree_two_conflicts_on_reciprocal_prism_cells.py) · [Named draws](../experiments/named_prism_samples_from_two_nominated_rotations.py) · [Reduction](../experiments/charging_a_uniform_independent_set_count_to_one_silent_prism_rotation.py) · [Integer checks](../lean/SilentPrismRotation.lean)

## Result and scope

Work with the original signed, measured reciprocal programs in the input link. In every Latin cell **exactly two** different rotations are nominated by the three exchanged positions. Every legal selection has the same number of physical lifts at the floor. Recover the rotation containing the marked edge. If it is nominated, sampling the XOR of the two original output names to total variation $1/4$ is elementary. If it is the unused (silent) rotation, the following threshold holds.

* With no degree promise the elementary error bound is $1/3$. With at most $d$ other live neighbors per marked endpoint in the recovered graph, for any fixed integer $`d\ge1`$, it is
```math
R_d=\frac{2^d-1}{3(2^d+2)}.
```
* A polynomial-time sampler for that one XOR on all such inputs at any **fixed strictly smaller** error gives a randomized polynomial-time relative approximation scheme for the number of independent sets on **all** simple graphs admitting an orientation of maximum outdegree two. The reverse reduction produces the entire named exterior, with arbitrary inverse-polynomial TV error. The oracle reductions also work when the sampling and estimation subroutines are quantum, using fresh calls.
* Hence $d=3$ gives error $`7/30<1/4`$ without a count. Already $d=4$ gives $`R_d=5/18>1/4`$, so the quarter-error question is equivalent to that full approximate counting question. The cap is local to the two marked endpoints.

These are reductions and sufficient conditions. A polynomial relative approximation on that whole graph class, or a hardness consequence for it, is unresolved here. Neither complexity objective follows.

## Exact graph class

Use the [original input recovery](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) from the signed rows, supplied frame, disjoint comparisons and two unused names. It returns an indexed list of edges with three addresses each, a marked index, the tap inversion and common lift. The contact reader recovers the nine positions of each cell, the Latin colors before exchanges and every reciprocal pair (wire). This needs neither producer labels nor the default. Each reflection still uses two positions of the same color. Each rotation originally used every color once. The final count of a color at one end of a wire is $1-a+b$ for the two binary position choices. Thus the two ends must agree.

Credit 306e for the local proposal. Number the repeated nomination first. The possible wire triples in a cell are exactly $000,110,001$, **once each**. Join the two equal wires in a multigraph whose vertices are wires. Degrees are at most two. Contract each path or cycle, including isolated wires as paths and double edges as cycles. Each cell excludes simultaneous occupation of its singleton component and its tied component. Draw an arc from the former to the latter. Every path emits two arcs from its ends, including both ends of an isolated wire. Cycles emit none.

An arc from a component to itself forces that component vacant. Remove all such components before counting degrees. Merge parallel conflicts, keeping one available direction for each edge. The resulting simple graph $G$ has outdegree at most two. Its independent sets are in bijection with legal selections. Indeed, the set fixes every wire and therefore the unique rotation in every cell. Conversely the rotations specify the occupied components. The empty set is always available. No factor of two is owed for an unused contact. This distinguishes the [two routed colors](joining-shared-color-parities-at-both-values-of-the-prism-marker.md) with a complete private color. The [unbounded conflict reduction](testing-the-both-absent-marker-on-two-routed-prism-colors.md) there can require dense subgraphs unavailable here.

**Converse.** A simple graph admits the orientation exactly when every vertex subset $S$ spans at most $`2|S|`$ edges. Match each edge to one of two slots of either endpoint. Hall's condition follows by applying the inequality to the union of the endpoints of any set of edges. Direct from the matched endpoint. This both recognizes the class and supplies the orientation. For a specified arc to be probed, put its cell first.

Fill unused outgoing slots with arcs to a dummy, giving the dummy two self-arcs whenever it is used. Make a cell for each arc with one singleton for its tail and two tied ports for its head. Join the two outgoing singletons of a vertex by a path through the tied pairs of all its incoming cells. For a dummy with self-arcs in cells $a,b$, put the singleton of $a$ first, visit the tied pair of $b$, then all incoming nonself cells, then the tied pair of $a$, then the singleton of $b$. Thus consecutive ports never belong to the same cell. Every port is used exactly once. Logical loops do not require a physical self-exchange.

Take home color $x+y$ on the order-three square and rotations $y-x$, with arithmetic modulo three. Nominate rotations $1,1,2$ at colors $0,1,2$ respectively. Each color has one position on each rotation. Swap colors at every paired port. A color moves to one foreign cell and keeps its other two occurrences at home, so even parallel exchanges preserve uniqueness of address pairs. The contracted graph after loop removal recovers $G$, using at most $`2|V(G)|+2`$ cells. A connected graph gives a connected exchange system. The position $(0,0)$ in the first cell reads joint vacancy on the specified arc. The empty set default permits the complemented output. Using the tail alone as an independent set permits the ordinary polarity with the same marker position. The [split into services](../experiments/exchanged_latin_blocks_at_the_prism_marker.py) orders the default first and carries both choices into measured programs. This constructs instances of the reciprocal measurement promise. It makes no image claim for a narrower translator from guarded formulas.

## Charges at the two unused names

Let $n$ be the number of surviving vertices. The [parent normalization](rotation-covers-for-prism-matchings-with-reciprocal-color-exchanges.md#from-counts-to-the-named-law) has $m=9B$ labels in $B$ cells, $V=9m$ program variables, $U$ spare edges, $t=2+4V$ links, and $N=38(3+3V+U)/3$ free spins. If $`Z_0,Z_1`$ are the independent set counts without and with the marked rotation, the two floor masses in physical XOR order at inversion $i$ are
```math
DJ(Z_i,Z_{1-i}),\qquad D=2^V3^{U+3},\qquad J=2^{29(N-t)-14}.
```
Both tap names are individually fair by simultaneous flip. A sampled XOR and an independent fair bit suffice for their joint law. Invert all probabilities below when $i=1$. With $R=2N+31$, $q=w^R$, $`w<2^{-7}`$ and $`F=2^{N-t}`$, the mass fraction off the floor is at most $Fq$. In particular $`n\le 3B/2`$, so this is much smaller than $`1/(3(2^{\max(1,n)}+2)2^n)`$. Every use of the floor interval below allows this correction.

A nominated position queries one occupation. Forced zero and isolated give floor probabilities zero and $1/2$. Otherwise deletion injects occupied sets into vacant ones and misses the singleton of a neighbor. This bounds the floor probability above by $`1/2-2^{-n-1}`$. In the three cases use coins of probabilities $0,1/2,1/4$ respectively. Nonnegativity and the thermal reserve give the stated error.

A silent position queries whether **both** components are vacant. Let $r$ count the distinct live endpoints after deleting loop-forced vertices. In the graph with those live endpoints removed, let $`a_j`$ be the probability that every other neighbor of live endpoint $j$ is vacant. By extending the residual words,
```math
p_{00}=\frac1{1+\sum_{j=1}^r a_j},\qquad
\frac1{1+r}\le p_{00}\le \frac{2^d}{2^d+r}.
```
Indeed deleting at most $d$ neighbors has at most $2^d$ preimages. The low endpoint holds exactly when there are no outside neighbors. For $`r>0`$ the high endpoint holds exactly when each live endpoint has $d$ outside neighbors and they are all isolated in the residual graph. Necessity follows by testing the empty residual set and then the singleton of any remaining neighbor of one of those outside vertices. The two neighborhoods may overlap.

With no cap, return $1/3$ for an isolated live edge and $2/3$ otherwise. Away from the lower endpoint the floor gap to $1/3$ is at least $`1/(3\cdot 2^n)`$ by integrality. With a cap, first decrease any oversized cap to $`\max(1,n)`$. Return the true floor probability at recognizable endpoints. Otherwise use the midpoint. The floor gap to each strict endpoint is at least $1/(3(2^d+2)2^n)$ by the same denominator argument. The half-width with one live endpoint is $(2^d-1)/(4(2^d+1))$, at most the two-live $`R_d`$ for $`d\ge1`$. Two forced endpoints give probability one at the floor. This proves the upper bounds even at exact equality of the allowed error.

**Why the number of live endpoints matters.** Credit the [vacancy interval](when-a-two-route-prism-marker-needs-no-completion-count.md) at `77bff7d8` and the supervisor's ten-cell control. Direct three leaves to vertex zero, pad and mark a contact from zero to the dummy. The count without and with the silent rotation is $`1:8`$. Using the two-live midpoint $17/30$ at $d=3$ misses $8/9$ by $`29/90>1/4`$. The [checker](../experiments/check_native_outdegree_two_prism_contraction.py) gets $8/9$ and $1/9$ for the two signs and one for an uncomplemented double-forced mark. A separate edge with four common outside neighbors gives sector counts $`2:16`$ and $`16:2`$ in the two polarities.

## From relative counts to a named sample

Given a relative scheme on this graph class, apply it also to induced subgraphs. For target TV $`0<\epsilon<1`$ set $`\eta=\epsilon/(64(n+2))`$. Use relative error and per-call failure at most $`\eta`$, clipping a count on $k$ vertices to $`[1,2^k]`$. Count $G$ once. Then at each surviving vertex sample in proportion to counts after removing just that vertex or its closed neighborhood, and continue in the chosen graph. At most $2n+1$ calls are needed including the initial one. The receiver lifts the chosen set via its rotations with the indicated uniform multiplicities.

For the exact positive-temperature correction, race $`D\widehat Z`$ against $Fq$ as in the parent. On winning the second arm propose a uniform feasible logical word and accept at positive energy gap $g$ with probability $`q^{g-1}`$. Otherwise restart **both** arms using the same initial estimate. After summing restarts the floor is compared just once with the correct total tail weight. Actual physical lifts at the accepted spin are uniform. The expected trials are at most $1+Fq$, even with clipped bad estimates. Exact rational draws, the integer powers and all lift sizes have polynomial bit cost on the explicit input. Couple at each reached decision. The chance of any inaccurate count is at most $`(2n+1)\eta`$, and at most $n+1$ good normalizations each cost at most $`2\eta/(1-\eta)`$ in TV. Their sum is below $`\epsilon`$. This accounts for the observed conditional law. Preparing unidentified hot pins and repairing the native verifier word are separate tasks.

[Degree five](reading-independent-set-laws-from-numbered-prism-measurements.md) gives a direct implementation. There is also unconditional coverage for bipartite components on which one side has degree at most five, by [Liu and Lu, Theorem 3.1](https://arxiv.org/pdf/1412.0073v2#page=4). The low side is found by two-coloring, separately per component. Use relative tolerance $`\eta/(4n)`$ per nonempty component so the product meets $`\eta`$. For example, subdivide every horizontal, vertical and southeast edge of a toroidal square grid once. Direct both new arcs out of the subdivision vertex. The low side has degree two and the other degree six. Contraction recovers that connected graph, with arbitrarily large grid minors and no degree-five bound. The periods four and eight use 130 and 514 cells. The old logarithmic exception cap, private-color test, pendant or twin elimination and degree-five code all declined the same examples. This comparison uses the published approximation guarantee on the larger class. The executable large examples check acquisition, without running the Liu–Lu recursion.

## Why improving the silent coin suffices to count

Suppose the allowed error is $`\delta`$ strictly below the stated bound. Fix a positive rational margin $`\gamma`$ no larger than the difference. All calls below use a fresh sample of the original XOR on a constructed measured prism. Read through the known inversion. This argument only needs one output bit at constant error.

### Comparing the occupation of a root

First take any oriented graph and vertex with at least one free outgoing slot. Work only with its undirected component. Write $p$ for its uniform independent set occupation probability. For a dyadic $`z\in[0,1/2]`$ we need distinguish $`p\le z-\tau`$ from $`p\ge z+\tau`$. Intermediate answers are unrestricted.

A child in a disjoint component attached by one edge to its parent multiplies the parent's occupied to vacant ratio by the child's vacancy probability. Orient every new edge child to parent. A rooted tree can implement any rational root ratio $`0\lt t\le1`$. Each leaf child multiplies by $1/2$, so double the requested ratio until it exceeds $1/2$, recording a leaf at each step. If the resulting ratio $s$ is one, stop. Otherwise attach one further child with requested ratio $1/s-1$. Its reduced denominator is at most the old reduced numerator, strictly smaller than the old denominator. For initial denominator $`D_0`$ this uses $`O(D_0\log(D_0+1))`$ vertices.

Use the free slot to attach the queried root as a child of a new root of tree ratio $1/(9(1-z))$. The new occupation is
```math
x=\frac{1-p}{9(1-z)+1-p}.
```
At $p=z$ this equals $1/10$, with absolute derivative in $p$ at least $`9/121>1/14`$ throughout the indicated range. Now put twenty **independent** copies under a new parent of tree ratio $`b=10^{20}/9^{21}`$. Its occupation is
```math
f(x)=\frac{b(1-x)^{20}}{1+b(1-x)^{20}}.
```
It fixes $1/10$ and is decreasing. Throughout $`[.095,.105]`$,
```math
|f'(x)|\ \ge\ \frac{20b(.895)^{19}}{(1+b(.905)^{20})^2}\ >\ 3/2.
```
Outside this interval the two sides are mapped into each other by monotonicity and the endpoint bounds. Take the first even $t$ with $`(3/2)^t\tau/14\ge .005`$. That many levels suffice to reach the exterior on the original side of the center. Six more levels take the low side to at most $.000872$ and the high side to at least $.414474$ by outward-rounded integer comparisons in the Lean file. In particular the final $x$ is at least $.4$ for $`p\le z-\tau`$ and at most $.005$ for $`p\ge z+\tau`$.

Set $`\rho=\gamma/(16d)`$, using $d=1$ in this expression for the uncapped case. Choose the least positive $j$ with
```math
.72^j\le\rho,\qquad (2\cdot .995^2)^j\ge 2/\rho.
```
A root with $2j$ copies of the last system has occupation $`r=(1-x)^{2j}/(1+(1-x)^{2j})`$. A bank of $K=2^j$ fresh such roots multiplies a parent's ratio by $A=(1-r)^K$. At high $x$ we have $`Kr\le .72^j`$ and $`A\ge1-\rho`$. At low $x$ we have $`Kr\ge1/\rho`$ and $`A\le1/(1+Kr)\le\rho`$.

* Uncapped, attach one such bank to each end of a new marked edge. The silent probability is $1/(1+2A)$, within $`2\rho`$ of $1/3$ at high $x$ and of one at low $x$.
* Capped, give each end exactly $d$ independent children, each with its own bank. Each child has occupation $A/(1+A)$. The endpoint ratio $`C=(1+A)^{-d}`$ is within $`d\rho`$ of $`2^{-d}`$ at high $x$ and of one at low $x$. The silent probability $1/(1+2C)$ is within $`2d\rho`$ of $2^d/(2^d+2)$ and $1/3$ respectively. The direction is reversed.

The marked edge may point either way. All added vertices respect the bound of two outgoing edges, and each marked endpoint is live. Use the inverse compiler with the empty default. This always supplies a connected exchange instance. The two floor signals approach the two elementary endpoints within $`\gamma/8`$. Since $`K\ge1/\rho`$ and the registered $N$ is at least $K$, the thermal error is below $`\gamma/8`$. Even with the sampler's full $`\delta`$ error, the two means are separated from the midpoint by at least $`\gamma/2`$. Comparing the empirical mean to it costs $`O(\gamma^{-2}\log(1/\xi))`$ fresh samples for error probability $`\xi`$ by the bounded independent trial bound.

Bisection only asks dyadics of denominator $`O(1/\tau)`$. The fixed tree for $b$ has 141 vertices. All copies are charged. The overhead is polynomial in $`1/\tau`$ and $`d/\gamma`$ since the depth is $`O(\log(1/\tau))`$ and $`j=O(\log(d/\gamma))`$. The graph size includes a factor $`20^{t+6}`$. Its contacts give linear many cells, $N$ linear in cells on the usual padding and $O(N^2)$ pivots at registered strength, each printed as 570 or 750 clauses. The implementation's `Probe.expand` materializes the graph. `relative_count` takes a callback that must compile its program and obtain the physical XOR. Repeated references to a common subproblem in a diagnostic calculation give no such cost saving in the reduction.

### Opening a saturated graph

Bisection until the retained interval has width at most $`\tau`$ gives error at most $`2\tau`$. Indeed at each stage $p$ remains in the interval thickened by $`\tau`$ on either side, even if all intermediate answers are adversarial. For target relative tolerance $`0<\epsilon<1`$ take $`\tau=\epsilon/(256n)`$ on a nonempty graph of original order $n$. Recover the partition $Z$ by the following deletions.

If there is a sink $v$, delete it. Multiply the residual count by $`1/(1-p_v)`$ using its original occupation. The log error is at most $`4\tau`$ since all occupation estimates lie in $`[0,1/2]`$. Otherwise follow outgoing edges to a directed cycle. Delete one edge $`u\to v`$ of the cycle, forming $H$. In $H$, vertex $u$ has a spare outgoing slot. For queries at $v$, reverse the remainder of the cycle, a path from $v$ to $u$. This frees one slot at $v$ and consumes the slot at $u$. It is also a valid orientation after deleting $u$. The undirected law is unchanged by reorientation. Use
```math
P_H(u,v\text{ both occupied})=p_v(H)-(1-p_u(H))p_v(H-u),
\qquad \frac{Z(G)}{Z(H)}=1-P_H(u,v\text{ both occupied}).
```
The joint probability is at most $1/4$ since deleting either endpoint or both injects into each other class. Clip the estimate to $`[0,1/4]`$. The absolute error is at most $`6\tau`$ and the log error of the ratio at most $`8\tau`$. Continue on $H$ with its original orientation restricted.

There are at most $n+2n$ deletions, so total log error is below $`\epsilon/2`$, sufficient for relative error $`\epsilon`$. Split any requested failure budget among at most $`9n(1+\lceil\log_2(256n/\epsilon)\rceil)`$ comparisons. Exact dyadic arithmetic and the final product have polynomial bit length. Thus even the case with no free outgoing slot anywhere reduces to the same one-bit task.

## Checks and limits

The comparison with the [fixed-index degree-six reduction](tuning-the-connected-prism-front-at-one-fixed-back-length.md) is about the usable input. It permits two surviving shores and changes their relative weights. Here there is one contributing shore and the graph constraint holds on **every** induced subgraph. A 6-regular graph itself fails it. The [four-neighbor two-route reduction](testing-the-both-absent-marker-on-two-routed-prism-colors.md) also uses conflicts that can violate it. Neither hardness transfer has been substituted for the counting premise in this note.

* The [direct matching test](../experiments/check_paths_and_cycles_on_reciprocal_prism_contacts.py) counted all 324 pairs of two-nomination labelings on two cells. Exactly 108 allowed all three rotations, and 216 forced one. A four-cell cycle with two opposite chords gave absence and presence counts $(3,2),(4,1),(3,2)$ at the three marker positions. The [graph atlas](../experiments/check_native_outdegree_two_prism_contraction.py) tested all 1,245 nonedgeless representatives through seven vertices. There were 1,152 admitted, 93 rejected independently by density and 27,499 round trips through actual labels.
* The [amplifier check](../experiments/check_the_silent_prism_amplifier_and_saturated_graphs.py) verifies the 3,240 fractions with denominators through 80 and a full asymmetric level with 381 graph vertices and 764 cells. Directed rational intervals on copied subproblems checked 10,648 comparisons, including 1,092 within slack, taking both consistent conventions on the unresolved band. The counts on $`K_5,K_{3,6},K_{2,9},C_7`$, the eight-leaf star and the octahedron were $6,71,515,29,257,10$. Some expanded queries exceed $`10^{48}`$ vertices. Those tests use exact counts of small roots and intervals on copies. They do not call a hypothetical physical sampler at those lengths. The Lean file checks ten local identities and inequalities under Lean 4.19 at trust zero. The endpoint order at three versus four, center, slope bound and six iterations require no axioms. Other declarations use at most `propext`, `Classical.choice` and `Quot.sound`. The graph construction and full reduction are mathematical arguments above.
* The [two signed replays](../experiments/check_the_silent_and_nominated_prism_rotations.py) use 5251's packed reader on 6,232 free bundles. With identity slots paired between two cells, change the second cell from nominations $(1,1,2)$ to $(1,2,1)$. The empty-set default and tap are unchanged within each comparison. Exactly 240 observed pairs are replaced. An independent joint color table gives these counts in physical XOR order, each multiplied by $`2^{162}3^6`$ and then by $`2^{161864}`$. The ordinary marker uses the nominated position next to the silent one.

| Mark | Original counts | Changed counts | Bare names | Decorated names |
|---|---|---|---|---|
| Silent, complemented | 1, 2 | 1, 0 | 12515524, 12805334 | 15830713, 16366718 |
| Nominated, ordinary | 2, 1 | 1, 0 | 12758223, 12822376 | 15499592, 16213245 |

On each layout there were four conditional draws, two separate aligned repairs preserving measured data and one lift in the other silent sector. The bare run used the degree-five code and the decorated run an exhaustive small-graph count. Each completed word was checked at all pins, taps and comparisons. Native counts use 23,089,560 and 30,381,000 original clauses per single-strength print. Registered-strength counts below use the same verified repeating masks at $R=12495$. They were computed by grouped multiplicity.

| Word | Bare single | Bare registered | Decorated single | Decorated registered |
|---|---:|---:|---:|---:|
| Silent | 114114 | 767208232 | 114368 | 767133522 |
| Aligned | 57253 | 56730037 | 57479 | 56305467 |
| Other silent sector | 113743 | 762572587 | 114464 | 768333042 |
| Changed silent | 114373 | 770444437 | 114327 | 766621227 |
| Changed aligned | 57227 | 56405167 | 57500 | 56567862 |
| Nominated | 114204 | 768332782 | 114540 | 769282662 |
| Changed nominated | 113724 | 762335182 | 115461 | 780790557 |

The strict cutoffs are 113928.75 and 766573976.25 respectively. Both aligned controls on each print pass. Only one of the eight conditional draws here passes. The repaired words serve as verifier controls and do not sample the conditional reference. To reproduce, run the four linked Python checks with the repository experiments on the module path, running the last once with argument `0` and once with `1`, and use `lean -t0 -DwarningAsError=true lean/SilentPrismRotation.lean` with the pinned toolchain.
