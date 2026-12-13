# Intersecting signed attachments on the same three guard selectors

[The coupled comparison](where-the-classical-solvers-stop-on-coupled-edge-colorings.md) recovers the mixed 312-clause refusal below with both a bond and a quadratic gate. Keeping the same assembly on two coupled graph layers leads to a single polar block and a linear pin requirement for the cographic route under cyclic five-connectivity.

December 13 UTC · Family 947 · [Reader](../experiments/intersecting_signed_attachments_on_the_same_three_guard_selectors.py) · [Signed controls](../experiments/tripartite_prism_groups_on_a_cubic_torus.py) · [Lean](../lean/IntersectionPrismGuard.lean)

**Result.** Several private pieces can each exclude one assignment of three shared bits. All their individual pair projections can be full. Intersecting the tables **on the same three names** recovers parity constraints that can be coupled on a growing graph. On the class certified below, one obtains polynomial-delay enumeration of the complete marked primary words and an exact expected-polynomial sampler for the two unmeasured names at the registered temperature. Repeated exclusions can leave the equations unchanged and still change the marker odds.

## What is recovered

Keep the [numbered input and two signed splits](eliminating-two-selector-boundaries-in-a-numbered-prism-guard.md#reuse-and-input), including their calibration and layout hypotheses. The measured two-name comparisons and the tapped positions determine the ordered services, the marker and its inversion. The [signed gate reader](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md) gives the primary clauses with their literal polarities. Require the check for the unique unmarked default. Each marked primary word then has a unique labelled selection. Both sectors have the same multiplier per selection. In the calibrated thirty-lane comparison, each measured link contributes thirty pair outcomes. The tapped bundle carries fourteen extra pairs on the first 28 lanes, leaving its last two names for the query. In the rail convention, membership of the tapped edge XOR the inversion gives the observed XOR. The input gives neither selector names nor equations on them.

Retain successes of the [earlier ordered procedure](choosing-the-selectors-before-private-prism-guard-pins.md), including its local binary projections and the components it can solve with arbitrary pins. Grant ordinary Gaussian elimination, [affine relations on a supplied tree](joining-affine-boundary-relations-in-the-rank-three-verifier.md) and the [earlier local extension algorithm](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md). The operation here discovers which pieces share a support, checks the **whole** remaining system for affine constraints and uses the resulting extension order without assuming equal witness counts.

For each unresolved incidence component try the name set $S$ of each component of its short clauses, then their union. A short clause is a unit or a pair. Require each clause wholly on $S$ to be short. Removing $S$ from the other clauses separates their remaining incidence into nonempty, disjoint sets of private variables $B_i$. Keep each original clause with the piece containing its remaining variables. Require at most three distinct selector names $A_i$ in that piece.

1. Order $A_i$ by recovered name. For each of its at most eight settings compile the residual extension procedure on **all** of $B_i$. This includes variables disappearing under restriction. If any required compilation declines, discard the trial. Let $T_i$ contain precisely the settings with an unpinned witness.
2. For each exact ordered support $A$ keep the intersection of all $T_i$ on $A$. Preserve the individual private solvers. Separately solve the pure short clauses on $S$. If inconsistent, this component is empty. Otherwise test the opposite of each bit of one solution by adding a unit and solving again. Record each bit whose opposite is impossible.
3. Restrict the intersections and every pure short clause to the forced values. Remove satisfied clauses, drop fixed positions, and intersect again whenever the resulting supports coincide. This also handles an empty support. An empty allowed table certifies zero.
4. For a remaining nonempty table on $k$ names, take every nonzero binary mask on those names whose dot product is constant on the table. Record the corresponding parity equation. Test **every** excluded point for violation of at least one recorded equation. Decline the trial on any missed point. Add the forced units. In particular a residual implication or disjunction cannot be discarded just because other pieces have provided equations.

The final test recognizes exactly the nonempty affine tables, after empty tables have been handled. In one direction the simultaneous equations give the whole table by the excluded-point check. Conversely, translate a nonempty affine table to its linear space. Given an excluded point, subtract the same origin. By basis extension there is a functional vanishing on that linear space and nonzero on this difference. Every such functional was tested. Each support has at most eight points and even the short clauses were included in this test. The resulting system handles only the certified conjunction. An uncertified mixture of XORs and binary clauses can be refused even when satisfiable.

## Prefix decisions and normalization

Use the inherited selector-first order. Put every selector for the joint and individual table tests first, in recovered name order, followed by every other declared variable. While the prefix specifies only selectors, append its units and solve the equations. The exact table equalities make every satisfying assignment extendible. Indeed, for each piece read one witness at its specified selector tuple and unite the results on disjoint interiors. Conversely, any global word must satisfy each table and unit. After all selectors have been set, test the actual private pins in each selected local solver. A vanished private bit still counts as an input. Components previously admitting arbitrary pins can be tested at either stage. Keep every other declared primary variable in the traversal.

With the recovered description length as size, there are at most linearly many trials per component, polynomial total forest construction per trial and polynomially many binary satisfiability and linear elimination operations. Failure to verify all components is a polynomial-time decline. On success the prefix oracle is exact. The depth-first traversal takes polynomial time to its first output, between outputs and at exhaustion. It backtraces words in the original primary coordinates. A local table entry thus supplies a feasibility test, while traversal retains **every** complete primary witness exactly once.

For a selector setting $x$, the private contribution is the product of its individual completion counts over all pieces. Let $W$ be the resulting total number of marked primary words, including any free choices. Use the [first-replacement sampler and positive-temperature correction](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md#the-returned-pair). The floor odds are $1:W$ in XOR order. With a fresh replacement probability $1/(j+1)$ at visit $j$, the probability to survive the first $j$ visits is $1/(j+1)$. The expected visits are at most $1+\log(1+W)$, plus a possible exhaustion test. This is polynomial even if $W$ is exponential.

In detail, let $D$ be the common floor factor, $L$ the number of compatible logical assignments, $q$ the positive activity and $h_b$ the off-floor weight of XOR $b$ relative to the floor. With $0<Lq<D$, mix arms of masses $D,Lq$. The first draws the floor bit. The second requires a fresh floor zero, draws a uniform compatible logical assignment and accepts positive excess $j$ with probability $q^{j-1}$. Each attempt therefore has success mass
```math
 \frac{D z_b+h_b}{(D+Lq)(1+W)},\qquad (z_0,z_1)=(1,W).
```
The first arm succeeds unconditionally. Retry on rejection and complete the pair by a fair first bit. This gives the exact pair in expected polynomial time, including when $W=0$. For $n$ recovered cycle names on $N$ logical spins with $q<2^{-N-n-2}$ the inherited fixed-budget coin gives zero if $W=0$ and $3/4-2^{-n-1}$ otherwise. In the second case the floor probability lies between $1/2$ and $1-2^{-n}$. The thermal tail contributes less than $2^{-n-2}$, giving joint error strictly below $1/4$. Neither operation requires uniform sampling of an entire marked assignment.

## One support with unequal weights

Use the [tripartite core](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md#a-connected-family-with-an-oversized-child-at-every-scale) on three private groups $A,B,C$ of three names each. Include every triple with one index per group. All three literals are positive if the indices sum to zero modulo three and all are negative otherwise. Its 42 words have one all-zero group and one all-one group. For three selector literals $a,b,c$ add the rows
```math
 (a,A_0,A_1),\qquad (b,B_0,B_1),\qquad (c,C_0,C_1).
```
For each ordered setting $x$ and all-false corner $y$ of these signed literals, write $d$ for the Hamming distance. Among the 42 words, impose a nonzero first pair on each of the $3-d$ affected groups. For $d=0$ none survive. With one group fixed to all zero and the other two required to have a nonzero first pair, at least one of those two is all one. Each has six eligible patterns. This gives $6+6-1=11$ when $d=1$. For $d=2$ the required group may itself be all one, giving $8+8-1=15$ choices with at least one of the others all zero. Otherwise five patterns in this group permit two orders of the other constant groups. Hence the counts in order are
```math
 (f(0),f(1),f(2),f(3))=(0,11,25,42).
```
Here and below the groups of different pieces are private even if their selector literals agree. After fixing selectors, only the core can still have ternary clauses. At a residual node these form the product of the unassigned members of the three groups whenever there are any triples. A bit on the smallest side of size $s$ removes at least a fraction $1/s$ on both signs. For $p$ remaining triples and $P(t)=t(2t-1)$ one has
```math
 2P(p-p/s)<P(p)\qquad (1\le s\le3).
```
The product is connected when nonempty. Extra binary rows introduce no excess. Thus a split is always available to the [local compiler](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md), including in descendants of any other accepted split.

Exclude every corner of parity opposite to the desired bit $b$ with its own piece. Any multiplicity of each such exclusion is allowed, provided each occurs. The intersection on these three selectors now enforces $x_1\oplus x_2\oplus x_3=b$. With $m$ exclusions in the list and $n(x)$ copies of the bitwise complement of $x$, the contribution of a permitted $x$ is
```math
 42^{n(x)}11^{m-n(x)}.
```
Indeed the distance to an excluded corner is odd, and distance three occurs exactly at the complement. The [Lean file](../lean/IntersectionPrismGuard.lean) checks the finite table implications `factor`, `zeroIfPresent`, `productPrice`, `support` and `repeated` without axioms. It assumes the distance weights defined there. The argument above and the [private enumeration](../experiments/restoring_private_words_from_intersected_prism_tables.py) verify those weights from the clauses.

In the odd case repeat $000$. Each of the three one-hot words now contributes 614,922 while $111$ contributes 2,347,884. Counting four selector solutions would predict $4/5$ for the marked floor probability instead of $4{,}192{,}650/4{,}192{,}651$. Every individual piece admits all four assignments of every pair. Pair projections remain full even after these pieces are intersected.

## A connected growing input

For each selector $x_i$ put in $(z,x_i)$. Add
```math
 (z,p),\ (-p,q),\ (z,-q),\ (-q,r),\ (-r,p),\ (-z,r).
```
The four helpers are forced to one. At zero, $z$ would require $p$ and forbid $q$, contradicting the implication from $p$. At one it forces $r$, then $p,q$. Every assignment of the $x_i$ occurs in this sole short component. These properties are unchanged under signed name permutations after transporting the forced values.

On two copies of the $s$ by $s$ torus, $s\ge3$, connect $U(i,j)$ to
```math
 V(i,j),\qquad V(i-1,j),\qquad V(i,j-1)
```
with cyclic indices. Use an edge selector per edge and one five-piece parity group at each vertex. The graph is simple cubic with $2s^2$ vertices and $3s^2$ edges. Supports of different groups are distinct. Contracting the same-position edges gives the ordinary toroidal grid. Even after deleting one vertex this graph stays connected before contraction. Indeed the other same-position edges contract to a grid minus one site, connected by the intact rows and columns. The surviving half of the missing site has a neighbor there. The incidence graphs of the recovered parity equations have unbounded treewidth, since they subdivide graphs with grid minors of unbounded size.

Use all odd right sides, or change just the first to even. The latter change is possible by flipping the third contact in each of the five pieces of that group. With either choice the four helpers are discovered, and the intersection on each triple passes the affine test. Summing the equations gives the necessary even sum of right sides. Conversely choose all edges off a spanning tree freely and solve toward a root. Only the total parity remains. Thus the two systems have $2^{s^2+1}$ and zero selector solutions. For the all-odd input repeat $000$ at each vertex. Write $Y$ for the edge set with selector zero. Each vertex has zero or two such incident edges, so the number of vertices with a nonconstant triple is exactly $|Y|$. Summing the actual products over these even subgraphs gives
```math
 W=(42^2\cdot11^3)^{2s^2}
       \sum_{\partial Y=0}\left(\frac{11}{42}\right)^{|Y|}.
```
Here $\partial Y$ is the set of odd-degree vertices in $Y$. The positive expression interprets the enumeration weights. The sampler needs only the prefix decisions. The earlier affine boundary algorithm would also solve the selector search given the regrouped tables. Indeed, use copy nodes for the edge bits and intersect each constant-size group first. Joining and projecting affine relations keeps each subsequent nonempty support in one coset. This grants the supplied-tree search on this example. The new input test acquires the groups on the measured guard and preserves every private choice. In the general class an interior can grow and is tested by extension rather than expanding all its assignments.

## Comparison at the same clauses

Let $m=10s^2$ count pieces. A complete tripartite core forbids a q-Horn chart by [summing the two polarities](paying-for-unbalanced-component-choices-in-a-recovered-prism-guard.md#a-connected-family-with-an-oversized-child-at-every-scale). In the earlier single-variable construction a helper trial retains all $30m$ ternaries in one connected component on the branch setting that helper to one in the generating coordinates. This uses contact through the torus even when $z$ is fixed. At any edge selector split, the other selectors are joined through $z$. Each piece is still attached and at most ten ternaries disappear. A private split leaves at least the other $m-1$ pieces joined. Hence the two nonhelper prices are both at least $2P(30m-30)>P(30m)$. This comparison uses the earlier literal restrictions before any extra inference.

Every selector assignment gives a different pattern of enabled contacts. The [assignment and effect lists](branching-on-few-visible-effects-of-many-binary-guard-assignments.md) on this sole short component have price
```math
 2^{3s^2}mP(27)>P(30m).
```
Each residual still contains the 27 core triples of every piece. The inequality follows already from $2^{3s^2}>2m$ for $s\ge3$. The two-end test sees three ends, and an individual table of size seven fails the older pair projection check.

The [static Horn test](recovering-one-horn-orientation-for-many-selector-prism-attachments.md) cannot orient these constraints. The three contact tails are pairwise incomparable. For any choice of high values on the three selectors, some excluded corner differs from them in at least two bits. Its three-literal conflict therefore has at least two high literals. The test fails even if one is given the minimal conflicts.

### Adaptive renaming

Grant the [adaptive reset rule](learning-guard-clauses-from-raw-implications.md) with a full private feasibility solver at each piece. At an unpinned failure the exact conflict forbids the all-false pattern of the three contact literals. No proper subset of those literals suffices. On the faulty torus **every distinct exclusion is necessary**. To see this, pick a vertex and any one of its four forbidden triples. Drop all its copies, including the repeated copy if present. Fix the three incident edges to the forbidden pattern. The remaining graph is connected. Its adjusted right sides sum to zero, since the assigned triple violates the one missing equation and the original sum was odd. Tree elimination extends the word. It meets every other exclusion, and every remaining piece can be completed.

Consequently no renamable Horn subset of these conflicts and the short rows is contradictory. A proper subset missing one distinct exclusion is satisfiable, and all four at any vertex already preclude the renaming. In a phase beginning at the low assignment, the clauses actually used for single forced moves, together with a putative final empty-head violation, would be a jointly Horn contradictory subset. Earlier forced moves are necessary in every model of the used clauses, by induction in that same orientation. Restarting after a multiple-head conflict does not retain the old forced moves. Thus this reset method cannot certify the negative input by any ordering of these individual conflicts. Additional inference combining conflicts could change that conclusion. A supplied positive selector word already lets the old procedure start at a successful low assignment.

### Earlier service-level tests

For the [static exposure check](../experiments/reading_the_guarded_split_twice_at_the_numbered_prism_marker.py) one can also price the ternaries before the signed inverse. Use the [actual gate encoder](../experiments/two_unmeasured_sat_names_in_a_parsimonious_prism.py) on this family. At a marked input set the output of every clause failure computation to zero, and all intermediate conjunctions of satisfied clauses to one. Complete the constant, marker and opposite rails and the corresponding fixed auxiliaries. Leave all primaries free. A short clause computes just one failure gate with output fixed to zero. A triple computes two failure gates, with the intermediate output free. For a gate computing the conjunction of $a,b$ with output $h$, the three exact-one rows are
```math
 (p',q',a),\quad (r',h,\neg a),\quad(q',h,\neg b).
```
For a fixed-zero output the last two are residual pairs. For a free intermediate output all three are ternaries. The input guards and complements of free names give pairs. These residual rows are stable under exact-one propagation, so propagation from the marked bit alone can fix no additional names.

Take the third row of the first failure gate of a core clause. It survives also the deletion of ternaries having a private slack. Its two gate names each occur in another distinct free row. Its third entry is a primary literal on the middle name of the input clause, also used in its input guard or complement pair. For each piece the 27 core clauses have at least three distinct middle names since a primary occurs in only nine of them. Choose three such rows per piece. They are pairwise disjoint, even across pieces. Thus every static hitting set costs at least $3m$ pins against a logarithmic allowance. The finite replay below counts a larger disjoint family directly.

The [late exhaustive branch](../experiments/reaching_a_late_exhaustive_search_on_the_guarded_prism.py) requires a consistent switch half reducing to exact-one pairs after propagation. Such a half is an affine set of cycle assignments. It cannot exist on the negative sign. On the positive sign fix any solution on a proposed half and hold its selectors fixed. Each intermediate conjunction of satisfied clauses has fixed inputs and unique auxiliaries. Every other gate name depends, for these fixed selectors, on at most one private piece. This follows because each clause is local to one piece or lies wholly on selectors, and a complemented rail has the same dependence. Thus the switch pin can constrain at most one piece. Any different piece still has exactly 11, 25 or 42 possible private words, all extendible by holding the other pieces at the chosen solution. Restricting an affine half by selector units and projecting onto this piece would give a nonempty affine space of power-of-two size, a contradiction. This argument concerns the earlier single-switch test and leaves other decompositions open.

## Checks and limits

* [All tables](../experiments/check_affine_intersections_at_the_prism_selector_order.py). Through arity three, 70 of 278 Boolean tables are affine or empty. All 65,536 pairs of ternary tables were intersected with a repeated entry. Two different triples with forced third names reduce to the same pair and jointly impose disequality. A satisfiable pair of parity groups with an additional unchecked OR on their outer selectors is declined. The previous reader already succeeds at 49,410 labels for two groups on the very same triple, both with matching and with contradictory parity. Moving the second group to a distinct linked triple gives 49,662 labels, old exposure price 80 against 16, and a first complete marked word by the joint reader.
* [Private counts](../experiments/restoring_private_words_from_intersected_prism_tables.py). Direct enumeration at every setting agrees with every local solver. Expanding the first five-piece product verifies all 4,192,650 distinct 52-bit primary words against all 159 clauses. For a second pair of tests take all eight forbidden patterns on one triple, so no selector word remains. Change each one-hot prohibition to $000$ and $111$ to $110$, one sign change per affected piece. Add a fourth selector $y$ and rows $(-y,-x_1,u),(-y,-u,v),(-y,-v,x_1)$ on both inputs. These give four choices at $y=0$ and one at $y=1$. The 82-name, 253-clause pair gives zero versus 251,601,485,520 marked words. Here the check uses products of independently verified private counts.
* [Measured comparisons](../experiments/measured_prism_pairs_after_joining_private_guards.py). From predecoded canonical bundle frames, shuffled address pairs with outcomes and the tap, both inversion signs pass on all three inputs. The full older ordered and late entries decline on these same data. The five-piece case has 25,245 service labels, 8,633,828 bundles, 259,014,840 free physical names and 27,264,674 comparisons per sign. Both eight-piece inputs have 40,383 labels, 13,811,024 bundles, 414,330,720 free names and 43,613,714 comparisons per sign. The older pin prices are 40 against 15 and 67 against 16. For every feasible selector setting one restored word passes the packed observation and tap checks, along with the default for every run. The fixed-budget check uses the calibrated activity upper bound. Repeated native templates are implicit. These tests do not simulate the exact thermal race.
* [Coupled equations](../experiments/check_received_xor_groups_on_the_cubic_prism_torus.py). The scrambled side-three tests begin with 439,074 service labels, the marker and inversion. These runs use the ordinary sign on the all-odd graph and the inverted sign on the faulty graph. The parser returns 841 primaries and 2,733 clauses. Both recover the expected 18 equations in the held-out naming. There are 1,398 disjoint residual ternaries after private slack deletion and the older greedy exposure uses exactly 1,398 against a cap of 19. A separate tree calculation on ten free edges gives 1,024 versus zero selector words. Both defaults and a positive lift on the first input pass all labelled coverage tests. The larger side-four test begins at the signed primary clauses, with 1,492 names, 4,854 clauses and 32 recovered equations on both signs.
* The service replay uses the earlier [incident-row worklist](../experiments/check_numbered_branch_taps_on_the_switched_prism.py) starting before propagation, retaining the repeated occurrences on the constant rail. It agrees with both closure scans on the five-piece comparison. The count of 1,398 is optimal for a static exposure since a pin can hit at most one of the packed triples. I stopped a full legacy traversal of the side-three graph after measuring its initial exposure. At the two large sizes the test calls the static Horn, individual projection and grouped rules directly. The first two decline. The smaller measured tests above run the full older entries.
* [Adaptive control](../experiments/check_adaptive_horn_conflicts_on_intersected_prism_triples.py). Both constant starting orientations decline on the scrambled side-three positive input and solve the side-four positive input. A supplied successful low assignment works on both. The two faulty inputs decline after six resets. Removing every copy of one forbidden corner in turn permits all remaining attachments to be filled in 72 and 128 tests respectively. These include 18 and 32 corners with two copies.

The checks use Lean 4.19.0 with `Std`. The finite proofs apply to the distance weights. Recovery, forest closure, the signed comparisons and the expected-time transfer are separate arguments. The general signed guard and the conditional complexity target remain open.

```sh
python3 -B experiments/tripartite_prism_groups_on_a_cubic_torus.py
python3 -B experiments/restoring_private_words_from_intersected_prism_tables.py
python3 -B experiments/check_affine_intersections_at_the_prism_selector_order.py
python3 -B experiments/check_received_xor_groups_on_the_cubic_prism_torus.py
python3 -B experiments/check_adaptive_horn_conflicts_on_intersected_prism_triples.py
python3 -B experiments/measured_prism_pairs_after_joining_private_guards.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/IntersectionPrismGuard.lean
```
