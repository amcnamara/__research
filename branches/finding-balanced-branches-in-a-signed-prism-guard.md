# Finding balanced branches in a signed prism guard

[Two seven-regular signed controls](the-guarded-prism-when-both-constant-words-satisfy.md#literal-controls-and-scope) miss the balanced test and the single chart. Their floor odds are two and four to one. The existence of the two constant assignments supplies a weaker sampler directly.

December 13 UTC. Family 947. [Reader](../experiments/branching_on_components_of_a_received_signed_prism_guard.py) · [Signed inputs and controls](../experiments/check_component_branches_of_the_signed_prism_guard.py) · [Affine readouts](../experiments/affine_primary_reads_from_component_prism_guards.py) · [Component budget](../lean/GuardedComponentBudget.lean) · [Affine bound](../lean/GuardedAffineProjection.lean)

**Result.** On the ordinary double split, a polynomial acquisition test can find different branch variables inside the components produced by the two possible values of a switch. Each accepted tree gives an exact classical draw of the two physical names in expected polynomial time, with the original heat correction. The fixed polynomial time option has joint total variation strictly below $1/4$. The receiver takes only the numbered clauses, calibrated frame, unordered comparisons with their outcomes and the two output addresses. It receives no old names, split variables, solution or count.

The test succeeds on a family of three-connected proper ternary inputs with distinct scopes and no pure literals. Their least component backdoor depth into q-Horn grows logarithmically with the side of a grid. Any fixed strong q-Horn backdoor needs at least one variable per cell. One sign change takes either branch of the switch from exponentially many choices to none. On the satisfying grids even polynomial mixtures of arbitrary uniform affine spaces fail at sampling the *whole* exterior. The pair sampler uses neither such a mixture nor a whole-word sampler.

## Which choices must be computed

Use the [signed gate recovery](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md) with every primary choice retained. A component backdoor tree alternates splitting on a variable with separating constraints on disjoint sets of variables. Grant the supplied-tree algorithm of [Dreier, Ordyniak and Szeider, Lemma 1](https://arxiv.org/pdf/2202.08326v1#page=5) and its volume argument. Their [Theorem 18 in that version](https://arxiv.org/pdf/2202.08326v1#page=19) gives a parameterized approximation for Horn, dual Horn and Krom, with a dependence on the depth that does not give the polynomial guarantee here for growing depth. The [journal version](https://doi.org/10.1016/j.jcss.2024.103520) uses different numbering. The [ordinary fixed sets](selector-cube-feasibility.md#sf-common-one-tractable-language-behind-logarithmically-many-selectors) and [adaptive implication chains](adaptive-implication-pins.md) are earlier comparisons. The step needed here is an affordable choice of the actual splitting variables after the gate inversion.

For a formula $H$ let
```math
    e(H)=\sum_{C\in H}\max(0, |C|-2).
```
Retain row multiplicities for this calculation. A restriction drops satisfied rows and deletes false literals. There is no implied-variable preprocessing. An empty clause gives a closed false branch. A formula with no clauses gives true.

* Decompose on incidence components. For each, attempt a q-Horn chart by the [full-row test](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md#price-prefix-extension-on-the-recovered-clauses). Save the chart on success.
* Otherwise try variables in descending occurrence order, breaking ties by recovered name. Explicitly restrict both ways and compute the two component partitions. Take the first variable for which **every** child component on either side has excess at most $e(H)/2$ for this parent. Recurse separately. If this fails anywhere, decline the input. Do not search over alternative trees after an unsuccessful choice.

For $`e=e(H)>0`$, let $`w_j`$ be the immediate child excesses on both sides together. Then $`\sum_j w_j\le2e`$. Also $`2w_j\le e`$. The sum of the excesses of *all branching nodes*, including the parent, is bounded inductively by
```math
    e+\sum_j(2w_j-1)w_j
       \le e+(e-1)2e=(2e-1)e .
```
A leaf costs zero in this measure. The same bound holds over the initial forest by superadditivity. The [Lean induction](../lean/GuardedComponentBudget.lean) proves this with the two child bounds as hypotheses. This charge alone would omit trials on many binary names. To price those too, let $L$ count literal occurrences and declared names. The path depth in variable decisions is at most the bit length of the initial excess $E$, with zero decisions needed when $E=0$. The total stored row length over all levels is at most $`L\max(1,4E)`$ because the two restrictions together at most double row length at each level. There are at most $L$ candidate variables per component, with a scan and incidence search per sign. Charts use at most quadratic many literal comparisons per component. Thus recognition takes polynomial time also on inputs that eventually decline.

**Pinned solve and delay.** Compile once. At a split follow the specified sign when pinned, otherwise try both. A sign is feasible if every disjoint child is feasible. At a leaf use the recorded weights and solve with the requested units. Join the returned bits on the disjoint supports. At the root restore every requested bit that vanished and set all other unassigned bits to zero. This gives one extension if any exists. Induction works since the only inter-child choices were already fixed on the path. Prefix enumeration still visits both values of any primary missing from the *chosen* path. Consequently it gives all distinct accepting primary words, once each, with polynomial delay. Pivots at an actual split are counted separately even when their child formulas coincide.

If $W$ words accept, [first replacement](reading-the-guarded-sat-marker-after-both-prism-splits.md#draw-the-pair-before-knowing-the-count) gives the floor probability $W/(1+W)$ by a harmonic expected number of visits. Each primary word lifts once to a labelled selection with the same logical and exterior multiplicities $`D,L_{\rm ext}`$ as the default. In the thermal correction the accepted masses are proportional to $`D+h_0,DW+h_1`$ in physical XOR order, with $`h_b`$ the logical higher-energy weight at XOR $b$ relative to one floor atom. This uses the fresh default test on the thermal arm. The first physical bit is fair independently. The same tree also supplies the one-leaf test for the dyadic quarter-error coin. No assumption about the relative weights of *subtrees* is used to draw a whole assignment.

**Tap convention.** In the ordinary compiler the first exact-one equation is a copy of the final test. For the [additional two-tap controls](../experiments/check_both_physical_signs_of_the_guarded_prism_replacement.py), the marker rail equation $`(\bar M,M,z)`$ traded places with that first row. The displaced constant is still located by its repeated zero name. If the row just after that constant differs from row zero, find its other copy in the suffix and undo the swap for the parse alone. It is unique there by its private slack. Check the zero slot and read $M$ in the middle of the rail. Keep the original slots for the lift. With inversion $i$ the tapped slot is $M$ at zero and $`\bar M`$ at one. Its selected status XOR $i$ is always $M$. Thus the same default and accepting orientations work with either tap. The [receiver option](../experiments/signed_gate_recovery_for_qhorn_prism_markers.py) is explicit. This does not assume an inverse for other arbitrary folded guards.

## Two different path systems on one signed input

For $`m,d\ge3`$ use an $m$ by $m$ grid indexed from zero. There is a switch $x$. Each cell has a center $y$, two groups $A,B$ of $d$ bits each, and five further bits $t,c,e,u,w$. There are $1+m^2(2d+6)$ variables in total.

1. Within either group put $`p\vee q\vee y`$ on every pair. Across groups use $`\neg p\vee\neg q\vee\neg y`$.
2. Make six more clauses by appending $y$ to the pairs $`(t,c),(\neg c,e),(\neg e,t),(\neg t,u),(\neg u,w),(\neg w,t)`$. At the two ends $(0,m-1),(m-1,0)$ append $`\neg y`$ instead and negate the last $t$. The negative input also negates that last $t$ at the origin, keeping the origin's appended literal positive.
3. Join consecutive centers horizontally by implications padded with $x$ and vertically by implications padded with $`\neg x`$. Each first line, row or column zero, points forward from the origin. On each other line the edge starting at position $i$ points forward for even $i$ and backward for odd $i$.
4. In the linked version every bit $p$ in $A$ or the five further bits also has the row $`p\vee y_{\nu}\vee x`$ where $`\nu`$ is the next cell horizontally, using the predecessor at the last position. For $p$ in $B$ do the same vertically with $`\neg x`$.

These are proper ternary clauses with distinct scopes and both signs of every variable present. In the linked version $x$ is universal in the primal graph. Without $x$, the grid of centers has no cut vertex and every private name is adjacent to two different centers. Hence the primal graph is three-vertex-connected. Even after setting $x$, each cell contains a clique of size $2d+1$.

When the six extra clauses are enabled, the first three force $t=1$. The last three then force $u=w=1$ and, if the final $t$ was negated, give a contradiction. With positive final $t$ there are three choices of $c,e$. Consequently the two ends must have $y=0$. For either value of $x$ one entire first line is forced to zero by the forward implications. The negative input requires $y=1$ at the origin and is impossible either way. On the positive input take every $y=0$ and all private bits one.

**Finding the splits.** A cell alone rules out any q-Horn chart. Take two names in each group. In doubled weights the two positive triples on the within-group pairs give combined sum at most four, counting the center twice. Two disjoint cross pairs use the negatives of exactly those six occurrences, requiring the same sum to be at least eight. Thus a global strong backdoor into q-Horn must meet each cell. This also holds on any accepting path using only restrictions without component separation or implied-variable propagation.

Write $`a=\binom{2d}{2}+6`$. In the linked version the initial excess is
```math
 E=m^2a+2m(m-1)+m^2(2d+5).
```
Omit the last term without links. Every trial other than $x$ leaves the other $m^2-1$ intact cells connected through $x$, since each such center has a grid edge avoiding the trial's cell. Their combined excess exceeds half by $`(m^2-2)a>m^2(2d+5)+2m(m-1)`$. Setting $x$ instead gives disjoint paths of excess $ma$ each, horizontal or vertical.

On a path, a remaining segment with $r$ intact centers has excess $ra$, with all extra contacts now at most binary. A removed center leaves its own private names attached to at most one neighboring center. Incoming links to it end at their sending cells or disappear. Thus these names can never bridge the two sides. Every median center is balanced. A noncenter touches at most $`\max(2d-1,4)\lt a/2`$ internal triples and leaves all the intact centers connected, so cannot be balanced. Components without intact cells are binary. Every tie order therefore works with depth $`1+\lceil\log_2(m+1)\rceil`$. This argument survives renamings, global flips of individual names and changes to the order of clauses and literals.

For a lower bound on the least depth, keep just the first horizontal path and its internal triples, restrict $x=0$ and take a satisfying path of the positive formula. Deletion and restriction preserve the q-Horn test and can only separate more components. An intact interval cannot be a q-Horn leaf. One decision touches at most one cell and leaves two intact subintervals, each still connected by the center implications. If depth $h$ suffices, the interval length is at most $2^h-1$ by induction, including when the decision was outside the interval. The [budget file](../lean/GuardedComponentBudget.lean) checks the chart contradiction and the integer step of this path argument.

**Comparators and counts.** A uniform primary proposal passes with probability at most $`(7/8)^{m^2}`$ by taking just one private triple per cell. Before extra decisions the failure gates of the signed parser retain a disjoint live ternary row per cell, using the middle literal and its two prefix values. The earlier forcing budget must hit them separately. Conversely, given the grid representation, a two-state path computation already solves the example. It gives independent exact prices for the acquired witnesses. The branch test uses no description of this grid.

For $y=0,1$ respectively the group counts are $`(d+1)^2,2^{d+1}-1`$. With links and $`y_{\nu}=0`$ in the chosen direction the active group is all one, changing these to $d+1,1$. Multiply by the six-clause count, zero on contradiction, 32 when disabled and three otherwise. With a horizontal link to zero, replace any positive six-clause count by one. Sum the products along each line subject to its implications, using the previous center to price the last cell. Multiply across lines and add the two switch counts. The floor odds against the default are the resulting sum to one.

| Linked side and group size | Horizontal | Vertical | Negative input, both |
|---|---:|---:|---:|
| 2 and 3 | 8,448 | 27,525,120 | 0 |
| 3 and 3 | 918,819,509,697,249,280 | 268,093,449,784,396,873,728 | 0 |

The side-two control uses the same construction, with its balancing choices checked directly.

## What a parity solution can recover

Consider the positive linked grid on the full measured print. We compare to drawing the whole exterior from arbitrary uniform affine cosets, including shifts that can output invalid words. The [fixed-edge argument](uniform-affine-seeds-on-the-fixed-edge-sat-path.md) gives a different test based on changes of dimension. Here the components of the proposal can have any dimensions.

**A total affine map to primary coordinates.** In the split cycle for each variable use its first slot. The edge from the first service row of that triple into the slot is selected exactly when the cycle is active. Locate the corresponding labelled group in a three-way service table and compensate its sign. The three alternatives have distinct 12-bit words. Their two differences from the first word are independent over the binary field, so two coordinates separate them by a nonsingular minor. Every requested bit on the three alternatives therefore agrees with a constant plus the parity of at most two of those coordinates. Each coordinate is itself a calibrated parity of 30 physical sites. This yields an [explicit map](../experiments/affine_primary_reads_from_component_prism_guards.py) on at most 60 exterior names per primary. It agrees on the floor and is defined on all words. The method works after the physical name permutation and the primary signed permutation.

Let $P$ be the law on exterior words conditional on a marked floor assignment. Its primary image is uniform on the $W$ accepting words. Given $x$, consider the forced first line. In each of its $m$ cells inspect the group with inactive links, $B$ for horizontal and $A$ for vertical. Since its center is zero these groups have independent uniform words with at most one zero. Their only live constraints are their own within-group clauses. Complementing the bits gives the alphabet
```math
 S=\{0,e_1,\ldots,e_d\}.
```
Under any uniform affine proposal, fixing $x$ and all earlier alphabet observations of positive probability leaves a uniform affine law on the next block. A subspace translate of dimension $k$ contains at most $k+1$ symbols since $S$ is affinely independent. Thus the conditional affinity, the sum of the square roots of corresponding probability products, is at most
```math
 \frac{k+1}{\sqrt{(d+1)2^k}}\le
 \frac{3}{2\sqrt{d+1}}=\rho\le\frac34.
```
The [affine Lean file](../lean/GuardedAffineProjection.lean) proves independence and the squared numerator bound for every finite family of distinct symbols in the span.

Factor the affinity sum on histories of positive mass for both laws, starting at the final cell. This gives at most $`\rho^m`$ after summation over $x$ by Cauchy–Schwarz. Grouping by these observations could only increase affinity. For a mixture of $R$ cosets, subadditivity of square root and Cauchy–Schwarz give at most $`\sqrt{R}\rho^m`$. Affinity bounds the common mass from above. The full physical law has default and thermal mass at most $`(1+2^{-2000})/(1+W)`$, using the [registered heat bound](reading-the-guarded-sat-marker-after-both-prism-splits.md#draw-the-pair-before-knowing-the-count). Moreover $`W\ge2(d+1)^{m^2}`$ by using zero centers everywhere, all other private bits one and arbitrary allowed inactive groups. Thus for the full exterior target and the mixture,
```math
 \mathop{\mathrm{TV}}\nolimits\ \ge\space
 1-\sqrt R\,\rho^m-\frac{1+2^{-2000}}{1+W}.
```
This tends to one for polynomially many cosets with $d=m$ on the polynomial-size prints. It leaves open other ways of drawing the full exterior. No part of it bounds a proposal on just the two names.

Two further consequences hold already on the logical solution set.

* The [free-half certificate](how-often-a-guarded-prism-sample-needs-the-last-assignment.md) in the late search needs one switch value giving a nonempty affine family of binary components, of size at least the number of other accepting marks. Its primary projection is injective by deterministic gate completion. Uniform sampling on this family would have affinity at least $`1/\sqrt2`$ to the uniform accepting law, exceeding $`\rho^m`$ even at side two. On the negative input there is no such accepting family.
* To cover the marked cycle solutions exactly by affine spaces contained in them, intersect each space with the slice $x=0$ and all centers zero. The projected inactive groups attain $`(d+1)^{m^2}`$ tuples there. On one affine piece each block can use at most two symbols, since $`2^k\le k+1`$ requires $`k\le1`$. At least $`((d+1)/2)^{m^2}`$ pieces are required.

## Verification and failure boundary

Run [the checker](../experiments/check_component_branches_of_the_signed_prism_guard.py) with the indicated options and the [affine checker](../experiments/affine_primary_reads_from_component_prism_guards.py) without options. Both Lean files use Lean 4.19.0 with mathlib at c44e0c8e. The six declarations check with trust zero and use only standard axioms. The formal claims concern the charge, the four-row obstruction, the interval arithmetic and the affine projection inequality. The parser, enumeration and probability arguments above are mathematical proofs with finite executable controls.

* **--small.** 81 tap comparisons, 231 marks, 1,500 pin requests on 100 test formulas and 2,812 leaf nodes. A 17-variable switch with four opposed four-bit cells has 2,727 labels and 21,609 satisfying assignments in each orientation. Only the switch balances. The old pin test spends 19 against 12 and the free-half test declines.
* **--grid.** 262,144 local truth tests and 128 center assignments verify the side-two prices. The side-two and side-three linked instances use the signed primary scrambling and both real service splits with 21,519 and 48,843 labels respectively, and opposite choices of tap polarity. The pin charges are 64 against 15 and 146 against 16. Without links the corresponding costs are 51 against 14 and 123 against 16. Both signs of the hidden switch are solved and positive returns lifted to labelled selections. At sides four and eight the test starts at the signed formula. The side-eight run has 1,409 variables, 9,520 clauses, 421 variable decisions in 2,162 nodes, depth five and positive counts of bit lengths 807 and 823.
* **--bundles.** At 132,392 spins and 418,034 shuffled observations per polarity the predecoded opposite triples give six accepting marks and depth one. This exercises the new split without generating the entire numbered clause file.
* **--physical.** One scrambled signed file per layout with 63 blocks, 21,584 spins, 1,942,560 pins and 68,114 measurements per program. For each tap sign the guards $`\neg x`$, $`x\land\neg x`$, $`x\lor\neg x`$ give floor masses $(1,1),(1,0),(1,2)$ in physical XOR order, with two exact draws per case. These are controls also accessible to the old small solvers. The [separate verifier repair](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) preserves the measured values and tap. It serves to test full scores and does not preserve the law.
* **Affine checker.** 29,196 affine cosets through dimension six and 168 cycle checks on predecoded 21,584-spin systems at both signs. Each of the seven measured cycle masks here uses 30 sites.

The following scores use all physical repetitions, with strict cutoff $146857050360/16$. The column of signed rows counts one layer.

| Layout | Signed rows | Original range | Repaired range | Pass counts |
|---|---:|---:|---:|---:|
| Bare | 79,968,720 | 9,148,520,452 to 9,197,292,123 | 693,136,983 to 694,303,356 | 3 to 6 of 6 |
| Decorated | 105,222,000 | 9,159,838,932 to 9,252,587,185 | 670,328,253 to 672,358,606 | 2 to 6 of 6 |

**A deliberate refusal.** Take three groups of three names indexed from zero and every tripartite scope. Use all-positive signs when the index sum vanishes modulo three and all-negative signs elsewhere. There are 42 satisfying words. Each name occurs equally often within its sign class as any other. Averaging the doubled-weight inequalities over the two sign classes separately forces the mean weight per variable to be both at most $2/3$ and at least $4/3$. Every first pin leaves 18 intact triples in one connected component out of 27 initially. The rule therefore declines. A general efficient acquisition of the required decision on arbitrary signed guards remains open, including under the external premise P = BQP.
