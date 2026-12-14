# A first public pair after many forced changes to the middle planes

[At prime thirteen, opposite pairs and squares](choosing-many-integer-lifts-before-the-first-public-pair.md) can force all the choices around odd cycles. Every single paired choice still passes the interval test. The 134,160-clause example here is also solved by enumerating four lift vectors.

The [five-plane reader](pinning-linear-sized-records-before-the-first-public-pair.md#central-equations-on-unlabelled-letters) can decline a satisfiable input if its central equations conflict. This happens even when removing all but one inconsistent linear equation is easy. The test here is production from the signed clauses and the public bit, with **no** supplied offsets, graph, group labels, word or address.

The [new solver](../experiments/recover_noncentral_prime_offsets_from_received_signed_dependencies.py) succeeds on a growing family at prime 17 where every feasible assignment has to change at least a quarter of all central records. Even using a common absolute offset with independent signs on every row requires at least that many exceptions. There are linearly many independent equations on those changes. A nearest negative input changes the target on just one recovered table. Its only violating cut up to complementation splits the hidden graph exactly in half. Thus the negative test can fail after every smaller cut inequality succeeds.

The result gives a deterministic polynomial clock on either promise. It does not supply a producer on all YES inputs or establish the project implication under $`P=\mathrm{BQP}`$.

## Previous operations and a cheap case

Grant the following.

* [Signed label recovery](additive-labels-from-three-partial-shifts-on-public-clauses.md) and [middle-plane extraction](pinning-linear-sized-records-before-the-first-public-pair.md) already supply one additive chart per group from literal clauses.
* [Graphic parity syndromes](graphic-row-syndromes-on-the-growing-girth-pivot-source.md#from-the-original-clauses-to-a-minimum-parity-correction) reduce correcting binary row errors to labelled graph recognition and a minimum join. [Unmarked cubic planes](aligning-unmarked-edge-planes-on-planar-sat-flow-sources.md#recovering-vertex-stars-and-coloring-without-a-graph-witness) use short dependencies to obtain stars. Here each coordinate of the error belongs to a five-element subset of an odd field. Its **step** relative to the recovered additive equation is needed to compare errors at different tables.
* [Exact charge integration on clocks](sparse-clock-periods.md#sp-search-complete-exact-face-periods-and-integrate-the-word) grants integer flow given divergence lifts. For feasibility, integrality and the cut criterion see [Gale, A theorem on flows in networks, pp. 1076–1078](https://msp.org/pjm/1957/7-2/pjm-v7-n2-p04-p.pdf). The flow algorithm below is elementary. The work here is obtaining this integer problem from hidden literal data and separating it from the center test.

For comparison, take the [order-47 circuit](../experiments/check_signed_joint_pins_on_five_parallel_planes.py) with eleven rows on ten groups. Its coefficient columns sum to zero, and it has rank ten. Moving one target by 21, 22 or 23 defeats the common center each time. The first requires one unit change and ten changes of two in the appropriate common orientation. The second allows all changes of two. The third is impossible. All three are decided by adding the five possible values to a set of reachable residues on each row. In general, for $k$ independent checks this direct state space has $p^k$ entries, quite cheap for the single check. We seek a different calculation when $k$ grows.

## From signed triples to unscaled errors

Use exactly the one-hot groups, shared false padding, private disjunction splits, arbitrary renamings and unordered exclusions of [the preceding reader](pinning-linear-sized-records-before-the-first-public-pair.md#central-equations-on-unlabelled-letters). Each scope on three distinct groups has one relation. The five allowed layers are equally spaced translates of a full addition plane. Recover the center from the five-letter windows and fit the additive digits as before. In the common group variables $x$ let the resulting central equation at row $e$ be $`L_e(x)=0`$.

Evaluate $`L_e`$ on **all** allowed tuples. Its values are $`0,\pm u,\pm 2u`$, each with multiplicity $p^2$, since the fitted equation differs by a nonzero factor from the true affine form. This can also be checked directly. Recover $u$ up to sign by trying the four nonzero values. For $`p\ge17`$, replacing $u$ with $2u$ would require $4u$ in this list, which is impossible. Divide by the chosen $u$. Write the new equations as
```math
                   Mx+c=z,\qquad z_e\in\{-2,-1,0,1,2\}.
```
All operations so far are in $`\mathbb F_p`$. The sign of each row remains free. The [reused reader](../experiments/recovering_prime_labels_from_partial_public_tables.py) now exposes `coordinates` and `finish` on either side of this solve.

## Recovering the divergence equations

Let $m$ be the number of rows and $g$ the number of groups. Among the coefficient rows $`M_e`$, list four-element signed dependencies with coefficients $1,-1$ up to common sign, allowing every sign pattern. One implementation sorts signed pair sums up to sign and compares collisions with the first two indices less than the second two. It declines if a pair sum is zero. It checks the following conditions.

1. Every row occurs in two candidate dependencies. Join their indices by an edge with that row's name. Require a connected graph.
2. Propagate one overall sign per dependency so that the two occurrences of every edge have opposite signs, checking all edges including those outside the propagation tree. Each index now has four incident edges. Let $B$ have a $+1$ at the tail and $-1$ at the head of each edge. By construction $BM=0$.
3. For $n$ indices require $`\mathop{\mathrm{rank}}\nolimits M=g=m-n+1`$. Since a connected incidence matrix has rank $n-1$ over this field, $`\mathop{\mathrm{im}}\nolimits M=\ker B`$.

Consequently any compatible error vector $z$ lifts to the group variables precisely when $Bz=Bc$. Reversing a row sign simply reverses the interpretation of its offset. We will prove that all the above checks succeed on the family below. There is no recognition claim for arbitrary graphic presentations with extra four-edge cuts.

Each divergence is the sum of four signed errors, hence in $`[-8,8]`$. At $`p\ge17`$ its residue has at most one representative in this interval. Take the least absolute representatives $b$ of $Bc$, refusing on any overflow or on a nonzero integer total. Now solve over the ordinary integers
```math
                    Bz=b,\qquad -2\le z_e\le 2 .
```
Start with zero flows. Select a vertex needing positive net outflow and find a residual path to one needing negative net outflow. Increase along the path by one with the appropriate signs. There are at most $8n$ augmentations. If no path exists, every edge leaving the reachable set is saturated outwards while the set still needs additional net outflow. The necessary inequality
```math
                    \sum_{i\in S} b_i\le 2|\partial S|
```
fails for that set. This proves completeness of the flow procedure. [Lean](../lean/PrimeWindowCut.lean) verifies uniqueness of the bounded lift and the cut inequality directly from the modular divergences.

On success, solve $Mx=z-c$ in the current chart, back-substitute the letters and their private bits and verify the whole signed word. With the stated table promise and all structural checks satisfied, failure of the integer solve rules out every satisfying word. Outside those hypotheses failure is inconclusive. Even there, no word is returned without its Boolean check.

## An unbounded family of full-rank systems

Take odd $`s\ge5`$, $n=s^2-1$, $h=n/2$ and $`p\ge17`$ prime with $`p\nmid n`$. This includes all odd multiples of 17 for $s$ at $p=17$. On vertices indexed modulo $n$, orient
```math
                H_i:i\to i+1,\qquad V_i:i\to i+s .
```
Both sets form Hamilton circuits since $s$ is coprime to $n$. There are $m=2n$ edges. Use their coordinate unit vectors to form the circulations
```math
            F_i=H_i+V_{i+1}-H_{i+s}-V_i,\qquad
            H=\sum_i H_i,\qquad V=\sum_i V_i .
```
The $`F_i`$ sum to zero. This is their only dependence up to scale, since the $`V_i`$ coordinates force consecutive coefficients equal. Summing the coordinates on the $`H_i`$ and $`V_i`$ families separately proves that $H,V$ supply two independent further columns modulo their span, using $`p\nmid n`$.

Use all $`F_i`$ except $`F_0,F_h`$, insert $`F_h+2F_0`$, and retain $H,V$. The combined column keeps the rank, because in the unique face dependence the coefficients at 0 and $h$ are equal. This gives $g=n+1$ independent columns of $M$, spanning the circulation space. The merger keeps each **row** ternary. Previously $`H_i`$ saw the pair of faces with indices $i,i-s$ and $`V_i`$ the pair $i,i-1$. Within each direction all these pairs are distinct. Since $`h>2s`$, identifying the two indicated faces collapses no pair and creates no repeat. The two directions still see different third columns. Thus every row supplies a proper scope and all scopes are distinct. Use the signed printing above with target arbitrary at each row.

Every nonempty proper cut has at least four edges since it crosses each Hamilton circuit at least twice. A four-edge cut must be an interval in the order of $H$. For an interval of size $j$ the other direction has $`2\min(j,n-j,s,n-s)`$ edges leaving or entering, by counting the symmetric difference with its translate by $s$. Hence only a singleton or its complement gives a four-edge cut.

Every dependency lies in the row space of $B$, so it assigns to each edge the difference of endpoint potentials. For a nonconstant potential each level set has at least four crossing edges, and each nonzero edge is counted twice. A dependency with support four therefore has exactly two levels, separating one vertex from the rest. Its unit signed version is exactly the corresponding star up to sign. This proves the claimed recovery of the hidden graph, including after reordering rows, multiplying any row by a sign and applying invertible column scalings from the group charts.

## Opposite inputs separated by one cut

For the analysis use the indicated original orientations and let $S$ consist of the vertices $`0,\ldots,h-1`$. There are $2(s+1)$ crossing edges. Put flow $f$ of two outwards across every one, one on each internal $`H_i`$ with even $i$, and zero elsewhere. Since $h$ is even, the even $`H_i`$ form an internal perfect matching. Thus all entries of $Bf$ are odd. Their absolute values are at most five, since at most one edge of each direction crosses at any vertex.

Choose any hidden group word $w$. On YES set the central targets to $Mw+f$, so the actual errors at $w$ are $-f$. In this paragraph we can negate all errors to use the divergence $Bf$. At each vertex the four incident signed contributions must sum to an odd number. If every incident edge had the same absolute error, even with freely chosen signs, the sum would be even. Consequently at least $n/2$ rows must differ from **any** one common absolute error, including zero. There are $n-1$ independent checks. For the ordinary method that carries every reachable syndrome, even restricting offsets to zero and one on any basis of incidence columns gives at least $`2^{n-1}`$ distinct terminal states. These comparisons concern the stated enumeration rules. They do not bound more efficient uses of the equations.

On NO increase the target on $`H_{h-1}`$ by one. The new generating vector $f'$ now uses three there, and all prescribed divergences remain in the integer range for unique lifting. Summing over $S$ requires $4(s+1)+1$ units at capacity $4(s+1)$. The old word violates exactly one raw clause, the exclusion of its own triple there. Thus this is a genuine NO at exact satisfiability with optimum raw loss one. Unary and pair counts agree by the same $p-5$ computation on each table.

To violate any cut inequality the exceptional edge must cross that cut. All other crossing contributions must be saturated in the same direction, since the excess on the exceptional edge is only one. Each edge internal to either half has slack at least one and therefore cannot cross the cut. Both halves are connected along $H$. This leaves precisely the displayed obstruction up to complementation.

## Why the prime matters

The argument uses the ability to lift a modular demand uniquely. At $p=13$ route two units outward along every edge incident to one vertex, leaving every other flow zero. This gives a legal word by the same target prescription. The divergence eight now has nearest representative $-5$, and the nearest demands sum to $-13$.

Even a **balanced** nearest choice can be wrong. Use $s=7$, so $n=48$ and $h=24$, and route the saturated flow out of $S$ only on crossing edges. Additionally draw two inwards along every edge at 12 and send two outwards on every edge at 36. These stars are disjoint and internal. The two charges of absolute value eight change by opposite multiples of thirteen on taking nearest representatives. The others have absolute value at most six. The nearest total is zero, yet the nearest demand on $S$ becomes 45 at capacity 32. A true flow and word exist. The implemented reader declines below 17. These examples exclude the simple nearest-lift extension. They do not exclude trying the few ambiguous lifts on these small inputs.

## Public costs and checks

One local chart and one normalization are tried per scope. Signed pair sums number $O(m^2)$, and even comparing all collisions costs polynomial time. The graph, divergence lifts and integer flow are deterministic. There is at most one final affine back-substitution and at most one complete word. The same bounds apply on negative inputs. The public bit then uses [the half-chain emitter](pinning-linear-sized-records-before-the-first-public-pair.md#producing-both-addresses). It takes the real mode, verifies the forced split records and uses the half-chain ties and stitches for one address and the public shift for the other. The dense fraction is at most $`649/2^{20}`$ with zero support error, hence [both original checks](verifying-a-public-pair-without-a-supplied-lift.md#a-half-chain-split-and-its-tolerance) accept with the given mark. Emission takes polynomial time in the explicit print and uses no supplied lift.

The [checker](../experiments/check_five_consecutive_planes_on_a_hidden_circulation.py) separates the following tests.

* Signed gauge changes and shuffled linear equations give both sides for graph orders 24, 48, 80, 120, 168 and 224. For the first, all 8,388,608 subsets up to complementation were checked per side. The sole violation on NO is the 12-vertex half with excess one.
* The actual order-17 formulas at $s=5$ have 778 names and 170,246 clauses each. There are 27,166 distinct signed cross-scope pairs. The old central solve declines both. The new solve takes only the signed clauses, returns a complete YES word differing from the generator on 143 bits and declines the NO. With 1,956,396,923 selector labels and field size $`2^{38}`$, the two marks give compressed symbols 93285231103 and 55210923931 at the previous nineteen $(0,1)$ point/form pairs, last point two, first-form direction and hash seven. Both tie and stitch pairs are $(1,1)$. This checks selected actual rows. Full-print acceptance is analytical.
* The order-13 tests at 67,128 and 134,160 clauses check the generating assignments and the nearest-lift failures. The optional `--circuit` checks the three 1,031,825-clause targets at order 47. The independent `--shorter` replay materializes 3,144,952 address bits with 1,408 ones on each mark and verifies all four calls. The costs are 270,336 and 306,240 or 306,242 below 393,119.
* `PrimeWindowCut.lift` and `PrimeWindowCut.capacity` pass Lean 4.19 at trust zero. The graph construction, digit recovery, positive flow solve and verification transfer are separate mathematical and executable arguments.
