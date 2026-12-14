# Reading one silent rotation when every prism flag has exactly seven contacts

Family 947. Keep the calibrated [three-cycle prism input](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md), including its numbered clauses, pins, disjoint observations and two other physical names. Use one surviving shore. Each acquired Latin cell has one private color and two routed colors nominating different rotations. Each contact joins two distinct flags. Require the recovered flag graph to be **simple, connected and seven-regular**. In particular no two cells use the same flag pair. The tap reads the rotation with neither endpoint active, up to the measured inversion.

**Result.** A polynomial-time uniform quantum sampler for those two names at total variation $1/4$ exists on this class if and only if $`\mathrm{NP}\subseteq\mathrm{BQP}`$. The same is true for their XOR. In fact the [earlier error threshold](locating-the-error-threshold-for-one-unit-rotation-under-seven-contacts.md) survives the regularity restriction. For every fixed positive tolerance below $`D_*=0.2953374448633902\ldots`$ the same equivalence holds. At $`D_*`$ the earlier classical algorithm already suffices. This concerns the specified linear three-cycle image. The construction uses bridges and nonbipartite graphs.

## What needs to be recovered

The [variable-degree construction](testing-a-degree-seven-ceiling-on-the-entire-two-route-prism-conflict-graph.md) used tunable paths with dangling cycles and a source of maximum degree six. Completing all unused slots changes the occupied-to-vacant ratios. Even on a fixed source it can reverse the comparison. A vertex deletion would also leave several degree deficits at its neighbors. Instead delete one **edge** at a time and define the remaining partition function with a known factor for each lost contact. Three ordinary vacancy queries then price the changed normalization. This will use the two-name sampler only through the public physical input.

Grant the hardness of the regular independent-set partition function in [Sly and Sun, Theorem 1 and Section 4](https://arxiv.org/pdf/1203.2602#page=20). Their fixed gadget can be taken simple and regular before its designated edges are removed. Their construction fills the resulting distinct deficits one for one across copies at adjacent vertices of the cubic Max-Cut input. It therefore supplies simple regular targets. At degree seven, unit activity exceeds $6^6/5^7$. The argument needs the bounded-error gap reduction itself, which can be composed with bounded-error quantum subroutines. We also grant the use of [effective fields from rooted graphs](https://arxiv.org/pdf/2004.09238#page=6). Whole counts, averages and an externally adjustable fugacity do not give the single marked pair with every degree fixed. The new operations here are the particular regular attachments, the exposed-edge interpolation and the use of five arms to calibrate a genuine unit probe.

## Three small attachments

A port has one root of degree six and every other vertex of degree seven. Joining the root by a fresh edge fills that one slot. Let $`m_0,m_1`$ count independent sets with the root vacant and occupied. Write $`x=m_1/m_0`$. When the external endpoint is vacant the attachment contributes $`m_0+m_1`$ and when occupied it contributes $`m_0`$. Thus after removing a common positive factor an occupied endpoint gains $1/(1+x)$. Use distinct fresh copies at every occurrence.

| Attachment | Order | $`m_0`$ | $`m_1`$ | $x$ |
|---|---:|---:|---:|---|
| $M$ | 9 | 12 | 3 | $1/4$ |
| $L$ | 61 | 66,065,625 | 11,390,625 | $5/29$ |
| $H$ | 43 | 195,112 | 79,507 | $(43/58)^3$ |

* In a nine-clique remove two edges from the root and a matching on the six remaining vertices outside those three. This is the degree-seven instance of the odd-degree completion graph in [Narang, Section 2](https://arxiv.org/pdf/2610.38164#page=8), used there to preserve the independent-set optimum up to a known offset. We need the two full counts. The residual eight-vertex graph has the empty set, eight singleton sets and three independent pairs. With the root occupied there are three choices.
* In a seven-clique keep one vertex as root. Attach one $M$ to each other vertex. The root ratio is $`1/(1+6\cdot4/5)`$.
* Take three pairs of disjoint seven-cliques. In each pair distinguish one vertex in each clique and join the six other positions across the pair by a perfect matching. Connect one new root to the six distinguished vertices. With the root vacant one pair contributes $8^2-6$, and with it occupied $7^2-6$.

Let $R=4/5$ be the occupation factor from $M$, and $S=58^3/(58^3+43^3)$ the one from $H$. The ratio $t=S/R$ satisfies $`1-t>1/9`$.

## Deleting edges and retaining all four sectors

Start with a simple seven-regular graph $G$. At any spanning subgraph $J$ produced by deleting edges define

```math
 Z(J)=\sum_{I\text{ independent in }J}\prod_{v\in I} R^{7-\deg_J(v)} .
```

Thus $Z(G)$ is the original count and the edgeless value is $`(1+R^7)^{|V|}`$. Consider the next edge $xy$. Delete it and sum using the **old** factors, before installing the two newest $R$ factors. Let $A,B,C,D$ be these four sums in endpoint order $00,10,01,11$. The fourth can be positive even when the deletion disconnects the graph. Then

```math
 Z(J)=A+B+C,\qquad Q=Z(J-xy)=A+R(B+C)+R^2D .
```

Fill every original missing contact by $M$. At the new pair of deficits leave $x$ open for measurement and fill $y$ by $M$. Keep only the component of $x$ after the deletion. Removing the rest cancels its common factor in a probability. This is still true when the indicated $y$ attachment is in the discarded component. Every vertex of the retained graph has degree seven except $x$, which has degree six.

If its open vacancy is $u$, restoring the $R$ factor gives vacancy $f(u)=u/(R+(1-R)u)$. Measure at $x$, then measure with the endpoints exchanged. For the third measurement open $x$ again and use $H$ at $y$ in place of $M$. Restoring the open end in each case gives

```math
 p=\frac{A+RC}{Q},\qquad q=\frac{A+RB}{Q},\qquad
 w=\frac{A+SC}{A+RB+SC+RSD}.
```

The last denominator divided by $Q$ is $t+(1-t)q$. The last numerator divided by $Q$ is $tp+(1-t)A/Q$. Hence the joint vacancy and the desired ratio are

```math
 j=\frac{w(t+(1-t)q)-tp}{1-t},\qquad
 \frac{Z(J)}{Q}=\frac{p+q+(R-2)j}{R}.
```

In particular each evaluation may use a different connected probe. No common random seed or coupled draw is needed.

Clipping all three restored probabilities to $`[0,1]`$, errors at most $`\eta`$ change the numerator for $j$ by at most $`(1+(1-t)+t)\eta`$. Thus $j$ changes by at most $`18\eta`$, and the ratio by at most $`30\eta`$. The true ratio lies in $`[1/4,5/4]`$. Indeed $`D\le A`$ by erasing both occupied endpoints, and $`Q\ge R(A+B+C)`$. Clip to this interval. The function $f$ is $5/4$-Lipschitz. These bounds remain uniform through the very last deletion.

## Tuning a vacancy comparison at exactly seven contacts

Write $`\ell=5/29`$, $h=(43/58)^3$ and $`I=[7/50,19/50]`$. Use a path with one continuing child and five side children at each vertex. For $`j=0,\ldots,5`$ choose $j$ sides of type $H$ and the rest of type $L$. With continuation ratio $y$, the vertex ratio becomes

```math
 T_j(y)=\frac{(1+h)^{-j}(1+\ell)^{j-5}}{1+y}.
```

These six images cover $I$. The smallest left endpoint $`T_5(19/50)`$ is below $7/50$ and the largest right endpoint $`T_0(7/50)`$ exceeds $19/50$. Successive images overlap since $`(1+h)/(1+\ell)<69/57`$. To implement a rational target in $I$, repeatedly choose an image containing it and invert the corresponding branch. After $d$ inversions terminate at $M$, whose ratio is $1/4$. An implemented continuation can leave $I$ because the branch images extend beyond it. For every $`y,z\ge0`$ we have

```math
 |T_j(y)-T_j(z)|=\frac{(1+h)^{-j}(1+\ell)^{j-5}}{(1+y)(1+z)} |y-z|
 \le (1+\ell)^{-5}|y-z| \le \frac45 |y-z|.
```

Thus the error at the top is at most $(4/5)^d$. Each path vertex has six children and its incoming edge, and the final $M$ uses the continuing edge. Every inverse adds only constant bit length to the rational data before reduction.

Let $`F(x)=(1+x)^{-6}`$ and let $`\xi`$ be its positive fixed point, in $`[0.255,0.256]`$. Compare the open probe's vacancy $`u\in[1/2,1]`$ with rational $`z\in[1/2,1]`$, allowing uncertainty $`\tau\le1/8`$. The [implementation](../experiments/pricing_a_single_silent_rotation_on_seven_regular_conflicts.py) bisects $x(1+x)^6=1$ to interval length $`\tau/128`$. Divide its midpoint by $z$ to obtain a target close to $`\xi/z`$. The image of $I$ by $`(1+y)^{-5}`$ covers $`[0.255,0.512]`$. Bisect for $y$ to width $`\tau/512`$ and implement its midpoint to error $`\tau/512`$. Attach **five copies** of that path to one new vertex, also attaching the open probe as its sixth child. Its ratio is $Cu$, with

```math
 |C-\xi/z| \le \tau/64+10\tau/512<\tau/16 .
```

This follows by the derivative bound five on the last power and $`z\ge1/2`$. For $`|u-z|\ge\tau`$, $`Cu-\xi`$ has the sign of $u-z$ and magnitude greater than $`\tau/8`$. The seventh slot is still available.

Use the [earlier expansion and thirty-level certificate](testing-a-degree-seven-ceiling-on-the-entire-two-route-prism-conflict-graph.md#comparing-a-vacancy-at-a-threshold). Every level creates a parent with six independent copies and one incoming slot. Use the least even $k$ with $`(6/5)^k\tau/8>1/200`$, then another thirty levels. Join two such final roots by their one remaining edge. This is the marked edge. All edges are simple and all vertices have degree exactly seven. The two final ratios are equal, say $x$, and the both-absent probability is $1/(1+2x)$. It is at least $16/17$ for $`u\le z-\tau`$ and at most $5/13$ for $`u\ge z+\tau`$.

Use [one unit Latin cell per contact](testing-the-both-absent-marker-on-two-routed-prism-colors.md). Each flag now occurs on exactly seven cells. Each such occurrence is on that flag's one color circuit. There is no repeated pair or caller-supplied graph in the reader. With inversion one, take the common all-inactive default. With inversion zero use just one active endpoint at the first edge. In both cases the original compiler gives an admissible default with physical XOR zero. Measured signs determine the inversion. The marked probability is restored by undoing it. The two output names are otherwise fair at fixed XOR. The measured ground law has the counted ratios since every labelled selection has the same lift multiplicity. The off-floor mass fraction at registered strength is below $`2^{-13N-217}`$ for $N$ free bundles. No ground conditioning is supplied to the sampler.

## Error of a whole count

Write $`m=|E(G)|`$. Return one on the empty seven-regular graph. For relative error $`0<\epsilon<1`$ and failure allowance $`0<\rho<1`$, put $`\tau=\epsilon/(1024m)`$. At each of the three probes per edge bisect $`[1/2,1]`$ to length $`\tau`$. There are at most

```math
 B=3m\mathop{\mathrm{bitlength}}\nolimits(\lceil1/\tau\rceil)
```

comparisons in total. At quarter error the two separated probabilities, after allowing $`1/4+2^{-10}`$ for sampling and heat, are still on opposite sides of $2/3$ with margins above $1/48$. Compare to $2/3$ using $`1152\mathop{\mathrm{bitlength}}\nolimits(\lceil B/\rho\rceil)`$ fresh draws. The larger mean indicates the smaller vacancy. By the one-sided Hoeffding inequality even conditionally on the prior history the probability of a wrong comparison outside the ambiguity band is at most $`\rho/B`$.

For any smaller-than-threshold guarantee, choose a fixed rational slack $`\gamma>0`$ between the permitted error and $`D_*`$. Replace the last step by the [repriced comparison](locating-the-error-threshold-for-one-unit-rotation-under-seven-contacts.md#every-smaller-fixed-error-transmits-a-count), `b6ec6eb2`. Its extra levels all have six children and one incoming contact. The proof there gives the same probability of failure using the computed cut and at most $`\lceil 2\gamma^{-2}\mathop{\mathrm{bitlength}}\nolimits(\lceil B/\rho\rceil)\rceil`$ calls.

With probability at least $`1-\rho`$ all separated comparisons are correct. Inside the ambiguity band either answer still leaves $u$ within $`\tau`$ of the retained interval. Its final midpoint has error below $`2\tau`$, so all restored estimates err by at most $`3\tau`$. After interpolation and clipping the error on each ratio is at most $`90\tau`$. Its log error is at most $`360\tau`$ by the lower bound $1/4$. Multiply the ratios by the exact edgeless value. The accumulated log error is less than $`\epsilon/2`$, giving the requested relative precision.

Each measurement is on a connected graph. All emitted vertices can be enumerated explicitly. A probe before calibration has order $`O(|V(G)|)`$ and each calibrated path has length $`O(\log(1/\tau))`$. If the calibrated starting graph including its probe has order $v$, each side of a depth-$`d`$ comparison has order $6^dv+(6^d-1)/5$, with $`d=O(\log(1/\tau)+\log(1/\gamma))`$. Thus even explicit copies have polynomial size in $`|V(G)|,1/\epsilon,1/\gamma`$. Each side has one open end and the two together have exactly seven times the order of one side in contacts. The earlier translation to the measured numbered prism is polynomial in this size. For a constant per-vertex log allowance, $`\tau`$ can be a sufficiently small constant instead. Each graph query then has only linear order in the original graph, though still with a very large constant.

This gives the bounded-error count needed in [the regular Max-Cut reduction](https://arxiv.org/pdf/1203.2602#page=22). Conversely the [NP-assisted two-count upper](locating-the-error-threshold-for-one-unit-rotation-under-seven-contacts.md#consequences-for-uniform-algorithms) applies without change for each fixed positive error. Under the external premise $`\mathrm P=\mathrm{BQP}`$, supplying the uniform sampler strictly below the threshold would prove $`\mathrm P=\mathrm{NP}`$. Neither that sampler nor the premise follows from this argument.

## The comparator on the same source

Take $`G_0=K_{7,7}`$ or $`G_1`$ consisting of two seven-cliques joined by a perfect matching. Choose $xy$ across the two sides, a matching edge in $`G_1`$. With no earlier deletions, the four masses after removing this edge are respectively $(127,64,64,1)$ and $(43,7,7,1)$. The vacancy at the first end with $M$ on the other is $11/15$ or $81/94$.

**An actual failed completion.** On $`G_0`$ use the [old threshold routine](../experiments/unit_degree_seven_at_a_both_absent_prism_rotation.py) at $z=7/10$, $`\tau=1/50`$. The true vacancy $11/15$ exceeds $`z+\tau`$. The old path and its square attachments give starting ratio $0.2675357143$ after multiplication by the probe vacancy. Reserve the probe edge and parent edge at the path root. Put one fresh $M$ on each unused slot of the old path and squares. This changes the ratio to $0.2349936193$, below $0.253$. It enters the opposite amplification interval. The new regular path gives $0.2675903733$, above $0.258$. All three displayed decimals are rounded from the tested rational values.

**A common short calibration.** At $z=39/50$ and $`\tau=1/50`$ use five copies of $M$ directly. Their product $R^5$ is within $`\tau/16`$ of $`\xi/z`$. The two vacancies are separated on opposite sides. Each comparison uses the same default positions, degree, size and marked edge. [Exact enumeration by articulation blocks](../experiments/check_regular_slot_prices_at_a_single_prism_rotation.py), `2e17bd94`, followed by acquisition from three-cycle successor slots gives the following probabilities. The other physical sign complements the last two columns.

| Additional levels | Vertices | Distinct contacts | Membership on $`G_0`$ | Membership on $`G_1`$ |
|---|---:|---:|---:|---:|
| 0 | 138 | 483 | 0.675403081 | 0.639089892 |
| 1 | 830 | 2,905 | 0.645419727 | 0.689777125 |
| 2 | 4,982 | 17,437 | 0.682019756 | 0.628052263 |

The odd level reverses the comparison. At the prescribed **34** levels the directed interval calculation gives approximately 0.9554082905 and 0.3647584481. The latter calculation represents more than $`10^{29}`$ contacts. It does not materialize that graph. Only the first three levels were built and recovered in this control. The thermal errors are below $`2^{-2000}`$ throughout.

The checker also verifies all three port counts, 129 arm targets, 129 calibrated gains and a 1,575-vertex path with each choice of side multiplicity. For $`K_8,G_0,G_1`$ it constructs all 378 physical probe graphs at 126 deleted edges. In 33 cuts the opposite deficit is in a different component. The exact products recover $9,255,57$. Using 14,196 synthetic comparisons at both extremes of a bias allowance, the quarter-error case yielded 8.99963006 and 9.00022081. With slack $1/256$ below the limiting error the other estimates were 254.99546988 and 56.99994223. This test prices errors in the bisection using scalar bounds on the copies. It does not claim to have run a smaller-error oracle.

## A fixed number of nonadaptive queries for the decision gap

The gap argument needs only a constant additive error in the log count per vertex. In fact at fixed error we can choose all queries before seeing **any** answers, at constant cost in sampler calls independent of graph order. This also gives some tolerance for failed deletion positions on each individual source.

Fix $`0<\kappa\le1`$ and a fixed sampler tolerance below $`D_*`$. For $`n>0`$ order the $m=7n/2$ edges and write $`r_i`$ for the deletion ratio at position $i$. For a uniform position we have

```math
 \frac{\log Z(G)}{n}=\log(1+R^7)+\frac72\,\mathbb E_i\log r_i.
```

Here are the choices in the [fixed batch](../experiments/estimating_regular_prism_pressure_at_fixed_vacancy_queries.py), `b5e76e0b`.

* Sample $`K=\lceil1024/\kappa^2\rceil`$ independent positions with replacement. Reduce a uniform string of $`\mathop{\mathrm{bitlength}}\nolimits(\lceil100m/\kappa\rceil)`$ bits modulo $m$. Its position law is within $`\kappa/100`$ in total variation of uniform, by comparing the floor and ceiling multiplicities.
* Put $`D=\lceil4096/\kappa\rceil`$, $`\tau=1/(2D)`$. Ask each of the three probes at all $D$ midpoints $`1/2+(j+1/2)\tau`$ for $`0\le j\lt D`$. Use the preceding fresh trial bound with $B=3DK$ and $`\rho=1/64`$. Every query uses a graph of order $`O_{\kappa,\gamma}(n)`$ with the same regularity and a genuine mark. The overhead for printing numbered clauses is polynomial.
* For $c$ decisions saying that the vacancy is higher, estimate the raw vacancy by $`1/2+c\tau`$. If all decisions at distance at least $`\tau`$ are correct then this differs from the truth by at most $`3\tau/2`$. Indeed the ordinary midpoint counts at the clipped bounds $`u-\tau`$ and $`u+\tau`$ enclose the decision count, and have rounding error at most $`\tau/2`$. Inside the band even nonmonotone answers are allowed. Restore the vacancies, interpolate and clip the ratios as above. The output represents the estimate as $`\log A/(2K)`$ for the positive rational

```math
 A=(1+R^7)^{2K}\left(\prod_{j=1}^K\widehat r_{i_j}\right)^7 .
```

Allow an exceptional set of at most $`\kappa m/100`$ deletion positions fixed for this source, with arbitrary answers on those positions. The remaining positions must have the sampler guarantee for each required comparison. With probability at least $1-1/64$ every separated comparison at a good sampled position is correct. Then, even if the exceptional answers are correlated with the chosen batch, each recovered log ratio lies between two fixed functions of the sampled position. Use the lower and upper endpoints of the following interval.

```math
 [\log(1/4),\log(5/4)]\ \cap\space
 [\log r_i-e_i,\log r_i+e_i],\qquad
 e_i=\begin{cases}
 360\tau & i\text{ good},\\[0pt]
 2 & i\text{ exceptional}.
 \end{cases}
```

Both endpoint functions have range less than two. The expectation of either under the implemented position law differs from the true uniform log mean by less than $`0.084\kappa`$. The three charges are $`360\tau<0.044\kappa`$, at most $`0.02\kappa`$ for the exceptional uniform mass, and at most $`0.02\kappa`$ for rounding the position law. Apply one-sided Hoeffding to the two functions of the original independent indices, **before** conditioning on any success event. With probability at least $`1-2\exp(-K\kappa^2/200)>1-1/64`$ the two sample means satisfy their respective bounds within another $`\kappa/10`$. A union bound gives log error per vertex at most $`(7/2)(0.084+0.1)\kappa<\kappa`$ with failure probability below $1/32$. There is room to evaluate the logarithms to fixed rational accuracy if needed. This is a guarantee for each input with its own allowed exceptions. It does not assume a particular average distribution of graphs.

The [batch control](../experiments/check_estimating_regular_prism_pressure_at_fixed_queries.py) schedules 384 comparisons on four grids of size 32 at depths 36 and 74. It tests synthetic replies at both ends of the allowance using the calculated arm ratios. At $`\kappa=1`$ it samples 1,024 positions for each of $`G_0,G_1`$, reaching all 49 positions of each. With $D=4,096$ and 34,560 trials per comparison, it compresses the comparison outcomes to counts of positive votes using the true vacancy. Setting all ambiguous votes low or all high yielded estimates within a factor two of each whole count, verified by integer powers. These are controlled replies and arithmetic checks of the procedure.

## Received controls and scope

The [measured replay](../experiments/check_a_marked_pair_on_two_numbered_seven_regular_prisms.py), `2e17bd94`, uses the 49 contacts of $`G_0`$ and $`G_1`$ directly. It starts at the already decoded, pinned identity frame. For each inversion the two inputs have the same default, the same targets, the same tap and the same 150,860 bundles. Exactly 4,560 of the 476,354 measured pairs change partners. The reader receives the shuffled pairs and two free names. It recovers both successor programs and checks the common per-solution scalar before comparing normalized probabilities.

| Physical tap | XOR on $`G_0`$ | XOR on $`G_1`$ | Earlier range coin | Endpoint coin on $`G_0`$, $`G_1`$ |
|---|---:|---:|---:|---:|
| 241889 and 241890 | $127/255$ | $43/57$ | 0.6532422672 | 0.5603286856, 0.7522869514 |
| 239879 and 239880 | $128/255$ | $14/57$ | 0.3467577328 | 0.4396713144, 0.2477130486 |

These are floor probabilities with thermal error below $`2^{-2000}`$. The earlier range coin already passes at quarter error on all four inputs. The exact pendant and twin reduction succeeds on $`G_0`$ and declines $`G_1`$. The degree-six estimator declines both. All eight exterior lifts, one per membership and sign on each graph, attained minimum parity energy and passed every measured pair and the tapped XOR. These tests use the identity frame with actual numbered observations. They omit the full microscopic clause stream, whose [packed parser and backtrace](../experiments/packed_numbered_prism_three_cycle_inputs.py) have separate smaller controls. In particular a lifted floor witness does not simulate the true thermal law.

[Transposing the sparse measurement columns](../experiments/binary_features_in_the_measured_planar_sat_reference.py) changes the work of constructing the equations. At height at least 128, for nonnegative columns of density at most one eighth, entry $j$ of row $i$ is set exactly when bit $i$ occurs in column $j$. Enumerating set bits still distinguishes equal columns by $j$, then emits every row, including missing keys with value zero, in increasing order. This leaves the pivots, right sides, zero tests and choice of solution unchanged. The [old-scan comparison](../experiments/check_transposing_signed_prism_measurement_columns.py), `0d53f402`, checks 2,387 cases with zeros and duplicates, 676 additional cases at length and density boundaries, and a 4,096-column chain. The first two groups include 1,194 and 424 inconsistent targets respectively. The old and accelerated readers gave byte-identical replay logs for the four numbered inputs, including in separate signed archives.

[Five Lean lemmas](../lean/SevenRegularVacancies.lean), `78be28d9`, verify the restored probability, its error, the interpolation identity, its true range and perturbation bound. They take the scalar sector hypotheses explicitly. Graph realizability, oracle cost, threshold amplification and the complexity reduction above remain mathematical arguments. Lean 4.19.0 with Mathlib `c44e0c8e` checked the file at trust zero with warnings as errors. All printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.

Run the following from the project root, with NetworkX and NumPy installed. For the Lean command use the pinned Mathlib checkout as the working directory and pass the absolute path of the Lean file.

```sh
python3 -B experiments/check_regular_slot_prices_at_a_single_prism_rotation.py
python3 -B experiments/check_estimating_regular_prism_pressure_at_fixed_queries.py
python3 -B experiments/check_transposing_signed_prism_measurement_columns.py
python3 -B experiments/check_a_marked_pair_on_two_numbered_seven_regular_prisms.py
lake env lean --trust=0 -DwarningAsError=true /path/to/pnp/lean/SevenRegularVacancies.lean
```
