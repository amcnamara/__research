# Reading one both-absent rotation on bipartite untied prism cycles

Family 947. On the [numbered measured prism](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) use the original pins, disjoint comparisons, registered temperature and two unmeasured physical names. The received three-cycle program has one ground shore. Require one private color and two routed colors at each complete three-by-three cell, nominating different rotations, with a bipartite graph on the recovered flags. Each cell has two distinct incident flags. The marker selects the rotation where neither is active. Parallel conflicts are allowed. Count neighbors in the simple graph.

**Result.** Relative approximation of the number of independent sets of a bipartite graph ($`\#\mathrm{BIS}`$) and sampling the physical XOR at total variation $1/4$ on this class reduce to each other by randomized polynomial-time oracle reductions. The lower direction needs just **four other neighbors at each end of the marked edge**. Other degrees may grow. The same equivalence holds for the joint law of the two names. A quantum sampler would yield a quantum relative counting scheme. This comparison leaves both the general sampler and the conditional P versus NP objective open.

More precisely, for fixed $`d\ge 1`$ impose at most $d$ other neighbors per end. Define
```math
 h_d=\frac12\left(\frac23-\frac{2}{2^d+2}\right).
```
The equivalence holds for every fixed positive tolerance below $`h_d`$. At $`h_d`$ the [earlier classical range rule](when-a-two-route-prism-marker-needs-no-completion-count.md) applies to the unit both-absent event. In particular $`h_3=7/30`$ and $`h_4=5/18`$. With no degree restriction the lower direction works below $1/3$ and the range rule attains $1/3$.

The [old-endpoint comparison](bipartite-counts-from-two-occupied-shores-of-a-measured-sat-prism.md) at `67159db1` grants the power test, the integer root operation and the use of a count oracle for conditional draws. Its two separate old shores supply the two competing weights. The [general unit construction](testing-the-both-absent-marker-on-two-routed-prism-colors.md) puts both weights on one shore, using triangles. Here the graph stays bipartite and there is one surviving shore. Each end regulates a separate copy of the comparison. A single end with unit activity has occupied odds at most one and occupation probability at most one half. Both ends matter at the requested quarter tolerance.

## A mirrored pair of rooted graphs

[Implementation](../experiments/reading_bipartite_counts_at_one_both_absent_rotation.py), `a0f0bee4`. Remove isolated vertices of the given simple bipartite graph, multiplying the final estimate by two for each. If nothing remains, return this exact count. Let the parts left over have sizes $`a,b>0`$ and the count be $Z$. In particular $`1\le Z/2^a\le 2^b`$.

Take $r$ disjoint copies and $t$ mutually nonadjacent bank vertices on the left. Each bank vertex is adjacent to **all** $rb$ right vertices. Before attaching the root, empty and nonempty bank selections have respective counts
```math
 Q=Z^r,\qquad B=(2^t-1)2^{ra}.
```
If the bank is nonempty, every right vertex is absent and all $ra$ left choices are free.

For the bounded case attach $d$ private mutually nonadjacent neighbors to a root $X$. Each such neighbor is also adjacent to every bank vertex. For the direct case, with no bound, connect $X$ to the bank itself. The two counts for $X$ absent and present are
```math
 (H_0,H_1)=
 \begin{cases}
 (2^d Q+B,\ Q+B)&\text{bounded},\\[0pt]
 (Q+B,\ Q)&\text{direct}.
 \end{cases}
```
In the first case the $d$ neighbors are free just when the root and the bank are both absent. In the second case the root excludes the bank when present. Take another copy rooted at $Y$, interchange its sides, and add only the edge $XY$ between these graphs. This gives a connected bipartite graph even if the starting instance is disconnected.

The three weights at $XY$ in order $00,10,01$ are $`H_0^2,H_1 H_0,H_0 H_1`$. Place $XY$ first and use the inverted default. The [unit cell realization](../experiments/unit_independent_sets_with_a_both_absent_prism_marker.py) has marker-membership counts $`(2H_0H_1,H_0^2)`$. Thus the physical floor probability of XOR one is
```math
 p=\frac{2H_1}{H_0+2H_1}
   =\begin{cases}
     2(Q+B)/((2^d+2)Q+3B)&\text{bounded},\\[0pt]
     2Q/(3Q+B)&\text{direct}.
   \end{cases}
```
The common factor $`H_0`$ cancels, even when both copies could have empty banks. The limiting values for dominant $Q$ and dominant $B$ are $2/(2^d+2),2/3$ in the bounded case and $2/3,0$ in the direct case.

### Realization at a single pair of names

For uniform size allocate two contacts per potential left-right edge in each copy. Use both for that edge if present, otherwise repeat a bank conflict with the right endpoint. Every retained left vertex has at least two contacts. The bank, its right neighbors, any private neighbors, and the roots also have at least two. Use $`1\le t\le rb`$. Pad each half with repeats of an existing bank-right conflict for each unused contact up to capacity $T=rb$. With $j=d$ in the bounded case and $j=0$ in the direct case the total number of cells is
```math
 c=1+2\left(2rab+Trb+j+T\max(1,j)\right).
```
Only the contacts change with $t$. Repeating a conflict changes no independent-set multiplicity.

Cycle each vertex's nominations through its distinct cells, reusing the receiving rule of [joint color parity](joining-shared-color-parities-at-both-values-of-the-prism-marker.md). The three allowed rotations at every cell realize $00,10,01$ once each, including in the repeated contacts. Each moved color keeps two edges in its home and has one in another cell. Every recovered circuit has length at least two. The empty independent set always selects the first rotation, so listing true entries first gives a common service default. The successor permutation advances through three classes. The first slot always belongs to the marker, with inversion. This is the calibrated linear three-cycle compiler, with no narrower upstream image assumed.

The old numbering and frame can be fixed once. In the [reference emitter](../experiments/bipartite_counts_from_two_ground_shores_of_a_measured_prism.py) keep the same seeds, replacing only the observed partners from the new program. The two unmeasured names and the compatible common exterior from the [unit proof](testing-the-both-absent-marker-on-two-routed-prism-colors.md#one-unit-interaction-per-cell) persist. Exact ground counts in XOR order multiply $`(H_0^2,2H_0 H_1)`$ by the acquired common factor `unit` times the named lift count. With $N$ free bundles and $D$ feasible logical words, the true thermal change is at most $`Dq\le 2^N 2^{-7(2N+31)}`$. This also controls either name orientation because flipping both free names together preserves every logical parity and observation.

## From a fixed error to a relative count

Use positive rational slack $s$ at most the relevant half-width minus the promised tolerance. In particular $s=1/36$ works for four other neighbors and TV $1/4$. Choose an integer $`k\ge j+2`$ with $`2^{j+2-k}\le s/4`$, and $`r=\lceil8(k+1)/\epsilon\rceil`$ for relative error $`0<\epsilon<1`$. Set $`L=r\log_2(Z/2^a)`$. For an integer $t$ below $L$ by at least $k$, $`B/Q\le 2^{-k}`$. Above by at least $k$, $`Q/B\le 2^{1-k}`$. In the bounded formula for $p$, the coefficients of $Q,B$ in the denominator have ratio at most $`2^{j+1}`$ in either direction. The probability of the smaller phase thus bounds the distance from the corresponding limiting value by $`2^{j+2-k}`$. In the direct formula the distance is at most $(2/3)B/(3Q)$ below and $2Q/B$ above, also at most $`2^{2-k}`$. Since $`N\ge r`$, the temperature allowance is less than $s/4$ by the choice of $k$. Even with the sampling error the mean is on the correct side of the midpoint by at least $s/2$.

Keep sentinels $0,rb+1$ and bisect. For each queried $t$, threshold the mean of fresh samples at the midpoint. A low mean in the bounded test or a high mean in the direct test moves the lower sentinel to $t$. Otherwise move the upper sentinel. There are at most $`J=\mathop{\mathrm{bitlength}}\nolimits(rb)`$ such tests. For failure target $`0<\rho<1`$, the code uses
```math
 \left\lceil 2\mathop{\mathrm{bitlength}}\nolimits(\lceil J/\rho\rceil)/s^2\right\rceil
```
independent draws per test. The one-sided Hoeffding bound conditional on the previous history is at most $`\rho/J`$ outside the ambiguity band. The union bound covers adaptive tests. On success, the lower sentinel never exceeds $L+k$ and the upper never falls below $L-k$, even for arbitrary reversals in the band. At adjacent sentinels the final lower value $u$ has $`|u-L|\le k+1`$.

Reuse `recover` from the [two-shore code](../experiments/bipartite_counts_from_two_ground_shores_of_a_measured_prism.py). It rounds $`2^{u/r}`$ down on the grid of spacing $1/r$ by integer powers. Before rounding the ratio to $Z/2^a$ lies in $`[2^{-\epsilon/8},2^{\epsilon/8}]`$. Rounding loses at most $`1/r\le\epsilon/8`$ relatively since the true value is at least one. Multiplication by $2^a$ and the isolate factor gives the requested estimate. All compositions have polynomial size in the input and $`1/\epsilon`$ at fixed slack and degree parameter. The number of draws is polynomial in $`\log(1/\rho)`$. Only the logarithmic number of adaptive threshold queries varies the comparison list. Fresh circuit runs at a given threshold need the same input.

## From relative counts to the entire measured exterior

The converse works for any received graph of the stated kind, including graphs with multiple components. Use [the numbered primitive](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) and `RotationFactors`. Require every local table to contribute a binary conflict, the number of resulting flags to equal the number of circuits, the marker to belong to the unique $00$ rotation at its cell, and the simple conflict graph to be bipartite. The local tables have unit entries for the three allowed corners. Thus uniform labelled floor sampling is uniform independent-set sampling with the recovered rotation map. This test never requests the bank, the root decomposition or the original bipartition.

Delete both marked endpoints. For state $00$ use this residual graph. For $10$ or $01$ delete in addition all neighbors of the selected endpoint. Each resulting bipartite graph counts the completions of exactly that state. Select the state by these three counts. Repeat the two analogous induced-graph counts at each next vertex until the ground rotation is filled. Return its labels in the original quotient and lift. The two marker masses for `ReceivedJoin.draw` are the sum of the first two active-state counts and the $00$ count, before inversion.

For total error $`0<\eta<1`$ and $m$ flags, request relative error and failure probability $`\xi=\eta/(128(m+3))`$ per estimate. Round each answer to the nearest integer, clipping to $`[1,2^{|V|}]`$. Correct answers still have relative error at most $`2\xi`$, since the nearest integer is no farther from the estimate than the true count. The three top counts are computed once. The conditional choices below them occur once if the ground is accepted. At most $3+2m$ calls are made. Coupling failed calls to exact answers costs at most $`(3+2m)\xi`$, even under adaptive conditioning.

For the remaining error, `ReceivedJoin.draw` races the estimated total times `unit` against $Dq$. Accept the former directly, or in the latter case select a uniformly random eligible logical word of gap $h$, accepting with probability $`q^{h-1}`$ for $`h\ge1`$ and zero at gap zero. On a miss retry only this race. Thus the estimated ground total competes with the exact positive-gap mass. The estimate is positive and $Dq$ is negligible, giving constant expected attempts. At each accepted normalized choice the ratio to an exact transition is between $`e^{-5\xi}`$ and $`e^{5\xi}`$ from the relative error bound. This holds also for any mixture of successful estimates given the history. There are at most $m+2$ such choices on a complete path, including the initial accepted phase, so $`e^{5(m+2)\xi}-1`$ bounds the remaining TV discrepancy. The unchanged lift preserves this bound. The two errors sum to less than $`\eta/2`$, leaving slack to cap the expected polynomial procedure by Markov's inequality. Projecting to the two names or to their XOR cannot increase TV.

The upper transfer grants a relative count oracle. It supplies no unconditional polynomial approximation algorithm for arbitrary bipartite independent sets.

## Checks at the acquired flags and the two physical names

Signed `26438fa2`. The [graph and successor checker](../experiments/check_bipartite_counts_at_one_both_absent_rotation.py) prices all 15 nonempty labelled subgraphs of a two-by-two rectangle plus an isolated vertex. With direct, one-neighbor and four-neighbor access, two bank sizes and both marker polarities, the 180 cases agree with independent one-side enumeration and the prior exact pruning rule. All 540 sampled selections satisfy its labelled verifier. The new reader rejects a triangle and a marker on an active rotation. Thirty power searches, including adversarial replies throughout the ambiguity band, gave valid relative estimates. These use 5,697,216 synthetic replies to test the decision schedule. They assume correct signs outside the band.

Here is a separate same-size comparison from the ordered successor program alone. The first source has three disjoint edges, the second is a complete three-by-three bipartite graph. In the final line add a disjoint six-cycle to **each** source before building the two connected halves. Thus the respective counts change from $27,15$ to $486,270$. The test uses capacity $T=t$ for each displayed pair. Both members have the same number of cells, the same default and the same two tap addresses under the compiler.

| Access | Copies | Bank size | Cells | XOR on first | XOR on second | Earlier signed midpoint on both |
|---|---:|---:|---:|---:|---:|---:|
| Direct | 12 | 16 | 1,617 | 0.66006500 | 0.05303594 | 0.33334859 |
| Four other neighbors | 24 | 32 | 5,737 | 0.11119446 | 0.66391376 | 0.38888889 |
| Four, with a six-cycle | 18 | 45 | 12,681 | 0.11157280 | 0.65019395 | 0.38888889 |

The midpoint of `77bff7d8` misses on both sides in every displayed pair at quarter tolerance. The first two pairs are already solved exactly by the [pendant and twin rule](joining-shared-color-parities-at-both-values-of-the-prism-marker.md). Both six-cycle tests fail that rule, with midpoint errors over $0.261$ even after the thermal correction below $`2^{-2000}`$. A preliminary six-cycle comparison at $r=16,t=40$ gave an error of only about $0.248845$ on the second graph. Increasing the number of copies is material. These sizes price the programs. Their full clause files were not enumerated.

For growing instances one can adjoin a six-cycle before amplification and divide the estimate by 18. Its induced copy prevents complete pendant and twin reduction by the hereditary characterization used in the parent proof. On the four-neighbor family with increasing $t$, the [refined rule](when-a-two-route-prism-marker-needs-no-completion-count.md) assigns each external neighbor a lower odds bound of $`2^{-t}`$. Its two endpoint upper bounds approach one while its lower bounds stay at $1/16$. Choosing $r,t$ proportional with threshold rate strictly between the two base rates thus gives the limiting midpoint errors $5/18$ on both graphs. This concerns those two prior solvers. A specialized algorithm can of course count the two fixed base graphs. The full equivalence concerns arbitrary bipartite sources.

At four, the displayed bounded probability also equals `UnitConflictMarker.floorXor Q B` after canceling $`H_0`$. The [existing Lean comparison](../lean/UnitConflictMarker.lean) therefore applies with the two arguments exchanged. For instance at $`|L-t|\ge15`$ the required dominance is at least $`2^{14}`$ in either direction and it leaves a margin $119/4608$ at quarter error with thermal change below $1/1024$. The graph realization and power search above are mathematical proofs with executable checks.

The [one-frame replay](../experiments/check_the_bipartite_marker_on_one_numbered_prism_frame.py) starts after the old host and frame are decoded. It takes one input edge, $r=1$, $d=4$ and $T=2$. At 33 cells and 101,612 bundles, both bank sizes have 320,834 disjoint measured pairs and the same two reserved names 162119 and 162120 in the identity numbering. Exactly 3,360 pair entries change partners. Every target, the other partner at every entry and the explicit default spin word stay fixed. The [old order reader](../experiments/weighted_order_ideals_on_measured_prism_implications.py) refuses the three-root services. The new induced counts and the earlier exact rotation rule agree.

| Bank size | Membership counts before the common factor | Physical XOR-one probability at the floor |
|---|---|---|
| 1 | $(500,2500)$ | $1/6$ |
| 2 | $(972,2916)$ | $1/4$ |

The code checks the registered thermal mass inequality against the named counts by integer cross multiplication. Each input gives one full measured exterior from exact counts and one with a perturbed count oracle. The latter perturbations are small enough here to round back to the same three top counts. Both complete outputs on each input satisfy every signed pair, with observed XOR zero and zero excess in these four draws. These few draws test the constraints and lifting. The law follows from the mass calculation. This replay uses the measured bundle interface of `eabb7156`. It does not reprint the earlier [full signed parser controls](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md) or run a large physical count oracle.

    python3 -B experiments/check_bipartite_counts_at_one_both_absent_rotation.py
    python3 -B experiments/check_the_bipartite_marker_on_one_numbered_prism_frame.py
