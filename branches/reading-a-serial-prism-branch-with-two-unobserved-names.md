# Reading a serial prism branch with two unobserved names

[A single successor transposition](a-single-merged-cycle-at-the-original-serial-prism-tap.md) retains the old addresses at a cost of sixty changed comparisons, but it creates a six-cycle. It tests survival of the hard branch. By comparison, the twelve changed images here preserve all serial assignments and read a different value on them.

**Decision.** There are unpadded [six-use serial guards](two-directed-choices-at-the-six-regular-guarded-prism.md) with a polynomially acquired active completion on every input. The [original two names](paying-for-unknown-blue-forks-from-one-viable-prism-core.md) admit an exact classical draw in expected polynomial time. On the same signed primary instances, allowing a primary branch to be read at two names makes sampling within $`1/2-1/\mathrm{poly}(S)`$ in total variation as hard as deciding SAT. Here $S$ is the length of the complete numbered input. The first name remains exactly fair. Error $1/2$ is immediate from two independent fair bits.

Two changes of the observation scheme suffice individually.

* Keep every comparison **between** bundles. Move the fourteen comparisons **within** one bundle to another bundle and read its last two names. This allows a reserve outside the old first row.
* Keep the first-row addresses and the fourteen comparisons there. Transpose two rows before the last split. The successor permutation changes at twelve slots, preserving its ordered three-cycle promise. This changes exactly 360 paired comparisons between bundles, with unchanged targets. The resulting first row reads a branch instead of the original acceptance flag.

In each version use the original strength, printed frame and raw pair law. The signed primary words and their multiplicities agree across all three placements. No one needs to generate a full sample in the reduction. Choosing two other unmeasured free names while holding **all** comparisons fixed gives no such transfer.

## The weighted test

Take a nonempty three-literal SAT formula with $n$ variables and $m$ clauses. Use the [prior switch](paying-for-unknown-blue-forks-from-one-viable-prism-core.md#one-acquired-core-with-arbitrary-sat-behind-a-single-pin). Number $z$ immediately after the $n$ inputs. For each old clause $(u,v,w)$ introduce a distinct $`t_j`$ and use $`(z,u,\neg t_j),(t_j,v,w)`$, writing tuples for disjunctions. At $z=0$ one can take $`t_j`$ equal to the truth of $u$ on any satisfying old assignment. Conversely each such extension satisfies the old formula. Let $b=n+1+m$.

Prepend, in the indicated slot order, the $k$ binary clauses
```math
 (\neg z,x_1),\ldots,(\neg z,x_k)
```
on fresh names after those $b$ variables. Use the [original serial compiler](../experiments/two_directed_choices_at_a_six_regular_mixed_prism_guard.py) with zero extra variables. Every added variable occurs and every clause has a role in the active graph. Every printed primary name occurs exactly six times, with connected mixed triples of distinct scopes. The all-one **source** assignment still works. In particular the original automatic trial taking all larger private successors in this numbering succeeds.

A nonconstant **primary** word has the active lock and two opposite rails. Recall that a red one must have a red one successor, and a blue zero must have a blue zero successor. The private positive-occurrence start of a blue fork reads the decoded bit. A zero there forces every positive occurrence to zero. A one there forces the negative start to zero and hence every negative occurrence to zero. The red walk witnesses a true occurrence in every source clause. These are implications about actual printed words, including ones with more than one path.

Write $E,H$ for the sets of nonconstant primary words reading respectively one and zero at the positive start of $z$. Thus $E$ is always nonempty, and $H$ is empty on NO. We show, for arbitrary integer $`p\ge1`$, that taking
```math
 h=14m+4b,\qquad B=7h+4,\qquad k=2(B+p+1)
```
gives
```math
 |E|\ge4^k,\qquad 2^p(|E|+1)\le |H|\quad\text{on YES}.
```
The first bound holds on both promises. Counting just the source assignments or pairs of paths would omit the free completions in the two pools.

## Where the shared occurrences land

Use the [sorted head lists](two-directed-choices-at-the-six-regular-guarded-prism.md#fill-the-four-successor-occurrences), with array indices starting at zero. The core $V$ contains the $L=2k+6m$ shared occurrence positions followed by the red and blue private positions and the equalizing chain. The red private count before equalization is $2k+8m$, the blue count $a=4k+4b$. Thus the chain is red. Each color now has $L+a$ vertices. The rail length and each pool length are
```math
 K=L+2a+3,\qquad T=L+3a+2.
```
Write $P,Q$ for the pools whose ordinary values are respectively zero and one. Call the other value a switch. Both initial positions are ordinary, forced by the two exits. Two consecutive switches are impossible since the ordinary predecessor of the first such run would have neither required successor. With no consecutive switches the chain constraints hold, including the final two heads by the active lock. Clearing any switches preserves these constraints and only helps the inactive heads asking for ordinary values.

A pool switch requires a matching core successor. Indeed for a color with $d$ forks there are
```math
 2(K-1)-(L+a-d)=T+d+2
```
remaining copies of the opposite rail before the core in the sorted list. The first $T$ slots are therefore blocked. Every shared occurrence has one remaining incoming place for this color. The first $2k$ shared names are the new ordered pairs. Their pool locations form consecutive intervals starting at $d+2$, with $d=k+4m$ for $P$ and $d=k+b$ for $Q$. Thus a switch at the corresponding location of $P$ needs a one there, and a switch in $Q$ needs a zero.

There is no extra live constraint from the inactive heads on these intervals. For interval index $j$, its copies in the sorted doubled list with two extra initial entries have ranks $2j+2,2j+3$. Both ranks are below $K$, since
```math
 j\le3k+\max(4m,b)+1,\qquad K=10k+6m+8b+3.
```
Consequently each such inactive head is on the opposite rail, with the wrong value to trigger its requirement. The first and last pool sites are outside the intervals.

## Two maps on complete words

For any word in $E$, every new occurrence of $`\neg z`$ is zero. The red walk through each new binary clause forces its $`x_i`$ occurrence to one. The corresponding blue private starts must be $(1,0)$. All red clause entrances and exits, blue variable entrances and exits, and the equalizing chain are forced to their path values. Thus each cell has at most four interval patterns, from switching $P$ at the $`x_i`$ position and $Q$ at the $`\neg z`$ position independently. Starting with the canonical all-one source completion, these switches in alternating positions realize all $4^k$ choices.

The old part of $V$ consists of $6m$ shared positions, $8m$ red private positions and $4b$ blue private positions. Erase these $h$ bits. In the pools erase the sites incident with these bits and the two exterior neighbors of each interval. This costs at most $6h+4$ further bits. There are at most four head occurrences targeting each old core bit, each touching at most one pool site when the target is a core bit. Its own inactive head can touch two pool sites. Its active head has no pool site except possibly the initial exit target, which is always ordinary. In particular, more precisely, a private bit with the exit edge has an incoming route edge in its active color, leaving at most **three** incoming places from pool heads. A shared bit has both active colors and no inactive head. These bounds include any touched initial site. The erased sites are disjoint from the intervals by the rank calculation.

Let $C$ consist of the restrictions of easy words to everything outside the erased positions, the two intervals and the $2k$ new occurrences. It keeps the actual lock choice and all untouched pool information. The restriction, at most $B$ erased bits and the four-valued codes of the $k$ cells specify the easy word uniquely.

On YES fix a single old satisfying assignment for the counting argument. Given any restriction in $C$, use this assignment and $z=0$ in the old core. Keep the new blue private starts $(1,0)$. All new $`\neg z`$ occurrences are set to one, so the red binary clauses have their first continuation. Set every erased pool site to its ordinary value. All retained switches still have their required successors, and every newly triggered inactive head touching a changed core bit has ordinary successors. The blue arm of $z$ through the new negative positions starts at one, so the old continuation of that arm is allowed. The active zero arm takes the positive occurrences. This gives consistent boundary values regardless of the easy word that supplied the restriction.

For each cell independently, make these choices.

1. At $`\neg z`$ either switch $P$ or leave it ordinary. Keep $Q$ ordinary.
2. At $`x_i`$ keep $P$ ordinary. Choose occurrence one with $Q$ ordinary, or occurrence zero with either value of $Q$.

The positive start for $`x_i`$ is one, so the blue path leaves this single occurrence free. If zero, its successor is the blue exit of the variable and has value zero as required. The interval switches again alternate, and the exterior neighbors were cleared. This proves feasibility of all six choices. The retained coordinates and the choices can be read back, so this is an injection into $H$. In particular
```math
 |E|\le |C|2^B4^k,\qquad |H|\ge |C|6^k.
```
Now $`2\cdot4^2\le6^2`$ and $`|E|+1\le2|E|`$ give the claimed margin.

[SerialPrismBranch](../lean/SerialPrismBranch.lean) verifies the rank arithmetic, the size of the local alphabet, and the cardinality implication from the two injections under Lean 4.19.0 with mathlib at `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The declarations use only propext, Classical.choice and Quot.sound. The identification of the contacts and the construction of the injections above are mathematical inputs to that last theorem.

## What the two addresses read

The [guard inverse](recovering-the-signed-cnf-of-a-guarded-prism-from-its-numbered-rows.md) names the private start as one ordinary primary. Its rail row has this name, its opposite and the zero. Each source slot of this row gives an equally valued incident edge of the [first split](reading-the-guarded-sat-marker-after-both-prism-splits.md). Specifically, for row $i$ and local index $s$ take the edge with endpoints $3i,3i+s$. Call its zero-based index in the numbered first class $e$. In the final split, service variable $3e+1$ has this value. Select the positive slot at phase zero or the opposite slot at phase one.

The [port layout](../experiments/disjoint_name_pairs_at_the_original_planar_sat_floor.py) assigns each three-use source two consecutive edges even if it is reserved. The fourth available port is on edge $4+6e$, at active offset two, with the original source value. It is absent from the $`T_0`$ complete links. Transfer the fourteen local comparisons to this bundle, applying the phase on the first pair after the known physical sign correction. Positions 29 and 30 now have XOR equal to the primary. The sign-reversed output is also available by reversing that comparison. This placement is legal for the [general measured pair](../experiments/two_unmeasured_sat_names_in_a_parsimonious_prism.py). It extends the earlier first-row rule.

Alternatively use [place_first](../experiments/reading_one_blue_branch_in_a_serial_prism.py). Move the three-slot row containing $e$ to the front by transposition within the first class. Pair the true-default positions and pair the two false positions so $e$ lands at position one for the ordinary print or position zero for the inverted print, numbering from zero. The opposite rail is true by default. These are the old service variables 4 and 1. Conjugating the successor by this involution preserves the ordered classes, all cycle lengths and the default. Transport of every labelled cover is a bijection. The six moved slots and their six predecessors are disjoint because they are in different classes. Only those twelve successors change. Only the first column of twelve last-layer service triples changes, with one complete link per column entry. Each involved source had two earlier uses, so it contributes its third port with the same offset in either order. With an all-negative exterior frame all targets agree. This is an instance of the ordered three-cycle program with its first tap. The stricter acceptance-first syntax of the old inverse need not hold after the transposition.

With **unchanged** observations, every other unmeasured free name outside the old tap is in a bundle with no complete link and no internal comparison. Conditional on the logical spins, two such names are uniform even if in the same bundle. Fixing their values still leaves at least 28 bits for the parity. A single queried member of the old tap is fair independently of any such outside name. Thus merely changing the query cannot implement this test.

## Normalization and decision

For $M$ final blocks put $`V_0=9M`$, $`T_0=4V_0+2`$, let $N$ count logical spins and $U$ count spare edges. [The calibrated multiplicities](two-directed-choices-at-the-six-regular-guarded-prism.md#transfer-to-the-signed-pair) are unchanged. Each primary word and the independent default has $`2^{V_0}3^{3+U}`$ logical realizations and each has $`2^{29(N-T_0)-14}`$ named lifts. The within-bundle comparisons fix fourteen independent pairs and leave the first queried bit independently fair. The last two free bits have their XOR determined by the bundle parity. This also holds at positive energy.

The all-one primary reads one, while the all-zero primary and the separate default read zero. The original and new floor probabilities of XOR one are therefore
```math
 \frac{2+|E|+|H|}{3+|E|+|H|},\qquad
 \frac{1+|E|}{3+|E|+|H|}.
```
At the registered ratio $`q=(524643/2^{27})^{2N+31}`$ the absolute error on either probability is at most $`2^{N-T_0}q<2^{-13N-217}`$. This bounds all above-floor logical mass even relative to one floor word. Writing $`\eta=2^{-p}+2^{-13N-217}`$, the new XOR-one probability is at least $`1-\eta`$ on NO and at most $`\eta`$ on YES. The original acceptance test can use one acquired core to pay for every later search. For a branch, many later words may instead change the desired output.

Take $p$ at least the input length. The new primary size is linear in $n+m+p$. All remaining maps and the complete print including repetitions are polynomial. The reduction receives arbitrary SAT, chooses the switch address by construction and supplies only the printed sampling input. Even revealing the easy active word would give no extra power against the reduction. With inverse-polynomial improvement $`\delta(S)`$ over error $1/2$, the samples' XOR means on the two promises differ from $1/2$ by at least $`\delta(S)/2`$ in opposite directions for sufficiently large inputs. Independent repetition $`O(\delta(S)^{-2})`$ times distinguishes them with bounded error. Finitely many smaller inputs can be decided directly. A known polynomial mean cost suffices by truncation with failure below $`\delta(S)/4`$ per call.

Conversely the [weighted approximate-counting argument](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md#from-a-flag-to-the-two-physical-names) applies to either event, using [Stockmeyer's algorithm](https://doi.org/10.1137/0214060). For $v$ failures out of $A$ factors, count a compatible exterior with $`524643^v 134217728^{A-v}`$ auxiliary indices. This is a polynomial-bit upper limit and an NP membership search. Check for empty sides by a SAT query. Relative error and failure probability at most $`\varepsilon/10`$ on each nonempty side give error below $`\varepsilon`$ after normalizing, rounding the Bernoulli parameter within $`\varepsilon/10`$, and drawing the fair first bit. A BQP SAT decision procedure can implement all polynomially many queries with total error below the remaining slack by amplification. Thus uniform quantum sampling with the stated improvement is equivalent to SAT in BQP. The same reasoning applies classically with BPP. Under the external premise $P=BQP$ the quantum acquisition would imply $P=NP$. No such acquisition is proved here.

## Checks and limits

The automatic trial need not first find the all-one source choice. With one appended variable, the signed reader applied to the switched single clause $(1,1,-1)$ first finds the zero branch. With $(1,1,1)$ it first finds the one branch. The numbered checker accepts `--trials-only` for these 82,251-block comparisons before bundle expansion. The proof needs only the availability of the easy assignment.

[The exchange test](../experiments/check_the_six_local_choices_at_a_serial_prism_marker.py) uses actual signed rows. For the eight one-variable, one-clause signings and $k=1,2,3$ it verified 672 easy words and 8,256 distinct restorations summed across the tests. For the signing $(1,-1,-1)$ the exact pool counts $`(|H|,|E|)`$ are $(58611506688,225853834464)$ at $k=1$ and $(27442518729120,36129663823104)$ at $k=2$. The easy side still dominates at both short lengths. For both repeated-literal SAT outcomes with $n=1,m=2$, precisions 8 and 40 gave $k=642,706$, with 75,006 and 82,430 primary clauses respectively. The erased pool set had 145 sites against a bound of 268. These large tests check structure, easy words and YES restorations. They do not enumerate the large mass or expand the repeated physical print.

[The numbered comparison](../experiments/check_numbered_branch_taps_on_the_switched_prism.py) uses the earlier switched inputs without the new amplification. The 141-name controls switch $(1),(-1)$ versus $(1),(1)$, also requiring $`(\neg z,1)`$. The 267-name controls use the earlier two ternaries without the final binary requirement. Counts below include both constants and the default. The middle column counts nonconstant route cores before the pool and lock multiplicities.

| Signed primary input | Cores at zero and one | New units at zero and one | Old units at zero and one |
|---|---:|---:|---:|
| 141, contradictory | 0 and 1 | 2 and 155521 | 1 and 155522 |
| 141, repeated | 4 and 3 | 864578 and 746497 | 1 and 1611074 |
| 267, contradictory | 0 and 328 | 2 and 35070928934977 | 1 and 35070928934978 |
| 267, satisfiable | 24 and 348 | 219620865026 and 37927694617345 | 1 and 38147315482370 |

Run the numbered comparison with `--prints` to include the 141-name inputs in both orientations. Each has 46,953 final blocks, $`N=16{,}057{,}964`$, 481,738,920 free names and 50,709,314 measured pairs. In the all-negative gauge the old pairs start at 41,416,333 and 41,414,323 respectively. The ordinary rail and its opposite have slots 41,248 and 41,247. Their new pairs start at 130,510,003 and 130,507,693. Eighteen labelled assignments across the four controls passed the old and moved reads, the reversed phase and the transposed first row. The code checks packed arrays for all thirty lanes per link and both numbered private truth tables. It uses predecoded bundle coordinates and implicit repeated native clauses. It does not expand those clauses or run a new full-stream inverse. The 267-name entries here are signed-core counts.
