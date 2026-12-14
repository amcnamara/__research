# Two single cycles at the signed prism marker

Family 947. December 13 UTC. [Path construction](../experiments/a_single_prism_cycle_in_each_of_two_orders.py) · [Direct counts](../experiments/check_twin_cycle_counts_at_the_two_prism_names.py) · [Arm prices in Lean](../lean/PrismInterleavedArms.lean)

## What the two orders constrain

Take the [one-cycle input](measuring-a-sat-path-on-one-cycle-of-paired-prism-contacts.md). Each left cell has two tied contacts and a singleton contact. The right cells between successive left cells form the first cycle of paired contacts. Orient it and name every right cell by its **preceding** left cell. Now require the permutation $`\pi`$ of singleton destinations in this naming to be **one cycle** too. A qualifying orientation must exist. The reverse orientation may fail. A receiver can check both.

For any fixed positive total variation tolerance below $1/2$, a uniform polynomial-time quantum sampler of the two untouched physical names on these inputs exists **if and only if** $`\mathrm{NP}\subseteq\mathrm{BQP}`$. The same equivalence holds for their XOR. It uses the calibrated, measured frame at positive temperature and a conditional sample, with no free postselection. Neither a polynomial sampler on all these inputs nor a separation is obtained. Under the external premise $`\mathrm P=\mathrm{BQP}`$ the missing sampler would prove $`\mathrm P=\mathrm{NP}`$.

Write $`x_i`$ for the event that the left cell uses its two tied contacts. For $d$ flags, indices taken modulo $d$, the [rotation equations](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md) are
```math
 x_i+x_{i+1}\le 1,\qquad
 x_i\le x_{\pi(i)}+x_{\pi(i)+1},\qquad
 \pi(i)\notin\{i-1,i\}.
```
The third condition gives distinct cell neighbors. Each admissible word of bits has exactly one complete rotation choice, since uncovered gaps use their incoming singleton and each other singleton is absent. All zero is the common default. The two probes read $`x_0`$ directly or the coverage of its destination, by complementing its singleton label. The array called `sigma` by the constructor uses $`\sigma(i)=\pi(i)+1`$.

## Why exchanging the old requests does not suffice

Read the [old four positions](measuring-a-sat-path-on-one-cycle-of-paired-prism-contacts.md#a-repeatable-conditional-weight) in the direction from center to terminal. Their targets in the old gap notation are $3,0,1,2$. In the forward orientation their preceding vertices are $2,-1,0,1$, with an internal two-cycle and an open strand. Two successive blocks have two cycles in addition to the strand. One transposition cannot merge all three. In the reflected orientation gap labels already refer to preceding vertices in this local numbering. The two four-cycles can then merge. Exchanging images at zero-based sources 0 and 5 gives terminal count rows $(4,0),(6,1)$. At 1 and 5 the rows become $(7,1),(6,2)$, allowing a terminal one with an input zero. Each table includes the empty word.

The checker tried all 16 transpositions and the 1,350,069 open paths of lengths 3 through 11 starting at the last flag and ending at the preceding outside position, excluding adjacent forbidden requests. With the outside bit zero, every tested path permits terminal one. This is a finite test of hard blocking only. We can instead suppress the **total mass** of undesired terminals by making a highly nonuniform path through both arms.

## One interval of length $8t+1$

Between consecutive real groups put a center $c$. Moving outwards on each side put $2t$ pairs in the order $`V_0,W_0,V_1,W_1,\ldots,V_{2t-1},W_{2t-1}`$. Distinguish the left and right arms by superscripts. The outermost $W$ on each side is its tip. Set
```math
 I=(0,t,1,t+1,\ldots,t-1,2t-1).
```
Follow this single directed path for $`\pi`$.

1. Start at the right tip. Visit all right $W$ positions in decreasing index, then the center.
2. For each $i$ in $I$, visit $`W_i^L,V_i^L`$ in that order.
3. For each $i$ in $I$, visit $`V_i^R`$.
4. The last $V^R$ will request an external gap touching a real flag.

Consecutive vertices of the path determine a request to the gap immediately following the second vertex. Every internal gap is used exactly once because only the right tip has no internal predecessor. On the right a $W$ requests the intervening $V$ and the next inward $W$ or center. On the left it requests the same pair by pointing to the intervening $V$. Its own selection excludes that $V$, so on either side the selected $W$ form a prefix reaching the center. The center and the $V$ positions request the next pair $W,V$ in the displayed interleaving, except at the external exit. These requests avoid both incident gaps. The exit source has two internal neighbors, so any gap touching a real flag is legal there.

## All eight conditional counts

Hold the external exit coverage $e$ and the two tips $l,r'$ fixed. The two exterior conflicts against the real flags are checked at the join. Use
```math
 q=2^t,\quad a=q-1,\quad b=3q-2t-3.
```
First take the center on and a **positive** prefix of $h$ selected $W$ positions in one arm. The first pair is covered, so the request entering that arm is satisfied for either value of its source. Denote by $u$ the coverage available beyond the last $V$ of this arm.

* For $`1\le h\lt t`$, the first $h-1$ outer positions in the interleaving have free $V$. The next outer $V$ points to the first unavailable inner pair, at index $h$. That inner $V$ is barred by the previous $W$. Both $V$ bits must be zero. The remaining $2(t-h)-1$ positions form a weakly increasing list. The two prices at $u=0,1$ are $`2^{h-1}`$ and $`2^{h-1}2(t-h)`$.
* For $`t\le h<2t`$ every inner pair is covered. On the outer pairs, $V$ is barred through index $h$ and later bits are independent, except that the last needs $u=1$. The price is $`2^{\max(0,2t-h-2+u)}`$. At $h=2t$ all $V$ vanish and both prices are one.

Summing over $`1\le h<2t`$ gives $a,b$ at $u=0,1$. More explicitly, increase $t$ from one to $t+1$. The two sums over short prefixes double and gain $1,2t$ from the new first term. The long sums gain $`2^{t-1},2^t`$ by indexing from the outer end. These recurrences start at $(0,0),(1,1)$. This proves the formulas including $t=1$.

If the center is off, every $W$ is zero and all $4t$ interleaved $V$ bits form a weakly increasing list, contributing $1+4te$ at two zero tips. With the center on, the left prefix must be positive. If the right prefix is empty, its first pair is barred. This forces $u=0$ on the left. The right arm contributes one or $2t$ by the same increasing-list count. If both prefixes are positive, use $u=1$ on the left and $u=e$ on the right. The complete tables in order $(l,r')=00,01,10,11$ are
```math
 \begin{array}{c|rrrr}
 e&00&01&10&11\\ \hline
 0&q+ab & b & q & 1\\[0pt]
 1&4t+1+2ta+b^2 & b & 3q-3 & 1 .
 \end{array}
```
Call the two entries at $00$ respectively $`Z_0,Z_1`$. For $`t\ge4`$,
```math
 q^2\le Z_0,\qquad 2Z_0\le Z_1\le16q^2.
```
Indeed $`2q\le b\le3q`$ and $`2t+3\le q`$. Every other entry is at most $3q$. The [Lean calculation](../lean/PrismInterleavedArms.lean) checks the sums and inequalities. The [direct tester](../experiments/check_twin_cycle_counts_at_the_two_prism_names.py) enumerates all independent words on 9, 17 and 25 positions. For example the 17-position tables are $(19,5,4,1)$ and $(46,5,9,1)$. For fixed prefixes the conjunction of implications on the $V$ sequence is a path calculation. Its suffix counts give rank selection in polynomial time. Every rank of all eight tables was checked through $t=6$.

## Assembling the second cycle and charging every word

Use the [first-true route](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md#one-real-path-per-assignment) before its triangle padding. It refines the forbidden-pair path in [Kováč, Theorem 1](https://arxiv.org/pdf/1111.3996#page=4). There are $r$ real flags in $g$ groups. Place the first padding flag at zero, then the other singleton groups and the consecutive forbidden pairs. Insert the interval above after each group, including the last. Each real source requests a gap whose **real** endpoints are exactly its allowed successors. There are two slots for a unary request to a singleton, one unary slot per member of a pair, and one joint slot per pair. The [previous construction](measuring-a-sat-path-on-one-cycle-of-paired-prism-contacts.md#exact-mass-and-all-remaining-configurations) uses these same slots. No real source requests its home group.

Assign the single return to flag zero to the gap immediately **preceding** zero. Its preceding vertex is the previous interval's right tip. Now $`\pi`$ is a partial permutation. Only the interval exits have no image. There are $g$ unused targets since $r+g$ gaps touch real groups and $r$ are assigned to real sources. Every arc between two real vertices goes forward in the acyclic route before its return. This follows because the preceding real vertex of a requested gap is always an allowable successor. No interval can lead out yet. Thus the partial permutation has no cycle. Trace its $g$ paths from vertices with no preimage. Connect each exit to the next path's initial vertex, closing once. Every added request is to a gap touching a real group. The number of flags is $d=r+(8t+1)g$ and $`\pi`$ visits them all.

Fix the $r$ real bits and $2g$ tip bits. Check the real requests and all remaining pair conflicts. Every interval exit sees a known pair. Even when it requests the external gap next to its own interval, the coverage is known. Therefore the counts multiply **after this fixing**. At two zero tips per interval, the real assignment is legal exactly for the empty route or a full first-true path. With $`n\ge1`$ variables, $m$ clauses and $`p\ge1`$ padding flags,
```math
 r=p+5n+43m,\qquad g=p+3n+29m,\qquad
 s=p+3n+17m,\qquad P=p+2n+15m.
```
Every nonempty path selects $s$ real flags and covers $2s$ gaps. Among the real requests there are exactly $s+n+2m$ to covered gaps, counting also inactive predecessors at chosen merges. The exits therefore have exactly $P$ covered destinations, including after the final path joining. For $`S=\#\mathrm{SAT}(F)`$, put
```math
 M=Z_0^g,\qquad A=Z_1/Z_0,\qquad
 (C_0,C_1)=(M, M A^P S).
```
These are both zero-tip marker counts in XOR order for **either** probe. The empty route gives both probes zero and every full path gives both one. This replaces the old factor $2^P$ per satisfying assignment relative to default by $A^P$. The [independent triangle audit](the-same-prism-marker-with-different-activation-weights.md) at `8838fd94` shows that unchanged marker totals alone can conceal unequal extension counts. Here $M A^P$ is the exact count **for each assignment separately** at zero tips. Arbitrary perturbations of the internal order are outside this count.

Let $E$ be the number of choices with **any** tip on. For each of at most $`2^{r+2g}`$ fixed settings, charge one such interval at its maximum $3q$ and the others at $16q^2$. Thus
```math
 E\le2^{r+2g}\,3q(16q^2)^{g-1},\qquad
 E/M\le 2^{r+6g-t}.
```
Set $t=r+6g+h$ for $`h\ge2`$. A single exact count of the marked sector divided by $M A^P$ and rounded recovers $S$ at the labelled level. An unsatisfiable formula may still have marked words. The ratio bound concerns all words, without an independence assumption on the tips.

## Physical names and the conditional implication

Use the [signed physical map](measuring-a-sat-path-on-one-cycle-of-paired-prism-contacts.md#the-physical-promise-and-the-fixed-error-comparison) without changing the first ordered row, the two names, or the default choice. The $2d$ Latin cells give $18d$ labelled triples. The three-class split uses $V=162d$ variables and $L=2+4V$ whole-bundle comparisons. For $U$ spare old edges there are $N=38(3+3V+U)/3$ free bundles. Each labelled choice, **including each excess choice**, contributes the same number of floor exteriors,
```math
 D=2^V 3^{U+3}2^{29(N-L)-14}.
```
The first factors count logical choices, the last counts the free named lanes. Divide out $D$ before rounding at the physical floor. All quantities here have polynomial bit length. The number of pivots is $N(3+7(2N+31)/2)$ and $d$ is quadratic in the padded formula size at the chosen accuracy.

The actual positive-temperature XOR probability differs from $A^P S/(1+A^P S)$ by at most
```math
 2^{-h} + 2^N(524643/134217728)^{2N+31}
```
by the previous off-floor bound and $E/M$. Given tolerance $`1/2-\epsilon`$, take padding and slack so that this sum plus $`2^{-p}`$ is below $`\epsilon/2`$. Since $`A\ge2`$, the returned XOR probability is then on opposite sides of half by at least $`\epsilon/2`$ for the two SAT outcomes. Fresh polynomial-size quantum trials with a constant number of repetitions depending on $`\epsilon`$ decide 3-SAT. This is a reduction to conditional samples with all observations supplied. Conversely grant the [integer witness count at positive temperature](reading-the-sat-marker-on-disjoint-triangles-of-paired-prism-contacts.md#from-a-flag-to-the-two-physical-names) and its approximate-counting simulation under $`\mathrm{NP}\subseteq\mathrm{BQP}`$. It applies to this restricted promise at every fixed positive accuracy. Given the XOR, one fair bit fills the pair by complement symmetry. Two independent fair bits already attain tolerance $1/2$. The common frame and measured inputs are produced without knowing a SAT assignment.

## Recovering the order and returning a sample

The [receiver](../experiments/reading_the_interleaved_prism_arms_without_their_order.py) gets the unordered labelled triples and one label index from [the numbered input](receiving-colored-joins-at-the-numbered-three-cycle-prism-marker.md). It uses the earlier paired-graph reader to identify all left modes, right gaps and requests. Walking from the marked cell, it tries each direction and checks that the preceding endpoints give a single orbit. This part tests the orientation promise on **every** simple paired cycle. Reversing the orientation replaces the preceding endpoints by the following ones. When $d$ is even a single orbit in both orientations is impossible, since composing with the cyclic shift changes permutation sign.

For the **constructed placement** the mark is a real singleton, at position zero, and the first interval starts at $s=1$. The arc from $s+1$ goes to $s+4t+1$, giving $t$. Check all indicated internal arcs, then try the next interval after one or two real flags. Dynamic programming on possible starts recognizes a complete decomposition in polynomial time. Any valid decomposition suffices. All gaps internal to intervals are already used. Real requests and exits therefore see two boundary bits each.

Enumerate just those boundary assignments, filter and multiply by the local entries above. Sum rows by the selected label, using the marked flag and the coverage of its destination. For a chosen integer index within that sector, choose a row by its weight and split the residual rank over the independent local entries by division with remainder. Recover every selected labelled triple from the resulting flags. This gives exact counting and sampling in $`2^{r+2g}`$ times polynomial work in $d$ and integer bit lengths. The conditional named entry then uses the original fiber multiplier, measured sign and thermal correction. A failed decomposition or a boundary cap gives no answer. The approach is efficient at logarithmically many boundary flags. In the SAT compiler $r+2g$ grows with the formula.

## Replayed limits

In the short test the singleton $a$ requires one of a conflicting pair $b,c$. In the first input both require $a$. In the blocked input they require each other. Join the unused exits as above. At $t=1$ these have 21 flags. The two input orders pass in either direction. The numbers of zero-tip choices are $9+24+24$ and $9$. The total counts are 196 and 147. The two signed probes disagree on silent choices. Both were evaluated on **all** choices. The [earlier three-address join](../experiments/check_all_three_addresses_on_the_fixed_pair_prism_guard.py), the ordinary paired traversal and direct binary enumeration agreed. Here are the probabilities in the floor law.

| $t$ | First direct | First inverted | Blocked direct | Blocked inverted |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 80/196 | 117/196 | 32/147 | 68/147 |
| 8 | 0.852220 | 0.853365 | 0.022287 | 0.027343 |
| 32 | 0.857142857 | 0.857142857 | 1.397e-9 | 1.707e-9 |
| 64 | 0.857142857 | 0.857142857 | 3.253e-19 | 3.975e-19 |

The new receiver used 128 boundary settings through $d=1029$. The [paired traversal](../experiments/counting_prism_rotations_along_the_received_pair_cycle.py) on the first direct comparison at $t=8,12,32$ exceeded 10,000 rows. The older three-address join solved those same comparisons at peaks 20, 16 and 18, testing 87,866, 79,210 and 189,139 intercell candidate pairs. The new parameter bound alone establishes no advantage over all possible join orders.

The [named replay](../experiments/check_recovered_interleaved_arms_on_numbered_prism_pairs.py) used a supplied decoded frame of 129,352 bundles and all 408,314 shuffled measurements in each input. Within each sign, 480 partner entries changed. The default and tap stayed fixed. The direct tap was $(207929,207930)$, and the complemented tap was $(205919,205920)$. Each input and sign produced one named lift per sector and one thermal draw. All twelve returned exteriors satisfied every measured pair, the prescribed XOR where requested, and the floor energy check. The analytic off-floor allowance was below $`2^{-2000}`$. This experiment starts at the decoded frame. It does not read a fresh microscopic clause file or claim passage of a repaired SAT word.

For the first-true assignment check at $t=1,4$, the one-variable unconstrained input, one repeated positive literal, a contradiction, a three-variable disjunction and a two-clause equality gave respectively 2, 1, 0, 7 and 2 valid assignments. All used the predicted exit count $P$. At $t=1$ the repeated-positive input has one valid orientation and 115 boundary bits. The test stopped at the declared 18-bit budget. At full $t=252$ and $h=5$ that formula produced 66,610 flags and 1,198,980 labelled triples. The first and last default and activated clean ranks were checked on the labels for both signs. The two clean counts have 16,685 and 16,713 bits. The excess bound is $1/32$ relative to default. The large labelled example was never expanded to the full microscopic file.

## Evidence

* `99971bd3`. Run `experiments/check_twin_cycle_counts_at_the_two_prism_names.py` with Python 3, NumPy and NetworkX. Includes the 16 failed forward splices, 1,350,069 short path checks, direct extension counts, small assignment comparisons and the 66,610-flag case.
* `c64891ff`. With Lean 4.19.0 run `lean -t0 -DwarningAsError=true lean/PrismInterleavedArms.lean`. The declarations `prefixes`, `prices`, `growth` and `clean` use `propext`, `Classical.choice` and `Quot.sound`. The total estimate `leakage` uses `propext` and `Quot.sound`. The formal statements start at the two recurrences and arithmetic bounds. Their combinatorial interpretation, the path placement, the physical transfer and complexity statements are outside Lean.
* `a30eb11c`. Run `experiments/check_recovered_interleaved_arms_on_numbered_prism_pairs.py`. The receiver learns the placement from shuffled triples, including the direction check. The named runs grant the calibrated frame. Both Python checks and the Lean file passed fresh Git archive runs.
