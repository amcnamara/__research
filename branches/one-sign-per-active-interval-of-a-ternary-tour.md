# One sign per active interval of a ternary tour

**Result.** On a single alternating circuit, any proposed set of nonzero arcs can be tested by a binary system with one bit per active interval. This also works for simultaneous prescribed arc readings. In particular a single interval works exactly when its two boundary visits give the only two odd vertices of a specified chord diagram. Translated single intervals suffice for **every pair of arc readings** on a growing family with grid minors of unbounded order. In an actual 1,080-clause trial a second interval supplies a word missed both by single intervals and by every single first-visit impulse. There is a cheaper one-change solution there from another basis.

[Binary test and public reader](../experiments/separating_ternary_arcs_by_the_parity_of_crossing_chords.py) · [Signed requests](../experiments/checking_translated_intervals_on_the_old_ternary_readings.py) · [Independent checks](../experiments/testing_the_run_parities_against_actual_ternary_arcs.py) · [Lean identities](../lean/TernaryRunsOnOneCircuit.lean)

## Data and the missing operation

Use the [positive ternary chart](separating-two-arcs-with-one-transitive-diamond.md) recovered from a signed cover with a centre and one negative link $g$ after switching. Summed conservation forces deviation zero at $g$. Seek a positive-chart word with that zero and a specified nonzero deviation elsewhere. A variable is attached to each indexed arc, with the rule

```math
 x+y=z+t,\qquad x=y\ \text{or}\ z=t
```

on the incoming and outgoing pairs of each vertex over $`\mathbb F_3`$. Pair the two incoming arcs, and separately pair the two outgoing arcs. Walking from each arc to its mate at the next end, assume there is just one circuit. [Zeroing a circuit](why-zeroing-an-alternating-circuit-can-separate-two-arcs.md) then fixes everything.

The tour lists each vertex twice. Join its two visits by a chord. In [Traldi, Theorem 5](https://arxiv.org/pdf/1607.04233v8#page=5) an integer matrix for a given circuit partition realizes the cycle space of its touch graph over the reals and reduces to a specified binary matrix. [Barabash and coauthors, Lemma 69](https://arxiv.org/pdf/2611.06776v1#page=78) compare binary cut rank with the size of a tour cut. Neither supplies the signed ternary readings with their local disjunctions. The [marked chord test](marked-circle-factors.md) uses parities of induced degrees with integer signed incidence. Here we derive the relevant induced graph from a support of *arcs* and retain one relative sign per interval. The first test compares actual words with these bits, including a circuit where signed interlacement alone fails. This leaves priority open.

## Exact test for a proposed support

Write the cyclic visits as $`w_i`$, with $`a_i`$ the arc immediately after visit $i$. Each chord joins opposite parities since incoming and outgoing visits alternate and every vertex has one of each. Fix the support $S$ of the readings. At each visit count the active incident arcs among $`a_{i-1},a_i`$. At the ends of a chord let these counts be $p$ and $q$.

* Reject if $`p+q=1`$ or $`p=q=1`$. A lone nonzero term violates conservation, and two singletons leave neither pair equal.
* Counts $`(0,0)`$ impose no further demand. For $`(0,2)`$ or its reverse, the two nonzero readings are opposites.
* Put the remaining chords in $D$. With $`(2,2)`$ all four entries are equal. Indeed the sum of two unequal nonzero trits is zero and that of two equal nonzero trits is nonzero. With $`(1,2)`$ or its reverse the doubled entries are equal and the singleton has opposite sign.

For a proper nonempty support let a run be a maximal cyclic interval of active arcs. Use a single run for the full support. Label each run $R$ by a bit $`u_R`$. Define $`b_i`$ to be the parity of visits through $i$ from a fixed start whose chords are outside $D$. This phase is periodic because each omitted chord occurs twice. Assign every active $`a_i`$ in $R$ value

```math
 (-1)^{u_R+b_i}.
```

These are exactly the possibilities along a run. At an interior visit the sign reverses precisely outside $D$. If a chord $c$ is in $D$, the run $`R_i`$ touching each of its visits $i$ is well defined, even if only the preceding arc is active. The phase of that arc still equals $`b_i`$ in the latter case.

Let $`G[D]`$ be the graph on these chords, with adjacency for alternating endpoints. For the two visits $`i,j`$ of $c$ impose

```math
 u_{R_i}+u_{R_j}=\deg_{G[D]}(c)+[p+q=3]\pmod 2 .
```

There are evenly many visits strictly between $i$ and $j$. Hence the parity of the intervening visits outside $D$ equals the parity inside $D$. The latter counts every crossing chord in $D$ once, all others zero or twice. This proves the phase formula, and the extra bit gives the required opposite sign in the three-end case. The local alternatives above prove sufficiency as well as necessity. [Lean](../lean/TernaryRunsOnOneCircuit.lean) checks the local cases and the parity step.

Test consistency by propagating bits on the run graph. A prescribed nonzero reading fixes one bit once its arc is known active. For the two-arc test impose inequality by one more binary relation if both arcs are active. It holds automatically if just one is active. Translate the result to make $g$ zero and scale by a nonzero trit to give the desired reading. For several prescribed readings test all three translations, imposing every value including the one at $g$ before translating back. Signs already allow a global negation. These changes preserve every positive-chart rule. The public routines restore the signs, centre, square completions and original sites, verifying each requested literal and every original clause.

The joint reader takes a noncentral request first, plus further external readings. With $n$ cells and a fixed positive budget $k$, enumerate at most

```math
 2\sum_{j=1}^{k}\binom{2n}{2j}
```

proper nonempty supports from the boundary visits. Empty and full supports only give constant words on this tour. The search concerns at least one noncentral request. It runs in polynomial time for each fixed budget. It is complete for words having that many runs or fewer after a common translation on the chart tried. A decline is inconclusive on unrestricted words.

For one interval the two end visits must belong to distinct chords with both ends in the closed visit interval. These twice-seen chords are exactly $D$. The binary equations reduce to requiring those two chords to be exactly the odd vertices of $`G[D]`$. Scan from each possible start. Whenever a chord enters $D$ toggle all its earlier neighbours and toggle the new chord if their number is odd. This gives a direct test before building the reading.

## Helical grids

Let $`n=d^2`$ with $`d\ge 4`$. In the cyclic word of length $`2n`$ the even visit $`2i`$ is letter $i$ and the odd visit $`2i+1`$ is letter $`i+d`$, computed modulo $n$. The arcs go from an even visit to either adjacent odd visit. This gives the steps $d$ and $`d-1`$ on the vertex labels. There is one alternating tour. The square array

```math
 (u,v)\longmapsto u(d-1)+vd,\qquad 0\le u,v\le\lfloor (d-1)/2\rfloor
```

has distinct entries by reduction modulo $d$ and then division by $d$. It exhibits a grid with both dimensions growing.

The step $`d-1`$ gives one Hamiltonian cycle. The step $d$ gives $d$ cycles, one per residue modulo $d$. A proper cut through six edges splits at most two residue cycles. The unsplit cycles are all on one side, since otherwise the Hamiltonian cycle would cross at least twice on each of its $d$ successive rounds through the residues. The other side lies in one or two residues. With one residue it has at least two Hamiltonian crossings per vertex besides at least two residue crossings, so at most two vertices. With two residues it must be a single Hamiltonian interval, and no three consecutive vertices lie in two residues. A separated pair must be adjacent to cost only six. This excludes the [transitive diamond](separating-two-arcs-with-one-transitive-diamond.md), a proper four-edge switch and any other proper four-cut away from singletons.

Start a run at any odd visit and use $`2d+1`$ consecutive arcs. In the closed visit interval the only twice-seen chords begin at this visit and two positions later. Their mates are $`2d-1`$ positions after each respective start. They interlace, so the odd-degree test passes. Each odd arc position lies in $`d+1`$ such intervals and each even arc position in $d$. Within each parity the containing starts form distinct proper cyclic intervals, so some run contains exactly one of any two distinct arcs. Use translation and scaling. This proves the growing two-arc guarantee.

### The price of keeping the zero fixed throughout

Put $g$ at odd position $`-1`$ and request a nonzero value at even position zero, shifting the tour by an even number of positions. Before allowing translation, the minimum number of vertices with three or four active ends is **four**. These are the junctions charged by the [opposite pair search](following-opposite-pairs-to-a-prescribed-ternary-witness.md).

Indeed each of two or more runs requires two distinct three-end vertices, with no boundary chord repeated. A single run must begin at position zero because $g$ is inactive. Its first visit has its mate $`2n-(2d-1)`$ steps later. The closed interval must include the mate, hence repeats at least $`n-2d+2`$ chords, each a junction. This is already at least four.

For the matching upper bound take active arc positions

```math
 [-2d-3,-3]\ \cup\ [0,1]
```

with integer endpoints included. In the two closed visit intervals the repeated chords start at $`-2d-3,-2d-1,-2d+1,-2d+3`$ and end respectively at $`-4,-2,0,2`$. These follow by adding $`2d-1`$ to each odd start. The span of the displayed visits is shorter than $`2n-(2d-1)`$, excluding any other wrap. All four chords cross one another, each has a boundary visit and each has odd degree. The equations therefore take equal run bits, realizing exactly four junctions. The representation by one run after translation saves this fixed-zero search.

When $d$ is a power of three both uniform choices give only constants. For outgoing equality each common value obeys twice itself equal to the sum at the two predecessors. With the reverse shift $R$ the polynomial is

```math
 2-R^d-R^{d-1}.
```

It has a simple root at one since $`2d-1`$ is nonzero modulo three. As $`R^n=I`$ and $n$ is a power of three, $`(R-I)^n=0`$. The other factor is invertible. Incoming equality is the transpose system. This argument gives no growing lower bound for changes away from a uniform choice.

## What the signed checks distinguish

The [signed script](../experiments/checking_translated_intervals_on_the_old_ternary_readings.py) fixes the arc order and two seeds, 37 and 38. The [independent comparison](../experiments/testing_the_run_parities_against_actual_ternary_arcs.py) uses the [one-impulse sweep](../experiments/sweeping_the_first_chord_visits_for_a_prescribed_arc.py) of `4750a3005` and direct enumeration. All ranks below are ternary dimensions after translating the negative arc to zero. A run minimum refers to the best common translation of a successful word.

* On `CASE` with 1,170 clauses there are 555 normalized words. Ten of the nineteen feasible single intervals separate arcs 22 and 23. Requests $`-622,-651`$ both lift. Two junctions and the small six-port search decline. [Visible changes](which-independent-ternary-choices-survive-the-last-check.md) succeed with one and two changes in the two recovered bases, and [cubic probes](choosing-ternary-lines-without-listing-the-square-covers.md) also hit.
* Exactly one unordered pair, arcs 10 and 11, is unseparated by every single interval on this chart. There are 198 normalized words separating it. Changing the reflected link to 10 and swapping vertex labels zero and four gives `SWAP`. The signs $`398,-187`$ need two intervals. The one-impulse search already handles this pair.
* On `EIGHT`, 720 clauses, one impulse separates all pairs as reported by 0321. Even the union of all those answers with all single intervals spans only seven of the eight dimensions. Two intervals supply the last one and give $`x_0=x_1=x_{12}=0`$, $`x_{14}=1`$. The signed triples are $`(-75,132,-253)`$ and $`(-52,-80,-277)`$. This is a different graph from the earlier 720-clause negative trial.
* On `TWELVE` from 0321, 1,080 clauses, all one-impulse and all single-interval choices keep arcs 20 and 8 equal. The ranks after one impulse, adding all single intervals, adding all two-run answers used in the check and allowing all actual words are $`9,9,11,12`$. Two runs give the signed requests $`548,640`$ with 108 normalized words at either noncentral value out of 483. Both [two impulses](../experiments/testing_two_first_visits_on_a_single_tour.py) and a single visible change also work.
* The 1,170-clause `K[208], K[46]` prefix from 9a1c needs three runs with `K[121]` and one with `K[124]`. On `ELEVEN`, 990 clauses, `K[22], K[148]` need one with `K[190]` and two with `K[193]`. The lower checks exhaust the preceding run budgets for the same chart.
* Grid sizes $`d=4,5,7,9,27`$ give both signed hits through 65,610 clauses. At the first three sizes the visible changes search also succeeds. All 26 signed positives include checks of the requested sites and original clauses, and a changed literal giving loss one. The clock checks include both original selector probes, both shifted-length trials, heavy refusal, odd counts and 2,048 host assignments.

For sizes five through eight, put the even letters in numerical order and enumerate odd permutations. Retaining simplicity, connectivity and no nonsingleton four-cut gives $`2,6,46,376`$ labelled permutations. Every pair separates by direct enumeration. On one chart per size the parity test agrees with literal solutions for all 87,040 proposed supports in total. These checks do not imply that arbitrary single tours have the separation property, or that a fixed number of intervals suffices.
