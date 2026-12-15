# When four reversed ternary links cannot be paired

**One exterior request can force a failure of every pairing under every minimum switching.** The nine-cell example has eight answers to that request. Each answer uses exactly three of the four negative links. Which link vanishes can change. A growing family has simple graphs, unbounded width and eight different minimum sets of negative links. All eight fail on every answer. The growing family has visible two-edge cuts.

[Public reader](../experiments/pairing_the_four_reversed_tails_on_actual_ternary_words.py) · [Switching and signed checks](../experiments/checking_every_minimum_ternary_pairing_on_the_signed_request.py) · [Lean proof of the nine equations](../lean/FourNegativeTails.lean)

## Which pairs matter

Use a connected [square chart](one-ternary-equation-per-square-in-a-signed-cover.md) with a common centre. Subtract that centre. At a cell the two arrivals $x,y$ and two departures $z,t$ over $`\mathbb F_3`$ satisfy

```math
x+y=z+t,\qquad x=y\ \text{or}\ z=t . \qquad (1)
```

A negative link negates the departure reading at its head. A switch negates all four readings at one cell and toggles signs on its edge cut. A loop keeps its sign. Use indexed occurrences throughout. Frustration is the least number of negative links under all switches. It is four here. The centre is unique, since a difference of centres would have one value per vertex transported with these signs and hence would have to vanish on a negative cycle and then everywhere.

In a minimum signature let $M$ be the four negative links and $Y$ the departures. Summed conservation gives $`\sum_{j\in M}Y_j=0`$. We can [exchange two reversed heads](when-two-ternary-reversals-must-both-move.md) to remove both reversals while keeping the actual arrivals if their tail readings sum to zero. Removing all four by two exchanges therefore asks for a partition into two cancelling pairs. The reverse operation must still enforce both sums and the original request.

Write $A$ for the active links, those with nonzero deviation. For four trits of sum zero, pairability is equivalent to

```math
\lvert A\cap M\rvert=0\pmod 2. \qquad (2)
```

Indeed one active trit is impossible, three must be equal and four must consist of two of each nonzero trit. This is `FourTails.parity`. The set $A$ is invariant under switching. Thus testing only the current frame can miss a successful pairing. In contrast with [three reversals](which-three-reversed-ternary-values-must-stay-nonzero.md), the union of the minimum sets loses the parity information.

[Brewer Castano, McDonald and Nurse, Theorem 2](https://arxiv.org/pdf/2306.04151v1#page=2) assume three-edge connectivity and group order at least six except seven. The ternary local alternative (1) is an extra condition here. [Wang, preprint `2 and Lemma 2.4](https://arxiv.org/pdf/2612.03547v1#page=3) gives the equilibrated-cut formulation and coverage of edges by minimum signatures in a critically frustrated graph. We use the cut formulation and test whole signatures against supported words. We require no criticality assumption.

## A forced choice on nine cells

Departure links at vertex $i$ have indices $`2i,2i+1`$. The following array lists the two incoming indices at each successive vertex, starting at zero.

```math
(10,17;\ 16,9;\ 5,15;\ 14,4;\ 11,0;\ 12,8;\ 1,13;\ 2,6;\ 3,7).
```

Take negative set $`\{5,6,10,13\}`$ and require $`Y_{14}=1`$. The two loops 5 and 13 are negative. To see that this is the unique minimum set, delete the four negatives. The positive subgraph is connected. For the two remaining negative links there are positive paths between their ends, using respectively the singleton link 14 and the path 12,1. In fact the following stronger cut test also settles uniqueness. For a proper nonempty vertex subset count its positive crossings and subtract the number of its negative crossings. The minimum over the 255 choices up to complementation is positive. This small check can be reproduced by taking each integer from 1 to 255 as the membership mask on the first eight vertices, leaving the ninth outside, and adding $`1`$ or $`-1`$ for each array entry whose two vertex bits disagree. The switching check in `direct` includes both complements.

Use these names in departure order.

```math
(p,q,\ z,r,\ t,s,\ u,d,\ w,y,\ a,v,\ j,k,\ 1,b,\ x,h).
```

The nine applications of (1) force the following reductions over the three trits.

* At cells 2, 3 and 7, the tuples are $`(-s,b,t,s)`$, $`(1,t,u,d)`$ and $`(z,-u,1,b)`$. The first requires $`b=0`$ or $`t=0`$. If $`t=0`$ the second forces $`u=d=-1`$ and the third forces $`z=b=1`$. If $`b=0`$ the third forces $`z=-1,u=1`$ and the second forces $`t=d=1`$. In either case $`u=d=s\ne0`$ and $`z=-s`$.
* Cells 1 and 8 give $`(x,y,-s,r)`$ and $`(r,s,x,h)`$. Thus $`y-h=s`$ and either $`y=0`$ or $`h=0`$. For instance if both are nonzero then they are opposite, $`h=s`$, $`y=-s`$. Conservation forces $`x=r`$ and the two alternatives respectively require $`x=-s`$ and $`x=s`$.
* Cells 0, 4, 5 and 6 give $`(-a,h,p,q)`$, $`(v,p,w,y)`$, $`(j,w,a,v)`$, $`(q,-k,j,k)`$. These force $`a=-h`$ and $`k=y`$. A small elimination sets $`p=h-a-q`$, $`j=q+k`$, $`v=j+w-a`$, tests the four displayed tuples and keeps $`y\ne h`$ with one of $y,h$ zero. The six free trits $`q,k,w,a,y,h`$ suffice. `FourTails.right` checks this implication. `FourTails.forced` composes all nine cells at Lean 4.19, trust zero.

Thus $`(s,u,a,k)`$ has the form $`(s,s,s,0)`$ or $`(s,s,0,s)`$, with $`s\ne0`$. One genuine departure word is

```math
(0,0,1,1,0,2,2,2,1,2,0,0,2,2,1,1,0,0).
```

Direct enumeration of (1) gives 133 words before the request. Each of the four possible displayed tail tuples occurs twice after it. This resolves the pairing question even if the switch and the zero position can be selected after seeing the word.

## Keeping all minimum sets in one test

For a connected chart with $n$ cells and $m$ links use the fundamental cycle columns $`H_j`$ over $`\mathbb F_2`$, with one row per chord. An edge mask $M$ represents the given signs up to switching precisely when its column sum equals the syndrome $b$ of the current negative set. Indeed equality makes the difference a cut, as can also be seen by propagating the desired switches on a spanning tree and checking the chords. Loops have their own coordinates.

Reject the four-link hypothesis if a sum of at most three columns gives $b$. Group all unordered pairs of distinct indexed links by column sum. Join lists for $h$ and $`b+h`$, once in each unordered case. Opposite lists are disjoint in link indices across any two chosen pairs, since overlap would give a shorter representation. Every minimum quartet appears three times over all joins, so divide the count by three.

It suffices to **keep the first pair on each side against every pair on the other**. Each omitted union is the binary sum of three retained unions, using the two fixed pairs and cancelling them. Reduce the masks to a binary basis, keeping the original masks at successful pivots. This uses quadratically many candidate pairs and at most $m$ final masks. Each original minimum mask is an odd sum of basis masks since its syndrome $`b\ne0`$. Thus if all retained masks fail (2) on a support, all minimum masks fail.

There is also a useful sufficient condition independent of the request. If the mask rank is $n$, every legal word admits a pairing in some minimum frame. Indeed the affine space of equivalent signatures has dimension $`n-1`$. Full rank makes the differences of minimum masks span the entire cut space. If all tests were odd then $A$ would meet every cut evenly. Each vertex would have active degree zero, two or four, counting loop incidences. At degree two the two active positions must be on the same side and opposite in value. At degree four all four nonzero readings coincide. Multiply all the nonzero port readings together. There are as many cells with just two active arrivals as with just two active departures, so the product is one. Multiplying instead by links gives $`(-1)^{\lvert A\cap M\rvert}`$, contradicting odd parity.

## One pass over actual words

The public input is the printed clause list and one signed rare literal. Use the [square recovery](when-two-square-partitions-give-different-ternary-choices.md) and work on the resulting occurrence chart. A statement about all switchings concerns that chart. In the simple family below even the square partition is unique. Retain an exterior request, undo the centre and the slope of its frame, and solve for that actual trit. The reader distinguishes an exact negative result from declining an unrecognized or overly wide input.

In any order of processing cells, index a table by the trits on the boundary links. Reject inconsistent choices of (1) and check the requested trit when encountered. At each boundary entry keep a binary basis of the augmented support masks

```math
(1,\ \mathbf{1}_{A\cap J}),
```

where $J$ consists of links whose tails have been processed. Store an actual partial assignment with each retained original row. The leading one is important. Any discarded mask is an odd sum of retained masks at the same boundary. Every retained witness there can accept the same local continuation. Extending the support by those common new bits preserves the odd sum. Thus the invariant holds at the next entry even though only actual continuations are tried.

At the end compare the two bases, trying to find an even intersection. If all intersections are odd, bilinearity and the two odd-sum properties give odd intersection for **every** word and **every** minimum signature. Otherwise we already have a witness and a frame. Recover the vertex switches by tree propagation. The reader prefers a pairable hit and returns an unpairable hit when necessary. It lifts through the original names and checks every clause. It does not combine hypothetical word coordinates into a new assignment.

For a boundary cap $w$ the table contains at most $`3^w(m+1)`$ retained words at a step. All other operations take polynomial time, including candidate recognition and pair grouping. At a fixed cap this is a deterministic polynomial procedure, including the time to decline. The implementation uses a greedy order and cap ten. Completeness requires a recognizable chart and a successful width test after reductions. In particular a decline gives no assertion of emptiness.

## What survives removal of two-edge cuts

A connected side with two boundary occurrences has one input and one output. Suppose all its internal signs can be switched to positive and the request is outside its interior. Sum (1) in that frame. The two boundary readings at the side must agree. Every such reading extends, by using it on every internal port. Contract the side to a link with the product of the two boundary signs in this frame. A request on either boundary occurrence transports through this same equality. The reader finds such cuts by equal fundamental cycle columns and checks the internal switches.

The reduction preserves the **quantifiers over minimum frames**. Fix arbitrary exterior switches. The best extension across the side costs zero or one negative link according to the effective sign. Switching all interior vertices together can always put the sole negative at the entering edge if needed. Zero is impossible for a negative effective sign by taking a path across the side. In any least-cost extension with one negative, that edge lies on every such path, hence is a separating bridge when the two boundary occurrences are included with separate exterior ends. In the frame with positive internal edges, conservation on the part up to this bridge makes its activity agree with the boundary activity on every word. This remains true if that word varies inside the side. Consequently every minimum frame projects to a minimum frame with the same active negative count. Conversely each reduced minimum lifts with this same count. In particular any pairability decision for a word outside survives **all** its lifts. The algorithm may therefore keep the entering index as the virtual index and reconstruct just the constant extension when returning the answer.

## Simple examples with growing width

Replace each of links 5, 13, 3, 6 and 8 of the nine-cell graph by a fresh directed graph of indegree and outdegree two with one edge opened. Route the old tail to the opened head and the opened tail to the old head. Put the old sign on the first new link. These replacements remove two loops and one edge from each of three parallel pairs. Use directed steps one and two on five vertices, allowing the replacement on link 13 to be a square torus of side $`d\ge4`$ directed east and south instead. All full replacement graphs are simple and four-edge-connected. On a torus a split row and column already give four crossings. If only rows or only columns split, the other direction being unsplit gives at least two crossings for each of $d$ cycles.

The result is simple and contains arbitrarily large grids. It has $`29+d^2`$ cells with the torus, or 34 with five equal small replacements. The three replaced negative links each give two possible minimum positions. There are exactly eight minimum signatures. Indeed inside any opened graph a nontrivial split would cost at least three internal edges. Thus a least-cost switch keeps its internal signs positive and the negative can only move between the two new boundary occurrences. The obstruction therefore holds in all eight frames.

For clarity, the greedy reductions cannot get stuck on a part of a torus. A cut of size two cannot split any replacement. If it splits the old vertices, its projection must be a two-edge cut of the old graph. The four smaller sides there are

```math
\{2\},\qquad\{6\},\qquad\{0,4,5,6\},\qquad\{2,3,7\}.
```

These are obtained by the same 255-mask check counting all crossings positively. Each splits the two negative loops onto opposite sides. The negative cycles replacing those loops are still wholly on their respective sides, since sending an entire loop replacement outside would add two more crossings. Thus neither side is balanced. If the old vertices stay together, the side without old vertices is a single replacement. The same argument applies after any number of these contractions, restoring the original signed loops up to switches.

On nine cells, the minimum-next-boundary rule begins at a loop, exposing two links. While there are unprocessed cells it can always add an adjacent cell at an increase of at most two. After five cells the boundary has size at most ten. If above eight at that point, one of the four remaining cells meets at least three boundary links and can decrease the size. Otherwise the next boundary has size at most ten anyway. From seven cells onward at most eight links are exposed. Thus the fixed public cap suffices. In the simple expanded graph every positive-size alternative square using an exterior edge would need two links joining the same two cells. Simplicity rules this out. Polynomial acquisition and lifting therefore hold throughout the growing family.

## Checks on the printed inputs

* Adding a fourth reversal to the earlier `EIGHT` example in each of 13 ways preserves the hit on both 720-clause signs $`321,-28`$. Every word at that request pairs in some minimum frame. When the added link is zero by **index**, all nine qualifying words also fail to pair in some other frame.
* In the separate `MISS` order of the checks, take negatives $`(0,2,4,12)`$ and require link zero to read one. The original frame has no pairing among the eleven answers. In lexicographic order the seven minimum sets admit $`0,8,5,7,9,8,9`$ answers respectively. The public words use a successful switch on the 720-clause signs $`80,-120`$. The full-rank criterion was also checked on all words in 24 switching classes each on `EIGHT` and `MISS`.
* The nine-cell obstruction gives $`-91,7`$ on the two 810-clause signs. The initial eleven-cell example `BASE` has four minimum signatures, all failing, with $`-197,-318`$ on 990 clauses. The two extra cells have positive loops and collapse by conservation. Full switching and direct enumeration agree with the binary tests, with and without contraction, for 264 choices of requested position over the small tests.
* The simple replacements give $`-582,763`$ on 3,060 clauses. At 7,020 clauses the same reader without contraction declines at cap six on both signs. The contracted tables succeed. At the largest checked side, 21, the signs $`-3233,-5599`$ on 42,300 clauses return actual words after 470 cells contract to nine. Their terminal support bases have size five. All 42 signed witnesses pass the original verifier and a unit implemented by four clauses. A changed unit loses one clause. The two selector probes, two shortened 3,144,952 tests, heavy refusal, odd counts and 2,048 host assignments pass.
* The [basis](which-independent-ternary-choices-survive-the-last-check.md) and [cut](choosing-ternary-square-readings-across-two-edge-cuts.md) readers also give hits on the comparisons through 7,020 clauses. The [cubic probes](choosing-ternary-lines-without-listing-the-square-covers.md) succeed on the smaller `MISS`, `CORE` and `BASE` positives. The new distinction is which pairings are possible on those actual words. The case without two-edge cuts is a separate test. Neither a general search procedure nor a complexity-class implication follows.
