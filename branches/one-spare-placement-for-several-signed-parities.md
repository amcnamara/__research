# One spare placement for several signed parities

December 15, 2026. Family 947.

Let ETH denote the Exponential Time Hypothesis. Given one pinned cyclic file of signed triples and $k$ prescribed binary affine readings of its names, return **one original word satisfying all the readings**, or decide that no such word exists. Include every printed helper when scoring a word. Let $L$ be the full input length including the readings.

| Allowed readings | Deterministic time | Lower bound assuming ETH |
| --- | --- | --- |
| Primary names on any promised chart | $`2^{O(k)}L^{O(1)}`$ | No $`2^{o(k)}L^{O(1)}`$ even on the compact positive pins |
| All names on the compact suffix prints | $`2^{O(k)}L^{O(1)}`$ | Same |
| All names on arbitrary promised charts | $`L^{O(k+1)}`$ | No $`f(k)L^{o(k/\log k)}`$ even for the positive prints containing all products |

The second row includes the [compact trials with costly neutral exclusions](how-affine-cells-price-the-signed-neutral-slot-proofs.md). The search starts with signed clauses alone. It uses no exclusion derivation or conditional lower bound on proof size. The full chart in the third row uses a different input transformation. The reduction puts the varying problem in the readings. It gives no hardness result for choosing an unconstrained word.

## Starting information and the cost of a joint test

Grant the [public partial tuples and permutation radius](how-many-spare-labels-must-move-to-answer-a-signed-query.md), including the cyclic promise, public parser and faithful completed print specified there. There are $s$ demanded spare names and $t$ special labels in each bank, with $`s,t\ge3`$. The optional extra label has flag $`E\in\{0,1\}`$. At pin zero the public feasibility check returns empty. At pin one the public algorithm lists $`R=t2^{3-E}`$ partial tuples in polynomial time using minimum weight matching on suffixes. Each tuple has $s$ blank positions to be filled by any permutation of the demanded spares. Every solution occurs once. The final $`s-1`$ ordinary idle positions are always blank. The remaining blank is one of the second bank's $t$ positions, each equally frequent.

On one partial tuple let $P$ be the spare permutation matrix relative to any reference order. Each primary bit is affine in $P$. A printed product bit has degree at most two, and a private parity prefix is affine in these products and primaries. Write each requested equality as $`f_i(P)=b_i`$. Its simultaneous success indicator is

```math
\prod_{i=1}^{k}(1+b_i+f_i(P)).
```

It has degree at most $k$ for primary readings and at most $`2k`$ in general. By the radius theorem a hit, if possible, exists moving at most $`2k+1`$ or $`4k+1`$ positions respectively. Testing those placements works even when the hitting word must be returned. This deterministic list works for every request of that length. Separate basis tests on the $k$ forms can lose the common placement.

## Deterministic search for affine readings on placements

I compared [one marked parity in matching, Theorem 19](https://drops.dagstuhl.de/storage/00lipics/lipics-vol283-isaac2023/LIPIcs.ISAAC.2023.28/LIPIcs.ISAAC.2023.28.pdf#page=14), the [randomized group computation](keeping-both-marks-after-the-graphic-quotient.md) and [group-weighted complete matchings, Theorem 1.2](https://link.springer.com/content/pdf/10.1023/A%3A1022433630971.pdf#page=3). The latter guarantees nonuniqueness at a side length one more than the group order if an identity-weight matching exists. Here every placement is available and we need to construct one attaining a specified signature. The radius bound makes [color coding by Alon, Yuster and Zwick](https://csaws.cs.technion.ac.il/~hadas/Seminar/Winter1011_236801/Papers/Color_coding.pdf) applicable even when the matching itself has arbitrarily many edges.

For affine forms collect their edge coefficients into vectors $`W_{ij}\in\mathbb F_2^k`$. Remove the identity placement's value from the target, including all offsets. A move $`i\to j`$ contributes $`W_{ij}+W_{ii}`$. We seek disjoint nontrivial directed cycles on at most $`r=\min(s,2k+1)`$ vertices attaining this XOR. Unused vertices stay fixed. The empty change is tested first.

The small support also follows directly. Minimize the number moved, then the number of nontrivial cycles. If at least $`2k+2`$ move, pair consecutive positions disjointly around each cycle, then pair leftovers from different odd cycles. Of these pairs use any $`k+1`$. Swapping the images in a pair changes the signature by a vector independent of all the other swaps. Some nonempty subset of changes sums to zero. If an adjacent pair is swapped, a position becomes fixed. Otherwise each swap merges two distinct odd cycles since each provided at most one leftover. Both possibilities contradict minimality. Completeness of the placement graph matters here.

For each coloring injective on a possible moved set, use the following tables.

1. For each possible least vertex of a cycle, grow directed paths from it, adding larger vertices with unused colors. Keep one path for each used color set, endpoint and XOR. Close each path with at least two vertices back to its first vertex, charging the closing edge. Retain one cycle for each color set and XOR.
2. Combine the cycles by taking disjoint color sets with total size at most $r$, keeping one union for each set and XOR. A replacement with the same state cannot occupy a future color. This proves that any solution colorful under this map is represented. Reconstruct the permutation and lift and check the actual word.

Here is the elementary hash family in the [implementation](../experiments/serving_all_requested_parities_after_one_public_slot_bit.py). On an alphabet of $n$ sites stop with the identity when $`n\le8r`$. Otherwise compress to at most $`2r^2`$ colors, using the identity if already small enough. For the other case choose a prime $`n\le p\lt2n`$ by trial division. Try all $`a=1,\ldots,p-1`$ and the maps

```math
i\longmapsto (ai\bmod p)\bmod(2r^2).
```

For distinct sites the difference after the first reduction is uniform modulo $p$ over nonzero residues. A collision requires one of at most $`2\lfloor(p-1)/(2r^2)\rfloor`$ signed nonzero multiples in that range. The union bound over pairs of any given $r$ sites is strictly below one. Pad smaller sets to $r$ for this argument.

If the compressed alphabet is still above $`8r`$ colors, try every ordered cut of the compressed alphabet allowing $`\lfloor r/2\rfloor`$ selected colors on the left and the rest on the right. Such a cut exists on the injective image. Recurse on the two smaller requirements with disjoint output palettes. The total palette has at most $`8r`$ colors. Below the first compression every subproblem has alphabet size quadratic in its own requirement up to a constant. Its branching multiplier is polynomial in that requirement. The sum of the logarithms of these multipliers over the balanced recursion tree is $`O(r)`$ by summing $`O(jr/2^j)`$ for sizes around $`2^j`$. Thus all maps and the cycle tables take $`2^{O(k)}s^{O(1)}`$ time. No random miss is interpreted as emptiness.

## Finding the useful printed bit

Fix a partial tuple. Let $A$ be the space of affine functions of $P$, of dimension $a$. Evaluate the constant, the $`s^2`$ placement entries and all old names on the permutations moving at most five sites. There are $`O(s^5)`$ such rows. A column of degree at most two that vanishes here vanishes everywhere, by the radius theorem. This makes the following a public decision procedure.

* Check whether the desired columns are already in $A$. For an input-independent test of all future queries, use all AND outputs as the desired columns. For a particular query list, one can use just its $k$ function columns.
* Otherwise try each nonconstant printed primary $T$, ignoring duplicates up to complement. Check whether all desired columns belong to $`A+TA`$. Both sides have degree at most two. Binary elimination supplies expressions $`C+TD`$ with $`C,D\in A`$, valid also away from the sample. The rank of the desired columns together with $A$ can be at most $`2a-2`$ for this to succeed. Indeed the map sending $`(C,D)`$ to $`C+TD`$ has independent kernel elements $`(T,1)`$ and $`(0,1+T)`$. This obstruction applies even to an arbitrary affine $T$.
* In each case $`T=b`$ append that equation to the affine requests $`C+bD`$. Retain all offsets and force all $`k+1`$ answers simultaneously. A split may differ between partial tuples. Report empty only when all cases in all tuples were settled. A missing split leaves the tuple unresolved and the radius fallback is still available.

For example with $N$ printed names and $p$ primaries one can store the sample matrix and reduce the $`O(s^2)`$ trial generators against the $`O(N+k)`$ requested columns in each trial. With ordinary elimination this costs at most $`O(R(p+1)(N+k+s^2)^2s^5)`$ binary operations besides forming the columns and the public recovery. Propagating every signed helper and scoring clauses at every sample is polynomial as well. The search does not receive the private transformation.

### Why the compact chart always passes

Use the [suffix chart](../experiments/mixing_the_slot_primaries_through_a_frozen_hub.py) with $`t=3`$, a neutral spare and $`s=2h+2`$. Here is the private calculation proving existence. Use indices from zero, width $`w=s+4`$, primary count $`p=(s+5)w+1`$, and $`T=U_0`$ for physical primaries $U$ before literal signs. Let $X$ be the unmixed slot coordinates, $Y$ their slotwise suffix parities and $`Y_{p-1}`$ the pin. The construction gives

```math
\begin{aligned}
Y_i &= U_i+T &&(i\ne0,2),\\[0pt]
Y_2 &= U_2+U_{p-1},\\[0pt]
Y_0 &= T+\sum_{j=0}^{h-1}\ \sum_{\substack{0\le i\le h\\ i\ne j}}X_{(7+j)w+i}.
\end{aligned}
```

Fixing $T$ fixes $`U_{p-1}`$ and every physical bit of slot zero since that slot is real in every partial tuple. All ordinary primary bits elsewhere are affine in the local choice and $T$. The only products appearing before equation mixing come from consecutive suffix guards $`Y_{i+1}(1+Y_i)`$ within slots. In particular when the exceptional $`Y_0`$ is expanded into many bits, the other factor $`Y_1`$ expands only into bits fixed on the case. Every other product either has a fixed factor or lies in a single slot. XOR mixing introduces no further products.

On a fixed case even an individual product of two local affine functions is affine on the available one-hot choices. Use its table on the $s$ possible labels of a blank to give this affine expression. Thus every gate has an affine expression $`g_b`$ on each case, and $`g_0+T(g_0+g_1)`$ works everywhere. Literal sign changes only add constants or affine corrections. This proves success of the common scan without requiring that it identify the originally planted bit.

## Lower bounds on the same requested output

### Primary bits already require exponential dependence under ETH

Use the compact chart above at the positive pin. Given a 3-CNF with $n$ variables and $m$ clauses, make $`q=n+m`$ groups. Give each group distinct ordinary idle positions, one for each of the two assignments of a variable or each satisfying assignment on the distinct variables of a clause. Choose even $`s=O(n+m+1)`$ large enough and designate $q$ spare labels. Read a position as selected when it holds one of those labels. This is a primary affine reading since each relevant choice is a simplex coordinate and the writer knows its exact signed transformation.

Ask for odd occupancy in each group. At most $q$ designated spares can occur there altogether. Hence each group has exactly one and there are none outside. For each distinct variable of each clause ask for even parity between its selected true value in the variable group and the selected rows setting it true in the clause group. These $`k\le n+4m`$ requests enforce consistency. They are computable as explicit signed parities in polynomial time, including the affine offsets.

Each satisfying assignment selects exactly one set of positions. Every such set has exactly $`R\,q!(s-q)!`$ legal lifts. This is a counting reduction by division as well as an existence test. A $`2^{o(k)}L^{O(1)}`$ algorithm would contradict ETH by [Impagliazzo, Paturi and Zane, Corollary 1](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturiZane_2001_jcss.pdf#page=12), applying sparsification with arbitrarily small fixed exponent. The printed instance can depend only on the required size. The formula is in the queries.

### All products can express an arbitrary edge test

Use instead the positive [all-product chart](how-many-spare-labels-must-move-to-answer-a-signed-query.md#making-every-quadratic-test-a-signed-affine-reading). For any two different primary bits, some actual AND wire gives their product up to affine correction. Square terms reduce to the bit. Expand a product of any two original placement indicators by the writer's affine inverse and compile the result as a parity of these old names. All wires are in the polynomial length print. This construction is deterministic and does not require recovery of a secret map from the output.

Reduce Partitioned Subgraph Isomorphism. Let $G$ be the pattern with $k$ edges and $H$ the host partitioned into classes $`C_i`$ indexed by pattern vertices. Handle empty classes directly. Use a distinct ordinary idle position for each vertex of $G$ and a spare label for each host vertex, padding with additional labels as needed. Let $`X_{i,a}`$ denote the indicator that position $i$ receives label $a$. For each edge $`ij\in E(G)`$ require

```math
\sum_{\substack{a\in C_i,\ b\in C_j\\ ab\in E(H)}} X_{i,a}X_{j,b}=1
\quad\text{in }\mathbb F_2.
```

At most one term can be true. A common answer therefore gives the desired embedding on all nonisolated vertices. Isolated vertices can be filled from their unused classes. Conversely an embedding extends to a permutation on the remaining blanks of any partial tuple. The output length is polynomial in the graph input with fixed exponent. [Marx, Corollary 6.3, page 22](https://theoryofcomputing.org/articles/v006a005/v006a005.pdf#page=22) counts edges of the pattern. With precisely that many requests it gives the third lower bound, since any dependence on $k$ alone is allowed as a dependence on the pattern. No claim is made for the compact suffix chart by this reduction.

## Probability for one request and a list for all requests

For $`k\ge1`$ take $d$ to be $k$ for primaries, $`2k`$ for general words, or $`k+1`$ when a single split is certified for those readings. In the last case the indicator is the sum of the two branch indicators of degree at most $k$ multiplied respectively by $`1+T`$ and $T$. Truncate $d$ at $`s-1`$ in the following bound since a singleton permutation already suffices at that endpoint.

Grant [Werby, Theorem 1.1(a), version one](https://hexagonmath.org/pdf/2612.01574v1#page=1) on support over every field. Here is the binary argument used, following that note's acyclic partition proof. A nonzero function on permutations represented in degree at most $d$ has support at least $`(s-d)!`$. Put $`e=s-d\ge2`$ and normalize a hit to the identity. If every row took fewer than $e$ images on the support, draw an arc for each off-diagonal possibility. Outdegree is at most $`e-2`$. Greedily assign $`e-1`$ colors avoiding all previously colored outneighbors. Each color induces an acyclic graph since every arc inside runs forward. The only hit preserving these classes is then identity. But the XOR over class-preserving permutations is zero on each monomial. It prescribes at most $d$ rows, leaving at least $e$ free, so two in one class can swap images without affecting the monomial. This contradiction gives a row attaining at least $e$ different images. Fix the row in turn to each such image and delete its row and column. Induction gives at least $`(e-1)!`$ hits on each restriction. The base $`e=1`$ is immediate.

Thus a uniform legal word hits any fixed feasible request with probability at least

```math
\frac{1}{R(s)_d},\qquad (s)_d=\frac{s!}{(s-d)!}.
```

One can sample by a uniform partial tuple and a uniform spare permutation, using exact finite uniform choices by rejection from fair bits and expected polynomial work per word. For primary and all-product readings the bound is tight within a factor $`2^{3-E}`$. Force one specified second-bank position to receive a particular spare, and force $`d-1`$ further placements on distinct ordinary idle positions with distinct other labels. Use single indicators or group them into pairs as allowed, padding the readings with tautologies. The probability is $`1/[t(s)_d]`$. Varying the omission and the ordered labels gives $`t(s)_d`$ pairwise disjoint nonempty requests. Any single list serving all requests must contain at least that many words. The same example charges a constant-success uniform sampler for a particular rare request.

Conversely let $B$ be the augmented word rank from the [single-reading list](how-many-spare-labels-must-move-to-answer-a-signed-query.md), allowing the constant. There are at most $`2^{kB}`$ different lists of $k$ equations after moving the targets into the constants. Independent uniform draws numbering

```math
\left\lceil R(s)_d\left(kB\ln 2+\ln(1/\delta)\right)\right\rceil
```

suffice for one list hitting every feasible request with probability at least $`1-\delta`$ by the union bound, for $`0\lt\delta\lt1`$. Use the split improvement only if it works for every request being covered. Sampling alone never certifies absence. These bounds do not determine the optimal simultaneous list size.

## Finite checks

The [request replay](../experiments/check_joint_mixed_requests_on_physical_signed_words.py) checks 1,612 small signatures by permutation enumeration and tests elementary and recursive palettes. Both signs of each printed comparison were scored on every word. The table counts all legal words hitting each requested signature, before any sampling.

| Clauses | Legal words | Joint reading | Hits |
| --- | --- | --- | --- |
| 14,595 | 17,280 | Two distinct spares assigned to the same position | 0 |
| 14,595 | 17,280 | Two assignments to different positions | 576 |
| 84,684 | 2,880 | Two edges agreeing at a middle vertex | 48 |
| 84,684 | 2,880 | Two edges disagreeing at that vertex | 0 |
| 84,684 | 2,880 | Two disjoint specified pairs | 24 |
| 84,684 | 2,880 | Two single placement requests | 144 |

The compact chart has 3,699 printed names. All 24 partial tuples have affine rank 26 and joint rank 50. Of 31 nonconstant primary candidates up to complement the first successful name was 10 on every tuple. Three simultaneous readings of lengths 53, 68 and 75 each include three primaries, five products and further helpers. All eight signatures were returned and validated. The first test generator at `1a3caaba9` sampled the name types without quotas and failed its coverage assertion. The corrected stratified test at `c71d4dd64` passed from a clean archive.

In the second chart with five spares each of the 24 rank pairs is 17 and 78, exceeding the split cap of 32 on the full set of gates. For the two incompatible edge requests each reading uses seven physical names and has 144 hits individually. The printed-primary scan on these two requests returns unresolved. The radius search supplies the exact negative decision. The [truth-row replay](../experiments/selecting_one_truth_row_per_group_by_signed_primary_parities.py) checks lift counts on both compact signs. Repeated identical unit clauses give 864 words, opposite units give zero, a two-literal tautology gives 2,304 and two free variables give 4,608.

These results separate two kinds of requests on a structured family. They give no general algorithm or lower bound for finding SAT witnesses and no implication from the external premise $P=BQP$.
