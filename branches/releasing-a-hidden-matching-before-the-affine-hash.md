# Releasing a hidden matching before the affine hash

December 16, 2026. QBIAS, family 947. The [single-slope preparation](the-cost-of-using-only-clause-reflections-at-the-supplied-hash.md) needs a first positive signed average on the actual forced histories. A large affine family inside the solutions would supply this if we could find it from the public clauses. Here is a deterministic acquisition result with variable parity signs. It works even when conditioning on a single sampled core assignment would lose exponentially in the supplied hash.

## Claim

Fix constants $`\Delta,C\ge1`$. The input is a proper ternary formula on $n$ used sites of occurrence at most $`\Delta`$. Count all its solutions by $W$. Choose by a polynomial public rule some core sites and an affine space $V$ of assignments to those sites of dimension $d$. There are $f$ remaining, or free, sites. For example, collect the [complete parity packets](native-loss-after-extracting-ternary-xor-packets.md) and use their variables and equations. Empty core is allowed. A polynomial list of choices works as well.

Suppose there exists a matching $N$ on the free sites and a subset $`B\subseteq V`$ such that

```math
 |B|\ge 2^d n^{-C},\qquad
 W\le n^C 2^{d+f-|N|}.                                             \qquad (1)
```

For every $`w\in B`$ suppose some choice of one XOR value per edge of $N$ makes at least a fraction $`n^{-C}`$ of the $`2^{f-|N|}`$ independent switch settings satisfy the formula at $w$. A switch gives one fair bit per pair or unpaired site. The XOR values can change arbitrarily with $w$. We receive none of $`W,N,B,w`$, the signs, or a satisfying assignment.

A deterministic polynomial algorithm finds a wholly satisfying affine flat of dimension

```math
             \ge d+f-|N|-O_{\Delta,C}(\log n).
```

It does so **before** reading any hash bits. Thus there is inverse-polynomial signed bias on the forced law, both ordinarily and with the charged clause-reflection restriction below. The algorithm runs for a polynomial clock on every input. For instance, take affine gains and suppose an unknown nonempty restriction by a logarithmic number of further affine equations on core and switch settings gives a wholly satisfying flat containing a polynomial fraction of the solutions. Projection gives the required core and switch densities, and the fraction gives (1), after increasing the constant if needed. The gap in the unrestricted question is the structural and count promise.

## What can be done once a candidate matching is written down

Use addition modulo two. At a core point call a row active when its core literals are all false. A free pair inside an active row protects it whenever the XOR of the pair differs from that of the forbidden corner. A row contains at most one edge of a matching. Say it is missed if active and unprotected.

At each good point the signed $N$ misses at most $`k=O_{\Delta,C}(\log n)`$ rows. Indeed each missed row fails on at least one eighth of the switch settings. Any one switch occurs at most $`2\Delta`$ times, so greedily keeping rows on disjoint switches retains at least a $`1/(6\Delta)`$ fraction. A missed row with no free sites is impossible on a good point. Thus $`(7/8)^{k'/(6\Delta)}\ge n^{-C}`$ for the actual number $`k'`$ of misses.

Consider now any fixed unsigned matching $M$ missing at most $`K=O(\log n)`$ active rows for some choice of signs at **each** $`w\in B`$. Keep also the original hypothesis on $N$. The following search does not use $N$.

1. Every row with no $M$ pair gives a test firing on activation. Every row containing an edge requests the protecting XOR on activation. For each pair of requests of opposite values on one edge, make a test firing on joint activation. All tests are intersections of at most three affine literal equalities on $V$. At most $`(1+\Delta)K`$ tests fire at a good point, since a conflicting pair of requests includes a miss.

2. Branch on the core until each test has constant truth. Skip constant tests by elimination. For an undecided test reveal all its at most three core forms, keeping every feasible child. Some branch containing a good point stops after $`O_{\Delta,C,K/\log n}(\log n)`$ levels, by the following estimate. Under uniform $w$, every next undecided test fires with conditional probability at least $`1/8`$. Pad after stopping by independent trials of that probability. For $D$ steps the expected value of $`2^{-Z}`$ for the number $Z$ of fires is at most $`(15/16)^D`$. The probability of going beyond $D$ while in $B$ is at most
```math
               2^{(1+\Delta)K}(15/16)^D .
```
Choose this strictly below $`n^{-C}`$. Thus at least one terminal branch within budget contains a good point and costs at most $`3D`$ dimensions. This is the [dense affine conditioning argument](dense-affine-conditioning.md) with all forms revealed. Use all reached leaves having at most the test allowance, without recognizing a good point.

3. At a leaf expose every free site in firing no-pair rows and in the active rows of edges with a conflict. The set is determined by the pattern of firing tests. For an edge with a conflict, every active request participates in one, as both signs occur. This gives $`t=O(\log n)`$ exposed names. Try all their assignments together with the core representatives specified next. At a representative run ordinary unit propagation on the active free clauses with the exposure assigned. Reject a contradiction or a closure larger than $`P=\lceil2(C\log_2 n+t)\rceil`$.

At the good point of step 2, at least $`2^{f-|N|-t} n^{-C}`$ of its original good $N$ switch settings share one exposure assignment. Every propagated bit is common to all these settings. As one $N$ switch accounts for at most two free sites, the closure on this branch has at most $P$ free sites. The *indices* of the closure are unknown. Agreement on the core bits touching those sites suffices to reproduce the entire closure. Indeed, all active empty and unary free clauses were no-pair tests, fixed at the leaf. Any other new unit or contradiction requires a previously assigned free site. Induct over the propagation, including the final scan. At most $`2\Delta P`$ core bits suffice. Thus a hitting set for affine restrictions of that codimension inside the leaf works. An arbitrary first representative can miss every good case, as tested below.

Complete any singly assigned $M$ pair by its requested sign at the representative, or arbitrarily if absent. It cannot have a conflict. Now at most $`2P`$ free sites are pinned. Freeze all core sites in rows touching these pins to their representative values, spending at most $`4\Delta P`$ dimensions. A row with a pinned pair active there is satisfied. For two members pinned by propagation, either a pinned literal was true or the remaining literal was forced. For a newly completed pair its parity protects the row. Rows with no pair are either inactive throughout or were exposed and satisfied. Every unpinned pair sees no simultaneous opposite requests, since conflicted pairs have been pinned.

Choose an affine sign on the remaining core space for each unpinned pair. Each request event is constant or the zero set of one affine bit. If only one sign is ever requested, choose it. If neither is, use zero. Otherwise any two nonempty events of opposite sign are disjoint affine halfspaces, hence complements. All nonempty requests of one sign have the same event. Taking the indicator of the event requesting one works. This is where ternary width enters a second time. Each edge together with its affine sign gives one linear equation on the original assignment. Retain the largest resulting flat after direct verification by elimination against **every** original forbidden corner.

The successful output thus has a core subflat of codimension $`O(\log n)`$, a fixed set of $`O(\log n)`$ pinned free sites closed under $M$, and independent switches for the remaining $M$ pairs and singles. Its dimension is at least $`d+f-|M|-O(\log n)`$. At every point of its core base and for every original clause, either a pinned or core literal is true or one of the remaining pairs protects that clause. Indeed a nonconstant single free literal outside a pair never suffices for protection on a product of full switches.

## Why the hidden matching can be found to logarithmic accuracy

Apply the preceding argument in the proof with $`M=N`$. Write $A$ for the resulting core subflat and $D$ for the total dimension obtained, so
```math
 D\ge d+f-|N|-O(\log n),\qquad W/2^D\le n^{O(1)}.                 \qquad (2)
```
No search for $N$ has been assumed. Let $`N_0`$ consist of its unpinned edges. We will use the protection property at every $`v\in A`$, even if this point was outside the original good subset.

At any one $v$ find an unsigned matching $M$ by maximizing the number of active rows protected. Assign weight to each possible pair equal to the larger of its two counts of requests at $v$, then take a maximum-weight matching among positive weights. Keep a maximizing sign per edge temporarily. This objective is exact since each row can use at most one edge. The number of missed rows is $`O(\log n)`$ by comparison with $`N_0`$, since every active row without such protection touches a pin.

Here is the stability step. Form the graph of $`N_0\cup M`$, with degree at most two. From $`N_0\setminus M`$ exclude any edge at distance at most four from a pin or a free site of a row missed by $M$. This excludes $`O(\log n)`$ edges. Greedily retain a set $E$ at mutual distance greater than six from what remains, using minimum endpoint distance. Then
```math
               |N_0\setminus M|=O(|E|+\log n).
```

For an edge $`e\in E`$ consider its two sites, their partners in $M$ if present, and the partners of these latter sites in $`N_0`$ if present. This region uses at most three original switches. The following rule breaks the prescribed parity of $e$ at $v$ and keeps all needed rows protected.

- Give the endpoints of $e$ values violating its prescription. Set each neighbor in $M$ to obey its $M$ sign. Preserve the parity on any further $`N_0`$ edge touched, by setting its remaining endpoint.
- There is one possible collision. The two neighbors can themselves form a second $`N_0`$ edge. In this four-cycle use the values already set, allowing the second edge to break too.
- The only edges whose protection can be lost are $e$ and possibly that second edge. Every active row containing one of them is protected by $M$, since it is outside the exclusions. In a triple the protecting $M$ edge has to meet the broken edge. All such $M$ edges have just been imposed, including in the four-cycle. The statement includes a region ending at a site with no $M$ partner.

This comparison must be paid over the original count $W$. A single point $v$ can cost too many dimensions. For any subset $`J\subseteq E`$, freeze in $A$ the core literals occurring in rows containing the potentially broken pairs of the regions for $J$, to their values at $v$. There is at most one core literal in each such row. This costs at most $`2\Delta |J|`$ dimensions. All the freezes are consistent because they use the **same** $v$. At every resulting core point repeat the construction on those disjoint regions. Use the parity prescriptions of the current core point for the broken and preserved $`N_0`$ distinctions, keeping the chosen $M$ signs from $v$. Activations requiring compensation are unchanged. Elsewhere use arbitrary original switches. This gives at least $`2^{D-(2\Delta+3)|J|}`$ solutions. Different $J$ give disjoint sets, since the finished word determines its core and exactly which edges of $E$ disobey their prescription. Hence
```math
           W\ \ge\ 2^D (1+2^{-(2\Delta+3)})^{|E|}.                 \qquad (3)
```
No independence of the core activation events was used. By (2), $`|E|=O(\log n)`$. Also $`|M\setminus N_0|=O(\log n)`$. Each extra edge protects at least one distinct row. That row either touches an original pin or is protected by an $`N_0`$ edge absent from $M$, with which it shares a vertex. Charge at most two such extra edges to each absent edge. In particular $M$ and $N$ differ in only logarithmically many unsigned edges.

At **every** $`w\in B`$, the surviving common edges can now take the signs from $N$ at $w$, losing at most $`\Delta|N\setminus M|`$ additional rows. This supplies the hypothesis on $K$ for the public search. It is essential here to drop the signs learned at $v$. We have proved the guarantee for the matching learned at **any** one point in $A$.

## Hitting, verification and price

In an affine chart on $`d'`$ bits, to hit every nonempty affine restriction of codimension at most $b$, take a binary field of size $`Q\ge d'2^b`$ with degree rounded up to a power of two. Use all pairs $`x,y`$ in that field and bits $`\langle x^j,y\rangle`$ for $`0\le j\lt d'`$ in a fixed binary basis. For zero dimension or zero budget take one point. This is [Alon, Goldreich, Håstad and Peralta, Construction 3 and Proposition 3](https://www.cs.tau.ac.il/~nogaa/PDFS/kwise1.pdf#page=7) with zero allowed for $x$. Any nontrivial parity has bias at most $`(d'-1)/Q`$ by the root bound after averaging over $y$. The character expansion of the indicator of a nonempty affine restriction has absolute coefficient sum one, with constant at least $`2^{-b}`$. Therefore every such restriction is hit. Explicit construction, including the field, costs polynomial time at $`b=O(\log n)`$.

Use such a list in $V$ to hit $A$, and the second list of step 3 inside each retained leaf. All budgets are fixed computable multiples of $`\lceil\log_2 n\rceil`$ for fixed $`\Delta,C`$. For example, first take $k$ from the switch loss and $`K=k`$ to compute the budgets defining $A$, then (2) and (3) give the second matching allowance. One can use a factor of $`50`$ for each of the degree-two neighborhood bounds. Larger budgets are harmless. No tests of (1), or named exceptional sites, are inputs. Branch factors are constant and assignments at the leaves cost only polynomial time. Keep clocks also on NO and out-of-promise inputs. No certificate for membership in the promise is needed.

Let $a$ be the fraction of all source solutions in the largest returned family. By (1) this is at least $`n^{-O(1)}`$. Apply [the singleton calculation and the paid sign conversion](using-the-number-of-free-bits-to-orient-public-clause-signs.md#the-actual-signed-answer) to this flat. In detail, use elimination at the supplied rows, return the public masked label of a verified intersection point, and use a fresh fair bit on failure. At width $`\lceil\log_2 W\rceil+1`$, the probability of a singleton from the family is at least $`a/8`$ by pairwise independence. Account for the actual width mass and divide by the upper bound on forcing. The conditional signed average is at least $`a/288`$. This uses all masks, both trial signs and the original histories, including possible dead ones. In contrast, fixing a core point of the pure example below loses a fraction exponential in $d$, hence gives exponentially small conditional verified mass by the bucket first moment and the large-mean forcing bound.

Compute the data, verification and success flag reversibly with the entire scratch work paid. Phase by the bit, using the coin on failure, and apply the exact reverse, including coin preparation. The clean entry is zero on failure and the actual sign on verified success. To restrict how the affine data register is touched, use [equations (1) and (2) of the controlled reflection construction](the-cost-of-using-only-clause-reflections-at-the-supplied-hash.md) on this ordinary preparation and its inverse. This pays the single thermal slope $`\ln(n)/n`$, logarithmic extra preparation workspace, controls, basis and final verification, with additive precision below the promised polynomial. At bounded occurrence the conditional average in this model is $`\Omega(a\ln^2(n)/n)`$. There is no supplied initial bias or relative phase.

## Controls and boundary

In each cell take two core copies $`c,c'`$ equal to $`u+v`$ by two complete ternary parity packets. At $`c=0`$ protect equality of $`x,y`$ by two clauses using $c$. At $`c'=1`$ demand inequality by two other clauses using $`c'`$. No full packet appears on this free pair. On 40 scrambled cells the reader found all 120 dimensions from the 480 signed triples on 240 sites, with 40 varying gains. The unconditioned [pair switch chart](constructing-source-flats.md) cannot satisfy even one of the ternary parity packets identically, since its simultaneous switch reversal changes every ternary parity. Fixing the sampled core loses 80 dimensions. This simple positive control is independently easy by Gaussian elimination after detecting equalities. The proof permits logarithmic defects, incomplete implications and an arbitrary dense hidden set of core assignments.

A different cell switches between $`x=y`$ and $`y=z`$ as the core bit changes. Each slice has a perfect one-edge cover and the full count equals $`2^{d+f-1}=16`$. But the graph
```math
                  y=x+c(x+z), \qquad c=c'=u+v
```
is nonlinear on the four independent inputs. A satisfying affine subspace projects injectively to those inputs. Full dimension would force an affine graph. Thus the best dimension is three, attained by fixing $c$. Projection to each cell gives the same upper bound additively even with arbitrary correlations between cells. A polynomial list of wholly valid affine families fixed before the hash therefore loses exponentially. This tests the strategy when the pair identities may change. It says nothing adverse about an adaptive solver or a general signed quantum reader.

The [replay](../experiments/learning_a_hidden_pairing_before_the_public_hash.py) tests 6,082 local alternatives on signed paths and cycles including length four. It checks scrambled formulas with conflicts, a partially assigned pair, a length-two unit chain and a contradiction. In a ten-name trap two core pairs of equal bits are independent. One forces both free bits to one. The other switches a single request between two rows of the same requested sign. One row rejects those free bits, the other accepts. Testing the first representative of each leaf alone misses all eight solutions. The second hitting set restores four. On each of two seven-variable defective inputs the recovered flat contains eight of fourteen words. Forty complete physical trials on activations of 2,447 variables and 9,012 clauses include dead, forced hit, forced miss, and mixed cases with and without a hit. The phase and full inverse on the answer registers are checked separately. The 31-bit hitting test visits 65,536 points, with minimum occupancy 7,424 on the tested codimension-three fibers.

[Lean 4.19](../lean/ReleasingHiddenPairs.lean) checks `ReleasingHiddenPairs.gain` for the compatible affine request step and `ReleasingHiddenPairs.separated` for (3) from the per-subset families and their identifying marks. Both passed at trust zero with the three standard axioms. The propagation, local construction, coverage bounds and circuit reduction are handwritten. In comparison with other matching arguments, [Szeider, Generalizations of Matched CNF Formulas, Lemma 2](https://ac.tuwien.ac.at/files/pub/Szeider05.pdf#page=6) assigns disjoint sets of variable representatives to groups of clauses by the incidence graph. This does not impose the signed switch laws, release core coordinates or bound the relative solution count. Grant ordinary weighted matching and the earlier fixed-pair objective. The additional steps here are releasing near-covers and paying for matching disagreements by (3). Searches also included pairing strategies in rank-three positional games and sampled affine restrictions. No first-priority claim.
