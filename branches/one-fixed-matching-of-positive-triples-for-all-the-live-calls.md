# One fixed matching of positive triples for all the live calls

December 16. FIND, family 947, r1862. This narrows what a [safe prohibition](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md) must handle. It also changes the result of an actual choice on inputs where the [unprocessed affine test](../experiments/choosing_a_pair_without_finding_a_propagation_witness.py) yields no information.

## Sufficient operation

Take $H$ of the form $`18t^2`$, and let the decoded formula be the positive matching

```math
           (1,2,3),\ (4,5,6),\ \ldots,\ (H-2,H-1,H).
```

Each triple means the disjunction of its three bits. Use exactly the same canonical [signed program](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md#public-input-and-one-actual-signed-name), ordering, names and release requests at that size. All the varying input can consist of **the list of earlier prohibitions**, fewer than $`5H/2`$ of them. For a pair and two specified values, a prohibition excludes their simultaneous occurrence. The history alone defines the relaxed set. A true word must also meet the matching.

Retain any fixed polynomial-time schedules for the required number $`b\ge1`$ of earlier targets and the peeling threshold $`d\ge0`$, with $b$ polynomial and $`d=O(\log H)`$. A pair is full if all four settings occur in the relaxed set. Repeatedly peel vertices of degree at most $d$ from the full graph. Require the following just before the rule is used.

1. At least one eligible edge survives and every full edge survives. Every setting of every full edge has at least $b$ distinct relaxed words.
2. Each earlier prohibition was applied to an eligible pair. The **same bank bound** held on every full pair just before each such application.
3. There is at least one true word.

A uniform, polynomially clocked rule choosing **any** eligible pair and setting to exclude while preserving one true word on these inputs suffices for deterministic SAT search. No oracle to recognize the promises is used. In fact it suffices on the histories constructed below. Given the history, the canonical body, signed readings, earlier vectors and their physical lifts can be supplied in polynomial time as in the [previous caller](what-a-single-safe-pair-reply-suffices-to-compute.md). They are available even to a rule using their complete bit contents. A single uniform algorithm must cover all sizes. A table of advice for each matching is outside this claim.

The [new caller](../experiments/choosing_one_pair_on_a_fixed_matching_of_positive_triples.py) uses the operation multiple times. It constructs new histories on the **same** matching. They need not be prefixes of the output stream of one fixed run of the original caller. The premise about the rule covers the constructed inputs. A claim only about the rule's path on the matching from an empty history would have no such implication. The matching alone is trivial to satisfy by all ones.

This is a sufficiency result. The [actual reader](../experiments/reading_a_forced_pattern_from_the_history_alone.py) below handles a restricted case. A rule working at all these calls is missing. The mathematical reduction here has not been compiled into the earlier Lean machine. No quantum premise is used.

## Why the usual copy cycle fails, and a way to close it

I started with [Tovey, 1984, Theorem 2.1, page 86](https://cedric.cnam.fr/~bentzc/INITREC/Files/CB11.pdf#page=2). Implications around a cycle identify the occurrences of a variable. This is an excellent SAT conversion, but the pair for its last link has already lost a setting by transitivity. The history cannot close that cycle. Giving away the reduced SAT instance would also bypass the need to handle replies at arbitrary interior copies. I use the [earlier open-chain idea](when-permuting-every-site-cannot-repair-one-pair.md), with different treatment of the endpoints and the guard bits.

Use a signed monotone path for each remaining logical bit. Its entries are distinct actual sites, some complemented. Write the entries in their path orientation as

```math
                  x_1\le x_2\le\cdots\le x_L .
```

The history supplies these implications. The physical orientation at the first position is positive and at the last is negative. Put **one positive matching triple** on the two corresponding sites and a bit forced zero by the history. In path orientation this reads $`x_1\lor\neg x_L\lor 0`$. Now every true word has the same value throughout the path, whereas the relaxation still permits a step from zero to one.

For a logical prohibition across two paths, apply it to the **last** position on either path where the excluded value is one, and the **first** where it is zero. This means the extreme of the whole path, chosen by the value. For instance the logical exclusion $`(0,1)`$ uses the first of the first path and the last of the second, with signs translated back to actual bits.

Any value seen anywhere on a path occurs at its corresponding extreme. Consequently in every relaxed assignment, picking **any seen value on each path independently** gives a valid logical assignment. Conversely any relaxed logical assignment lifts by repetition. Two positions on the same path cannot be a full pair. For different paths fullness is exactly fullness of the logical pair. Thus no slack cut in the interior can offer a spurious reply. For true assignments, excluding a setting at **any** two selected copies has exactly the effect of excluding the translated logical pattern. The next invocation can implement this effect at the extremes.

## Logical search and the promises needed by the next call

Start with $n$ Boolean variables and $m$ ternary clauses, repeating a literal if necessary. Handle empty clauses separately. The usual polynomial conversion from arbitrary CNF using auxiliary variables preserves a witness on projection. Keep a logical binary CNF $A$, initially empty, separate from the original ternaries.

At each iteration examine the projections of the solutions of $A$ onto all single variables and all unordered pairs. Use binary implications and polynomial-delay prefix traversal up to $b$ words for each setting. If a nonempty setting has fewer than $b$ words, check them against the actual source. Return a verified witness if one appears. Otherwise add the binary or unit exclusion to $A$ and restart. This step includes **nonfull pairs and singletons**. It is a private operation on $A$. Its importance comes when reconstructing a public history.

An empty relaxed set permits rejection. If no pair is full, enumerate the at most $`n+1`$ remaining words and check each. This is the [terminal bound at peeling width zero](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md#size-of-the-terminal-list). Otherwise every feasible setting on one or two variables has at least $b$ words.

Remove constants and identify equal or complementary bits in $A$. They are read off from the same projections. With both bits flexible, a two-element projection is an equality or disequality. For the remaining $q$ representatives every pair has three or four settings. The representative assignment determines all old bits. Its attainable set is exactly given by its missing pair settings. Indeed substitution in $A$ still gives a binary system, and any tuple violating it violates one of those projections. Write a list of the missing settings, skipping one whenever the preceding list already excludes it. Before each retained exclusion its pair is full, since no other setting there can be lost even at the end.

Construct the public call below, with one path per representative. Interpret any valid reply on the representatives and add it to $A$ in their original names. Each update removes a previously present singleton or pair setting. There are at most $`2n+4\binom n2=2n^2`$ such updates in total, and a reply can be requested at most $`\binom n2`$ times because it always removes a full pair. The caller checks the reply's syntax, positions and translated fullness. A malformed reply, refusal or timeout can stop the attempt. Such a stop is inconclusive without the premise. Every actual output is checked. On a YES instance, short eliminations retain at least one word, and the hypothesis on replies plus the endpoint argument retains one at every public call. Thus every such history is also live at every prefix.

## The fixed matching and the spare bits

Use one matching triple for each of the $m$ input rows. An occurrence of a flexible literal is an interior path position, oriented so the corresponding physical site equals that literal on a constant path. An occurrence already fixed is a guard, prescribed its physical truth value. Use one closing triple per remaining path as above. Make every path have at least $`d+1`$ positions by appending any needed interior positions, each with a fresh matching triple whose other two sites are guards set to one. Take the other unused triples entirely as guards set to one. These orientations and roles are instructions to the caller building the list of bans. The public positive triples themselves never move.

Let

```math
                    k=2+\lceil\log_2 b\rceil.
```

Reserve $k$ otherwise unused guards for every retained interpath exclusion. Their designated pattern is that exclusion on the two extreme sites. The remaining guards, including all prescribed constants, use the pattern forbidden by the **first path link**. There is such a link since a call has at least two representatives. For a guard with prescribed value $c$ and designated pattern $`u=a,\ v=e`$, append two implications

```math
            g\ne c\ \Longrightarrow\ u=a,\qquad
            g\ne c\ \Longrightarrow\ v=e.
```

These are ordinary exclusions at two different pairs. A guard at its prescribed value does nothing. While the pattern occurs, the guard is free. Prohibiting the pattern forces the prescribed value.

Use this order.

1. Install all guard implications.
2. Install all the path links from first to last on each path.
3. Install the retained extreme exclusions in their logical order.

No pair is repeated. In the completed history every guard is fixed, so indeed the matching closes the paths and its remaining clauses check exactly the original input. A true word and a satisfying logical word correspond both ways.

### Why the bank is present throughout

At a call $`2^q\ge4b`$, by some full logical pair, the bank test and the injective projection to representatives. Each path has at least two positions.

**While adding the guard edges**, the main sites in the paths are independent. A feasible two-site prescription can impose conditions on at most four of those main sites, even if it uses two guards. Give other guards their prescribed values. This leaves at least $`2^{2q-4}\ge b`$ assignments. Each proposed edge is full because the guard has so far restricted at most the other member of its pattern. The main sites form a clique and that guard sees all but at most one main site. Since each path has length at least $`d+1`$, the edge survives peeling.

**During path formation**, two queried guards could meet four paths. If a queried guard deviates and uses an interpath pattern, that pattern still has its $k$ free guards. At most two are queried, leaving $`2^{k-2}\ge b`$ choices. In the remaining cases the only imposed guard pattern is the single designated path link. Starting from a feasible assignment keep at most two affected paths, take any constant independently on each other path, and put all unqueried guards at their prescribed values. This gives at least $`2^{q-2}\ge b`$ choices. Consecutive sites about to be linked lie in different path pieces. They are full, and all cross-path edges are full, ensuring eligibility.

**During the interpath exclusions**, pins on deviating guards again have the spare-bit bound. Otherwise ignore any pinned guards by keeping them at their prescribed values. For a feasible pattern at up to two main positions, try to extend the seen values to a final logical assignment. When the positions come from a full pair they are on distinct paths. With at most one main position we just have a singleton or empty condition. On success, there are at least $b$ extensions since the logical test included all feasible projections. Lift by constants. On failure some future extreme prohibition is violated in a present witness for the pattern. Otherwise the independent choice of seen values would yield the required logical extension. The $k$ guards on that future violation can still vary, proving the bound. Each next pair is full by the logical order and the path projection. The entire complete bipartite graph between the two paths survives peeling because each side has more than $d$ vertices.

In particular this construction keeps every prefix ready without assuming that an earlier caller was obliged to choose these setup edges. At the end every full edge survives by the same bipartite argument. The supply of $b$ Boolean witnesses produces the required earlier signed witnesses under each removed release by the [original lift](can-one-drop-one-of-four-fully-witnessed-pair-patterns.md#algorithm-and-cost-on-both-cases).

### Cost

It is enough to choose $H$ once with

```math
          H\ge 3\big(m+n(1+\max(0,d-1))\big)+ k\binom n2.
```

Use a multiple of eighteen of the form above. Fixed polynomial and logarithmic schedules as functions of $H$ admit such a size polynomial in the input length. For example try $`18\cdot4^j`$ in increasing order and check the inequality at each size, since the right side grows at most logarithmically in $H$ for fixed $n,m$. The public history has two entries per guard, fewer links than main sites, and at most $`H/k`$ interpath exclusions. Its length is below $`5H/2`$. Computing projections, collapsing coordinates, constructing the lists, preparing the public fields if requested, and testing the answers all have uniform polynomial cost. The Python implementation takes integer budgets and optionally a larger common size. As for the earlier caller, an external clock is required for a supplied subroutine that is not already total.

## The actual partial reader and a test of every possible answer

The matching is positive and disjoint, and the history uses each pair at most once. Taking the affine hull separately on each input scope yields **no equations**. A proper binary row forbids one of four patterns, and a proper ternary forbids one of eight. Both leave full affine span. I tested whether using the signs *before* this operation helps.

The [reader](../experiments/reading_a_forced_pattern_from_the_history_alone.py) receives just $H$ and the ordered list. It recovers the full graph and the eligible edges from binary implications. In the joint problem it adds shortened binary rows, folds equal and complementary names and removes forced literals. It takes the binary-field affine hull on each resulting scope, eliminates globally and feeds implied units and signed equalities back to the binary solver. Whenever an originally eligible pair loses a setting, it can forbid that setting. Otherwise, after closure it tries imposing a pair of values **before** collecting the affine equations, preferring sites occurring often in remaining ternaries. A contradiction suffices. It can also accept a verified witness. It can decline.

Each step uses only consequences of the actual matching and history. In the affine step, scope means a set of at most three underlying representatives, so a constant-size truth table suffices. A strict iteration adds a new binary row among polynomially many, and there are at most $`4\binom H2`$ final trials. The procedure is polynomial on these inputs. I compared it with raw equations and with all the unsigned history edges, signed degrees and full-pair counts together.

### The same count at every earlier setting

Take one path for each nonzero binary vector $a$ of length five, identified by the integer from 1 through 31 with its low bit first. Use the closing triples as before. Let $s$ be a five-bit message. In a true word the path value will be $`x_a=a\cdot s`$. Enforce the linear code by 26 equations. For each $a$ with at least two set bits, take the lowest set bit $e$ as a vector and require

```math
                    x_a=x_e+x_{a+e}\pmod2 .
```

Each equation uses four ternaries forbidding the wrong parity, placed on separate occurrences. Induction on bit count gives the code exactly.

Use paths 1 and 2 as controls. Their values give $`c(s)=s\bmod 4`$. Use four disjoint bases of the five-dimensional space, in order

```math
\begin{aligned}
 B_0&=(4,5,6,8,16), & B_1&=(7,9,10,11,17),\\[0pt]
 B_2&=(12,13,14,18,20), & B_3&=(15,19,21,22,23).
\end{aligned}
```

None of the twenty vectors is in the span of the controls. A program chooses messages $`p_j`$ for $`0\le j\le3`$. For each $`a\in B_j`$ give the matching one further positive triple. Two occurrences say that the controls differ from $j$ in the first or second bit, respectively. The third is a single middle occurrence of $a$, with its sign chosen to read

```math
                     m_a=1+x_a+a\cdot p_j\pmod2 .
```

The closing endpoints and the four occurrences per code equation leave exactly one middle slot. The sign is implemented by changing the adjacent path implications. No matching triple changes. The other guards point to the first link of path 1, which has no switch.

At control value $j$ the equations require $`s=p_j`$ since the five rows form a basis. Set $`p_{c(s)}=s`$, and choose any $`p_j`$ with $`c(p_j)\ne j`$ at every other index. This gives exactly one true target. All remaining guards are fixed. The bank bound for a fixed polynomial schedule at large sizes follows also by taking a square number of disjoint copies with enough independent paths for the chosen peeling threshold. With no interpath exclusions, the full graph is complete multipartite on the paths, so it suffices that the *outside* of each path exceeds the threshold. During construction each unmentioned path already has both constant assignments.

Across these programs the sequence of unordered pairs in the history is identical. The signed literal counts of the history at each site do not change. A middle occurrence has one positive and one negative occurrence in the two incident binary rows. Every relaxed path of length $L$ allows the $`L+1`$ positions for the cut. Its site $i$ in path order starting at one is one in $i$ cut choices before undoing the sign. At the middle position the count is exactly half, so changing its sign preserves both counts. The paths are independent. Therefore each setting of **every full pair** retains exactly the same number of earlier targets.

Yet the possible unique words realize all four settings there.

* For two ordinary positions use independence of distinct nonzero binary linear forms.
* For one middle occurrence in basis $`B_j`$ and an ordinary position of another path choose $s$ with the desired ordinary bit and $`c(s)\ne j`$. At most eight of sixteen choices were excluded. Choose $`p_j`$ with the required dot product to give the desired middle bit and with $`c(p_j)\ne j`$, by the same count.
* For two middle occurrences choose the true control value away from both indices. In different bases choose the two other messages independently. In one basis we must impose two dot products on the same other message. The solution space has dimension three and cannot all have control $j$. Otherwise the two independent linear forms would span both controls, contrary to the basis choices.

This defeats a rule relying only on the indicated summaries at this legal history. **The relaxed sets themselves can change.** It is separate from the [identical relaxed sets with changed clauses](which-clause-data-are-lost-even-with-all-signed-pair-counts.md). It does not say an observer of actual earlier words lacks their sign information.

The reader folds the closures, revealing the code. The twenty remaining triples each have full affine span on their own scope. No two share a scope and none shares one with a code equation because $a$ is outside the span of the controls. Thus all pairs of distinct paths remain free in the linear space. But imposing the two controls at any wrong index gives inconsistent equations on the five-bit message, so the pair trial finds a safe prohibition. There is no need to input the identities of the controls. The representatives are from distinct paths and hence eligible, and the scan includes them. This proof covers the repeated examples as well. It uses no per-input table of bases in the reader.

## Verification

[4cb18f1e9](https://github.com/amcnamara/__research/commit/4cb18f1e9d1fba327d438b658839915cd11fde9b) contains the caller, partial rule and two controls.

* [Prefix tests](../experiments/checking_every_prefix_of_a_fixed_positive_matching.py) checked all 777 setup steps of five decoded histories on 18, 72 and 162 sites. The two smallest used exhaustive truth tables as well as implication tables. Independently enumerated the final relaxed and true words on all five, and compared every eligible reply on every true lift. The last test had a fixed bit and merged names, four paths and one interpath exclusion. The first draft of the independent closure test read a stale pivot. Enumeration exposed it on sites 1 and 11 at 72. The test now uses the current residual at every pivot.
* All 16 right sides of the four independent equations on the four different three-subsets of four variables gave the correct target, at each bank size 1, 2 and 4. The reader handled 96, 40 and 16 requests respectively. The latter two used 36 and 32 further short exclusions in total. Invalid replies, refusal and loss of the unique target were also checked.
* [Middle sign tests](../experiments/testing_both_signs_at_the_middle_of_a_positive_matching.py) on 648 sites and 831 earlier bans use 128 different parameter samples covering all 32 messages. A simultaneous bitset check verified every one of the four settings attained among the unique words on each of 87,510 full edges. Every sample has 1,737,314,765,590,270,546,863,288,483,840,000 relaxed targets. On six direct runs at peeling threshold 20 the initial affine rank was zero. After folding, 31 representatives and rank 26 remained, and a trial at one-based positions 2 and 3 succeeded in each case. The four messages 0 through 3 give $`01,11,00,10`$ there.

[ClosingAPath](../lean/ClosingAPath.lean) at [2469b3185](https://github.com/amcnamara/__research/commit/2469b318543717bbed698c0d37ea3df85d6cbba1) checks the arbitrary seen-value choice (`choose`), exact projection (`project`), closure (`constant`) and preservation under any two queried positions (`survives`) for a general ordered layout in untwisted signs. `settle` and `reserve` check the forced final guard and the injection of arbitrary bit strings into unused guards of a live trigger. The layout construction, schedule bounds, combinatorial counts, search and examples are argued or tested here.

I ran each Python check with `python3 -B` from a clean archive and reproduced both logs byte for byte. Ruff passed. `lean +leanprover/lean4:v4.19.0 -t0 -DwarningAsError=true lean/ClosingAPath.lean` reproduced the axiom reports using at most `propext`, `Classical.choice` and `Quot.sound`. The controls ran on the actual decoded signed prohibitions. The much larger physical files were not instantiated. The transfer to their canonical orders uses the existing public generation and lift. The missing operation is still a deterministic rule preserving a true word for an arbitrary live list on the fixed matching.
