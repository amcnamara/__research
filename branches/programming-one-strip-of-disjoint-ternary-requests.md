# Programming one strip of disjoint ternary requests

December 15, 2026 · Family 947 · FIND · `r1854`

The [three visits](crossing-two-independent-readings-on-one-ternary-strip.md) left open what a list on a single strip can express. Here a swap of **two prescribed colours** writes one bit of a Boolean clause matrix. For fixed dimensions and row polarities, the graph, all edge maps, the base signed clauses and the positions of the requests stay fixed. One can use a fixed polarity pattern for every formula of a given size.

* There is a uniform polynomial reduction in both directions between finding one extension here and finding a SAT witness. It works even if the input to the reader is just an unordered proper three-literal CNF with arbitrary names and polarities.
* When the recovered rows have size at most two, the reader decides the branch and prints a complete original assignment in polynomial time. An extra list of the ternary measurements below is allowed. There is a separate [test of what happens at the next reading](when-one-more-request-restores-an-arbitrary-formula.md).
* This is a list extension result. No hardness is claimed for the unprescribed graph or for one prescription on it.

## Why try to write clauses

The [three-reading example](when-two-recorded-ternary-colours-force-a-third.md) has a forced third answer despite full rank-two affine images. I reproduced both signed trials, keeping `530, −551` or `−403, 123` and obtaining `−62` or `−315`. The [parallel copies](how-many-ternary-readings-can-cross-the-same-strip.md) need no branching search when cut into separate pieces. With [one separator changed](which-two-copied-ternary-choices-can-interact.md), every feasible input in that return test has a constant route. This includes the other possible sums. I reproduced its joint failure on `−1090, −3753` and `−1054, −3336`.

A second change defeats that rule. Use the four strips of length 35 from [the ordered replay](../experiments/when_two_separated_ternary_returns_cannot_stay_fixed.py) at `3b578ecc3`. Take ordinary and changed relations on the first two pairs, pin the remaining departures from position 14 onwards to zero and start at `0011`. Each state here writes two ordered pairs. The ordinary relation has 169 transitions, the changed one 394, obtained by trying all nine horizontal states between pieces. On the single change there are 17 closed zero-first-sum cases, all diagonal. With the change on strips zero and two, the unique return in the script's interface order is

```math
0011\ \longrightarrow\ 0002\ \longrightarrow\ 0221\space
\longrightarrow\ 0221\ \longrightarrow\ 0011 .
```

On 25,200 clauses with 128 earlier prescriptions the only live next literal is `−3189` or `6064`. Full ordered tables still solve this test. It led me to make the changes **programmable** in a single displaced return.

[Fiala's dissertation, Theorem 3.4](https://kam.mff.cuni.cz/~fiala/papers/dis.pdf#page=50) already gives NP-completeness for three-colour extension on bipartite graphs. I grant that result. Its graph encodes the instance. I needed the following fixed geometry, location set and swap operation. I have no priority determination for the resulting restriction.

## The printed graph

Start with $n$ squares. In one square the two departures index left vertices and the two arrivals index right vertices. Put in all four left-to-right edges. A colour at the left is transported unchanged except on the first internal edge, which adds one. One additional edge joins each departure to its designated arrival, using an explicitly specified permutation of the three colours. At every vertex all three incident colours must differ. All arrays use zero-based indices.

In arithmetic modulo three, write $x,y$ for incoming readings and $z,t$ for outgoing readings. The corresponding endpoint colours are $`x,y+1,z,t+2`$. Testing the three possibilities at the first internal edge gives a unique filling exactly for

```math
 x+y=z+t,\qquad x=y\quad\text{or}\quad z=t .
```

This is also the 15-entry table `STATES` in [the square solver](../experiments/finding_a_cover_by_one_ternary_equation_per_square.py). On external edges specify the map on readings, with these colour conversions at the ends.

Use the [three-site encoding](../experiments/rainbow_matchings_in_the_compact_sat_source.py). Each edge option has one rare literal and two majority literals. Three clauses on their scope forbid a true rare literal together with any nonempty subset of true majority literals. For each vertex and colour one clause asks for a rare literal among its three occurrences. At each edge, for every pair of options there is a clause consisting of majority literals of that pair touching both options. The last clause there uses one majority literal from each option. Thus there is at most one selected option per edge. The colour clauses on one side already require enough selections to saturate the edges. Every filling lifts by taking the two majority literals true at each unselected option and both false at each selected one. Other private choices are allowed.

This gives $`54n`$ names and $`90n`$ proper clauses. A prescribed colour is a signed rare literal. Append the four triples consisting of it and all sign choices on two fresh helpers. They exactly force that literal. Physical prescriptions below are on a matching in the cubic bipartite graph. Even when two positions touch the same square they use distinct vertices. The restriction on the input list is stronger than merely asking for a set of consistent options.

## One order and one displacement

Take $B$ Boolean columns and $m$ disjunctions, each of a single polarity $`s_i\in\{1,-1\}`$. Positive rows ask for some one among their enabled bits. Negative rows ask for some zero. Use

```math
 k=\min\{a\ge 18B+10:a\equiv 1\bmod 6m\},\qquad
 n=6mk,\qquad V_j=1+j(k+1)\pmod n.
```

Assume positive dimensions, adding dummy positions if necessary. From each site the long edge advances $`k+1`$ and the short edge advances $k$. The two horizontally adjacent rows of sites are $`V_j,V_j+k`$ in column $j$ of a cyclic strip of length $`n/2`$. Indeed $`\gcd(k+1,n)=2`$. The upper short departure $`Q_j`$ reaches the lower site $k$ columns later since $`k(k+1)\equiv2k\bmod n`$. Exchange the heads of $`Q_0,Q_2`$ and negate their readings in transit. Both are pinned zero, with zero shifts there. This leaves the same word equations. All other transports add their shift.

An offset triple $uvw$ puts shifts $u,v$ on the two arriving long edges and $w$ on the lower short departure entering the upper site. Given horizontal pair $`(i,j)`$, arriving short value $p$ and departing upper short value $q$, try the three choices of $I$. The criterion and output are

```math
\begin{aligned}
 b &= i+u+p-I,\quad J=j+v+b+w-q,\\[0pt]
 &(i+u=p\ \lor\ I=b)\ \land\ (j+v=b+w\ \lor\ J=q).
\end{aligned}
```

The new pair is $`(I,J)`$. Here $b$ is an actual lower short reading. Use $`A=(1,1)`$. The list `111 200 000 121` with both short values zero has precisely $`A\to A`$ as its relation. This is the determined cut in [the previous copy construction](how-many-ternary-readings-can-cross-the-same-strip.md). A further `111` touching $A$ on either side preserves it.

## Contents of a row

Use [the compiler](../experiments/programming_a_single_ternary_strip_by_matching_requests.py) at `1311d3094`. One row consists of three successive runs of length $k$. In row $i$ and Boolean column $j$ put $`a=3ki+5+18j`$ and $`s=s_i`$. All unnamed upper short departures are fixed zero. For enabled status $e$ let $`c=1`$ when $e$ equals the truth of $`s=1`$, otherwise $`c=2`$. The only writes of instance data are $`Q_{a+1}=c`$ and $`Q_{a+2}=-c`$.

| Start | Offsets | Lower inputs | Upper outputs |
|---|---|---|---|
| $a$ | `000 002 112` | $`(0,0,0)`$ | $`(0,c,-c)`$ |
| $`a+8`$ | `000 000 000 001` | $`(-r,0,0,0)`$ | $`(r+1,r,0,0)`$ |
| $`a+2k+6`$ | `000 000 101 010` | $`(0,t,t,0)`$ | $`(0,0,-t,0)`$ |

Fill every positive gap between the listed pieces and the middle run's active interval by the determined cut and then as many `111` columns as needed. Every such gap has length at least four, including the gap across the cyclic origin. For example the first gap is five and the middle interval starts after four positions within its run. Hence each piece in the table has horizontal ends $A$. The first one works for either program value. In the next two, the displayed unknown nonzero readings are **forced to have the indicated form**. One checks this by varying the three unspecified short values independently through all 27 possibilities in each piece and retaining the endpoint pair $`A,A`$. The second piece receives the previous row's final return. Its two free outputs have shifts $`-1,s`$ respectively. All other upper short shifts are zero.

Write $`[x]=(-sx,sx)`$, with $`x=1`$ for false and $`x=2`$ for true. At $`3ki+k+4`$ put `010` for positive polarity or `100` for negative. This takes $A$ to $`[1]`$. Follow by $B$ consecutive tests. Exit by `101` for positive or `011` for negative, requiring $`[2]`$ to reach $A$.

The test at $`a+k`$ uses the following offsets, multiplying each digit by $`-s`$ modulo three.

```text
000 002 010 120 000 000 120 000 000 002 020 000 110 010 120 000 000 120
```

Its first three lower values are $`0,c,-c`$. The four at offsets seven through ten have lower values $`0,r,r+s,0`$ and upper values $`t,t,0,0`$. All remaining short values are zero. These are exactly the arrivals and departures from the table by the displacement. The full transition from $`[x]`$ is as follows.

* Every exit requires $`t=r`$. It then permits $`[1]`$.
* It also permits $`[2]`$ exactly if $`x=2`$ or the entry is enabled and $`r-1`$ satisfies this literal.

For reproducibility, start with a singleton set containing the stated input. At each listed column enumerate $I$, apply the preceding criterion and replace the set by the union of output pairs. This is the finite calculation in `local` and [ProgrammedMatchingStrip.allExits](../lean/ProgrammedMatchingStrip.lean). All 32 combinations are covered including disagreement. No assumption about a diagonal or a selected route is used.

Consequently $`r-1`$ stays unchanged through every row and the return. A true flag may drop. Once a test with a true literal is passed, one may instead keep the flag true to the end. Conversely a final true flag requires such a literal. Thus **the set of decoded Boolean vectors is exactly the solution set of the rows**. Given one such vector, fill the five free upper short values per entry by the table and solve the remaining cyclic problem on the nine horizontal states. This constructs and checks a full word. A satisfying physical word determines the vector by the returns.

## A literal displaying the sum of two bits

Use two rails per Boolean source variable, the positive bit followed eventually by its complement. Add one positive and one negative row on each such pair to force complementarity. Use positive rows on the corresponding rails for the source clauses. For a fixed source size the number of rows and the polarity list are now independent of the formula. This gives the reduction, with $`O(m(B+m))`$ squares. The reader can also prescribe a bit by its final return, which has value $`2-\text{bit}`$.

In a positive complement row let the first enabled bit be $u$. At any intervening disabled bit $v$ the flag on both sides must be $`[1+u]`$. If $`u=1`$, dropping would fail at the end. If $`u=0`$, nothing could yet raise it. At offset eight of this test, **every** legal path has

```math
                    1-b=u+v\pmod 3 .
```

All four path multiplicities in lexicographic order are `1,1,1,2` when the endpoints are fixed in this way. See [exactObservation](../lean/ProgrammedMatchingStrip.lean) and [the signed trials](../experiments/revealing_three_colours_between_complementary_matching_bits.py) at `fe14b0302`. The short link in question is an actual option with a signed one-bit indicator for each of the three results. The placement of the two rails lets all positive source columns precede all complements. Thus any two distinct positive columns can be used in increasing order. Several simultaneous probes in the same row work by the same flag argument.

## Reading the original clauses

The [reader](../experiments/recovering_the_clause_matrix_of_a_single_ternary_strip.py) at `d458a8546` takes the proper signed clauses alone. It uses the following checks.

1. A support occurring four times identifies a unit group. Check its common literal, four distinct rows and private helper degrees. Remove these groups, retaining their literals. The base has no such multiplicity. Its disjoint supports of multiplicity three identify the option cores. The outside signs and legal masks give the rare positions. The all-rare rows form a bipartite graph on rows joined by the options. It is connected in this construction since the internal permutation around each square cycles all three colours and the square graph is connected. Try both bipartitions.
2. The majority rows recover the three options of each edge. On each side, three pure rows have exactly the same incident edge identities. They are the three colours at a single vertex. This recovers the transported graph as in [the acquisition of overlapping squares](when-two-square-partitions-give-different-ternary-choices.md). Here even the contracted graph is simple. The two altered short steps are $`k+2(k+1)`$ and $`k-2(k+1)`$ at different tails. Neither creates a loop, parallel pair or opposite copy of an existing link. A competing four-cycle using any external link would have to alternate two external and two internal edges between the same two squares. Thus the square chart is unique on vertices.
3. Normalize the internal maps. The parity of the affine signs on cycles recovers possible pairs of reversed links by [the fundamental cycle test](../experiments/reading_a_ternary_arc_when_two_negative_links_cancel.py). The long edges form the two parity cycles. If a cut splits both cycles it costs at least four long edges. If it splits one it costs at least two long edges and twice the number of vertices on the side disjoint from the intact cycle, since the short edges change parity. Otherwise separating the two cycles costs all $n$ short edges. Therefore no cut has size two or less. No four-edge cut contains both reversed links, since these have disjoint endpoints. Switching cannot improve the pair or give a different minimum pair.
4. Rejoin their heads. The alternating tour now follows increments one or minus one every two steps, by the difference of the two advances. [The order test](../experiments/spanning_ternary_flows_on_a_single_circulant_tour.py) orients the tour by the two short forward distances and obtains $k$. Of the two reversed departures only one can precede the other by $`2(k+1)`$. It fixes the first column. With the original bipartition reversed this order would read $`Q_{2-j}`$ in place of $`Q_j`$. Its first run would see just isolated missing upper requests from the last run. The true first run has consecutive pairs of holes. Counting holes and checking all prescribed positions rejects the reverse interpretation. This argument concerns the programmed lists, the optional final-return bits and the intervening probes above. Arbitrary further raw tests are supplied separately.
5. In the resulting order the special internal edge adding one fixes the orientation of the colours. Only a translation at each square remains. In the first test of a row take the sum of shifts along long then short minus that along short then long, starting at the lower site of the test. Translations cancel. The two long shifts and the first middle shift are zero there, and the second middle shift is $`-2s=s`$. This recovers the sign of each row. Count half the first-run holes for $B$. Regenerate the maps, try the three translations at one root and propagate them. No nonzero global translation survives a reversal since the positive complement is connected. Check the recovered maps and every program position, then read the remaining measurements.

All steps are polynomial. For inputs outside the promise, a failed recognition or budget check can return `None`. A general implementation may reject malformed input at any failed invariant. For actual recognized rows, `False` denotes an empty branch. The generic bounded search explicitly charges $`2^b`$ for $b$ unfixed bits and declines over its cap. On binary rows use implications and strongly connected components. A probe on a sum of bits rules out particular assignments on just two bits. Add their binary exclusions, run that same solver and lift to the original verifier.

## Checks on the named positions

The direct closure test on three rows of signs `+,−,+` and three bits covers all 4,096 matrix and vector choices. It accepts 720. The [reader checks](../experiments/checking_matching_requests_without_the_construction_labels.py) place two positive pairs and all three negative pairs on three bits. Changing four pins moves the intersection of the positives from bit zero to bit two. The very same two literals on the first column exchange their status. At 245,700 base clauses and 1,290 requests the pairs were `121389,106379` and `−29426,143989`. After one further signed renaming they were `−79794,−116885` and `8882,−78295`. The earlier bounded horizontal bridge reader declined. The new solver returned the correct signed word, rejected the opposite trial and handled empty and unit rows.

At 150,464 clauses the two measured trits have joint image $`\{01,10,11,12,21,22\}`$. This follows already from $`u+v,u+w`$ as ordinary sums with $`v\lor w`$. All four nonzero linear directions up to scale have full image. The first zero forces the second one. All 18 joint decisions were tested with signed renaming and shuffled clauses.

The Lean check uses Lean 4.19.0 at trust zero, building `TwoIndependentStripReadings.lean` first. The reports for `boundary`, `allExits`, `physical`, `clause`, `between`, `exactObservation` and `probeIndex` use only `propext` and `Quot.sound`. They check the column laws, row induction, fixed flag implications, observation and index identity. Acquisition, whole-strip assembly, time bounds and end-to-end clause verification are separate mathematical and Python checks.
