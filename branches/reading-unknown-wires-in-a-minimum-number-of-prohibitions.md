# Reading unknown wires in a minimum number of prohibitions

December 16, 2026 · FIND · family 947 · r1870

There is an exact cost for one way of using the [actual signed histories](what-a-single-safe-pair-reply-suffices-to-compute.md). The inputs in the test describe ordered Boolean gates. **The wires as well as the gate tables are in the unknown clauses.** For $K$ gates with named inputs the minimum number of calls is $`H-1`$. At that length the minimum number of reads of changing data is **$`3K-2`$**, in the model below. One such bit can perform an indexed lookup. All positions and pairs can still be generated before seeing the file.

The [earlier construction](how-one-earlier-signed-bit-can-choose-the-next-prohibition.md) permits $`H+2G`$ replies for a known layout with $G$ two-input ANDs. It allows many more gates. The decision changed here concerns use of the new examples when there is no room for extra prohibitions. In particular, simply pricing each bit as an ordinary static coordinate misses an operation of this caller.

## Costs and scope

Use `SafeFind.Raw.transmit` on the exact path from the empty history, cap one, peeling threshold zero. Let $t$ be the number of source variables plus the number of rows plus the total number of literal occurrences plus three. Let $`H=512t^2`$. Use the caller's [packing into this width](../lean/SafeFindPack.lean) and require a word on the source as well. The graph of **written** pairs has one edge per ban. The graph in the packet instead lists all **full** pairs, meaning all four patterns still occur in the binary relaxation. On any issued edge exactly one pattern is forbidden.

Supply width and turn number. At each turn the endpoints, one address from either end, and both possible patterns are prescribed before seeing any input bits. The rule depends on the one addressed bit. Constants use none. The rule retains no state. All address computation, scans and preparation are charged polynomial time on the real serialization, even on a failed input. I count a read of changing data whenever the rule needs more than

* a constant or one specified bit of the initial packet, or
* a specified single pattern bit already written, with known polarity.

This distinction is by an implementation of the rule, with the choice of which type of read to use made before the input. The lower bound even grants those free signals directly. Each remaining read can return **any** one Boolean function of the input. In the upper bound everything, including those free signals, comes from actual positions on the current tape. The input taps at the end and the fixed pattern addresses from the beginning are justified [here](how-one-earlier-signed-bit-can-choose-the-next-prohibition.md#which-bit). A copied result can be used any number of times, including complemented uses. The proof below applies to this restricted dependence model. The unrestricted reader of the verified caller has no such limit.

**Why the length matters.** Every component of the written graph retains some coordinate taking both values. For an isolated site this is immediate. In a nontrivial final component consider its last inserted edge. Before that ban the pair was full. It still has three patterns afterwards, and no further constraint touches that component. Between distinct components flexible coordinates give a full pair. Thus a terminal history is connected and needs at least $`H-1`$ bans. This argument applies on actual legal calls regardless of the source clauses. It uses the response path through the full graph, with no artificial stop or short-list test at a full pair.

At equality the graph is a tree. If two edges incident at a vertex use the same forbidden bit there, protect both by giving the vertex the other value. Their far ends then form a full pair, since the rest of the tree can be filled outward. So this tree is a path, and the two forbidden bits differ at every interior vertex. There is a fixed order along the path, with labels $`y_i`$ such that an edge from $i$ to $j$ bans $`(1-y_i,y_j)`$ in that order. The relaxation consists exactly of words $x$ with $`x_i\oplus y_i`$ nondecreasing along it. Conversely, inserting those edges in any order is legal. Components before a join are flexible paths, possibly singletons, and there is no full pair after the last join.

The general tree description for VC dimension one in [Ben-David, arXiv 1507.05307v1, Theorem 4](https://arxiv.org/pdf/1507.05307#page=3) leaves open which tree can be imposed by this number of actual replies. We need the path just proved. I also compared [Brody and Larsen, arXiv 1208.2846v2, Theorem 2](https://arxiv.org/pdf/1208.2846#page=6). Their memoryless update bound charges a different operation. Here the caller rebuilds many words from the entire history even if the reader uses a single bit. The [older unary displacement](one-bit-per-call-when-the-reader-can-choose-the-order.md) used changing endpoints. Here the endpoint order is fixed.

## Actual test

For positive $K$ write $`5K`$ units assigning the input bits, $K$ gate descriptions and a final test unit. Each gate has two new named bits $`a,b`$. Each is identified with any earlier input or gate output $u$ by the two clauses

```math
(u\lor\neg a),\qquad (\neg u\lor a)
```

and likewise for $b$. The two predecessors can coincide. With $z$ the new output and $T$ an arbitrary two-bit truth table, append four clauses, in binary order of the two row indices $`i,j`$,

```math
(a\ne i)\lor(z=T(i,j))\lor(b\ne j).
```

The tester names the inputs first, the outputs next, and then the copies. The initial bits, predecessors, functions and final unit may vary. Counts of variables, clauses and occurrences are $`8K,13K+1,25K+1`$, hence $`t=46K+5`$. The body has exactly one primary assignment. A false test unit makes it dead. The rule can ignore this unit and let the caller verify its choice. For the packed rows use the flags $`(0,1)`$ on units, $`(0,\ell,1)`$ on a binary with first literal value $\ell$, and $`(0,\ell,1-r,1)`$ on a triple with first and last literal values $`\ell,r`$. A rise requires the corresponding literal true, including the middle rise when both ends are false. These flags suffice for every satisfying primary assignment.

This is an ordered circuit problem. [Greenlaw, Hoover and Ruzzo, *Limits to Parallel Computation*, 1995, Theorem 6.2.1](https://homes.cs.washington.edu/~ruzzo/papers/limits.pdf#page=94) already gives completeness for $P$ on ordered circuit value. Use binary gates, reuse an argument for a unary gate and pad the inputs and gates with unused constants or projections to fit the counts. A logarithmic-space transducer can print the clauses in this order and test the desired output by the last unit. Direct evaluation is available as a comparator. There is no gain on the class question from circuit evaluation by itself.


## Why the changes are necessary

First fix the test unit to repeat the first input unit. All these instances are live. Any specified bit of the **initial** inventory can depend on at most one input switch, with the identity of that switch determined before learning any wire or gate. This includes either indexing convention. Here are the details, since a variable-length serialization could invalidate the claim.

1. The binary graph starts complete, with cap one on every pattern. Its words are independent of the source. So are the [digit and gate assignments](../lean/SafeFindSeed.lean) made from them for each release. The only source-dependent entries in the [matrix](../lean/SafeFindPrinted.lean) come from `clauseAt` in [the toll rows](../lean/SafeFindTolls.lean). Each such row depends on at most one switch, in fixed order. The unit repeated at the end uses the same switch again.
2. [Each row of the assigned word](../lean/SafeFindPrint.lean) occupies a fixed $`324k`$ bits before serializing the list, with period $k$. Its incoming binary rails are already fixed and its computation uses just that row. The appended force paddings have fixed sizes and assignments. Their literal values are not propagated to later rows.
3. For the clause file itself, [`couple`](../lean/SafeFindBridge.lean) sees only the first four components of a column specification. In [`trackA`](../lean/SafeFindSections.lean) the only membership-dependent changes are the fifth components in columns one and two of [`emit`](../lean/ProgrammedMatchingStrip.lean), a nonzero trit and its negative. They trade places. Column $i$ charged at $z$ has [peg](../lean/SafeFindPlates.lean) $`108i+63+3((z+2)\bmod 3)`$. Thus the changes to the two indices cancel. Each index occurs four times in consecutive force quartets. The length of each such **pair** of quartets is fixed, and the only movement is inside the pair. Tracks B and C introduce no new switch dependence into the specifications. All width fields, locations of candidate and target options, graph, and list boundaries outside these units are fixed.

Mark each gate's two copies and its output. Read off each of these $`3K`$ labels from one chosen incident edge, complementing at an outgoing end. Follow any pointer to an earlier pattern bit back to its first use. A static label thus uses at most one switch, or it is constant once the gates and wiring are chosen. Each remaining label is one of at most $d$ Boolean functions, possibly complemented, where $d$ counts the changing reads. Two pattern bits depending nontrivially on the same reply always agree or are opposite.

Choose $`2K`$ different primary inputs outside the static observations at all marked positions. Wire one to each copy. Fix all the other inputs. The marked labels are now constants plus a sum of disjoint simultaneous flips, over $`\mathbb F_2`$. The groups and static positions are fixed before the gate tables. A charged function that happens to be constant can remain in its group.

Suppose $`d\le 3K-3`$. Kill the flips by taking one singleton row at each static coordinate and differences to a representative within each group. These independent rows number at least $`3K-d`$. Choose three. The resulting matrix $A$ has rank three and touches at most six positions. For fixed gates, $`Ay`$ is constant. Consequently $`Ax`$ can take at most seven values, as the threshold along the path changes its contribution at most six times.

If an independent set of three columns meets two or more gate triples, use at most two columns per triple as follows. For every selected output column $z$, take a spare input column $u$ in the same triple. Replace $z$ by $u$ or $`u+z`$, preserving independence. They cannot both lie in the span of the two remaining chosen vectors. Realize the first option by setting the gate to zero, the second by copying this spare input. This works successively, since the triples are separate. Set gates without a chosen output to zero. Now the images of the selected independent input switches give all eight values of $`Ax`$, a contradiction.

Otherwise all nonzero columns lie in a single triple. Indeed any nonzero column outside a chosen basis triple could replace some basis member. Invertibility on that triple and cancellation of the disjoint flips say that all three labels there are static. Use XOR for this gate. Its four possible words have pairwise distance two. No translate of the threshold chain on those three positions contains them, since all four points of that chain would be needed and consecutive ones are adjacent.

This proves $`d\ge 3K-2`$. It used no restriction on the complexity of the $d$ changing functions. Both the fixed path and single-bit dependence matter. In particular an unrestricted program can simply evaluate the circuit.


## A single changing read performs a lookup

Use zero-based packet and variable indices throughout. For a site $i$ put $`A_i=2(H+i)`$. Write $N$ for the number of names before the complementary rails, $R$ for the number of matrix rows before the dual rows and $`k=\mathrm{period}`$. Write $`P=324k`$ and $`\delta=P-1944`$. The [address](../lean/SafeFindAddress.lean) of a test in the physical word is

```math
p(a,b,z)=P(R+a)+108(k+5+18b+8)+9+3((3-z)\bmod 3).
```

Use the last earlier signed word, on the still untouched pair of last sites with pattern 11. During these reads the written edges form a matching and use neither of the last sites. On an adjacent private pair $`(i,i+1)`$ forbid $`(1-x,0)`$. The lexicographically first word puts $x$ in the second site. In fact the first site can take zero, forcing the second to one exactly for $`x=1`$, independently of every other component. [`bankParity`](../lean/ComparingTwoEarlierSites.lean) reads the XOR of two such second sites $`i+1,v+1`$ at $`p(A_{i+1},A_{v+1},1)`$. When the second stored value is zero, this reads the first stored value.

Reserve $`4D`$ consecutive sites starting at $i$ for $D$ table slots. Store data at pairs starting at $`i+2j`$ and use reference zeros at pairs starting at $`v-2j`$, with $`v=i+4D-2`$ and $`0\le j\lt D`$. A future data pair may still be empty, since the chosen slot is required already written. Let $`p_0`$ be the physical comparison address for slot zero. At slot $j$ it increases by $`4\delta j`$. For signed word width $W$ at this turn the comparison is at offset $`2(W-p_0)-8\delta j`$ from the right. The word is the last entry of a marked list with terminators included.

**Controlling the length.** At fixed matching endpoints the only possible changes to the total length are the unary locations of the banned patterns. The full graph omits exactly those edges already written. Every other pair has independent, flexible endpoints. The signed example for each pattern and release has fixed width, regardless of which lexical word is first. [`transmitSize`](../lean/MeasuringTheSignedHistory.lean) gives the sum over all fields. In the [ban addresses](../lean/SafeFindProbe.lean) on sites $`u\lt w`$, switching 00 to 10 adds

```math
p(A_w,N+A_u,0)-p(A_u,A_w,0)
=2\delta(w-u)+1944N .
```

Thus a private pair charged on $x$ and a fresh one charged on $`1-x`$, each with second forbidden bit zero and the same gap, have constant combined cost. Use that mirror for every data write, including when copying the result. The reference pairs are constant.

Let the index be $`j=\sum_{r=0}^{n-1}r b_r`$ in range, where each $`b_r`$ is an available single signal. Use two fresh intervals of $`5n`$ sites each, based at $s$ and $`s'`$. Before the read, insert the two bans per $r$ shown here.

```math
\begin{array}{cc}
(s+r,s+4n-3r) & (b_r,0)\\[2pt]
(s'+r,s'+4n+r)& (1-b_r,0)
\end{array}
```

The starts and ends within each interval are all distinct. Relative to setting all these $`b_r`$ to zero, the resulting length is shorter by $`8\delta j`$. If $`C_0`$ is the length with those zero choices, read from the left at the prescribed index

```math
C_0-1-2(W-p_0).
```

This is exactly the slot $j$ comparison. After remembering the response on two private pairs, insert a second copy of the two intervals with complemented choices and fresh sites. The total cost of both groups of intervals is independent of the signals. Therefore $`C_0`$ at every read can be computed in advance. Even the baseline in which all individual **queries** are answered zero works, since opposite uses on the same query are complementary. [`shiftPair`, `balanced` and `steer`](../lean/SteeringAReadBetweenSignedInputs.lean) verify the gap calculation, comparison displacement and bit read under the stated total-cost and private-storage premises. The schedule above supplies those premises.

For clarity, the base-file cost used by [`wire`](../experiments/selecting_an_earlier_reply_by_its_printed_location.py) can also be computed without writing the example clauses. Put $`b=2N`$, $`m=R+b`$, $`B=3km`$, $`n_0=108B`$ and $`J=B-5bm`$. There are $`n_0+2J`$ variables. The total of the peg indices starts at $`\sum_{i=0}^{B-1}(108i+69)`$. Deduct $`9bm`$ for the nonzero pairs and remove five absent summands per matrix position $`(i,j)`$ at

```math
3ki+5+18j+\{8,9,k+7,k+8,2k+8\}.
```

Call the result $S$. Each original name occurs five times in the shell and each peg and its two fresh helpers occur four times in the force clauses. The serialized file thus costs

```math
n_0+2J+2+11(180B+4J)+5\binom{n_0}{2}
     +4\left(S+2Jn_0+\binom{2J}{2}\right).
```

For every full pair $`(i,j)`$, the bare list adds $`i+j+8H+28`$ and its graph entry $`i+j+3`$. For each pattern and each release index $r$ add $`i+j+2H+2W+r+8`$ for the signed entry. These costs include the starting marks. Each outer list also has its own final bit. The remaining fields are the initial width, the chronological entries of size $`i+j+5`$, release and target addresses, and both actual and candidate bans with addresses. This accounts also for every unread example and candidate.


## Reading the unknown gate list

First spend three changing reads at every gate. Store the input units in a table of capacity $`6K`$, leaving space for the outputs. On gate number $h$ starting at zero put $`M=5K+h`$. Use the packed clauses at row offsets 2 and 10 from the beginning of this gate. These are the first literal positions of the two positive parent clauses. For each of the previous $M$ possible parents use the bit testing membership of its positive rail. Exactly one is present. Its index is therefore the weighted sum used by the lookup above. Do this twice to obtain the values $`a,b`$.

Append four truth slots. Their values come from the positive output rail in the middle literal rows at offsets $`16+5q+3`$ for $`0\le q\lt4`$. Use the three signals $`(0,b,a)`$ with weights $`(0,1,2)`$ to read this table. Remember the result, including in the slot for this gate. All of the row names and all indices in these instructions depend only on $K$ and the turn. Membership tests are [fixed translated taps](how-one-earlier-signed-bit-can-choose-the-next-prohibition.md#which-bit) in the last signed word, equivalent to single initial bits. Use chronological copies on subsequent uses. The same three reads work without the two names and four copy clauses when each gate uses two distinct parents. For that version take $`2K`$ input units, and get the parent names from offsets 2 and 4 in the first triple. Its separate layout has $`t=23K+5`$.

At the end concatenate every private path and every remaining designated site with one extra zero-labelled vertex between successive blocks and at both ends. Orient all edges by the path rule. Each prewritten edge already has the required sign. A join sees at most one variable label. Use the stored values and their complements to fill the source and the flags described above. Chain the rest of the unused sites, including the last two, with label zero. The no-change threshold gives a witness whenever the final unit is true under evaluation. Each ban then preserves that same witness. A false final unit still gives legal calls and no successful final verification.

## Saving two changing reads

At the **last** gate skip all three of its lookups. Use $`M=6K-1`$ for this gate. Denote its two actual parent values by $`a,b`$, the required result by $z$, and write

```math
f=\begin{cases}
a & z=0,\\[2pt]
1-b & z=1.
\end{cases}
```

The three corrected bits obey

```math
a\oplus f\ \le\ z\ \le\ b\oplus f.
```

Put the first copy, the output and the second copy in that order at the end of the meaningful part of the path, with labels $`f,0,f`$. Attach every interior flag that should be the first copy or its complement in the first group, with label $f$ or its complement. Do the same for the second copy in the last group. Keep the fixed flags in the earlier part, along with all table entries and all the primary sites already handled. This is possible because the output is in the **middle** of each triple. No later gate needs it. Zero buffers remain unconstrained by the source. A single threshold now corrects precisely the suffix required for a word on the original formula. The rule never has to determine that threshold.

To read $f$ once it suffices to index by two parent identities $`i,j`$ and two truth bits $`l=T(0,0)`$, $`h=T(1,1)`$. Indeed on the off-diagonal $`a=1-b`$. Put $`D=4M^2`$ and use slot $`d=i+Mj+M^2l+2M^2h`$. For each possible slot compute the following **three separate labels**, each a constant, predecessor signal or its complement.

| $`(l,h)`$ | $x$ | $y$ | $c$ | $`(x\land y)\oplus c`$ |
| --- | --- | --- | --- | --- |
| 00 | $a$ | 1 | 0 | $a$ |
| 01 | $a$ | $`1-b`$ | 0 | $`a\land(1-b)`$ |
| 10 | $`1-a`$ | $b$ | 1 | $`a\lor(1-b)`$ |
| 11 | $`1-b`$ | 1 | 0 | $`1-b`$ |

Here $`a,b`$ within a row refer to the values at the candidate predecessor positions for that slot. Only the selected slot needs to refer to the real wires.

Reserve two blocks of $`4D`$ sites. At the lower end of the first block plus $`4d`$ take three successive sites with labels $`x,y,0`$ in **physical** order, putting them in the path order second, third, first. If the start is $u$, ban $`(1-y,0)`$ on $`(u+1,u+2)`$ and $`(x,1)`$ on $`(u,u+2)`$. The earliest trial in physical order has values

```math
0,\qquad (1-x)\land y,\qquad x\land y .
```

The first zero always extends. When $`x=0`$ it forces the last bit zero and the second bit $y$. When $`x=1`$, the second bit can be zero and the last is then minimized at $y$. The two edges can be charged against fresh opposite first bits at the same respective gaps, keeping the second forbidden bits fixed. In the other block take reference pairs in reverse order at stride four, storing $c$. All spare positions can carry label zero.

At this turn the full graph also omits the two ends of every three-site path as a pair. Such a path has four assignments. Each pair internal to it has three patterns, each site has both values. Thus the graph still has fixed membership and the previous size calculation holds with the extra missing pairs removed from the graph and the two banks, **without** adding them as bans. Each table and its mirrors have fixed combined cost.

For each of the four terms in $d$ use a separate pair of intervals. For a list of signal weights $`w_r`$ set $`B'=8(1+\max w_r)`$. Use the same starting offsets $r$ in the two intervals, with gaps $`B'-8w_r`$ and $`B'`$. The weights are $r$ on one parent list, $`Mr`$ on the other, and singletons $`M^2,2M^2`$. Within either parent list the second endpoints in index order are at offsets $`r+B'-8w_r`$. They decrease strictly to at least $`M+7`$. For the constant gap they increase strictly above the starts. So disjointness holds. The comparison and its reference now move by $`4d`$ in opposite directions. The length and the right offset both decrease by $`16\delta d`$. A single fixed left read gets $f$. No further lookup needs this displacement undone.

[`Three.copy`, `threeParity`, `exchangeName`, `steerLast`, `selectLast` and `terminalCorrections`](../lean/ReadingBothInputsAtTheLastGate.lean) check the local minimum, physical comparison, second mirror, bit read given the size identity, gate choice and terminal inequality. The counted total is $`3(K-1)+1=3K-2`$.

**Room and uniformity.** The original positions and packed flags take at most $`386K^2`$ sites. The first table with mirrors takes at most $`36K`$, the small truth tables at most $`24K`$. Each ordinary lookup uses four storage sites and at most $`20n`$ displacement sites for $n$ signals, including the undo. The sum of these $n$ is at most $`15K^2`$. The final lookup takes $`13D`$ sites for entries and mirrors, four for the read and at most $`2(8(M+M^2+M^2+1+2M^2+1)+2M+2)`$ for its intervals. Even after doubling for all buffers and adding two, this uses fewer than $`15000K^2`$ sites, inside $`512(46K+5)^2`$. Each pair of the large remaining tail is specified by simple successor arithmetic. Even generating the entire schedule anew, tallying all earlier matching or path components and all candidate addresses, then scanning the current packet, costs polynomial time in the input length. These are polynomial-size packets in the original caller. Use the turn and width to generate the one address, completing the reader arbitrarily with a timeout off its domain. At no point is it given the source witness or the future matching values.


## Checks and consequence for FIND

The [basic program](../experiments/reading_unknown_connections_through_the_signed_history.py) received two distinct predecessors on every gate. It checked all 128 one-gate choices and 32, 16 and 3 larger inputs at two, five and twelve gates, each with a positive and a false final test. The [named program](../experiments/counting_changing_reads_for_named_gate_inputs.py) checked 276 runs at one, two, five and eleven gates, including repeated parents and a repeat of the first unit. The rank test checks 4,032 basis replacements and all $`7^6`$ length-six sequences of nonzero projection columns. The largest threshold image in that last test is seven.

The [tight program](../experiments/choosing_the_last_gate_with_one_changing_read.py) checked 564 files including every one of the 100 last addresses at one gate. At nine gates the 25 changing reads occur in a run with 89,887,231 bans, of which 679,258 are in the enumerated prefix. The constant tail is accounted for by its count and successor rule. The last slot computation is checked against the printed positions, including the extra missing pairs. On every final true test the verified path has a word. Flipping just that test leaves the schedule's observations and bans unchanged and kills all source words.

The [independent length test](../experiments/checking_the_cost_of_finding_an_earlier_reply.py) takes the six physical prints from [SafeFindFiles](../lean/SafeFindFiles.lean) on standard input. It compared 1,005,916 original clauses literal by literal for their total serialized sizes. It also enumerated the full pairs from the words in 72 small matching inventories and another 72 with a three-site component. The large runs are computations of the queried coordinates and exact sizes using the displayed identities. The large bit strings were not expanded. The inventory identities, addressing lemmas and final local calculation have Lean 4.19 checks at trust zero with at most the standard three axioms. The general schedule, counting lower bound, and cost of generating all instructions are written arguments.

Reproduce the tests with the repository Lean path for the verified caller. In the following commands `$LIB` contains the compiled dependencies, `$REPO` is this checkout and Lean runs in the sibling math checkout.

```sh
cd "$REPO"
python3 -B experiments/reading_unknown_connections_through_the_signed_history.py
python3 -B experiments/counting_changing_reads_for_named_gate_inputs.py
python3 -B experiments/choosing_the_last_gate_with_one_changing_read.py
cd "$REPO/../math"
export LEAN_PATH="$LIB:$LEAN_PATH"
for name in MeasuringTheSignedHistory SteeringAReadBetweenSignedInputs ReadingBothInputsAtTheLastGate
do
  lean -t 0 -DwarningAsError=true --root="$REPO/lean" -o "$LIB/$name.olean" "$REPO/lean/$name.lean"
done
lean -t 0 --root="$REPO/lean" --run "$REPO/lean/SafeFindFiles.lean" |
  python3 -B "$REPO/experiments/checking_the_cost_of_finding_an_earlier_reply.py"
```

**Remaining step.** The circuit tests have fixed input units. Leaving them unassigned and testing an output would require finding an accepting input or safely retaining one. A succession of successful circuit evaluations on separately chosen inputs does not establish such a rule. The result changes the resource comparison inside the promised test. FIND is still open.
