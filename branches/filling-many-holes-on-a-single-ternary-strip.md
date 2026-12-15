# Filling many holes on a single ternary strip

[Two sections](../experiments/reading_two_sections_of_one_ternary_strip_together.py) · [Ordered tables](../experiments/propagating_the_ordered_states_of_a_ternary_strip.py) · [Tests](../experiments/checking_many_missing_matching_trits_on_one_cycle.py) · [Lean](../lean/PairedStripSections.lean)

Two polynomial cases extend the [matching reader](when-every-shorter-list-of-ternary-readings-extends.md#a-table-after-retaining-the-matching). In the first, an arbitrary subset of a long interval can stay unspecified. In the second, unknowns return at intervals around the entire strip, and the graph left after fixing the requests can still contain large grids. The second test uses **which ordered pair occurs** at each join. Replacing a pair by its sum can allow all three choices when only one extends.

In both cases the public `read(C,J)` in the ordered solver gets just the clauses and the requested original rare literals. It returns a full Boolean word, `False` for proved impossibility or `None` outside the tests. The guarantees are deterministic for recognized inputs. Acquisition uses the earlier polynomial traversal of square frames, the two reversals and the circulant order. All further tests take polynomial time even on refused inputs. The scope is a particular structured matching in that traversal. Arbitrary lists on this matching remain open.

## The common column

Rejoin the two negative wires $g,h$ and use the gauge of the [matching reader](when-every-shorter-list-of-ternary-readings-extends.md). A departure has an offset added on arrival. The two special departures sum to $`-S`$ for the recovered constant $S$. Each site conserves its two readings and requires either the arrivals or the departures to be equal. All arithmetic on readings is over $`\mathbb F_3`$.

Take $`n=2L`$, odd short step $k$ and long step $`k+1`$, with $`\gcd(n,k+1)=2`$. The short departures at one parity form the matching containing all requests and $g,h$. Pair each site of the opposite parity with its short successor, making a column with bottom and top sites. Step forward by $`k+1`$ to the next column. Index columns cyclically modulo $L$. The top short departures $`q_j`$ enter the bottom sites after a displacement $s$ given by

```math
 s \equiv k((k+1)/2)^{-1}\pmod L.
```

Indeed two short steps move by $`s(k+1)`$ modulo $n$. Use a nonzero representative $`1\le s\lt L`$. The entering value $`p_j`$ is $`q_{j-s}`$ plus its own offset.

At column offsets $`(u,v,d)`$, horizontal input $`(x,y)`$ and output $`(X,Y)`$, try each $X$ and determine the internal departure $b$ and upper output by

```math
 b=x+u+p-X,\qquad Y=y+v+b+d-q.
```

Test $`x+u=p`$ or $`X=b`$ and also $`y+v=b+d`$ or $`Y=q`$. With the matching fixed, these are the old nine-state relations. Each chosen transition recovers the associated site values and the signed lift then checks every requested bit.

Grant ordinary [transfer across bounded cuts](which-ternary-response-cuts-compress-the-drawing.md) throughout. The [group connectivity preprint of Brewer Castano, McDonald and Nurse, version 1, Theorem 2](https://arxiv.org/pdf/2306.04151v1#page=2) requires groups of order at least six, excluding seven, on 3-edge-connected, 2-unbalanced signed graphs. The present group has order three and the local disjunction is additional. The [several-strip comparison](when-the-total-between-ternary-strips-loses-a-request.md) exhibits an explicit failure of keeping only totals on two unassigned links per interface. It suggested testing what would be lost even on one cycle.

## Two sections with a common choice

Try the three pairs of special readings at $g,h$, respecting any requests there. Suppose the remaining holes can be rotated inside $`[0,w)`$ with $`w\le\min(s,L-s)`$. A largest cyclic gap finds a shortest such interval, including singleton and empty cases directly. This takes linear time by scanning a membership vector, or $`O(L\log L)`$ by the comparison sort in the code.

Read the two sections $`[0,s)`$ and $`[s,L)`$ simultaneously, padding the shorter on the right by identity transitions. At time $j$ with a hole, try a single trit for $`q_j`$. Use that same trit with its offset for $`p_{s+j}`$. These two positions exhaust its occurrences, and every other input to the two column tables is known. Use the ordered pair of horizontal states, with 81 possibilities.

For each starting pair $`(a,b)`$ demand the final pair $`(b,a)`$. This joins the end of the first section to the start of the second and closes the cycle. The invariant is exact by induction. After each step, a reachable pair means precisely two partial paths with the same choices at each previous omission. The next transition appends a common choice, and removing that last choice gives the converse. Keep one predecessor including the common trit per reachable pair. There are constantly many starts and transitions, hence linear time and space after finding the interval. The Lean theorems `synchronize` and `close` prove the common-list equivalence for arbitrary relations, with the offset applied inside the second relation.

### Two different answers on the same clauses

Use the [two separated defects](when-every-shorter-list-of-ternary-readings-extends.md#one-long-cycle), with odd $`m\ge3`$, even $`r\ge26`$ and

```math
 T=rm+1,\quad D=r+2,\quad L=2T,\quad s=T+D,\quad k=2m-1.
```

Keep $`q_{12}=2`$, leave $`q_5,q_6`$ as the opposed pair and ask for $`q_{10}`$. All the other matching values are zero except for the following holes. Each row is a separate experiment.

| Holes | Attainable at column ten |
|---|---|
| $`T-r+1\le j\lt T-3`$ | $2$ |
| $`j=14+3i`$, $`0\le i\lt h=\lfloor(T-D-14)/3\rfloor`$ | $`0,2`$ |

For the first row the two four-column relations around zero and $T$ still force horizontal sums zero and two. The last output of the first and the first input of the second have a difference of two. Each omitted wire has both its departure and arrival in the intervening segment, so cancels, as do the two opposed departures. The sum change is $`-q_{10}-2`$, forcing $`q_{10}=2`$.

Here are finite checks proving sufficiency and the second row at every length. Let $M$ be the ordinary column $`(1,2,0)`$ at $`p=q=0`$, and $`M(p,q)`$ its general relation. Multiply Boolean matrices in travel order. A repeated block in the two sections has matrix

```math
 R=\left(\bigvee_{a\in\mathbb F_3} M(0,a)\otimes M(a,0)\right)(M\otimes M)^2.
```

Direct enumeration in `exact` gives $`M^4=M^2`$ and $`R^7=R^5`$. Both $`R^5`$ and $`R^6`$ have 415 nonzero entries. Reduce $h$ to five or six with the same parity. The prefix of length 14 in each section is fixed for each of the nine trials of $`q_5,q_{10}`$. After the final repeated block the second section has $`T-D-14-3h`$ ordinary columns. The first has this many, then $D$ more ordinary columns, the two defects at $`T,T+1`$, and $`D-2`$ ordinary columns. The last two ordinary columns of the last block ensure a run of at least two even if the tail is empty. Thus changing the lengths after reducing $h$ preserves each Boolean product whenever the parities agree. This reduces to $`T=79,D=28`$ with five or six repetitions. At each base the crossed test gives exactly $`(q_{10},q_5)=(0,0),(2,0)`$. The separate direct product with every hole zero verifies the first row at $`q_{10}=2`$ and $`q_5=0`$. The same reduction of ordinary runs applies there.

## Scattered holes with ordered states

There is a second exact test when no short interval suffices. Suppose the length is divisible by four and at least twelve. Partition into groups of four consecutive columns, trying all four origins. Keep $g,h$ as separate variables with their two-field relation including any pins on them. For every group tabulate its two ordered horizontal endpoint states and the missing matching trits touching it, allowing at most two distinct such trits per group. Enumerate each trit only once in the group, even when both ends are present there.

Discard rows whose left or right horizontal state is absent on the adjacent side in the original tables. Stop with impossibility if a table is empty. The sufficient test is that **each field by itself determines the entire row** in every remaining table. In this test an ordered horizontal pair is one field with at most nine values. The same missing trit is one shared field wherever it occurs. Every participating row is an actual four-column path after existentially eliminating the internal states.

On a connected component of fields and tables, try each possible value of an initial field. Each table then has at most one row for an assigned incident value. Reject a trial on a missing row or conflicting implication. A consistent trial fills the entire component, so choices on distinct components are independent. Conversely a real solution supplies a trial reaching all its fields. At most nine trials per component suffice. The implementation takes the resulting matching and runs the original nine-state construction once to recover the full word. This is linear work and space on the indexed strip. Failure of the sufficient test is a refusal unless some other tested origin or method succeeds.

### A family with growing width after retaining the pins

Choose $`u\ge0`$ integral and put

```math
\begin{aligned}
 m&=48u+5,\qquad d=6u+6,\qquad B=md-(5m-1)/8,\\[0pt]
 L&=8B,\qquad n=16B,\qquad k=2m-1,\qquad s=8d-3.
\end{aligned}
```

Here $d$ is a displacement in blocks. $B$ is odd and divisible by three. Also $`m(8d-5)=8B-1`$, giving $`\gcd(m,L)=1`$ and $`ms\equiv k\pmod L`$. Use bottoms $`1+2mj`$ and tops $k$ sites later as before. All matching offsets vanish. Pin all matching departures to zero except

```math
 a_i=q_{8i+3},\qquad 0\le i\lt B .
```

Cross the heads of $`a_1,a_2`$ and reverse these links for the print. The rejoined relation is $`a_1+a_2=0`$. The lower arrival at the start of block $i$ is $`a_{i-d}`$. All indices on blocks wrap modulo $B$.

Write three digits for the three column offsets. The following four-column groups in order make block $i$.

| Group | Columns in order |
|---|---|
| $E$ | $`012,\ 221,\ 012,\ 100`$ |
| $`W(c_i)`$ | $`(1+c_i,2-c_i,0),\ 000,\ 000,\ 120`$ |

All offsets together sum to zero. To force the value $t$ at $`a_0`$, set $`c_i=t`$ for residues zero and two modulo three and zero for residue one. The unpinned structure has no common centre. At the last two columns of a group $W$, zero vertical shifts would require coincident readings within each column while the horizontal shifts between them differ. As in the [original construction](when-every-shorter-list-of-ternary-readings-extends.md#one-long-cycle), removing the matching leaves two long circuits joined by the other matching. Every cut there has at least three edges. This gives the unique minimum reversal pair up to common switching, and conservation alone allows arbitrary pins away from the reversed pair. In particular all short requests here really are on disjoint links.

Write $`[x]=(x,-x)`$. The exact relations are as follows.

* With all matching entries of the group fixed, $`W(c)`$ takes $`[x]`$ to $`[x+c]`$ and admits no other endpoints.
* Hence $E$ has both endpoints of sum zero. With lower input $p$ in its first column and upper output $q$ in its last, it takes $`[x]`$ to $`[y]`$ exactly for $`x=p=q`$ and $`y=-x`$.

The first statement results from shifting the inputs to the old zero-sum relation. Both are checked directly by `filter` and `ordered` in Lean and by independent matrices in `exact`. Thus the one round of deletion using adjacent groups suffices. For the $E$ groups it keeps exactly the indicated rows before further restrictions at a query. For the $W$ groups it can only remove rows, preserving the property. The reader needs no guessed order of the trits inside the horizontal states. Reversing both sections interchanges left and right and the two roles of the exposed links. Rotations and the local bijections of readings also preserve the test.

The complete system on the open values is therefore

```math
 a_{i-d}=a_i,\qquad a_{i+1}=-a_i+c_i,\qquad a_1+a_2=0.
```

The assignment equal to $t$ at indices divisible by three and zero elsewhere works. The difference of two assignments would alternate sign around an odd cycle, so is zero. Thus only $t$ extends at the tested position. If the ordered horizontal state at each join is projected to its sum, the middle equation is lost. All three choices in place of $t$ then pass, even with the correct vertical equalities and both reversed values zero. Keeping only the sum loses information on the same single strip.

The open links return $d$ blocks away. Even after the pins are fixed, contract each eight-column block to one site. In addition to successive blocks there is a link from $i$ to $`i+d`$ apart from the two crossed links and possibly the tested one. Use the distinct sites

```math
 \{\, b d+j : 1\le b\le d-1,\ 0\le j\lt d\,\}.
```

For $`u\ge1`$ we have $`B\ge d^2`$. These sites avoid all three exceptional departures. Consecutive positions within rows and corresponding positions in consecutive rows are joined. The remaining graph has a grid minor of growing order. The ordinary bounded-width explanation for the interval case therefore leaves a real residual test here. Once the partial bijections are recovered, propagation bypasses the width.

## Signed replays

Every acceptance below includes an actual verification against the old clauses and four additional clauses with fresh padding bits per requested literal. The signed tests give the procedure no ordering hints. For the two interval experiments the numbers of omitted trits exclude the two special free positions.

| Clauses | Consecutive | Spaced by three | Last choices at column ten in order, by sign layout |
|---|---|---|---|
| 28,440 | 22 | 12 | $`-16129,-4699,-5645`$ and $`-16161,13548,-8122`$ |
| 50,760 | 24 | 32 | $`-22603,11758,-18380`$ and $`-19967,-9668,-12155`$ |
| 75,960 | 26 | 55 | $`-21037,-31564,-315`$ and $`4576,-3637,-14519`$ |

At 38,880 clauses there are 189 prior requests with 27 open positions including the reversed links. The three choices at $`a_0`$ are $`1578,12490,1629`$ on one sign layout and $`22044,-14702,-15097`$ on the other. Only the $t$-indexed choice works, counting from zero. As $t$ varies the literal lists themselves stay the same. At $`t=1`$ the procedure also produces a word with the forced reading when the last request is omitted. Separate chart tests check all three forced values through 55,728 sites.

On the 28,440-clause trials with last reading two, the capped reader at eight and the previous special zero-list reader both decline. The same occurs on the successful middle choice at 38,880 with $`t=1`$. In a smaller comparison with exhaustive matching enumeration at four omissions, 120 successful and 95 empty decisions of the two-section solver all agree. It declines 55 further cases. This includes both possible relative lengths of the sections. An early test harness included two multiple-cycle parameter pairs, which failed its one-cycle assertion. They were replaced by single-cycle cases before the reported comparison.

The Lean 4.19.0 trust-zero checks of `synchronize` and `close` use no axioms. The finite relations, composition, subtraction and odd-cycle lemmas use at most `propext` and `Quot.sound`. The matrix powers, public acquisition and signed verification are computational checks separate from those declarations.

The general unresolved case permits many missing links in several widely separated runs with local tables that are far from partial bijections. These tests give no unrestricted complexity conclusion.
