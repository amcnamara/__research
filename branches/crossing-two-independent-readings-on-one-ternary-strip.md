# Crossing two independent readings on one ternary strip

[Public solver](../experiments/reading_a_ternary_strip_through_horizontal_bridges.py) · [Signed tests](../experiments/checking_two_crossing_readings_on_a_ternary_strip.py) · [Lean calculations](../lean/TwoIndependentStripReadings.lean) · [Four-column comparison](../experiments/checking_unassisted_four_column_crossings.cpp)

**One horizontal bit can pass through an arbitrary number of independent vertical bits.** They travel on a single cyclic strip, with the same matching pins for every choice. At one intersection the horizontal state goes from $`(x,-x)`$ to $`(x-1,1-x)`$ and the vertical reading stays at $`-r`$, where $`x,r\in\{1,2\}`$. All four choices extend. There are no other exits for these inputs, even before connecting the last vertical wire. The fixed pins also exclude the two unused input symbols.

This is a routing result. The examples admit a polynomial witness algorithm by cutting horizontal bridges. The result leaves open both a general algorithm and hardness for arbitrary partially specified matchings.

## Column convention and prior tests

Grant the [two sections and ordered propagation](filling-many-holes-on-a-single-ternary-strip.md). After rejoining the two negative wires, each column has bottom and top sites, incoming ordered horizontal pair $`(i,j)`$, outgoing pair $`(I,J)`$, lower short arrival $p$ and upper short departure $q$. Three digits $`uvw`$ denote offsets on the two entering horizontal wires and the short internal wire. Over $`\mathbb F_3`$ take the internal departure $a$ and test

```math
\begin{aligned}
 a &= i+u+p-I,\qquad J=j+v+a+w-q,\\[0pt]
 &(i+u=p\ \lor\ I=a)\quad\land\quad(j+v=a+w\ \lor\ J=q).
\end{aligned}
```

Write $`[x]=(x,-x)`$ and $`A=(1,1)`$. The [determined ends on several strips](how-many-ternary-readings-can-cross-the-same-strip.md) supply an essential operation. The four columns $`111,\ 200,\ 000,\ 121`$ with both short values fixed at zero in each column have the single endpoint pair $`A\to A`$. Denote this list by $R$. This permits two visits of a matching signal to have known horizontal endpoints. We use a third visit with varying horizontal endpoints. The [comparison of two parallel pairs](../experiments/checking_two_ternary_pairs_with_just_the_middle_columns_changed.py) changes only the intervening columns between adjacent pairs on several strips. Its return does not give the displacement computed below. We use the determined ends from the earlier test.

[Fiala's dissertation, Theorem 3.4](https://kam.mff.cuni.cz/~fiala/papers/dis.pdf#page=50) establishes NP-completeness for extending an edge precolouring of a bipartite graph to three colours. That construction uses a graph built from the formula. It does not impose our circulant, two reversed links, ternary shifts or the locations allowed for the matching. The test here asks for one local operation under these constraints.

## The three visits

Number the four columns in a group from zero. Unmentioned lower arrivals and upper departures are zero. Distinguish the readings $`-r`$ and $`-t`$ on the two ends of the final return until its closure has been justified.

| Group | Offset triples | Nonzero or free positions |
|---|---|---|
| $U$ | $`000,\ 000,\ 000,\ 001`$ | $`p_0=-r,\ q_0=a,\ q_1=b`$ |
| $E$ | $`000,\ 000,\ 010,\ 000`$ | $`p_1=a-1,\ p_2=b-1,\ q_0=c,\ q_1=d`$ |
| $G$ | $`000,\ 000,\ 101,\ 010`$ | $`p_1=c,\ p_2=d,\ q_2=-t`$ |

In this table $`a,b,c,d`$ name matching values. Internal departures are eliminated separately at each column. Place $`U,G`$ between copies of $R$. The exact relations at horizontal endpoints $`A\to A`$ follow by trying the three lower horizontal outputs at each step.

```math
\begin{aligned}
 U &\iff r\ne0,\qquad (a,b)=(r+1,r),\\[0pt]
 G &\iff t\ne0,\qquad (c,d)=(t,t).
\end{aligned}
```

At $E$ the horizontal endpoints must be of sum zero. Conservation including the upper horizontal shift in the third column gives

```math
 r+(r-1)+1=2t,
```

so $`t=r`$. With this substitution, the following small table specifies *all* the exits of $E$ for the four permitted inputs before applying $G$. Each entry is $`(c,d,y)`$ where the outgoing horizontal state is $`[y]`$.

| $x$ | $r$ | All exits from $`[x]`$ | Exit allowed by $G$ |
|---|---|---|---|
| 1 | 1 | $`(0,2,0),(1,1,0)`$ | $`(1,1,0)`$ |
| 1 | 2 | $`(0,1,1),(1,0,0),(1,0,2),(2,2,0)`$ | $`(2,2,0)`$ |
| 2 | 1 | $`(0,2,0),(1,1,1),(2,0,2)`$ | $`(1,1,1)`$ |
| 2 | 2 | $`(0,1,1),(2,2,1)`$ | $`(2,2,1)`$ |

In particular every input admits the unwanted exit $`(0,-r,r-1)`$. Keeping the displayed central columns alone would give a false crossing claim. With the two other groups the exact result is $`t=r,\ y=x-1`$. Lean checks `extra` and `crossingOpen`, including the outputs on both intermediate matching wires. This checks both directions of the relation independently of the final connection.

### Why the extra groups matter

The C++ check exhausts bare four-column groups with sum-zero horizontal endpoints, two lower positions for an input pair and two upper positions for an output pair. The latter positions are a common integer translate of the former inside the four columns. All other lower and upper matching entries are zero. The two varying entries on either side are unrestricted trits. We ask if any two distinct input pairs and two distinct horizontal inputs have unique exits with separate injective maps to vertical and horizontal outputs. No restrictions are placed on exit codes in advance.

The check propagates a nine-bit set of horizontal states. Given a vertical input and a proposed first vertical output digit, the horizontal sum condition determines the second digit. For each of the three horizontal inputs record the unique exit, if there is one. For any two horizontal inputs retain those vertical inputs on which both exits are unique with the same vertical output and different horizontal outputs. Two such rows with identical ordered horizontal outputs and different vertical outputs would suffice. Across $`3^2+2^2+1^2=14`$ placements and $`27^4`$ offset words each, none of the 7,440,174 tables qualifies. This limited exhaustion allows arbitrary trit offsets on the free wires by relabelling their codes. It leaves other fixed matching values and other geometries outside its claim.

## Fitting all visits on the same cycle

Choose $`B\ge1`$ independent vertical bits. Take spacing $`D=24`$, or $`D=12`$ for the smaller case $`B=1`$. Use

```math
 k=DB+1,\qquad n=6k,\qquad L=3k .
```

Take short and long steps $`k,k+1`$ on the $n$ sites. Column $j$ has bottom $`1+(k+1)j`$ and top $k$ sites later modulo $n$. Since $`k\equiv1\pmod 6`$, the long step has greatest common divisor two with $n$, giving exactly one strip. Also $`k(k+1)\equiv2k\pmod n`$. Thus the top departure of column $j$ enters the bottom at $`j+k`$ modulo $L$.

For $`0\le i\lt B`$, set $`u_i=iD`$, $`e_i=u_i+k-1`$ and $`z_i=e_i+k-1`$. Start groups $`U,E,G`$ respectively at these positions. Leave the following five short departures unspecified for each $i$ and pin every other top departure to zero.

```math
 u_i,\quad u_i+1,\quad e_i,\quad e_i+1,\quad z_i+2.
```

The first two receive offset $`-1`$ on arrival. Every other matching offset is zero. The first pair therefore enters at $`e_i+1,e_i+2`$ with values $`r,r-1`$. The second pair enters at $`z_i+1,z_i+2`$. The last goes to $`z_i+2+k=u_i+3k`$, exactly the start of the original $U$ group. There is no identification of different vertical choices. The two reversed links in the print are the top short departures at columns four and six, with heads exchanged. Both are pinned to zero, as required by the gauge since the total offset sum is zero.

Here is the full specification of the horizontal links. Begin with copies of $R$ from column zero through the first $`L-3`$ columns, then replace the last eleven columns of the strip by $R$, three copies of the single column $`111`$, and $R$. Each padding column admits $`A\to A`$. Overwrite the designated four-column groups as above. Complete the middle part as follows.

* Immediately before the first $E$ place $`000,\ 002,\ 210,\ 020`$. Its only outputs from $A$ are $`[1],[2]`$.
* Immediately after the last $E$ place $`000,\ 000,\ 002,\ 021`$. The only inputs reaching $A$ are $`[0],[1]`$.
* Each gap between successive copies of $E$ consists of $`W(1)`$ followed by $`D/4-2`$ copies of $`W(0)`$. Here $`W(c)`$ uses $`(1+c,2-c,0),\ 000,\ 000,\ 120`$ with zero matching values. Its entire relation is $`[y]\to[y+c]`$.

All lengths fit. In particular the first and last middle lists above have an adjacent $R$ on the outer side even for spacing twelve. To check balance, the $`U,E,G`$ groups have total column offset $`1+1+3`$. Subtract two for the two matching shifts. The two end lists together have total offset $`7+5`$, and each $R$ or $W$ list also has total divisible by three. A common centre would require top minus bottom to be one at the first column of $R$ and zero at the second. The second column changes this difference by $`-2`$, incompatible with the required zero. Removing the top matching leaves two long circuits joined by the other short matching. Every cut in this remainder costs at least three, so switching cannot improve or tie the two reversed links except by a global sign.

Consequently a horizontal choice $x$ enters each intersection as $`[x]`$, leaves as $`[x-1]`$, and reaches the last list in its permitted domain. Each vertical choice can be made independently by the local equivalence, and the $R$ boundaries let these choices be concatenated. In the reverse direction the start forces $`x\ne0`$, each exit of $E$ has sum zero by the next list, and `crossingOpen` rules out every unintended intermediate pair. This proves exactly $`2^{B+1}`$ distinct choices of these exposed bits. It makes no assertion of uniqueness for unexposed readings or the Boolean lifts.

## Public reconstruction by horizontal bridges

The input to `read(C,J)` is the printed clause list and a nonempty list of distinct requested exterior literals. The reader checks the [public matching acquisition](when-every-shorter-list-of-ternary-readings-extends.md#a-table-after-retaining-the-matching), allowing extra long-link readings. No cut, offset list or active position is provided. The new part is an extension test after acquisition. Here is the sufficient condition that the test recognizes.

1. Try the at most three opposed assignments at the reversed links consistent with the requests and the recovered gauge. Work on the single strip with the given matching values. For any four columns with both matching ends known throughout, compute the horizontal endpoint relation. Reject a trial if such a relation is empty or if forced pairs conflict. As in the [several-strip solver](../experiments/reading_separate_ternary_choices_across_multiple_strips.py), a singleton relation fixes both boundary pairs. Require at least one fixed boundary to use this method.
2. Put one vertex at each column. Cut the horizontal cycle at every such boundary, keeping its forced state on both sides. Add an edge for each still unknown matching link, retaining parallel edges. Remove every **horizontal** edge that is a bridge of this graph. Keep its two ordered trits as a joint interface of nine states. An unknown matching link stays within a connected piece even if it too is a bridge.
3. The removed bridges form a forest on the resulting pieces. Require each piece to contain at most $h$ unknown matching links, with $`h=5`$ by default. In leaf-to-root order try each pair offered to the parent. Enumerate just the matching values internal to the piece. For each assignment the remaining horizontal paths are independent. Run the nine-state table along each path using forced boundaries, the proposed parent value, and the already computed child domains. Enforce each additional long request at its departure. If all paths pass, store a predecessor on every path and the chosen states for the children.
4. At each root ask for one success, then reconstruct in reverse order. A child interacts with the rest only at its own bridge, so its reported set is exact by induction. Once the internal matching values are fixed, the horizontal tests omit no other variable shared by two paths. This proves both soundness and completeness on the indicated pieces. A failed width or recognition test is a refusal, and an empty result is returned only when every possible assignment at the reversed pair was excluded.

At fixed $h$ this takes polynomial time on all inputs. After acquisition the tables require $`O(3^h L)`$ work and linear storage at fixed alphabet size, in addition to graph traversal and sorting. The dictionary implementation uses indexed states. It is deterministic and constructs a verified original word on every covered positive input.

For the crossing family, each $U$ and $G$ is separated from its neighbours by fixed boundaries of $R$. The middle strand has only the successive $E$ groups joined along it. All missing links at one $E$ return to the corresponding $`U,G`$ and nowhere else. Between consecutive intersections the horizontal links therefore become bridges unless already cut by other forced boundaries. Each residual piece sees at most the five links from one triple of groups. Further pins only delete edges or impose more restrictions. This argument survives reversing the recovered traversal, interchanging the two horizontal coordinates, or permuting the trits in each coordinate. It gives a direct bypass of any enumeration over all vertical strings. Standard [bounded-width transfer](which-ternary-response-cuts-compress-the-drawing.md) on this residual graph gives another such algorithm by carrying the at most five internal matching trits while scanning the paths of each piece.

## Actual clauses and checks

On 7,020 clauses and 34 matching pins, both sign layouts allow all four combinations. In the table select either literal in the horizontal column and either in the vertical column. The output literals in the last two columns follow the corresponding choices in order. The horizontal readings are on long links and are additional observations of the same fixed matching.

| Layout | Horizontal input | Vertical input | Horizontal output | First upper departure of the crossing |
|---|---|---|---|---|
| 37 | $`-2355,-1818`$ | $`3758,-3200`$ | $`3749,-3227`$ | $`-3140,2577`$ |
| 38 | $`-818,4207`$ | $`3825,-3522`$ | $`-408,-3487`$ | $`1771,-1941`$ |

The test tries all nine input pairs, including the unused symbols, per sign. It also rejects two wrong output requests for each of the eight valid trials across the two layouts. Every hit is checked on the initial clauses and after padding each literal by four further clauses. Before either input is requested, the earlier single-strip method and the several-strip reader decline. Once the vertical bit is supplied, direct enumeration of the four remaining matching trits gives a word, choosing horizontal input one in layout 37 and two in layout 38.

At 26,460 and 52,380 clauses, the tests keep respectively 137 and 271 short pins, leaving ten and twenty holes. The previous global cap eight declines, as does the [one-field test](filling-many-holes-on-a-single-ternary-strip.md#scattered-holes-with-ordered-states). The bridge procedure has at most five unknown matching values per piece. It lifts either initial horizontal choice, rejects a conflicting last reading and lifts the additional alternating vector of vertical choices on each sign. An initial chain generator wrote $`200`$ for the leading $`210`$ in $`W(1)`$. The offset balance assertion caught this before the chain checks. The table and replays use the corrected value.

Additional controls compare 100 perturbed cases to full matching enumeration, agreeing on 30 hits and 70 exclusions. Direct chart tests include all 64 choices at five intersections and 22 sampled choices at ten. The finite four-column comparison uses a separate C++17 program with assertions enabled. The Lean file builds with Lean 4.19.0 at trust zero. The local relations and `crossingOpen` use only `propext`. The index arithmetic also uses `Quot.sound`. The graph algorithm, enumeration and lift to the original clauses are checked separately from the Lean statements.

The independent choices here remain in distinct groups after cutting the horizontal bridges. A stronger routing result would have to preserve them when additional interactions destroy this decomposition.
