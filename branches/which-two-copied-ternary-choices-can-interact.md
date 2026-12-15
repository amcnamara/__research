# Which two copied ternary choices can interact?

**Changing four columns between two consecutive pairs excludes exactly $`(1,2)`$ from their first readings.** Each reading separately takes every value in $`\mathbb F_3`$. Even when we allow all possible return sums, this layout cannot force a nonconstant function of one first reading at the other. The remaining strips permit an exact test of the interaction.

[Signed reader](../experiments/closing_a_changed_boundary_between_two_ternary_pairs.py) · [Enumeration and lifted requests](../experiments/checking_two_ternary_pairs_with_just_the_middle_columns_changed.py) · [Lean checks](../lean/ChangedTernarySeparator.lean)

## Changing one strip

Use the [parallel matching construction](how-many-ternary-readings-can-cross-the-same-strip.md), including its displacement by one column. Take $`b\ge 2`$, $`L=7b`$, $`m\ge3`$ dividing $`L+1`$, $`n=2mL`$ and $`k=2L+1`$. On the positive rejoined chart the two rows of strip $r$ in column $j$ have indices

```math
i(r,j)=-1+(k-1)r+(k+1)j,\qquad i(r,j)+k\pmod n.
```

The top short departure $`q_{r,j}`$ enters the lower row in the next strip and next column. All matching offsets vanish. Cross and reverse the two heads at $`q_{0,0},q_{0,1}`$ on printing. In the rejoined coordinates these two trits sum to zero because the total offset is zero. In every seven-column group request zero on the last five top short departures. The two remaining matching trits, in order, form a pair.

In each column the digits $`(u,v,d)`$ give the shifts on the lower and upper horizontal arrivals and on the short link between them. For horizontal inputs $`(h,j')`$ before shifts, matching input $p$ and matching output $q$, try all three lower horizontal outputs $H$. The middle departure $w$ and upper horizontal output $J$ obey

```math
w=h+u+p-H,\qquad J=j'+v+w+d-q.
```

Keep exactly those trials satisfying

```math
(h+u=p\ \lor\ H=w)\ \land\ (j'+v=w+d\ \lor\ J=q).
```

Write pairs as strings of two digits. The ordinary group is

```text
200 211 201    111 200 000 121
```

The last four columns have zero matching inputs and outputs. Their only horizontal transition is $`11\to11`$. The first three columns take matching inputs $`(0,a_1,a_2)`$ and outputs $`(b'_1,b'_2,0)`$. Between horizontal ends $`11,11`$ their relation on matching pairs is $R$, with $`R^2=R`$, as [computed before](how-many-ternary-readings-can-cross-the-same-strip.md#a-matching-with-independent-pairs). Every step of $R$ preserves the sum of the pair.

Choose a group $i$ with $`0\le i\le b-2`$. Only on strip two, replace its last four columns by a word of total offset zero. We observe the two first trits

```math
x=q_{1,7i},\qquad y=q_{1,7i+7}.
```

The exceptional strip receives pairs $`a,c`$ from strip one and sends $`b',d'`$ to the next strip. They can return through all other strips exactly when

```math
R(b',a),\qquad R(d',c).
```

Indeed the four-column ends on every other strip separate the positions, and the positive power $`R^{m-1}`$ equals $R$. If $`i=0`$ require also $`a_1+a_2=0`$. Preservation of the sum gives exactly the reversal condition anywhere on this return path. If $`i\ne 0`$, neither observed pair has any prescribed sum. The untouched groups can independently use $`00`$.

## Which exits survive the return?

Both three-column pieces have total offset zero. Summing their conservation equations and using the return relations forces the horizontal states next to the changed columns to have sum two. Write $`s(z)=(z,2-z)`$. The left piece goes from $`11`$ to $`s(z)`$. The right goes from $`s(t)`$ to $`11`$. Let $M$ be the relation of the four changed columns on $`(z,t)`$ when their matching values are zero.

Evaluate the column rule three times on each side, including the return test. The right side always has $`d'=c`$. On the left the only possibilities with $`a\ne b'`$ are

```math
(a,b',z)=(02,11,0),\qquad (22,10,2).
```

Each also allows $`b'=a`$ with the same $z$. Thus whenever an input extends, it can leave **both pairs unchanged**, even with the middle transition held fixed. In particular, if an admitted input determines the two output pairs uniquely, it determines the original pairs. This conclusion is for the two local pairs with the other returns free as specified above.

For the observed first readings, take the union over the free second trits on the diagonal. The table gives all possible $z$ on the left and $t$ on the right. Braces contain individual trits.

| First trit | Left with $`i=0`$ | Left with $`i\ne0`$ | Right |
| --- | --- | --- | --- |
| 0 | {1,2} | {0,1,2} | {0,1} |
| 1 | {1} | {1} | {1,2} |
| 2 | {0,1,2} | {0,1,2} | {1} |

Denote these left and right sets by $`A_x,B_y`$. The necessary and sufficient condition on a request is

```math
M\cap(A_x\times B_y)\ne\varnothing .
```

Necessity uses the unchanged alternatives. For sufficiency choose their witnessing second trits and take the constant diagonal returns on all other strips. Concatenate the horizontal paths at the specified ends and restore the square readings. This accounts for both return sums even far from the reversal sites.

Since $`A_1\subseteq A_0\subseteq A_2`$, any $y$ allowed with $`x=1`$ also works with each other $x$. Thus an exact function on all three inputs must be constant, for **any** middle relation on these states. In particular a permutation cannot be forced here. An unchanged four-column group allows $`(z,t)=(1,1)`$, available in every row on both sides, giving all nine joint choices.

## A single missing pair

Replace the four columns by

```text
010 200 111 111
```

The column rule gives

```math
M=\{(1,0),(1,2),(2,0),(2,1),(2,2)\}.
```

The intersection test fails exactly when $`(x,y)=(1,2)`$. With unrestricted sums, 45 choices of $`(a,c)`$ give 52 distinct tuples $`(a,b',c,d')`$. The only unequal exit uses $`(a,b')=(22,10)`$. With $`i=0`$ there are 17 tuples, all diagonal. These counts concern matching values. No assertion about the number of signed assignments is needed.

For a complete finite comparison, start with the identity on the three horizontal states of sum two and cumulative offset zero. For each column and each of its 27 possible shift triples compose with the full nine-state relation, update the total shift and add multiplicities for coincident results. Keep intermediate horizontal states of every sum. After four columns retain total shift zero. The $`27^4/3=177147`$ balanced words give 162 distinct relations. The table counts words giving every individual trit on both sides, by the number of joint choices.

| Position | 5 | 6 | 7 | 8 | 9 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $`i=0`$ | 366 | 216 | 1,230 | 622 | 27,002 |
| $`i\ne0`$ | 0 | 0 | 1,508 | 926 | 27,002 |

Hence in either setting exactly 2,434 words have full individual projections and a joint exclusion. This enumeration does not cover a change to the total charge at the reversals.

## Deciding the request from signed clauses

The [reader](../experiments/closing_a_changed_boundary_between_two_ternary_pairs.py) receives the original signed clauses and a list of requested literals. It uses the [matching reader](../experiments/retaining_a_matching_of_requested_ternary_colours.py) to obtain square coordinates, the positive order, offsets, two reversals and readings of distinct departures on one matching. The reader can decline when this recovery or a structural check fails. It receives no changes of coordinates, position of the altered columns, boundary states or designated high-degree segment.

Try the at most three settings of the two reversals satisfying their required sum and any requests there. Use [the earlier cuts](../experiments/reading_separate_ternary_choices_across_multiple_strips.py) at both ends of each determined four-column horizontal transition. An empty transition or conflicting determined values rule out that setting. For each intervening segment enumerate assignments of at most eight unassigned matching links and keep those admitting a horizontal path between the determined ends. On this construction the exceptional segment contains at most two neighbouring groups of three active columns and therefore at most eight free matching entries. All other groups retain the ordinary cuts. When both requested first trits enter the exceptional segment at most six entries remain free there.

Make one vertex per nonempty table with free entries. Join tables sharing a free link, recording all shared entries on the edge. Each such link has exactly two occurrences on different strips. With maximum degree two, match adjacent rows along each path or cycle, remembering the first row on a cycle and requiring agreement at the closing edge. If exactly one vertex has more than two neighbours, try each of its rows. Restrict every other table to agreement with that row, then remove assigned entries and any satisfied tables with no free entries. The remaining graph has maximum degree two. With more than one high-degree vertex, a missing cut or an exceeded cap the method can decline.

A global assignment projects to some tried row and a path of compatible rows in each residual component. Conversely a successful traversal agrees on every shared entry. Replaying the nine-state horizontal transitions reconstructs the remaining links. Undoing the rejoining and lifting the squares gives a word on the original variables. Thus the procedure is deterministic, accepts by a checked word, and excludes a request only after all applicable settings have been ruled out. For each recovered chart meeting these caps the extra work is linear in the number of cells. This bound uses at most $`3^8`$ trials of one exceptional table, independent of the number of strips. Total time on the [signed input model](when-every-shorter-list-of-ternary-readings-extends.md) is polynomial, including the inherited public recovery, checking the caps and final scoring.

The relevant comparison from cyclic trellises is [Forney, Spring 2005, §11.3.3, Theorem 11.1](https://ocw.mit.edu/courses/6-451-principles-of-digital-communication-ii-spring-2005/52c980d47cfedb6cd0614524b04a6e5f_chap11.pdf#page=9), which bounds a product of state sizes at a separating cut. Here the actual return relation decides which proposed pairs coexist. The [one-strip crossing](../experiments/checking_two_crossing_readings_on_a_ternary_strip.py) at `3c2679e49` uses the earlier determined ends with a different displacement. The nesting obstruction concerns only the displacement and returns above.

## Original requests and verification

Run `python3 -B experiments/checking_two_ternary_pairs_with_just_the_middle_columns_changed.py` from the repository root. Each row keeps the indicated number of zero requests. The named pair failing on the changed chart uses $`x=1,y=2`$. The final column changes only the second request to $`y=0`$, in seed order 37 then 38.

| Groups, strips, changed group | Clauses | Zeros | Excluded at 37 | Excluded at 38 | Live second literals |
| --- | ---: | ---: | --- | --- | --- |
| 2, 3, 0 | 7,560 | 30 | `-1090, -3753` | `-1054, -3336` | `3042, -1062` |
| 3, 11, 1 | 41,580 | 165 | `9097, 4449` | `-20843, 19379` | `16930, -10460` |
| 4, 29, 1 | 146,160 | 580 | `12521, -28208` | `-24420, -8289` | `-61410, 26605` |

On both smaller sizes the check covers all nine choices per seed. On the largest it covers $`(1,2),(1,0),(0,2)`$. All 36 hits in the 42 trials satisfy the original clauses with each request appended as four clauses. Changing the second literal back from zero to two costs the same lifted word exactly one clause. Restoring the ordinary four columns supplies words for all six exclusions with the identical literal names.

The earlier reader with at most two neighbours declines on all 18 trials of the smallest size even with six entries allowed. The [ordered strip reader](../experiments/joining_ternary_strips_across_unpinned_links.py) with cap four already decides those 18. At both larger sizes the earlier default and the ordered reader at four decline on the excluded pair. For each of three reversal settings the new reader sees a table with four neighbours and 45 rows. Of these, 17 pass the immediate neighbour tests and all 17 fail on the remaining paths. These are row counts during acquisition and completion, distinct from the counts of matching tuples above.

[ChangedSeparator](../lean/ChangedTernarySeparator.lean) proves the two return tests, nesting, common state, missing pair and constant-function consequence. The six declarations report only `propext` under Lean 4.19 at trust zero. To reproduce from `lean/` run

```sh
out=$(mktemp -d)
lean -t 0 -o "$out/JoiningTernaryStrips.olean" JoiningTernaryStrips.lean
LEAN_PATH="$out" lean -t 0 -o "$out/ParallelTernaryReadings.olean" ParallelTernaryReadings.lean
LEAN_PATH="$out" lean -t 0 ChangedTernarySeparator.lean
```

Running the Python checks from the `7cfa82214` archive separately verifies the enumeration and signed reconstruction. Its output matched both earlier runs byte for byte. The result concerns one interaction in a prescribed family. It gives no complexity classification for arbitrarily many interacting segments or unrestricted SAT.
