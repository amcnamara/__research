# Choosing the edge matches after reading two given words

December 14, 2026. Continue the [scaled quotient comparison](reading-a-coloring-through-independently-scaled-old-edge-quotients.md) at `33e93171`. Let the reader see the two words **before** choosing the edges. It can ask for the counterpart in the right chart of any edge in the left chart. Each answer is an unordered edge label. The true correspondence is fixed by one hidden graph isomorphism. Allow adaptive choices using earlier answers.

The worst-case price for an exact decision and a checked coloring on success is the following. Write $n$ for the order of the graph after adjoining the twelve-clique.

```math
\begin{aligned}
 C(12)&=4,\qquad C(13)=5,\qquad C(14)=5,\qquad C(15)=6,\\[0pt]
 r&=\lfloor 2(n-12)/3\rfloor,\qquad
 C(n)=\max\{r,4+\lceil r/2\rceil\}\qquad(n\ge16).
\end{aligned}
```

From $`n=24`$ on, the price is just $r$. The upper bound uses a **single batch** computed from the left word and the two vertex types. It outputs the coloring in the right chart. This comparison concerns the supplied pair. Finding a pair remains open.

## The reader

Grant the two scaled vertex charts in [the previous calculation](reading-a-coloring-through-independently-scaled-old-edge-quotients.md#build-a-chart-and-fix-the-scales) and check both free padding symbols. The left vertex value is a ternary color. Transporting that color is enough. On the right side the other value is already known. Check every edge for different paired colors, remove twelve universal vertices and directly verify the three-coloring.

Write $u$ for the number of universal vertices and $`w=n-u`$. The universal clique contains at most five vertices of each ternary color in any passing pair. At most $`15-u`$ different ternary colors may occur on the other vertices, since they can use none of the $u$ paired colors. Reject violations. Choose a most frequent ternary color in each nonempty type. It suffices to mark all exceptions to these choices. Every unmarked position can receive the common color of its type.

Suppose $`w\gt0`$. Let $h$ be the larger of one and the number of nonuniversal exceptions. For each such exception query one edge to a universal vertex. When there are none, query a single contact from an arbitrary nonuniversal vertex. The right chart identifies the universal endpoint, so both colors are transferred. Use these same $h$ requests to touch the universal exceptions, taking one from an odd remaining color class whenever possible. Once all universal exceptions are touched the remaining contacts may use any universal endpoint.

At least one contact has been used, so among the two remaining exceptional universal classes at most one has odd size. Query disjoint pairs of vertices of the same exceptional color. There is no need to identify which endpoint is which. For any last singleton query a contact with a nonuniversal vertex. With $j$ universal exceptions initially this costs

```math
 h+\lceil\max(0,j-h)/2\rceil.
```

For $`u=12,13`$ we have $`j\le8`$ and $`h\le\max(1,\lfloor 2w/3\rfloor)`$. For $`u=14`$ all nonuniversal vertices must have the same paired color, so $`h=1`$ and $`j\le9`$. These give the displayed budget. At orders 14 and 15 the noncomplete cases cost at most five. A larger universal clique with a nonempty remainder makes passage impossible.

For the complete graph pair same-color exceptions directly. Join any remaining singleton to a vertex of a previously queried pair. The images need no ordering because the common endpoint is identified by incidence. With exceptional class sizes $a$ and $b$ this costs $`\lceil a/2\rceil+\lceil b/2\rceil`$. The three class sizes lie in $`[0,5]`$ and sum to $n$. For the four possible complete orders the maxima are $`4,5,5,6`$, attained by $`(4,4,4),(5,5,3),(5,5,4),(5,5,5)`$ respectively.

## Lower bound after the words

For $`n\ge16`$ take the join of the twelve-clique and $`w=n-12`$ independent vertices. Put the twelve colors other than $`(0,0),(1,1),(2,2)`$ on the clique. Spread the latter three colors as evenly as possible on the independent vertices. All three occur. Consider the transcript on this passing pair. Reidentifying two untouched vertices within a type leaves every answer unchanged, even when the choices were adaptive. The calibrated data stay fixed by the transported restrictions of the previous proof.

Untouched independent vertices must all have the same color. Otherwise a transposition creates an off-diagonal pair already used on a universal vertex. Thus at least $r$ contacts are needed. The untouched universal vertices must share one ternary value or one quinary value. Indeed, if two differ in both entries, transposing their quinary identities creates a pair already used on a third vertex. A subset of a Cartesian product with every two points agreeing in some coordinate lies on one line. Take any two with different first coordinates. They share the second coordinate, and a third point differing there could not agree with both. Each ternary row on this clique has four entries and each quinary column at most three. Thus at least eight universal vertices must be touched.

If $t$ queries include $h$ contacts, they touch at most $`2t-h`$ universal vertices. Hence $`t\ge h\ge r`$ and $`2t\ge8+r`$, proving the claimed lower bound.

### The four complete orders

Use the preceding twelve cells for order 12. For 13, 14 and 15 take all cells of the first two ternary rows and respectively three, four and five cells of the last row, starting in column zero. A hidden matching of vertices gives a passing pair whenever each chosen cell occurs once. The observed left row sizes and right column sizes are fixed.

At order 12, any five untouched cells allow a failing exchange. If two differ in both coordinates, the only way both crossed cells can be absent from the grid is that the two cells are $`(i,j),(j,i)`$ with $`i\ne j`$ among the first three indices. A third cell cannot be another such partner of either, and to agree in a coordinate with both it would have to be a missing diagonal. Thus a safe set of five would have to lie on a line, which has size at most four. Three queries leave at least six untouched. For orders 13 through 15, any two cells differing in both entries permit a failing exchange because at least one of their rows is full. At most five cells may be untouched. This proves the lower bound of five for order 14.

At orders 13 and 15 the count alone permits four and five queries respectively. To achieve those costs all queried edges must be disjoint and all five untouched cells must make up one full row. Otherwise an exchange among untouched cells already works. To handle adaptivity keep a passing completion as follows. In each row reserve its diagonal cell. Until the first queried edge with endpoints in different ternary rows, answer same-row queries with two of the remaining nonreserved cells of that row. There are always enough while queries are disjoint, since each row size is odd. Use unused right vertices of the indicated quinary colors. The required counts are available because replies use distinct cells. A query touching a previously used vertex already leaves too many untouched, so in that event complete the bijection arbitrarily to a passing one.

There must be a cross-row query in a potentially optimal transcript. The two rows outside the untouched full row both have odd size. On the first cross-row query give the two reserved diagonal cells. Their quinary entries differ. Complete to a passing bijection by matching unused cells with the remaining vertices of each color. If all queries stay disjoint, exchanging just the endpoints of the cross-row reply preserves that unordered edge and every other reply. It creates a collision. If any endpoint is reused the earlier untouched-set bound applies. This proves the additional query is necessary in both cases.

The two completed identifications are admissible for the same input spaces and words. The argument is an exact worst-case transcript bound. It leaves procedures allowed to err separate.

## Replay

The [implementation](../experiments/matching_scaled_edge_quotients_after_the_words_arrive.py) and [checks](../experiments/check_matching_scaled_words_before_either_answer.py) at `75d076285` use the preceding signed old-column generator. Both odd-prime words are read back from the scaled data and every returned vertex value is compared to the hidden chart up to a global affine renaming in its field. The old graph coloring is checked on all its edges. These are projected data, with no raw-clause lift.

| Joined order | Universal vertices | Before the words | With the words |
| ---: | ---: | ---: | ---: |
| 12 | 12 | 8 | 4 |
| 13 | 13 | 8 | 5 |
| 14 | 14 | 9 | 5 |
| 15 | 15 | 10 | 6 |
| 16 | 12 | 9 | 5 |
| 19 | 12 | 10 | 6 |
| 24 | 12 | 11 | 8 |
| 28 | 12 | 15 | 10 |

In the last four rows the unaltered words pass, and a different true partner map creates a collision with the same question list. There are also three joins of order 17, including a five-vertex path. A clean archive passed 6,735 class-size checks through order 50 and 10,516 unmarked-subset checks on the small complete grids. [Lean](../lean/MatchingLabelsAfterTheOldWords.lean) at 4.19.0 trust zero verifies the Cartesian-product step, lower count from the incidence conditions, larger-order upper arithmetic and simplification beyond 23. The hidden-bijection game and the small-order adversary are proved above.
