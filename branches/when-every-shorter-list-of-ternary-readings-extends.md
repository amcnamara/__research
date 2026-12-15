# When almost every requested ternary colour matters

[Solver](../experiments/retaining_a_matching_of_requested_ternary_colours.py) · [Signed checks](../experiments/checking_the_last_colour_of_a_ternary_matching.py) · [Finite relations](../lean/CyclicTernaryStrip.lean)

The [two-colour extension](when-two-nearby-ternary-readings-have-eight-distinct-endpoints.md) with eight distinct endpoints does not extend to arbitrary lists. Here is a family with $n$ sites and $`n/2-2`$ prescribed wire colours forming a matching together with the two reversals.

* The list is impossible. Each pair of requested wires allows every pair of colours, even on one pattern of equalities. Conservation allows every assignment on the whole list.
* There are $`n/2-2r-2`$ individual requests whose deletion makes this list feasible. In each such case the remaining requests force one different colour at the deleted position. Hence **every sublist with fewer than that many entries extends**. We can take $`r=\Theta(\sqrt n)`$ with unbounded width of the original drawing.
* Given the chart, a nine-state cyclic table decides any colouring of this matching in linear time and constructs a word on success. The two reversals can be left free. Polynomially many patterns chosen in advance, even with sublinear Hamming changes, do not suffice to cover all successful lists on these same layouts.

In fact there are exactly two minimal forbidden subsets, each with $`n/2-2r-1`$ entries. A [second reader](../experiments/detecting_both_minimal_forbidden_ternary_lists.py) uses this characterization to decide every nonempty sublist of the displayed list on its recovered chart. For other targets the solver allows additional unspecified positions at a cost exponential in their number. This gives a witness algorithm on the stated inputs and no general SAT algorithm.

## A table after retaining the matching

Use the [affine rejoining convention](three-prescribed-ternary-values-without-a-common-centre.md#rejoin-with-offsets). After rejoining, each directed wire carries a departure value $Y$ in the ternary field. Add the offset of the wire on arrival. Each site satisfies

```math
 x+y=z+w,\qquad x=y\ \text{or}\ z=w
```

for its two arrivals and departures. Ordinary rejoining also shifts all values by a common amount. We work directly in the gauge $`Y_g+Y_h=-S`$ on the two reversed links $g,h$, where $S$ is the original offset sum. Thus the variables are the actual restored departures, up to the known local colour permutations. The offsets after rejoining sum to zero.

Take an even number $n$ of sites and steps $`k,k+1`$ with $k$ odd. Prescribe short departures of one parity, except possibly $g,h$ of that same parity and $d$ additional holes. Try the at most three possibilities for $g,h$ and the $`3^d`$ possibilities for the holes. The following works with arbitrary offsets. For each site $i$ of the other parity pair it with $`i+k`$ to form one column. The two long wires go to the next column, at $`i+k+1`$. Thus these columns decompose into cycles. The intervening short wire at $i$ is internal to the column. The two other short wires have known arrival $p$ below and known departure $q$ above.

Let $`(x,y)`$ be the long departures from the previous column, in order from bottom to top. Denote offsets entering the column on the two long wires and on the internal short wire by $`(u,v,d_0)`$. Try the three possible bottom horizontal outputs $X$. The middle departure $b$ and upper output $Y$ are determined by

```math
 b=x+u+p-X,\qquad Y=y+v+b+d_0-q .
```

Keep the transition $`(x,y)\to(X,Y)`$ exactly when both local disjunctions hold. In particular the horizontal sum changes by $`u+v+d_0+p-q`$. For each of nine initial states retain one predecessor per current state at each position. Demand the starting state again at the end, then trace backwards. All remaining constraints are checked once and the cycles have no free wire in common.

For each fixed cap this takes deterministic polynomial time on the [receiver's signed inputs](keeping-an-exterior-colour-while-choosing-a-second-one.md), including acquisition and lift. The extra table costs $`O(3^{d+1}n)`$ time and linear working space given the chart. The code accepts the clauses and named literals, finds the first applicable recovered chart, and returns a full original assignment or `False` when the exhaustive table excludes the list. It declines with `None` outside the recognition and cap tests. The signed acquisition uses the receiver without a common centre. The table itself works in either case.

This is ordinary transfer along small interfaces after fixing the matching. Grant the [physical width method](which-ternary-response-cuts-compress-the-drawing.md) on any small remaining component. The new point is the form and size of the obstruction on graphs initially of large width. [Brewer Castano, McDonald and Nurse, version 1, Theorem 2](https://arxiv.org/pdf/2306.04151v1#page=2) gives group connectivity on 3-edge-connected, 2-unbalanced signed graphs for abelian groups of order at least six except seven. That result cannot supply the ternary local disjunction or these prescribed values.

## One long cycle

Choose odd $`m\ge3`$ and even $`r\ge26`$. Put

```math
 T=rm+1,\qquad L=2T,\qquad n=2L,\qquad k=2m-1,\qquad D=r+2,\qquad s=T+D.
```

The columns have bottoms $`1+2mj`$ and tops $`1+2mj+k`$ modulo $n$, with $j$ modulo $L$. This lists each site once since $`\gcd(m,L)=1`$. Let $`q_j`$ be the short departure from the top of column $j$. It enters the bottom of column $`j+s`$, since $`ms\equiv2m-1\pmod L`$. All these short wires have zero offset. The two at $`5,6`$ are the reversals. Cross their heads and reverse their slopes in the print. In the rejoined coordinates we have $`p_j=q_{j-s}`$ and $`q_5+q_6=0`$.

Use ordinary columns $`M=(1,2,0)`$, written in order $`(u,v,d_0)`$. Make just these changes.

| Column | Offsets |
|---|---|
| $`0,1`$ | $`(0,0,0)`$ at both |
| $T$ | $`(0,0,2)`$ |
| $`T+1`$ | $`(0,0,1)`$ |

The offset sum is zero. A solution with all sites satisfying both equalities would be constant at each site and translate by each wire offset, impossible on an internal short wire with zero shift between two successive ordinary columns whose horizontal shifts differ. Thus the public test without a common centre applies.

With the whole matching removed we still have the two long circuits on the parity classes, joined by the opposite short matching. Every cut in this remainder has size at least three. A split circuit contributes at least two edges, and if exactly one circuit is split some opposite matching edge crosses too. Separating the circuits crosses all the opposite matching edges. Thus the original connected even graph has minimum cut at least four. The two reversals are the unique minimum up to a common switching sign, since changing their frame across a cut adds at least three positive edges. Also every prescription on the listed matching edges is consistent with conservation. Give $g,h$ any allowed values, then solve for the residual demands on a spanning tree of the connected remainder, since the total is zero.

The lower bound $`n\ge52k+40`$ holds. Every pair therefore has all nine outcomes by the earlier theorem. For growing width, take $`r=m+25`$. The grid of sites $`ik+j(k+1)`$ with $`0\le i,j\lt m`$ embeds without wrap by coprimality and the bound on $n$. At most two of its edges have been changed by crossing. A binary layout has a cut with between one third and two thirds of the grid vertices on one side, by following a heavy child. If at least a third of the rows are mixed we have that many grid edges crossing. Otherwise both a full and an empty row occur, so every column crosses. Losing two edges still leaves growing width. Holding $r$ fixed in this particular parametrization would not prove that claim.


## Exactly which single changes work

Request $`q_j=0`$ for all $`j\notin\{5,6\}`$. For a column with $`p=q=0`$, also use its offset triple to denote its relation on the nine states. Products of relations are written in travel order. Write $xy$ for the state $`(x,y)`$. Direct substitution in the column equations gives

```math
\begin{aligned}
 M(0,0,0)(0,0,0)M &:\quad 00\to00,\quad 12\to12,\quad 21\to21,\\[0pt]
 M(0,0,2)(0,0,1)M &:\quad \{02,20\}\ \to\ \{11,20\},\\[0pt]
 M^4&=M^2 .
\end{aligned}
```

The second row is the full rectangle. These three equalities are `zero`, `two` and `period` in the Lean file, checked at trust zero with Lean 4.19.0 using only propositional extensionality. The first four columns in this calculation straddle position zero. They force horizontal sum zero. The next four straddle $T$ and force sum two. Between the two groups all ordinary shifts have total zero. The two free departures occur consecutively on one side with sum zero, their arrivals consecutively on the other side with sum zero. Thus the two forced sums contradict conservation along either intervening arc.

With just one request $j$ removed, the following are the possibilities at that position.

| Position, excluding $`5,6`$ | Attainable values |
|---|---|
| $`0\le j\lt T-r`$ or $`j=2T-1`$ | $1$ only |
| $`T\lt j\lt 2T-r`$ | $2$ only |
| Remaining positions | None |

Here is a finite reduction proving the whole table. In the base case $`r=26,m=3`$ there are 158 columns. For each of 156 possible deletions and each of three replacements, try all three opposite values on $`q_5,q_6`$. Multiply the nine-state Boolean matrices and require a diagonal entry. In `direct` the code builds each matrix independently by trying all three internal readings for every input and output, then checks the rows of the table entry by entry. Each row accounts for 52 positions.

For the reduction write $`j=i+\epsilon T`$, $`0\le i\lt T`$, $`\epsilon\in\{0,1\}`$. In the two halves mark the fixed exceptional columns, including those touching the free trits. The within-half coordinates are among

```math
 0,1,5,6,D+5,D+6 .
```

The two moving columns are at $i$ and $`i+D\bmod T`$ in their respective halves. The second changes half by $`1+\lfloor(i+D)/T\rfloor`$ modulo two. Add anchors so as to record where either moving column passes a fixed one, a half boundary, or a table boundary. The full sorted list is

```math
 0,1,5,6,D+5,D+6,T-D,T-D+1,T-D+2,T-D+5,T-D+6,T-1,T .
```

Indeed subtracting $D$ modulo $T$ from the fixed coordinates gives only anchors again when applied to the six fixed exceptional coordinates. The extra term $`T-D+2=T-r`$ marks the deletion threshold. All consecutive anchor distances have the same parity as at the base. Each distance is identical to its base value or at least 17 at both sizes, by $`r\ge26,m\ge3`$.

Map $i$ to its corresponding anchor or into the corresponding open gap at the base. Preserve parity, copying its distance from any endpoint within two places, otherwise keeping both distances at least three. This is possible by the gap bounds. The order and coincidences of all tagged columns are preserved, including the half assignment. Each distance from a moving position to a fixed one in the same half is either preserved exactly through two or remains at least three with parity preserved. This follows for the shifted position by taking the preimage anchor. A preimage outside the half is harmless because then the position is at least three away, or the corresponding half boundary controls the distance. The two moving positions on the full cycle are $`T+D`$ and $`T-D`$ apart in the two directions, both large with fixed parity. Across a half boundary distances add, using that zero is always a fixed exceptional position in each half.

Consequently each intervening run of ordinary columns with both short values zero has unchanged length if it has fewer than two entries, and otherwise length at least two of unchanged parity. The relation is identical by $`M^4=M^2`$. This applies to each trial of the free trits and the replacement. It proves the table for every permitted $m,r$.

The first two rows give $`T-r-1`$ positions each. A feasible word after changing one of them meets every sublist avoiding that position. A sublist with fewer than $`2T-2r-2`$ entries necessarily avoids at least one. In particular the feasible witness for a small sublist can be obtained by choosing a single missing position from these rows and running the full table on that completion. For fixed $r$ this count is within a constant of the maximum possible matching size. For $`r=m+25`$ the loss is $`O(\sqrt n)`$.


## The two minimal forbidden subsets

Let $I$ be the positions in the first two rows of the deletion table. Every forbidden subset contains $I$. By shortening the local test, as suggested in the companion proof-degree comparison, the **only** minimal forbidden subsets are

```math
 I\cup\{T-1\},\qquad I\cup\{T\}.
```

Let $`F_j`$ denote the horizontal sum leaving column $j$. On columns $`-1,0,1`$ all lower and upper short readings are zero under $I$, so $`F_1=0`$. On $`T-1,T,T+1`$ the lower three are zero and so is the last upper one. The other two upper values $`x=q_{T-1}, y=q_T`$ are still free. If either vanishes then $`F_{T+1}\ne0`$. These are precisely `first` and `second` in `CyclicTernaryStrip.lean`. However

```math
 F_{T+1}-F_1
 =\sum_{j=2}^{T+1}(q_{j-s}-q_j)
 =\sum_{j=T+2}^{2T-D+1}q_j-\sum_{j=2}^{T-D+1}q_j=0 .
```

Here $`D=r+2`$, the two special internal shifts cancel, and every surviving term belongs to $I$ except the two with known sum zero. This excludes either additional pin.

To see that $I$ alone extends, choose $`x=1,y=2`$, with every other matching departure zero, including the reversals. The base product has a diagonal entry by `direct` in the second reader. All variable runs between special columns lengthen by even amounts. Their extra events are exactly at $`T-1,T`$ and $`D-1,D`$. The long gaps have length at least two already at the base. Thus the same trial succeeds by $`M^4=M^2`$. This proves minimality and provides a completion. Any omission from $I$ instead has the single-change completion.

To identify this list in the signed print, try each order of the two reversed links in positions five and six and both directions of the recovered bipartition. The two step lengths distinguish long and short. A reversal of the whole chart places an original departure at its old head, with negated offset. The two reversed names may exchange on rejoining. They both have matching offset zero and only their sum is used. For either common sign $a$ and direction $`\eta=\pm1`$, compute the shift at every site by requiring

```math
 \beta_{\mathrm{head}}-\beta_{\mathrm{tail}}
     =\delta_{\mathrm{model}}-\eta a\delta_{\mathrm{received}}
```

in model order. Verify every edge. The additive constant is uniquely fixed by requiring the two model reversals to sum to zero. All matching offsets are zero in model coordinates. Therefore checking the transformed pin values, then mapping a proposed completion back, uses the departure shift at the appropriate end. This is linear time given the order. The receiver declines outside the recognition test. Treating just one direction as sufficient caused a preliminary decline on the second sign. Both directions are used in the checked reader.

## How many equality patterns are needed

Change $`q_{10}`$ to one, and take both reversals zero. The first arc from column 16 up to but excluding $`16+s`$ admits a path from horizontal state $20$ to $00$. The rest admits a return path. These reachability checks use the base product in the second reader. The two entry points cut long ordinary runs. The gaps between them and the exceptional positions, including $`10,10+s`$, keep their parity and have length at least two whenever they grow. Thus these paths exist at all sizes.

Start at 16 and place consecutive eight-column blocks lying strictly before $`T-D`$. Independently in each block choose upper departures `00000000` or `00110100`. Their lower copies arrive exactly $s$ columns later inside the other arc. We use

```math
 b=\left\lfloor\frac{T-D-16}{8}\right\rfloor=\Theta(n)
```

such blocks. To check the splicing, at horizontal sum two the ordinary transitions are $`02\to20`$, $`20\to11`$ and $`20\to20`$. Thus the only interior state of a long ordinary run there is $20$. At sum zero both $00$ and $21$ return in two steps and $12$ loops. So the chosen paths can have respective boundary states $20$ and $00$ throughout the block boundaries. On the four variable positions in the middle of each block, both strings `0000` and `1101` have a path from $20$ to itself on the first arc and $00$ to itself on the second. This is the finite check `programming`.

For **any** lift of one of these lists the first arc's block region still has sum two at each block boundary. This follows from $`F_1=0`$, the cancelling reversals, the change at ten, and the zero sum of each four-digit choice. Thus the two ordinary columns before the middle leave state $20$ or $11$, and the two after it require $20$ or $02$. Trying the three candidate bottom outputs successively gives just these paths between the permitted ends.


| Upper departures | States including both ends | Required equality at the second bottom site |
|---|---|---|
| `0000` | $`20,20,20,20,20`$ | Arrivals only |
| `1101` | $`20,01,21,00,20`$ | Departures only |

Each block consequently forces a different bit in a pattern, even if the solver changes all other readings. There are $`2^b`$ successful lists needing different patterns. A predetermined pattern can serve at most $`\sum_{i\le h}\binom bi`$ of these lists by changing at most $h$ equalities. For $`h=o(n)`$ this is $`2^{o(n)}`$ by the binomial bound. This is a limitation of fixed lists of patterns. The transfer table reads the requests before choosing its path.

## Replays and comparison

On each signed layout the tests set the last position to column ten. The three literal IDs are shown in model trit order. Only the middle one succeeds. Each hit also satisfies the original signs with all requests individually enforced by the extra clauses. The last column reports the minimum numbers of changes needed for a true word from the [unpinned basis and its opposite](which-independent-ternary-choices-survive-the-last-check.md). Replace Boolean reachability by least cost in the same table, charging a unit whenever the local choice is unavailable. Minimize also over the three trials at the reversed pair.

| Clauses | Retained | Last literal IDs | Greedy open wires | Changes |
|---|---|---|---|---|
| 28,440 | 155 | $`-16129,-4699,-5645`$ | 22 | 131, 130 |
| 28,440 | 155 | $`-16161,13548,-8122`$ | 22 | 130, 131 |
| 50,760 | 279 | $`-22603,11758,-18380`$ | 40 | 224, 225 |
| 50,760 | 279 | $`-19967,-9668,-12155`$ | 50 | 224, 225 |
| 75,960 | 419 | $`-21037,-31564,-315`$ | 62 | 331, 330 |
| 75,960 | 419 | $`4576,-3637,-14519`$ | 54 | 331, 330 |

The greedy widths are measurements before applying the matching constraints. The [separated reader](keeping-an-exterior-colour-while-choosing-a-second-one.md) declines these lists. At 28,440 the three checked assignments changing columns $`10,11,T+10`$ separately suffice to witness every pair from the impossible zero list. At three sampled pairs the two-response solver lifts all nine combinations each. We also check all eight lists from varying the first three blocks in both signs. The subset reader verifies both minimal exclusions of size 105 and the common feasible subset of size 104 on each sign. At 50,760 the corresponding sizes are 225 and 224. The direct table control also compares 54 smaller cases with several strips against independent wire enumeration.

The [shorter-step transfer](when-two-recorded-ternary-colours-force-a-third.md) already forces a third reading despite full projections with ten distinct endpoints. That grant led here to testing growing necessary supports. In the other direction, a comparison of proof degrees on these same large examples suggested using three columns instead of four. This shortened the witness obstruction to the two exact minimal lists. A lower bound on the number of essential requests by itself supplies no lower bound on polynomial calculus degree. The remaining general search question concerns arbitrary values with many holes, where guessing every missing wire can again be expensive.
