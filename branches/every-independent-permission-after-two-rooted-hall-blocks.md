# Every independent permission adds a run after two rooted Hall blocks

**For every integer $t\ge0$ the exact number of positive runs is $14+t$.** The two ordered side-four blocks start at ff77 and each additional one-cell block is independently switchable. A named Hall selector requires exactly $\lceil\log_2(14+t)\rceil$ shared NOTs. The lower bound allows arbitrary negative outputs and the polynomial-size upper returns zero on them. In particular nineteen extra cells raise the optimum to six NOTs on side 27.

The [starting theorem](fourteen-hall-runs-from-two-aligned-doubles-and-three-independent-permissions.md) established this for $t\le3$. Its terminal refutations grew with the switch cube. The [last switch comparison](four-interior-levels-at-the-last-hall-permission.md) shows why merely remembering the reports and corner levels loses feasible continuations. Here each corner can use its **own neighboring switch setting**. Deleting two different permissions in either order must give the same input, even for a selector whose choices depend arbitrarily on all the other permissions.

## Game and local facts

Each shore is a clique on $n=8+t$ vertices. Cross permissions are all present strictly below the block diagonal, all absent strictly above it. Each ff77 mask has two fixed holes and fourteen free positions, in row-major order from the least significant bit. The $t$ smaller diagonal cells are free. A report on a positive graph names $n+1$ vertices of a clique. Extract the single block tag and five vertices there, or the tag of an available singleton, by the [ordered-block rule](hall-witness-switches-on-ordered-triangular-block-hosts.md). This cannot increase the run count. A run means a maximal consecutive segment of identical reports on a descending positive chain.

At each input let $L$ be the maximum number of runs starting there. It cannot rise on restriction and falls strictly when the report changes. The local deletion game assigns each block a price, minimizing over reports one plus the largest price after deleting a required edge. Local prices add to a lower bound on $L$. A switch contributes one when enabled.

Use the three price-four masks 3777, 5777, 6777 from the [peak computation](../experiments/check_two_peak_rows_and_three_columns_below_the_hall_doubles.py). Any two distinct peaks intersect at price four. Over all restrictions of each peak preserving price four, the unique common five-sets are respectively 55, 87, 103. Those are the three favorites.

Choose two peaks as rows and three as columns, in independent blocks. Let $S$ be the available switches. Each corner has game floor $B(S)=8+|S|$. Call level $B$ **cheap**, levels at most $B+1$ **bounded**, and levels above $B$ **high**. The same floor applies at every horizontal or vertical meet, obtained by intersecting the two masks of one coordinate and keeping the other fixed. Also included are intersections of a vertical and an incident horizontal meet, where each coordinate is a pairwise intersection.

We need two local rules from the starting theorem.

* At a fixed opposite input at most one peak is cheap. Two cheap peaks would share their report through their meet. The report survives all price-preserving restrictions of each. Their distinct favorites exclude a local choice. Deleting a common companion edge that drops its game price by at most one keeps both cheap. This cannot continue through companion price zero.
* If two bounded corners in the same row report an identical row word, it is that row's favorite. Otherwise a price-preserving row restriction losing this report makes both opposite peaks cheap. The same holds for two bounded corners in the same column reporting a column word.

## A certificate for each corner

Call a corner covered at $S$ in either of the following ways.

1. Its own level at $S$ is bounded. Use its report as the source word.
2. For some unavailable switch $j$, at $`S\cup\{j\}`$ all three incident meets are cheap. These three have one common report. Each horizontal meet intersects the vertical one without any price loss, forcing equality. Use this common report as the source word.

In the second case the corner itself can have any larger level at $S$. A row source of the second kind must be its row's favorite, by the cheap horizontal meet retaining the row. A column source is its column's favorite by the vertical meet. Consequently the second local rule still holds for equal row sources at two covered corners in one row. If either source is of the second kind, that one suffices. Otherwise use the rule directly. The column statement follows in the same way.

**Every incident high meet at $S$ reads the source word of that corner.** Both kinds of source have level at most $B(S)+1$. Restricting to the high meet cannot increase that level, so equality holds. In the second case this uses only deletion of $j$ at the meet.

## The common deletion

Suppose all six corners are covered. At least two of the three vertical meets are high by the one-cheap rule at their fixed row intersection. Each pair of columns has a high horizontal meet in at least one row, by the same rule at their fixed column intersection. The two high verticals and one connecting horizontal force the same word on all four of their corners.

This common word cannot be local. A row word would have to be each of two distinct row favorites, and a column word each of two distinct column favorites. It therefore names an available switch $x$. **Every high meet names $x$.** Every horizontal meet touches one of the four corners, since there are only three columns. If the third vertical is high, a high horizontal to the first column joins it to the same word.

Remove $x$. Each corner remains covered at $`S'=S\setminus\{x\}`$.

* With no high incident meet, its three meets are cheap at $S$. They give the second kind of certificate with the newly missing switch $x$.
* With a high incident meet and a direct certificate, the corner itself reported $x$. Its level drops, preserving the direct bound.
* With a high incident meet and a certificate from $`S\cup\{j\}`$, the three cheap meets there all reported $x$. Indeed the high meet reads their common word at $S$. Delete $x$ at all three. Each level falls and each floor falls by exactly one, so all three remain cheap. As $j\notin S$ and $x\in S$, the new certifying setting is exactly $`S'\cup\{j\}`$.

This is the step that uses the other deletion order. No assumption of identical choices at different settings is required. Iterate to the empty set, where the same argument demands an available switch. Thus six covered corners are impossible. In particular on every such two-by-three grid **some corner has at least $10+|S|$ runs**. This is a uniform lower bound independent of any search in the switch cube.

[TwoHallRowsThroughArbitrarySwitches.lean](../lean/TwoHallRowsThroughArbitrarySwitches.lean) checks the induction at Lean 4.19.0 trust zero. The type of the switch set, its deletion operation, the level comparisons and the local laws are explicit parameters. Theorems `read` and `common` use propext and Quot.sound. Theorems `preserve`, `impossible` and `peak` also use Classical.choice. The local game facts and their interpretation on the numbered host are mathematical inputs to this formalization.

## Return to ff77

Let $D$ be ff77. Its price is six and its favorite is 124. The [aligned double lower bound](expensive-single-permission-deletions-in-the-ordered-hall-clique-relation.md) adds a unit over the game floor in the presence of arbitrary companions. Adding permission 0800 to any of the three peaks gives a submask of $D$ losing 124. Map an output from that block requiring this permission to a new singleton tag. All other outputs there use no such permission and remain legal at the original peak. This embeds all restrictions of each peak with one independent extra switch. The fixed output map cannot increase runs.

First, on $D$ against three peaks with $k$ switches, some corner costs at least $12+k$. Otherwise the three levels are exactly $11+k$, including at the pairwise intersections and every price-preserving restriction of a peak. This forces a common word. The peak side is excluded by its different favorites. A singleton reduces to the identical claim with one fewer switch, so induction from zero excludes it. The word must be 124 by the second local rule applied to $D$. Replacing $D$ by the three peaks with 0800 forces a drop to at most $10+k$. The extracted grid with $k+1$ switches requires at least $11+k$ at one corner, a contradiction.

Now assume $L(D,D,S)\le13+t$ for $t=|S|$. Again a singleton reduces to the smaller case. A chosen double must use its favorite 124, since the other double retains the extra unit on every price-six restriction. The same substitution produces three corners against $D$ with $t+1$ switches, each at most $12+t$, contradicting the preceding paragraph.

The [seven-run table for each rooted block](fourteen-hall-runs-from-two-aligned-doubles-and-three-independent-permissions.md#upper-and-original-signed-words) followed by the first enabled singleton gives the matching upper. The positive rank thresholds add by sorting, merging total zero with one on the positive promise. The live bit clears both outputs on negatives. The shared threshold decoder and the inverse sort require $\lceil\log_2(14+t)\rceil$ NOTs and polynomially many gates. Conversely $q$ NOTs allow at most $2^q$ intervals of positive behavior on a chain, and an equal-weight named set must be constant in each. No bound on unrestricted matching computation follows. The two **fully free** blocks have a separate [one-switch result](a-nineteenth-hall-run-on-two-free-blocks-and-a-switch.md).
