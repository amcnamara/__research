# Every independent permission adds a run after two rooted Hall blocks

**For every integer $`t\ge0`$ the exact number of positive runs is $14+t$.** The two ordered side-four blocks start at ff77 and each additional one-cell block is independently switchable. A named Hall selector requires exactly $`\lceil\log_2(14+t)\rceil`$ shared NOTs. The lower bound allows arbitrary negative outputs and the polynomial-size upper returns zero on them. In particular nineteen extra cells raise the optimum to six NOTs on side 27.

The [starting theorem](fourteen-hall-runs-from-two-aligned-doubles-and-three-independent-permissions.md) established this for $`t\le3`$. Its terminal refutations grew with the switch cube. The [last switch comparison](four-interior-levels-at-the-last-hall-permission.md) shows why merely remembering the reports and corner levels loses feasible continuations. Here each corner can use its **own neighboring switch setting**. Deleting two different permissions in either order must give the same input, even for a selector whose choices depend arbitrarily on all the other permissions.

## Game and local facts

Each shore is a clique on $n=8+t$ vertices. Cross permissions are all present strictly below the block diagonal, all absent strictly above it. Each ff77 mask has two fixed holes and fourteen free positions, in row-major order from the least significant bit. The $t$ smaller diagonal cells are free. A report on a positive graph names $n+1$ vertices of a clique. Extract the single block tag and five vertices there, or the tag of an available singleton, by the [ordered-block rule](hall-witness-switches-on-ordered-triangular-block-hosts.md). This cannot increase the run count. A run means a maximal consecutive segment of identical reports on a descending positive chain.

At each input let $L$ be the maximum number of runs starting there. It cannot rise on restriction and falls strictly when the report changes. The local deletion game assigns each block a price, minimizing over reports one plus the largest price after deleting a required edge. Local prices add to a lower bound on $L$. A switch contributes one when enabled.

Use the three price-four masks 3777, 5777, 6777 from the [peak computation](../experiments/check_two_peak_rows_and_three_columns_below_the_hall_doubles.py). Any two distinct peaks intersect at price four. Over all restrictions of each peak preserving price four, the unique common five-sets are respectively 55, 87, 103. Those are the three favorites.

Choose two peaks as rows and three as columns, in independent blocks. Let $S$ be the available switches. Each corner has game floor $`B(S)=8+|S|`$. Call level $B$ **cheap**, levels at most $B+1$ **bounded**, and levels above $B$ **high**. The same floor applies at every horizontal or vertical meet, obtained by intersecting the two masks of one coordinate and keeping the other fixed. Also included are intersections of a vertical and an incident horizontal meet, where each coordinate is a pairwise intersection.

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
* With a high incident meet and a certificate from $`S\cup\{j\}`$, the three cheap meets there all reported $x$. Indeed the high meet reads their common word at $S$. Delete $x$ at all three. Each level falls and each floor falls by exactly one, so all three remain cheap. As $`j\notin S`$ and $`x\in S`$, the new certifying setting is exactly $`S'\cup\{j\}`$.

This is the step that uses the other deletion order. No assumption of identical choices at different settings is required. Iterate to the empty set, where the same argument demands an available switch. Thus six covered corners are impossible. In particular on every such two-by-three grid **some corner has at least $`10+|S|`$ runs**. This is a uniform lower bound independent of any search in the switch cube.

[TwoHallRowsThroughArbitrarySwitches.lean](../lean/TwoHallRowsThroughArbitrarySwitches.lean) checks the induction at Lean 4.19.0 trust zero. The type of the switch set, its deletion operation, the level comparisons and the local laws are explicit parameters. Theorems `read` and `common` use propext and Quot.sound. Theorems `preserve`, `impossible` and `peak` also use Classical.choice. The local game facts and their interpretation on the numbered host are mathematical inputs to this formalization.

## Price the internal permission on the actual masks

**Correction to the original transfer.** The earlier claim that adjoining 0800 embeds the entire independent-switch game is false. The mask 0800 alone has no five-set. Even on positive inputs, 3377 and 3b77 both cost four. We keep $L$ on the original graph throughout. Only the following six masks and their lifts need the extra unit.

Write $g^+$ for $g$ with 0800 enabled. For a peak or a pairwise peak intersection $g$, the price rises from four to five. The local menu gains exactly the word 244, whose required mask is 0f00. Use this extra word as a switch **within this grid**. Each block has its own distinct switch name. It is a fixed relabeling of that block's 244 on this grid. Deleting 0800 makes 244 illegal. The unit of price and the legality of all labels hold separately at each on or off setting of both blocks. Intersections commute with these deletions. In particular intersecting two lifted masks retains 0800 exactly when both had it.

| Mask | Lift | Five-sets common to every price-five restriction of the lift |
| --- | --- | --- |
| 3777 | 3f77 | 55, 244 |
| 5777 | 5f77 | 87, 244 |
| 6777 | 6f77 | 103, 244 |

Here are the two local rules with those switches. The [direct check](../experiments/check_two_peak_rows_and_three_columns_below_the_hall_doubles.py) enumerates the equal-price submasks, 36 mixed intersections, 729 two-axis comparisons and all 81,920 companion mask and report pairs.

1. Take two distinct peaks with the same setting of their internal bit. Fix the remaining input arbitrarily, of game price $K$. If both are cheap, equality through their meet gives a common report, preserved under all same-price restrictions. For a report from the two peaks' block, the only possibility is 244 with the bit enabled. Deleting the bit invalidates it and lowers the floor by one at both peaks, leaving both cheap with the bit disabled. For any report from the companion, use its actual game to delete a required edge with price loss at most one. Both levels drop, so both stay cheap, and the companion price must drop exactly one. The companion after such a deletion may be outside the grid. This argument uses only its game price and report and still applies there. Descend in $K$ plus the first block's enabled bit. At zero neither case is possible.
2. At two bounded points with different opposite peaks, a common local report must survive all equal-price restrictions of its own mask, since losing it makes both opposite peaks cheap at the same new companion. Consequently a nonswitch local source must still be the same favorite as before. The identical conclusion for one cheap meet retaining a peak follows from the table.

These are exactly the local rules for the covering induction. The floor $`8+|S|`$ includes each enabled internal bit, and each permission can be deleted in either order on this grid. All six masks are positive even when both bits are off. Thus the corner conclusion holds with zero, one or two internal switches included in $S$.

## Return to ff77

Let $D$ be ff77. Its price is six and its favorite is 124. The [aligned double lower bound](expensive-single-permission-deletions-in-the-ordered-hall-clique-relation.md) adds a unit over the game floor in the presence of arbitrary companions. Each lifted peak is a submask of $D$ losing 124.

First, on $D$ against three peaks with $k$ switches, including the peak block's internal bit if enabled, some corner costs at least $12+k$. Otherwise the three levels are exactly $11+k$, including at the pairwise intersections and every price-preserving restriction of a peak. This forces a common word. Different favorites exclude a nonswitch choice from the peak side. A switch report, including 244 if present, reduces to the identical claim with one fewer switch, so induction from zero excludes it. The word must be 124 by the second local rule applied to $D$. Replacing $D$ by the three peaks with 0800 forces a drop to at most $10+k$. The actual grid with $k+1$ switches requires at least $11+k$ at one corner, a contradiction.

Now assume $`L(D,D,S)\le13+t`$ for $`t=|S|`$. Again a singleton reduces to the smaller case. A chosen double must use its favorite 124, since the other double retains the extra unit on every price-six restriction. The same substitution produces three corners against $D$ with $t+1$ switches, each at most $12+t$, contradicting the preceding paragraph.

This also supplies the two rooted bounds used at $t=0,1$ in [the free-pair calculation](a-nineteenth-hall-run-on-two-free-blocks-and-a-switch.md). The separate [finite proof through three](fourteen-hall-runs-from-two-aligned-doubles-and-three-independent-permissions.md) verifies the reduced constraints directly.

The [seven-run table for each rooted block](fourteen-hall-runs-from-two-aligned-doubles-and-three-independent-permissions.md#upper-and-original-signed-words) followed by the first enabled singleton gives the matching upper. The positive rank thresholds add by sorting, merging total zero with one on the positive promise. The live bit clears both outputs on negatives. The shared threshold decoder and the inverse sort require $`\lceil\log_2(14+t)\rceil`$ NOTs and polynomially many gates. Conversely $q$ NOTs allow at most $2^q$ intervals of positive behavior on a chain, and an equal-weight named set must be constant in each. No bound on unrestricted matching computation follows. The two **fully free** blocks have a separate [one-switch result](a-nineteenth-hall-run-on-two-free-blocks-and-a-switch.md).

## Each deletion order alone can pass

The [finite checker](../experiments/check_the_two_deletion_orders_and_the_sixth_hall_inverter.py) supplies two explicit continuations from exactly the same top. Use the [eighteen-point grid and its comparison tests](four-interior-levels-at-the-last-hall-permission.md). Name two switches $X,Y$ and take the exceptional corner $e$ in the second row and third column. At the top, all corners have level 11. The report is $Y$ at $e$ and $X$ at the other five. The three intersections incident to $e$ and their descendants have level 10 and report $Y$. All other points have level 11 and report $X$.

Both single paths pass every comparison retained on the path. For the order $X,Y$ the final words at the first and last corners are row 87 and column 79. For $Y,X$ they are column 115 and column 103. The two continuations in the example thus give different answers on the same final input. The uniform proof is stronger. **No** common continuation exists even if all later choices can change, because all six corners are covered directly at the top. This application needs only the price-four points of the grid, their incidence and price-preserving local restrictions encoded by the two-point test. It does not require an assignment on the rest of either block.

## The 172 upper tables with more switches

For every $`k\ge2`$ the last-switch family's 172 upper tables split into exactly **168 passing and four excluded** for the finite tests. Use the same cheap ideal $C$ as before. Relative to the one-switch table add $k-1$ to all upper levels. Use $X$ as its singleton and keep the exceptional column word 103. All interior cheap flags remain the same.

The four excluded ideals are exactly those containing all three intersections incident to $e$. Deleting $X$ preserves the five bounds and the cheap levels at those three intersections. At the new setting those three cheap intersections also remain cheap after deleting $X$ because they had reported it. In particular, at that new setting the three intersections were cheap one step above. The exceptional corner therefore has a certificate of the second kind, so all six corners are covered, impossible.

For two switches, 22 maximal passing ideals have explicit tables on all four settings. The checker reads the compressed levels and signed words, verifies all legal labels, the horizontal, vertical and two-point constraints, and every comparable pair across the four slices, including precise switch identities. Raising some upper interior levels to remove cheap flags leaves each valid continuation usable for a smaller admitted ideal. The checker verifies all 168 directly. These tests are on the finite grid only.

For $`k>2`$, treat all switches other than $X$ as one aggregate switch $Y$. For each available set $S$, let $`\pi(S)`$ be the effective enabled set of size at most two. Use the two-switch table, replacing a $Y$ report by the first available switch in the group. Increase each level by
```math
|S|-|\pi(S)|.
```
This preserves all excesses over the game floor. If deleting a switch leaves the effective set unchanged, the correction decreases by one and pays for a possible change of the reported representative. When a deletion changes the effective set, a retained switch report has the same representative and the two-switch comparison applies. The necessary tests thus have continuations at every larger count as well.

## Original output at the sixth shared inverter

The checker calls the [same rank decoder and signed printer](../experiments/check_the_seventeenth_hall_run_on_eleven_per_shore.py) on the following two input sizes. Counts include a 384-case pseudorandom control, every single active switch alone with both large masks full or both empty, and an attaining chain.

| Side | Free bits | Gates | With opposite outputs | NOTs | Cases | Runs |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 26 | 46 | 10,266 | 16,766 | 5 | 467 | 32 |
| 27 | 47 | 10,507 | 17,527 | 6 | 470 | 33 |

On side 27 the final move deletes cross edge $(25,52)$ in zero-based order. The returned 28-sets have hexadecimal masks 1ffffffe000000 and 3ffffffc000000. With two isolates, each 15,529,260-bit completion passes its own 39,858,896 original clauses. The previous word fails exactly clause 39,855,392 in one-based order after the change. The shared inversion count prices the named sets and their opposite bits on positives. The completion and clause check are separate.
