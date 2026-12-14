# A second change at price four on six Hall blocks

**On any six aligned pairs of punctures there is a corner with at least 27 runs remaining.** The dynamic floor is 24. This excludes the preceding [729-input table](a-restricted-descent-before-six-free-hall-blocks.md#where-the-six-block-argument-stops) and every other level-26 table on this entire binary box that purports to extend to a real selector.

For the six unrestricted full blocks, the upper bound remains 33 and the proved lower bound here remains 32. To conclude 33 by this route one must force six earlier changes on paths to every corner of one box, or prove a stronger version that tolerates missing corners. Four compulsory changes alone leave two full blocks.

## Prices on the original inputs

Take ordered three-by-three blocks as in [the preceding calculation](a-restricted-descent-before-six-free-hall-blocks.md). Both shores are cliques. Permissions below the diagonal blocks are on and those above are off. For six blocks each positive input requires nineteen named vertices of a clique. The lower bound makes no requirement on negative inputs. Extract the unique block tag and a local four-set in a fixed order, also on reports using more local vertices. Extraction can only reduce the number of runs. The height $L$ from each input is the maximum number of constant runs on a descending chain of positive inputs starting there. It does not increase under restriction and strictly decreases on any change, including a voluntary one.

A puncture deletes one cell of a full block. In each varying block fix two holes in one row or column. A binary profile chooses a puncture at each position. Partial profiles may also use the double deletion, the intersection of the two choices. Every mask just described has dynamic price four. Any intersection of these masks still has price four. Each puncture has a unique favorite surviving every price-four restriction, different for the two choices. A report other than the favorite can be lost by a further deletion keeping price four. At two alternative punctures with the remaining inputs fixed, [simultaneous equality at the price floor is impossible](overlapping-cubes-force-the-seventeenth-run-on-three-free-hall-blocks.md#the-positive-permission-problem).

## A bound using only pairs of coordinates

Let $S$ be any family of distinct binary profiles on $`d\ge 2`$ varying blocks. Assume every two coordinates realize all four settings, and each symbol occurs at least three times at each coordinate. Keep any other three-by-three blocks at fixed inputs $x$ of total price $p(x)$. Then

```math
\max_{s\in S} L(s,x) \ge 4d+p(x)+2.
```

Use the [covered-corner comparison](a-common-switch-on-three-hall-blocks.md#reading-one-companion-answer) with **all unordered pairs of distinct profiles** as edges. At $x$ the floor is $B(x)=4d+p(x)$. A pair is low if its intersection has level $B(x)$, and high otherwise. A profile is covered if it has level at most $B(x)+1$, or if at some earlier $`y\supseteq x`$ of price $p(x)+1$ all its incident pairs are low. Suppose every profile is covered.

All low pairs agree wherever their intersections still specify a single puncture. Indeed if two low intersections fix opposite values at one coordinate, intersect all other coordinates of those two inputs, keeping the disputed coordinate unchanged on each side. This preserves every local price and gives two simultaneous equalities at aligned punctures. Choose a binary orientation $o$ agreeing with all these fixed values. The orientation need not be a member of $S$.

Give a profile its direct name if using a direct bound, and otherwise the common name at its incident earlier intersections. Those earlier intersections have a common restriction at the same floor. Every high pair reads both endpoint names by equality of levels. Two profiles differing from $o$ in the same coordinate have a high pair. **All profiles except possibly $o$ thus share a name.** For departures at two distinct coordinates, take a profile departing in both. Such a profile exists by the pair assumption, and connects the other two. Each departing coordinate has at least three such profiles, so each non-origin profile touches a high edge. Any high edge has a non-origin endpoint.

For any position and each of its two symbols choose two distinct non-origin profiles with that symbol. If their common name belongs to this position it must be the favorite there. An earlier certificate at one of them already forces this through their low intersection at the earlier setting. With two direct bounds, lose any other name at a common price-four restriction of the fixed puncture. Both resulting levels must attain the floor. Keep one position where the profiles differ and intersect the other coordinates. This contradicts the two-puncture bound. The two favorites are incompatible, so all high pairs report the same companion name.

This supplies the geometric premise of [restricted descent](a-restricted-descent-before-six-free-hall-blocks.md#which-settings-must-survive-a-deletion). Every profile touching a high pair reads this name directly or earlier. A profile with only low pairs gets an earlier certificate when the current setting is restricted. The compatible direct and earlier losses preserve coverage down to price zero, where there is no companion name. The contradiction proves the bound.

In particular **seven of eight corners of any binary triple suffice**, since seven still give all pair projections and each symbol appears at least three times.

## Ten complementary splits

Suppose all 64 corners on six aligned pairs have $`L\le26`$. All partial profiles are restrictions of such corners. Call a partial profile maximal here when it has level 26. Two compatible maximal profiles have the same report. A common extending corner costs at most 26 and hence preserves each report.

For a triple $T$ of positions consider assignments on $T$ with double deletions elsewhere. At least two assignments are maximal. Otherwise seven of eight cost at most 25, contradicting the preceding bound with three fixed companions of total price twelve. In particular there is a position in $T$ taking both values among its maximal assignments.

Partition the positions into complementary triples $T,U$. Each maximal assignment on one side is compatible with every maximal assignment on the other, so they all share one report. Pick a varying position $i$ in $T$. Swap it with any one position of $U$. The new triple containing $i$ and two old positions of $U$ shares precisely $i$ with $T$. Any of its maximal assignments agrees there with some maximal assignment of $T$. Thus the new partition retains the report. Starting instead at a varying position of $U$ gives three more swaps, with exactly one duplicate. Including the starting split, at least six of the ten partitions have this report. The same argument applies to every split, forcing a single common report.

Let its tag be $r$. Select a triple $T$ avoiding $r$ and a varying position $i$ as above. Form $J$ from $i$ and the two positions outside $T$ other than $r$. Select a puncture at $r$ where the common report can be lost without reducing price. This is possible even if that report is a favorite at the opposite puncture. Now vary $J$ through all eight assignments, retain the chosen puncture at $r$ and put doubles elsewhere. Each input agrees with some maximal assignment on $T$ at their sole shared single position $i$. If it is maximal it must read the common report. Otherwise its level is already at most 25.

Perform the same price-four loss at $r$ across these eight inputs. They now all cost at most 25. The bound for a triple with arbitrary fixed companions requires at least one to cost 26. This contradiction proves the claim for all choices of the six aligned pairs and all report policies on their extensions.

## The actual second deletion

[The checker](../experiments/check_the_second_equal_price_change_on_six_hall_blocks.py) uses least-significant row-major mask bits. In the previous table the punctures 510 and 509 have favorites 54 and 46. At 510 the two distinct restrictions 502 and 446 preserve price four, keep 54 and lose 46. Each puts exactly sixteen binary profiles of the other five inputs at level at most 25. They have at most two first symbols. Every pair realizes all four choices. Each symbol occurs five or eleven times. No triple realizes all eight choices. This is why the previous triple projection check alone missed the loss. At 509 the two restrictions 493 and 381 lose 54, and the same hand table forces no such drops there.

The test repeats the sixteen-profile obstruction in 768 choices of distinguished position, orientations and deletions. It also checks 252 local reports including surplus names in all 36 ordered aligned pairs, 15,680 cases of two maximal assignments on each of the complementary triples and 23,040 singleton-overlap comparisons.

On the actual side-eighteen input with 510 first and five copies of 509, the prior name `17fffe` in hexadecimal extends to a 7,089,789-bit assignment passing 18,197,336 clauses. After deleting cross cell $(1,18)$ or $(2,18)$ it fails only clause 18,192,144 or 18,192,424 respectively. The replacement `1bfffe` passes both entire files. This replacement is one example. The argument charges any new legal output.

[HallBinaryPairs.lean](../lean/HallBinaryPairs.lean) checks the orientation connectivity, two distinct profiles on each side away from the orientation, the exclusion of a local answer and the ten-entry counting inequality. The geometric conditions for `share` and `forced`, the split correspondence and the compatible loss test are separate. Lean 4.19.0 with `--trust=0 -DwarningAsError=true` reports propext, Classical.choice and Quot.sound for `connect`, `twoAway`, `outside` and `unique`.

The [three-pair circuit](a-restricted-descent-before-six-free-hall-blocks.md#real-gates-and-original-clauses) still gives a 33-run upper with six shared NOTs. The terminal result closes a particular escape under the stated input restriction. It does not settle whether the full problem requires six NOTs or whether a five-NOT selector can avoid the complete restriction.
