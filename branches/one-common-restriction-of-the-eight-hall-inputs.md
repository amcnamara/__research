# One common restriction of the eight Hall inputs

December 13 UTC · Family 040 · [Direct enumeration](../experiments/check_the_central_meet_of_the_ten_name_hall_cube.py) · [Lean implication](../lean/CentralTenNameHall.lean)

**The three free side-three blocks need 17 runs and five shared NOT gates.** This independently checks the [two overlapping cubes](overlapping-cubes-force-the-seventeenth-run-on-three-free-hall-blocks.md) using original ten-vertex reports. In fact the common restriction of *one* cube forces a whole face to have one name. Six cyclic comparisons suffice once the admissible names at the edges are given. A [different single-cube argument](a-common-switch-on-three-hall-blocks.md) uses an antipodal cycle of six low edges to handle external companions. Here all names come from the three original blocks.

## Count full words including extra endpoints

Take two complete shores of nine sites each. A cross permission from row block $i$ to column block $j$ is present for $`i>j`$, absent for $`i\lt j`$, and individually controlled on the diagonal. A legal output on every positive graph is the incidence vector of any ten-clique. Let $L$ be the maximum number of constant runs of this output along a chain of deletions starting at the given positive graph. A restriction cannot increase $L$. Any change, even when the old answer remains legal, costs at least one. At equal levels the reports agree. Negative outputs are unrestricted.

Every ten-set uses both shores. Its earliest row block must be at least its last column block. Strict inequality would leave at most nine names, hence they coincide. This block is its tag. The set uses at least four of that block's six sites. The variable permissions required by the word are precisely the rectangle on these local sites. Keep **all ten names** through the proof. Among the 43,758 possible ten-sets, 198 survive the fixed permissions. The following table is per tag.

| Local names | Required cells | Ten-sets |
|---:|---:|---:|
| 4 | 3 | 6 |
| 4 | 4 | 9 |
| 5 | 6 | 36 |
| 6 | 9 | 15 |

In each block independently, let $p(g)$ be zero for an empty menu. Otherwise take the minimum over its legal ten-sets of one plus the maximum price remaining on deletion of a required cell. Read all raw ten-sets on every one of the 512 masks. Prices from zero to five occur 247, 96, 81, 60, 27 and 1 times. A single hole leaves 21 reports of that tag, including 12 using five local sites. The five price-four restrictions including itself have just **one** report in common, its favorite. This report uses the four local sites avoiding the hole's endpoints. The 27 favorites are distinct. Double holes aligned in a row or column have price four with no further price-four restriction. Other double holes have price three.

The sum of prices is a lower bound for $L$ by deleting a maximizing required cell of the actual report and inducting. Two aligned punctures against the same other blocks cannot both meet this bound. Their common restriction still has that price, forcing the same name. Every price-four restriction preserves the name, excluding their own tag by the two different favorites. Lose the common outside answer at a maximizing cell. Both upper levels decrease, keeping both inputs at their floors with the outside price down exactly one. This cannot continue to zero. Likewise one full block costs at least six plus the other prices. At its lower floor an outside answer gives the same descent. A local ten-set requires two aligned cells, whose separate deletions force the forbidden equalities.

## A cube from arbitrary initial rectangles

Suppose $`L\le16`$ at the top. Delete either of two aligned cells required by its answer in A. Both results have level exactly 15, since B or C is full. Their common restriction and every price-four restriction on A retain this lower bound. The common answer is therefore in another block B. Delete either of two aligned cells required by it. The four results have level 14 by the same argument on the remaining full block C. Equality through intersections along both axes and through price-four restrictions forces a single C answer. Delete either of two aligned cells required by it as well. This gives a cube of eight corners with levels 12 or 13. Each of the 66 reports per tag supports the aligned choices, including a third neighbor for either endpoint if needed.

For an edge impose both holes on its varying coordinate. The resulting meet has level 12 (low) or 13 (high). Retain these three constraints.

1. Each high meet forces the same ten-set at both corners. For any fixed coordinate, a high answer bearing that tag must be its favorite. Otherwise take a price-four restriction losing the answer in this coordinate. Both restricted endpoints would be at the floor against the same other settings, contradicting the aligned puncture bound.
2. The setting with both holes in **all three coordinates** has price sum 12. It is a restriction of every edge meet. Every low meet shares its report there. On any fixed coordinate a low answer bearing that tag also has to be the favorite, by equality throughout its price-four restrictions.
3. Two opposite edges of a square face cannot both be low. Their meets are two aligned punctures at the floor with the same fixed double and third coordinate.

In either case the menu for the edge consists of the twelve ten-sets supported by its double and the two fixed-coordinate favorites. These necessary conditions are the only local restrictions used below.

## Force an entire face

Orient the three axes in a cycle. For each arrow $`i\to j`$, use the two comparisons from rule 3 between edges running along $i$ and separated in $j$, one at each setting of the third coordinate. That is six comparisons.

Call the tag of the central report $i$ and follow the cycle $`i\to j\to k\to i`$. On a face fixing $i$, a low edge would have to report the corresponding $i$ favorite. Since there are two different favorites, **one such face is entirely high**. This conclusion also holds when there are no low edges.

All four corners of this face have the same name. Its tag cannot be $j$, since the two high edges running in $k$ require opposite $j$ favorites. The same argument excludes $k$. The name must be the $i$ favorite of the chosen face.

On the opposite face, $`j\to k`$ supplies a high edge running in $j$. The comparison $`i\to j`$ gives a high connector to the first face from at least one of its endpoints. This high edge must carry the first face's name, yet its fixed $i$ setting prescribes the other favorite. This contradiction proves the lower bound with no assumptions on emptied faces or returns.

[CentralTenNameHall](../lean/CentralTenNameHall.lean) starts after renaming the central tag to the first coordinate. Only four of the six cyclic comparisons then enter the contradiction. The declarations `fullFace` and `impossible` check at Lean 4.19.0 with `lean --trust=0 -DwarningAsError=true lean/CentralTenNameHall.lean`. Both report only `propext`, `Classical.choice` and `Quot.sound`. The price recurrence, edge menus, common restriction and coordinate rotation are premises justified above.

## What the shorter certificate uses

The independent checker enumerates the 4,096 ways of designating low edges. For high edges it intersects original menus over each class of corners forced equal. For low edges it separately intersects the original menus at the central restriction. It permits voluntary changes at unequal levels.

* Without parallel tests, 279 patterns survive the two intersections. Exhausting all subsets of the twelve tests gives exactly two sufficient sets of size six, the two cyclic orientations. No smaller set suffices **in this edge relaxation**, which grants both candidate menus and the equality rules.
* With all twelve comparisons, 343 patterns pass the comparisons alone. Four pass the high test as well, 219 pass the central test as well, and none pass both. Deleting one corner and its incident tests leaves 33 patterns. A pattern passing these checks does not supply a continuation to all restrictions.
* Ignoring the central condition as in the earlier overlap test gives 36 original corner tables. By independent row and column permutations and local transpose on the required rectangles, one ordered pair of aligned holes per axis suffices. In replacing a hole by a different neighbor of the retained one there are two geometric cases, continuing the line or turning into a square. Both preserve the incidence of the possible ten-sets, since there are six choices of the missing outside name for a five-site rectangle and fifteen choices for a six-site rectangle independently of the local order. The checker compares actual ten-sets in the original order. Of $`36\cdot6\cdot2=432`$ specified replacements, 144 have no agreeing neighboring table and 288 have exactly one. For every table replacing the hole responsible for a displayed favorite fails. Agreement at a freely chosen neighbor alone would not prove consistency.

## Paid wires

The [two-block input](three-changes-of-block-in-eleven-hall-runs.md) permits eleven runs. Use the published pair followed by the last block's six-run rule. Once the first pair becomes infeasible it remains so, giving the 17-run upper bound. Along a monotone chain, splitting at the next negation in circuit order gives at most $2^q$ intervals for $q$ negations. A positive output of constant Hamming weight cannot change on such an interval. Thus four negations fail.

Run the linked Python checker under Python 3.14 with NumPy. The signed archive at `c83933f0` interprets the emitted gates directly, using their 27 inputs and 58,733 entries with five NOTs. Both polarities of the 18 original names were checked on all $`3\cdot 2^{18}`$ empty-block face entries, counting intersections on each face. The positive rails gave legal raw sets and the opposite rails were their complements there. Both vanished on negatives. Maximizing the observed runs gave **12, 12, 11**. Lifting the computed third-face chain with C full, then emptying C along its own worst chain, gave 28 inputs and 17 distinct inversion signatures at 17 positive run starts. This replay grants the general upper construction. It uses neither a full 27-bit sweep nor a new physical print.
