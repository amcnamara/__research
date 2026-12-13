# Forcing the same nine-name Hall reply on an overfull rectangle

Family 040, December 13 UTC. Independent check of [the two compulsory reports](forcing-the-first-two-reports-on-a-pair-of-hall-blocks.md) at 9b5bf4d3 and 8bf1edf3. We use the [ordered-block game floor](hall-witness-switches-on-ordered-triangular-block-hosts.md) and the [companion and pendant bounds](expensive-single-permission-deletions-in-the-ordered-hall-clique-relation.md).

**Raw conclusion.** On the positive inputs of the ordered pair of four-by-four blocks, assume at most 17 runs. Take the actual nine-name top report. Call its block A. Delete any one of its required A cells with B still full. The resulting **actual nine-name set** is identical for all these deletions and lies in B. This covers every cell of rectangles of sizes 4, 6, 8, 9, 12 and 16. No restriction on return to A or on outputs off the positive domain is required.

For any two proposed raw reports in that order, the existence of such a selector with this prefix is equivalent to the existence of a 15-run selector on the positive points where **both entire rectangles** have failed. For the unrestricted decision one still needs just the three products of the parent, by extracting five local names. The analysis here leaves feasibility of the residual products open.

## Independent levels and graph of forced comparisons

In a local permission mask \(x\) a five-set of vertices requires a rectangle whose shore sizes sum to five. The mask is positive exactly when its missing cells contain no permutation. Put \(v=0\) on negative masks. On a positive mask compute
\[
 v(x)=1+\max_{\pi}\min_{e\in\pi\cap x} v(x-e)
\]
over all 24 permutations, allowing the other entries of a permutation to be missing. Indeed, every legal rectangle has a deletion of value at least \(h\) exactly when the union of the missing cells with the deletions of value at least \(h\) contains a permutation. A permutation hits every rectangle of the stated sizes. If none exists, Hall's condition gives a rectangle disjoint from the union and therefore legal with every deletion cheaper. This proves equality with the original deletion game without using its minimization over reports.

[The independent checker](../experiments/check_raw_hall_rectangles_by_permutation_bottlenecks.py) computes all 65,536 values. The populations at 0 through 8 are 37,823, 10,568, 7,264, 4,748, 3,336, 1,448, 332, 16 and 1. For the full block \(F\), single deletions \(P_e\), and aligned doubles \(D=F-e-f\) the values are 8, 7 and 6. For each double the intersection of its value-six descendants consists exactly of the edges whose individual removal from \(D\) decreases its value, by monotonicity. These six cells form the unique five-set rectangle \(u_D\) avoiding all endpoints of the two holes. Distinct doubles give distinct rectangles.

An extracted report consists of the block tag and five local names. Write \(L(x,y)\) for the maximum number of runs on a descending positive chain from a point. The inherited bound is \(v(x)+v(y)\), with one extra when either argument is full, an aligned double, or missing three collinear cells. Levels cannot increase on restriction and must fall when a report changes.

Two distinct doubles are linked when their meet has value six. There are 96 strong links with three collinear missing cells, 144 with an L of three missing cells and 72 with a missing square. Call \(D\) low if \(L(D,F)\le15\).

**Coloring constraint.** The graph induced by low doubles is bipartite and contains no strong link. This is a necessary condition. It permits up to sixteen vertices. Each of eight lines supports at most two disjoint pairs of holes since intersecting pairs there give strong links. The checker exhibits sixteen satisfying the graph constraint alone.

To prove the constraint, use the parent's synchronized descent fact. For a fixed companion of price six, three collinear single deletions cannot all have level at most 13. Otherwise their common doubles force equal reports, and avoiding both endpoints of each hole leaves too few vertices for a local reply. A common companion reply can be invalidated at all three inputs by the same deletion, losing at most one companion price. Continuing would eventually force a local reply.

On each nonsingleton component of low doubles all \((D,F)\) have one common B reply. Indeed each comparison through a linked meet retains level 15 by the full-block bonus, and an A reply must use \(u_D\) by the equal-level descendants. Fix any three collinear cells \(T\) required by that common B reply. In each row \(D\) of the component record whether the three replies at \((D,P_e)\), \(e\in T\), are constant or varying. Their levels are exactly 14.

At a corner \((D,E)\) of level at most 13 with both entries aligned doubles, the level is 13 and the only possible reports are A with \(u_D\) and B with \(u_E\). Restricting either axis through its price-six descendants retains the bonus from the fixed double. In particular two such corners in one row with linked second coordinates force the A favorite at both corners, since the meet retains level 13. The transposed rule holds as well.

* Two adjacent varying rows cannot occur. Each has unequal replies on at least two of the three pairs in \(T\), so they share one such pair. In either row every unequal pair forces a capped corner at its double. The two or more doubles are linked, so their corners have the A favorite of their row. The shared pair now has two different A favorites in one column, impossible by the corner rule.
* Adjacent constant rows agree somewhere. If they differed everywhere their A meet, of price six, would have all three punctures at level at most 13. Therefore the constants are equal. An A constant would have to be \(u_D\) in each row, since a price-six descendant losing it would make all three punctures cheap. For a B constant the checker enumerates all 704 choices of \(T\) and a legal local five-set avoiding \(T\). Removing a required edge aligned with a missing cell produces, among the resulting doubles, a linked pair in every case. This same pair gives capped corners on both rows. The two forced A favorites again conflict.
* Thus adjacent types differ, which gives the coloring. Across a strong link the A meet still receives the extra unit, forcing all three entries to agree coordinate by coordinate at level 14. This excludes the link.

Now take each top five-set rectangle \(W\) on A. For \(e\in W\), the reply after deletion has level 16. Enumerate partitions of those cells according to equality of the replies. Different replies at an aligned pair force the corresponding A double to be low. Of 9,864 equality patterns on the 56 rectangles only the 56 constant patterns survive the coloring constraint. Ignoring the 72 square links would leave 48 further patterns, one per six-cell rectangle. The two disjoint parallel triples have distinct replies, forcing three perpendicular doubles which form a triangle by their missing-square intersections. This deletion of constraints tests the coloring proof alone. It supplies no full selector. Finally a constant A reply has to avoid \(W\). All 504 such choices with their top rectangles force an inadmissible low graph by deleting aligned required cells. The reply is therefore in B.

## From extracted to actual words

Use row names 0 through 7 and column names 8 through 15. Lower-left cross cells are present and upper-right cells absent. Nine vertices cannot fit in the two exterior groups alone. Exactly one diagonal block has both local shores occupied, and its local count is at least five. Every selection of five of these names meets both shores and stays legal whenever the original report is legal. A fixed choice function on raw reports never increases the number of runs. Each five-set has a unique canonical nine-set with exactly those five local names, using all four compatible exterior names.

There are 440 raw top reports, with local counts 5, 6, 7, 8 in populations 112, 224, 96, 8. The following freedom is useful.

1. For **any two** required cells of the raw top, at most four local endpoints suffice to cover the pair. Extend them to five local names. An extraction using those five at the top forces both new replies to lie in B.
2. If the two raw replies differ, one can choose their extractions to differ. Each has at least one choice and their union has at least two choices. Indeed a singleton forces exactly five local names and therefore the canonical extension. The new reports differ from the top by invalidation. Fix these choices and the top choice simultaneously, choosing arbitrarily on other outputs. This defines one function on the entire output alphabet. The extracted theorem for this function would force equal replies, a contradiction.

The checker verifies the first property on all 36,096 ordered top cell pairs with multiplicity over top name sets, and the second on all 96,580 unordered pairs of distinct reports. No comparison uses different extraction functions on different inputs of the same run.

## Exact level transfer

Let the two raw required areas be \(W,V\). On the domain missing both, choose a missing \(e\in W\). The point lies below \((P_e,F)\). Its raw report differs from the B reply, which is now illegal, and that reply differs from the top one. The level therefore falls twice to at most 15. Conversely use the top report at level 17 while \(W\) survives, the B reply at level 16 while only the second test succeeds, then the given levels at most 15. The tests are monotone. On a descending positive chain this adds at most two runs. The level formulation is exact on this finite order, since strict decreases charge every change and actual maximum runs give such levels. Locally negative masks remain in the residual domain when the other block is positive.

[Lean 4.19.0](../lean/HallNineNameReports.lean) verifies **HallNineNameReports.common_raw** from the universal extracted rule, coverage and separation assumptions. **HallNineNameReports.reduction** proves both directions for any ordered positive domain with the stated principal tests and puncture witnesses. The graph prices, the extracted rule and the 440-name-set census use the mathematical and finite arguments here.

```sh
python3 -Bu experiments/check_raw_hall_rectangles_by_permutation_bottlenecks.py
lean --trust=0 -DwarningAsError=true lean/HallNineNameReports.lean
```

Separate clean archives at d321234c and f6d9e2cd passed. The first Lean declaration uses propext. The second uses propext and Quot.sound. Choosing between 17 and 18 runs on the full host still requires testing the residual products.
