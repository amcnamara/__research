# Exact parity parts after several rank losses

December 15, 2026. Family 947. **Keep the requested order and total rank allowance simultaneously.** At order four, a measured file with $92913$ equations fails the test with allowance two and passes with three. The earlier enlarged-order reader already handles both signs of that file. What changes is the validity of the requested partition certificate.

## Decision

Use a maximal paired reading of the [mixed quadratic rows](one-remote-payment-for-each-missing-parity-product.md#public-decision). Item $j$ has vector $`v_j`$ of all coefficients of the sum of the two forbidden corners on its scope. The product is $`[x_i=b](x_u+x_v+e)`$ over $`\mathbb F_2`$. Its labels $`L_j`$ are the two quadratic monomials $`x_ix_u,x_ix_v`$. Distinct items have distinct pairs of labels, since the unordered pair determines the whole scope. The order of a set of items is the number of distinct labels used. Parts can overlap in labels.

For the item set $E$, let $r$ be the rank function of the full vectors. Given $`d\ge 2`$ and $`t\ge0`$, [the reader](../experiments/exact_parity_parts_by_repeated_row_lifts.py) finds a partition $`\mathcal P`$ into parts of order at most $d$ with

```math
 \ell(\mathcal P)=\sum_{S\in\mathcal P}r(S)-r(E)\le t
```

or certifies that there is none. For input length $L$ the time is

```math
 (2+dt)^{O(dt)}\mathop{\mathrm{poly}}\nolimits(L).
```

The case of zero loss is polynomial. The [previous loss-one algorithm](keeping-the-exact-parity-order-at-one-lost-dimension.md) has the better $`2^{O(d)}`$ factor at one. If only a parameter bound is needed, [polynomial enlargement](finding-small-parity-parts-with-little-total-rank-loss.md) is still available.

Apply the test on each eligible old reading. On success return to the **original** product vectors and use the [hidden-corner search](one-remote-payment-for-each-missing-parity-product.md#public-decision) with the actual partition. That argument uses a bound of two quadratic names per product, local span deficiencies summing to at most the actual loss and at most $d$ names to try per issuing block. It applies to these parts as well. With $n$ old sites and the earlier hidden deletion promise at budget $k$, the additional cost to return a checked physical word or exclusion is bounded by

```math
 (8d+2+2\lfloor\log_2(2n)\rfloor)^{k+t}\mathop{\mathrm{poly}}\nolimits(L).
```

A negative partition test alone skips the reading. It cannot certify a negative answer on the equations.

## Comparison and invariant

I checked matroid splitting, branch decompositions, rank-sum partitions, vertex splitting and code decompositions. [Pirouz and Shikare, 2012, Definition 1.9](https://onlinelibrary.wiley.com/doi/full/10.5402/2012/406147) recall the generalized splitting operation that appends a binary row supported on any given subset of columns. Grant this operation. [Jeong, Kim and Oum, version 3, Theorem 1.1](https://arxiv.org/pdf/1711.01381v3#page=2) control the rank transferred at one cut. [Aprile and Ronco, version 1, Theorem 1](https://arxiv.org/pdf/2611.23624v1#page=4) give direct factors via the fundamental graph in any basis. Use that graph at every step, including **after** each row append. The [prior acquisition comparison](finding-small-parity-parts-with-little-total-rank-loss.md#width-connectivity-and-deletion-comparisons) stays in force. The independent loss-one investigation proposed the long-column coordinate rule used below. The short-component step here chooses a flat instead of enumerating all groupings.

The minimum total loss equals the fewest rows one needs to append to make every direct factor fit the original order. Indeed on dropping $s$ rows, the whole rank falls by at most $s$ and the ranks of individual factors cannot increase. Conversely for any partition, restrict all original rows to each part, padding with zeros elsewhere. These rows span a space of dimension equal to the sum of the part ranks and contain all original rows by adding restrictions. Complete the original row space to this space. The added basis has size exactly the loss, and the final representation is a direct sum across the parts. This argument alone needs the partition.

The algorithm branches on particular extra rows. Every candidate raises the total rank by one. Keep the label sets unchanged and decrease the remaining allowance by one. At each stage accept if every direct factor fits, and reject when more factors exceed the cap than the remaining allowance. In fact intersecting each promised part with the direct factors preserves summed ranks. Splitting any oversized factor costs at least one. It suffices to consider promised parts confined to direct factors.

Let $M$ be the original quadratic incidence matrix, with two ones per column, and put

```math
 h=\min\left\{\binom d2,\ d-1+r(E)-\mathop{\mathrm{rank}}\nolimits M,\ 2d+1\right\}.
```

This bounds each original part rank. The first bound counts pairs. The second uses even support and the dimension lost on quadratic projection. For the third, on $b$ labels in $c$ connected groups of monomials, the quadratic rank is at most $b-c$. Consecutive labels along an edge share one site, so at most $b+c$ sites occur. Include their linear terms and the constant.

The invariant for completeness is existence of a partition at the remaining allowance with each part rank at most the **original** $h$. This need hold on just one successful branch. We may refine parts and move columns without increasing any required rank. We never assert that the arbitrary appended rows themselves describe parity products. Since all old rows are retained, a column in the span of any set of columns can still use only labels of that set. Indeed a label absent throughout the set has a zero row on it.

## A choice on a long support

Work with one oversized direct factor $C$ and remaining allowance $s$ with $`s\ge1`$. Take any current basis of actual columns. Denote the basis coordinates of item $j$ by $`w_j`$. For a promised part $S$ inside $C$, its deficiency is its current rank minus the number of basis items in $S$. There are at most $s$ deficient parts with at most $hs$ basis positions in them. Every other part is spanned by its own basis positions. Call these latter positions ordinary.

Project the columns of the deficient parts to ordinary positions. The rank there is at most $s$, since the projection kills the basis positions of every deficient part. Among those columns with support size at most $h$, at most $hs$ ordinary positions occur in all. Take a basis of their projections, as in [the support bound](../lean/IndependentPacksOfLongParityColumns.lean).

If one $`w_j`$ has more than $`2hs`$ positions, try any $`2hs+1`$ of them, one at a time. At position $b$ append the row

```math
 \lambda_i =
 \begin{cases}
  w_i(b) & \text{if } |\mathop{\mathrm{supp}}\nolimits w_i| \gt h,\\[0pt]
  0 & \text{otherwise}.
 \end{cases}
```

This is zero on every basis item and nonzero on $j$, hence independent. At least one trial is ordinary and outside every short support from a deficient part. In that trial the new row is the coordinate $b$ throughout all deficient parts. On every other part it is zero, because such parts have no long column. Thus its restriction to each part is linear on the current columns of that part and all part ranks stay unchanged. This proves the invariant at $`s-1`$. The implementation also skips duplicate trial rows.

## Closing a small basis

Suppose every support in $C$ has size at most $`2hs`$. The same projection bound now shows that at most $`2hs^2`$ ordinary positions occur in **any** deficient column in $C$. Every ordinary part inside this factor has to be touched by such a position. Otherwise that part is separate in the fundamental graph. It cannot be the whole oversized factor. The total number of labels in $C$ is therefore at most

```math
 D=d(s+2hs^2).
```

Reject on exceeding this bound. There are at most $`\binom D2`$ items left in $C$.

Choose one item $j$ in $C$. Try each independent set of size at most $h$ containing $j$ and using at most $d$ labels. One such set is a basis of the promised part of $j$. For each trial take its span $U$ and the set $J$ of **all** items of $C$ in $U$. This is the flat spanned by the trial set inside $C$. Its labels are exactly those of the trial set by projection to the original rows. In the correct trial, move all of $J$ to the part of $j$. That part gains no rank, other parts only lose columns, and the cap on labels still holds. Delete empty parts.

The nonempty set $J$ is proper since $C$ exceeds the order cap. In the fundamental graph find a nonbasis column $i$ with a supporting basis position $b$ on the other side of this cut. Append the row that equals coordinate $b$ on $J$ and zero outside. In the fundamental dependency of $i$, the column itself and that basis item are the only two with coordinate $b$ equal to one. Just one survives the restriction. The dependency is broken, so the rank increases by one. In the correct trial the row is linear separately on each adjusted part. This proves the invariant again.

The [Lean theorem](../lean/OneExtraDimensionThroughAnOverlappingPart.lean) `crossing` checks the corresponding dimension change over any field. Map one subspace to the graph of a functional and the other to height zero. When the functional is nonzero on some common vector, the old ranks are preserved separately and the joint rank rises by one. The sum over the inside portion of the crossing dependency gives that common vector here. The Lean check concerns the dimension calculation. The choice of a trial and the search are proved above.

In either case the branch count is at most $`(2+dt)^{O(d)}`$. Indeed $`h\le 2d+1`$, and the bounded case tries at most $h$ generators from a set of size polynomial in $d,t$. Recompute every support in the new basis and apply the same argument at most $t$ times. Soundness on **any** accepting branch is the row-dropping argument. Check the actual price on the original columns.

## Why the labels alone do not identify a part

The [signed controls](../experiments/check_repeated_lifts_on_scrambled_parity_products.py) use a common trigger $x=1$. A link $u,v$ with sign $e$ gives $`x(u+v+e)`$. Form two cycles of length eight sharing exactly $u,v,w$, with all other positions private. In the next display each line closes back to its start.

```math
 \begin{aligned}
 &u,\ a,\ v,\ b,\ c,\ p,\ w,\ f\\[0pt]
 &u,\ v,\ g,\ w,\ q,\ i,\ j,\ l
 \end{aligned}
```

All comparisons are equalities except the two incident to $u$ on the second cycle. The first cycle therefore uses the column direction $xu$ and the second uses $`xu+x`$. Those two directions are independent of each other and of the other site directions. In the full vector space this is an incidence matrix of four internally disjoint paths from $v$ to $w$ of lengths $4,4,2,6$. The quadratic label for the two copies of $u$ remains the same. The paired list is maximal by the common trigger and absence of target-target monomials, as in the [ring test](finding-small-parity-parts-with-little-total-rank-loss.md#one-connected-input-with-one-dimension-to-spare). All zero lows with $u$ deleted suffice.

All dependencies select whole paths in even numbers. Global rank is $13$ and the two cycles have rank seven each. For loss at most one, at least two independent dependencies must be inside parts. No three paths fit in a part of order eight, as follows by counting their site labels. The three shortest paths use $9$ labels since the length-two path omits $u$ and only one of the length-four paths contains $u$. With the length-six path, even the minimum $`6+4+2-1-1=10`$ exceeds the cap. Thus two pairs of paths must be kept whole. Joining a length-four path to the length-six one uses at least nine labels. The only possible pairing is the original two cycles.

The flat of the first cycle adds no item. Closing by **labels alone** would also bring in the edge $u,v$ from the second. The first side's rank then becomes eight while the other stays seven. This loses two dimensions instead of one.

## Other exact and physical checks

* At order four the [five triangles sharing an edge](keeping-the-exact-parity-order-at-one-lost-dimension.md#independent-checks) have $75$ optimum partitions of loss two among $198751$ admissible partitions. Adding the independent three-triangle example makes the minimum three by directness. The algorithm rejects allowance two in $17$ nodes and accepts three in $14$. For three triangles, all $16384$ choices of trigger and target signs on the seven products were compared to exhaustive partitions at order three. The minima zero, one and two occurred $13568$, $2688$ and $128$ times.
* Two disjoint cycles of lengths $m$ and $`m+2`$, each with an extra triangle on its closing edge, need one loss each at order three. In each component take as basis the path omitting the closing edge and one extra triangle edge, with the latter first. The longest support uses the path and that extra position. Marking just through that position on long columns destroys the triangle dependency and leaves an oversized cycle. The next coordinate on the path marks both long columns and retains the triangle. For $`m=15,33,94`$ the solver used five nodes including two failed trials. Two long cycles sharing one edge formed a single initial factor. Two lifts sufficed even with two paths of length $109$ and the common edge. On successful runs at minimum allowance the test rechecks **each lift**, including local ranks on the final parts and the representation of every quadratic label.
* The original measured comparison starts with [one private group and a ring of length three](../experiments/check_parity_parts_on_a_ring_of_triangles.py). Attach the five triangles with the same positive trigger $e$ at the monomial $ev$, otherwise using fresh target names. The new cycles meet the ring only at that vertex of the monomial graph, so the direct factors are separate. The same six deletions work and one corner of the private group is omitted before printing. The old ring needs one loss, and the new triangles two, at order four.
* Both sparse mixed siblings have $83034$ physical bits and $92913$ equations. Acquisition uses [the sparse observation reader](../experiments/reading_triangle_components_before_a_physical_pin.py). The enlarged reader admits order seven and loss zero when given four and two. The exact test rejects that request, returning order four and loss three in eight search nodes on raising the allowance by one. With their respective actual losses both solvers take $15$ visits for exclusion and $16$ for a checked physical word. The [two-control test](what-a-negative-midpoint-search-proves-on-the-measured-bits.md) excludes the negative example at observed positions $3,16$. For the positive one, pinning observed bit $12$ to one and trying zero first in the remaining order gives another lift checked on every equation. Positions are zero-based. The general mixed input entry also checked a word on $204$ bits and $238$ equations.

These controls separate exact order recognition from witness cost. No conclusion about the main complexity objective follows.
