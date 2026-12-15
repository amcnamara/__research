# Keeping the exact parity order at one lost dimension

December 15, 2026. Family 947. [The public recovery algorithm](finding-small-parity-parts-with-little-total-rank-loss.md) preserves the allowed total loss and can enlarge the groups. I checked its guarantee independently. At loss at most one an additional test keeps the original order bound as well.

## Input and comparison

Use the measured paired products of the [mixed reader](one-remote-payment-for-each-missing-parity-product.md). Each item $j$ has a nonzero binary column $`v_j`$ comprising **all** its Boolean polynomial coefficients, including the affine part. Its labels are its two quadratic monomials. The order of a part is the size of its label union. Different parts may use the same label. For ground set $E$, rank $r$ and order cap $d$, seek a partition $`\mathcal P`$ with every part of order at most $d$ and

```math
 \ell(\mathcal P)=\sum_{S\in\mathcal P}r(S)-r(E)\le 1.
```

[The exact test](../experiments/obtaining_exact_parity_parts_at_one_lost_dimension.py) returns such a partition or certifies none exists in $`2^{O(d)}\mathrm{poly}(L)`$ time on input length $L$. Filtering candidate readings by this test leaves the deletion and low-word promises of the mixed reader in effect. An impossibility for this partition test alone gives no SAT verdict.

I searched for fundamental graphs, binary matroid splits, rank connectivity and labelled partitions. [Aprile and Ronco, preprint version 1, Theorem 1](https://arxiv.org/pdf/2611.23624v1#page=4) identifies the components for every basis. That changed the first test to one large connected component with many possible bases. [Jeong, Kim and Oum, version 3, Theorem 1.1](https://arxiv.org/pdf/1711.01381v3#page=2) control individual cuts of a tree. [Aigner-Horev, Diestel and Postle, version 2, Theorem 1.1](https://arxiv.org/pdf/1201.1135v2#page=3) give the canonical tree with adhesion two. The [archived rank minimization](two-hidden-parities-from-a-cut-between-choice-columns.md#terminal-circuits) handles two groups with terminal constraints. Here the number of groups is free and every label union must fit while the **sum** has just one extra dimension. I grant the [prior comparison on acquiring a mixed map](recovering-choice-paths-after-every-parity-is-eliminated.md#why-the-usual-algebraic-comparisons-give-different-costs). Priority remains open.

## A row that is linear on every part

Direct summands are found by joining each column to its supporting basis items. A zero column after a quotient forms a singleton. Intersecting each proposed part with the direct summands preserves total loss and can only decrease order. Splitting any connected summand into multiple parts costs at least one, by the same component characterization. Return the components if they all fit. Reject if two are oversized. Otherwise solve just the oversized component.

Fix any column basis $B$ there, write $`w_j`$ for the coordinates of $`v_j`$, and suppose a feasible partition exists. Its loss is exactly one. The nonnegative integers $`r(S)-|S\cap B|`$ sum to one. There is one deficient part $X$. Every other part spans only its own basis positions. On deleting the coordinates $`X\cap B`$, the columns in $X$ have rank one, so every nonzero projected column is the **same** vector $g$ over $`\mathbb F_2`$. Every other part contains a basis position hit by $g$. Otherwise it would be a separate summand.

If there are at least three parts, choose two such positions $`b,c`$ in different nondeficient parts. Try all pairs without knowing the partition. Append the row

```math
 \lambda_j=w_j(b)w_j(c).
```

It vanishes on $B$ and is nonzero somewhere, so the full rank increases by one. On $X$ it is precisely coordinate $b$, and on every other part it vanishes. Hence every promised part keeps its rank. In the augmented matrix the parts now form a direct sum. Its connected components refine the promised grouping, even if the exceptional part had disconnected internal pieces. Accept any nonzero trial row whose resulting components fit. For any such trial, dropping the row costs at most one in total since the original part ranks can only decrease and the full rank drops by one. This polynomial test applies without a size bound on the oversized component.

## When only two groups fit

Two groups can use at most $`2d`$ labels in total. If more occur and the preceding test failed, reject. Otherwise the component has rank at most $`4d+1`$ by the [product rank bound](finding-small-parity-parts-with-little-total-rank-loss.md#recovering-the-parts). For $b$ labels in $c$ connected groups of the product graph, the quadratic projections have rank at most $`b-c`$ and involve at most $`b+c`$ sites, leaving one constant coordinate.

For a two-way solution the spans $`U,V`$ intersect in a line. Try every nonzero $z$ in the span of the component and project with kernel $`\langle z\rangle`$. When that line is the true intersection, the two images are disjoint. Thus it suffices to assign **whole** direct summands of this quotient to the two sides. Retain one assignment for each ordered pair of label unions, starting with two empty sets. Add each summand to either side and drop any state exceeding $d$ there. At most $`4^{2d}`$ states occur per candidate. Projected zeros keep their original labels. Both final sides must be occupied because the component was oversized.

Conversely, any assignment found this way has disjoint image spans. In the original columns their intersection lies in the one-dimensional kernel. The dimension formula gives loss at most one. This proves completeness and soundness, including the case where several direct summands in the quotient individually use the common line upstairs. We charge the **two final unions**.

[The Lean checks](../lean/OneDimensionBetweenTwoParts.lean) `separate` and `originalCost` prove the forward and reverse linear algebra over any field. Lean 4.19.0 with `--trust=0 -DwarningAsError=true` reports only `propext`, `Classical.choice` and `Quot.sound`. The choice of the binary row and the enumeration are mathematical arguments with executable controls.

## Independent checks

[The enumeration](../experiments/checking_recovered_parts_by_enumerating_their_total_loss.py) starts from forbidden words, evaluates the whole Boolean truth table and counts its distinct linear combinations by set union. Each polygon edge asks two bits to agree when a common selector is one. A nine-cycle has one or two triangles attached along edges. At order three the exact numbers of partitions are

| Columns | Bases | Loss one | Loss two | Loss three |
|---|---|---|---|---|
| 11 | 26 | 34 | 343 | 0 |
| 13 | 75 | 21 | 272 | 1,710 |

I replayed the [parent algorithm](../experiments/recovering_a_low_loss_partition_of_parity_products.py) at each basis and 50 further orders per instance. Every one of the 201 runs returned loss one. In 22 runs two long columns had rank two before the repair. It recovered orders four or five there. The extra row recovers order three on the displayed inputs.

The four triangles sharing a common edge in `fan(4)` force the second test for the displayed basis. The common edge and one spoke per triangle form the basis. Each nonzero trial marks only one remaining spoke, leaving the three other triangles joined on five labels. At order four there are six legal partitions of loss one. Quotienting by the common edge exposes the four pairs of parallel spokes and the labelled zero. Assigning two pairs to each side succeeds. With five triangles all 198,751 partitions meeting the order bound have loss at least two and the algorithm rejects. Changing both bits of every gate on the same five edges of `fan(2)` gives 1,024 controls at order three. The exact table gives 960 direct and 64 requiring one loss, all recovered.

[The signed test](../experiments/replaying_a_rank_loss_allowance_on_scrambled_signed_controls.py) uses seed 9162 on the [ring and lock printer](../experiments/check_parity_parts_on_a_ring_of_triangles.py). Acquisition sees just the dimension and rows. For comparison I transport the original corners across the recovered permutation and rebuild the two forbidden words of each gate. I eliminate rows of values at inputs of weight at most two, which determine every Boolean quadratic by successive differences. Both trials use the same [solver](../experiments/charging_one_hidden_corner_per_missing_product.py) at six plus the measured loss.

| Printed bits | Rows | Rank | Parent order and loss | Exact test order and loss | Calls on false and true |
|---|---|---|---|---|---|
| 33,324 | 37,383 | 41 | 6 and 0 | 3 and 1 | 15 and 15 |
| 147,066 | 164,361 | 60 | 6 and 1 | 4 and 1 | 23 and 12 |

Both trials gave the correct exclusions and witnesses. Each positive lift passed all original rows and the original forbidden-word check. The narrower groups did not reduce calls here. On the smaller instance they spent one additional dimension within the allowance. The exact procedure concerns the order cap under loss at most one. It gives no general per-cut or proof-degree assertion and leaves the complexity objectives unchanged.
