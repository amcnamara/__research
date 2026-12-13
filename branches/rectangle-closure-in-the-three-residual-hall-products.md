# Rectangle closure in the three residual Hall products

The [two compulsory priority choices](forcing-the-first-two-reports-on-a-pair-of-hall-blocks.md) leave three products \(I_W\times I_V\) to test at cap 15. The unresolved cost is the maximum number of runs of a fixed selector on a positive chain. Repeated returns to a block are allowed. The five-NOT conclusion on the complete ordered host is settled.

## A repaired meeting point

The earlier assignment on 38 collinear masks per axis failed at the first missing square, mask 6ff6. If the labels are chosen afresh, adjoining 6ff6 on **both** axes is feasible. [Table and independent readout](../experiments/check_rectangle_closure_on_the_residual_hall_products.py) covers all 1,521 pairs and verifies 14,863 strict comparisons. Both prescribed rectangles are the first column. Levels satisfy the deletion bound and its extra unit for aligned doubles or triples, and stay at most 15. The table has 90 points lying strictly between a lower and an upper point both using the opposite tag. It came from a finite Boolean search. The checker reads its bytes directly.

| First mask | Second mask | Previous report | New report |
| --- | --- | --- | --- |
| effe | fffe | 14 A236 | 15 A47 |
| fff6 | ffee | 13 A110 | 15 A47 |
| effe | fff8 | 13 B206 | 14 B244 |
| 6ff6 | fffe | Impossible with the preceding three choices | 14 B244 |

## Reducing all comparisons with local game price at least six

Let \(H_W\) contain the masks in \(I_W\) of game price at least six. Define \(R(x)\) by filling out the **missing** cells of \(x\) to the Cartesian product of their row set and their column set. Retain all permissions outside that product. This is an idempotent map with \(R(x)\subseteq x\), and \(x\subseteq y\) implies \(R(x)\subseteq R(y)\).

A finite local fact makes this operation useful. On the whole four-by-four cube exactly 349 masks have price at least six. The check recomputes the minimum over all legal five-sets of one plus the maximum price after deletion of a required edge, with zero at empty menus. Of the 349, one is full and sixteen are single punctures. The rest have price six. The missing cells lie on one line of length at most three or span exactly two rows and two columns. In the latter case the full missing square also has price six. This verifies \(v(R(x))=v(x)\) on all 349. The operation preserves each membership failure \(W\nsubseteq x\). It preserves the distinction between collinear and noncollinear holes on the residual masks. In particular it preserves the extra local unit in the [inherited lower bounds](expensive-single-permission-deletions-in-the-ordered-hall-clique-relation.md).

Thus any order-compatible level and report assignment on \(R(H_W)\times R(H_V)\) with these floors extends to the whole high-price product. Use the levels and reports at \((R(x),R(y))\). Every chosen five-set is legal on its original block, and a comparable pair with different reports maps to a strict comparable pair. The converse is restriction. At a pair of missing squares choose an arbitrary legal word at level 12. Such a pair is minimal in the reduced product. Every strictly larger element has floor at least 13, so these choices impose no constraints on the others. This last step is only for testing existence on the high-price slice.

| Required cells | Original masks | After closure | Pairs after closure | Pairs of squares | Pairs to test |
| --- | --- | --- | ---: | ---: | ---: |
| 4 and 4 | 164 by 164 | 56 by 56 | 3,136 | 324 | 2,812 |
| 4 and 6 | 164 by 239 | 56 by 83 | 4,648 | 540 | 4,108 |
| 6 and 6 | 239 by 239 | 83 by 83 | 6,889 | 900 | 5,989 |

The problem remaining on those pairs uses only levels 13, 14 and 15. Failure in all three shapes would force 18 on the original host. A successful assignment on any high-price slice would still require a separate extension through the lower local prices. No such extension is assumed.
