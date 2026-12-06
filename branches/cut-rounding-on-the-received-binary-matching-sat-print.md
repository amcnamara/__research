# Cut rounding on the received binary matching SAT print

Suppose every shore element belongs to exactly two triples. Construct a graph with one vertex per triple and one edge per element, joining the two triples that contain it. The three shores color the edges. Each color is a perfect matching, so the graph is cubic. Parallel edges count separately. Let \(h\) be the minimum number of monochromatic edges in a two-coloring of these vertices. The unrestricted weak Boolean optimum of the signed fixed-gauge SAT reduction is **exactly \(2h\) on its compact clauses and \(30h\) on its exact-five regular clauses**. Both native layouts have the same absolute optimum.

There is also a deterministic polynomial-time conversion of solutions. Given the actual signed regular clauses in any switched, permuted numbering and any full Boolean word of loss \(C\), it returns a named source cut of loss at most \(\lfloor C/30\rfloor\). Its new word on the received names has loss exactly thirty times that cut loss. The conversion grants a candidate of known or unknown quality. Finding a minimum cut loss from scratch is the maximum-cut optimization problem on this source class. Deciding \(h=0\) takes an ordinary bipartiteness check. The mixed-arity NP-hard gap has its earlier constants. [Fixed-gauge compiler](a-positive-loss-gap-on-exact-five-sat-with-fixed-rainbow-phases.md) · [Anonymous chart recovery](recovering-the-matching-and-a-boolean-word-from-the-fixed-phase-sat-print.md)

## Rounding an arbitrary compact word

Call an edge good when its 483 signed compact clauses all succeed. Each vertex touched by a good edge has a well-defined role \(r_v\in\{0,1\}\) and level \(c_v\in\mathbb F_3\). Read them from the actual six-site banks of that block. The two endpoint roles on a good edge are opposite at a common level. Since the three occurrences of a vertex share their banks in a triangle, any two good occurrences give the same label. Each other incident edge has at least one bank constrained by that label. This argument examines all private clauses before declaring an edge good. [The signed local cost table and its unrestricted SAT test](the-unrestricted-loss-of-the-four-even-rainbow-triples.md)

Take one independent fair bit \(Z_c\) for each of the three levels. Give a touched vertex the source bit \(r_v\mathbin{\mathrm{xor}}Z_{c_v}\). Give every untouched vertex its own independent fair bit. For each edge the expected monochromatic indicator is at most half the number of its failed compact clauses.

| Actual endpoint information | Twice the monochromatic probability | Lower bound on failed clauses |
| --- | ---: | ---: |
| Two anchors, opposite roles and equal levels | 0 | 0 |
| Two anchors, equal roles and equal levels | 2 | 2 |
| Two anchors, unequal levels and equal roles | 1 | 1 |
| Two anchors, unequal levels and opposite roles | 1 | 2 |
| At least one untouched vertex | 1 | 1 |

An untouched vertex has no incident good block. Its fair bit is independent of the other endpoint because the edge has distinct ends. Each row of the table may be summed over the actual edge multiset without any independence assumption between edges. The conditional method fixes the coins one at a time. Edges to a still-free, different coin keep probability one half. Edges using the same coin at both ends have a constant cost. Among the newly determined edges let \(z,o\) be the counts that would be monochromatic if the coin were zero or one. Set it to the cheaper value, using zero on a tie. This replaces \((z+o)/2\) by \(\min(z,o)\). The final cut costs at most half the compact loss. The implementation puts each edge in one list, indexed by the later coin. After naming and sorting, this rounding step takes linear work. Lean checks the 49 possible endpoint conditions over the 32 assignments to their possible coin bits, and the one-coin conditional inequality. [Formal local rounding](../lean/BinaryMatchingWeakCut.lean) · [Conversion on numbered clauses](../experiments/rounding_unrestricted_binary_matching_words_on_the_received_sat_print.py)

## The fifteen physical copies

The existing signed inverse recovers the gauge, ordered endpoint maps of every block, source vertex names, and a legal assignment of the three sheet levels for the padding. Its local correspondence rechecks all signed clauses of each template. The repair groups blocks that share physical bank sites to recover the individual compact copies. Copies of one old connected component have the same set of recovered element names. Run the compact rounding independently on its fifteen copies, using the offered bits after gauge normalization. Take the cheapest returned cut for that component, breaking ties by its named bit sequence. If the unpadded losses were \(C_i\), the selected cut loss \(h'\) satisfies \(30h'\leq\sum_{i=1}^{15} C_i\). Combine the selected cuts of different components. Padding on the supplied word has nonnegative loss.

Conversely the existing source extension costs exactly two per monochromatic arity-two element per copy. On three sheets its phase levels rotate, every site appears true on at least one sheet, and it satisfies every actual positive padding clause including the shifted repetition indices. It restores the site switches at the end. Applied to the rounded cut, it therefore costs at most the offered unpadded loss. Applied to an optimal cut it attains \(30h\). The earlier pointwise native completion transfers the equality and the constructive upper to both physical layouts. The public repair consumes the regular ternary list and a word on that list. Acquiring such a word at a prescribed quality is a separate input condition. [Anonymous inverse and padding certificate, b880c3d7](../experiments/inverting_the_fifteen_copy_fixed_phase_matching_print.py) · [Pointwise native word theorem](lean-pointwise-loss-for-both-five-row-printers.md)

## Measurements on signed clauses

A connected simple 12-vertex graph has six edges of each shore color, a single automorphism even after removing the colors, and \(h=2\). Exactly two of its 4,096 cuts attain the optimum. The checker lists all 18 edges. One explicit assignment of roles and levels produces 19 compact failures, including six anchored vertices at two different levels. Reporting those roles with zero on untouched vertices costs 11 source edges. Level flips and the independent free-vertex choices meet the half-loss guarantee.

On the same anonymously renumbered 191,700 regular clauses, three supplied words gave the following actual scores.

| Supplied word | Full input loss | Unpadded input loss | Recovered cut loss | Rebuilt regular loss |
| --- | ---: | ---: | ---: | ---: |
| Mixed levels | 285 | 285 | 2 | 60 |
| Optimal extension | 60 | 60 | 2 | 60 |
| Independently damaged sites | 2,836 | 1,784 | 4 | 120 |

The pre-existing source-only entry returned 180 on these same clauses. The new entry also reads the supplied weak word. For the first two inputs we completed every private register and rescored all 3,642,300 bare and 4,792,500 decorated clauses. The output loss was 60 in all four cases. On two disjoint four-triple components the best cut among the externally aligned whole copies cost five. Choosing separately on the recovered component names gave cost four, improving the regular word from 168 to 120. [Executable graph, adverse words and full native checks](../experiments/check_cut_rounding_on_the_binary_matching_print.py)

For a connected family, begin with \(k\) disjoint copies of \(K_4\). Replace the edge \((0_i,1_i)\) in each copy by \((0_i,1_{i+1})\) cyclically, in the same shore. Each cell retains five edges including a triangle, so it costs at least one. Exactly one internal failure requires a balanced cut with \(0_i,1_i\) equal: deleting one edge from a full \(K_4\) can attain one only by deleting a monochromatic edge of an optimal two-against-two cut. Alternating the common bits between cells then satisfies all connectors for even \(k\), and all but one for odd \(k\). For odd \(k\) the equality requirement rules out cost \(k\). Thus \(h=k+(k\bmod2)\). The regular optimum grows as \(30(k+(k\bmod2))\). The independent two-state count checked the first 64 sizes. At three cells the anonymous full regular word attained 120.

Lean 4.19 checks `BinaryMatchingWeakCut.fair_edge_bound` and `BinaryMatchingWeakCut.fixing_one_coin`. The first declaration reports only `propext`. The second reports `propext` and `Quot.sound`. The source-to-print map and arbitrary-private block floor are the hypotheses supplying the last column of the rounding table.
