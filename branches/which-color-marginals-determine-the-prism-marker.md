# Which color marginals determine the prism marker?

December 13 UTC, family 947. Independent verification of the [joint completion table](../experiments/shared_color_completions_at_the_prism_marker.py) at `3d389b5b`. The input here is the recovered labelled quotient, with its ordered marker. The [three-cycle reduction](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md) supplies physical multiplicities. The calculations below do not infer the labels from printed clauses.

**Result.** For every \(k\ge2\), take two pieces joined on \(2(k+1)\) third-shore colors. Give a reader the entire left piece, the cut and its occurrence labels, and the right counts on every subset of fewer than \(k\) cut colors. The counts may distinguish individual occupied incidences of the queried colors. They may also condition on one specified guard. Two continuations have identical answers to all these queries, including the total right weight. Yet the joined counts \((Z_0,Z_1)\) are \((1,2)\) and \((1,0)\). This holds on linear cubic quotients with a common unmarked default. Expanding either quotient gives an admissible linear program with successor cycles of length three and a prescribed class order. Its only change is at 24 successor images.

The distinction concerns what a message across this cut reveals. Reading the right piece directly, changing the partition, asking for one long parity, or carrying the full joint table can all separate these examples. In particular it is not a lower bound for general marker sampling. A separate [proposal bound](separate-proposals-on-a-colored-matching-ring.md) prices independent draws across a cut.

## Direct count check

A label is a hyperedge \((u,v,c)\). Its first two projected endpoints must be matched once and its color must occur once. A complete matching of \(n\) edges using all \(n\) colors oddly must use each exactly once. On a partial matching the distinction matters. The [first checker](../experiments/check_marker_marginals_across_repeated_color_joins.py) tries every pair \(T\subseteq S\) of labelled edge sets on the two twelve-block inputs, with and without colors. It requires exactly one use of every row supported in \(S\), and at most one of each crossing row. It records the marker bit in \(T\) and all used crossing incidences by **row**, retaining source multiplicity when the keys coincide. The table from the signed solver, assembled in reverse order on \(S\), agrees on every entry including empty support. Parallel identical triples have separate label bits. The four runs visited 2,125,764 pairs, kept 220,105 and produced 181,486 distinct keys summed over the cuts.

The direct joins give \((6,8)\) on both endpoint projections and \((1,2),(1,0)\) with colors. The contracted twelve-block rows contain repeated intersections. Their expanded circuits are linear. On the ring of \(m\) Latin blocks, private colors 0 and 2 force a rotation. The remaining transfer is binary, indicating selection of the exchanged edge. The transfer bits must coincide around the ring. They have multiplicities two and one per block, respectively. With that edge marked, the weights are \((2^m,1)\), checked on a cut through \(m=33\) and directly by endpoint choices through \(m=4\).

## A four-color collision arbitrarily far away

The first checker gives explicit linear pieces and verifies their following short lists by endpoint enumeration. The four-row left piece has two private colors. Keeping each of these odd gives one unmarked use of colors \(\{1,3\}\) and one marked use of \(\{0,3\}\). The marker is edge 4, numbering from zero.

On the right use two \(3\times3\) Latin blocks. In each block assign private colors to the old 0 and 2, and distribute the three occurrences of old 1 among the crossing colors. The three surviving rotations select one occurrence apiece. The two lists of choices on the blocks are

\[
  (0,1,1),(2,3,3)\qquad\text{or}\qquad (0,3,3),(2,1,1).
\]

Both have nine completions with one-color totals \((3,6,3,6)\). Both supply \(\{0,2\}\) once in the same default way. The required set \(\{1,2\}\) has multiplicity two in the first and zero in the second. The first two endpoint projections are identical even as labelled graphs and give \((216,108)\) without colors. This collision is visible to a two-color test.

One relay on each color uses the checker's five-row block. Four private odd colors leave one use on its input or its output, with weight one each. Orient the contact of degree one toward an upstream degree-two contact, or reverse the two contacts if upstream degree is one. This preserves degree three and exactly the upstream choice of usage at the new output. Arbitrarily many layers can therefore separate the change from the fixed marker. The two inputs differ at four edge colors. In their expanded programs this changes eight successor images. At depths \(0,1,2,6,12\) the least distances to a changed label were \(2,4,6,14,26\) in the graph of labels sharing a row. The comparison applies the full join after every layer, checks the joint state counts on each side, unranks every full completion and tests the common default, linearity and three-cycle lift. The sequential table width was at most 16 on these tests.

## Increasing the required order

Use guard \(g\) and data \(x_1,\ldots,x_k\). The right side with sign \(d\) has one default at \(g=0,x=0\), and one completion for each \(g=1,\ \bigoplus x_i=d\). The left side fixes \(x=0\) and has one or two completions according as \(g=0\) or 1. Identifying corresponding ports gives the claimed totals. On the live right arm every assignment of \(r<k\) data bits has \(2^{k-r-1}\) completions, independently of \(d\). The default contributes one identical atom. The parity of all \(k\) bits separates the choices on the live arm.

Here is a positive exact-one construction. Write \(E(a,b,c)\) for a sum of one and introduce true \(T\) and false \(F\) by \(E(T,F,F)\). Start each side with \(E(\bar s,s,F)\) for \(s=g,x_1,\ldots,x_k\), then the constant row. Each bar is a separate name constrained by its row. On the left add \(E(T,x_j,F)\) and one row \(E(\bar g,z,w)\). On the right add \(E(\bar g,x_j,r_j)\) at each bit. For parity combine inputs \(a,b\) into \(c=a\oplus b\) using
\[
 E(\bar a,u,v),\qquad E(\bar b,v,w),\qquad E(\bar c,u,w).
\]
At most one of \(u,v,w\) can be true. The four choices including none give the four possible triples of even parity with unique extension. Chain from \(x_1\) through \(x_k\) using one fresh complement for each intermediate output. Use \(T\) as the last complement when \(d=0\) and \(\bar g\) when \(d=1\). All auxiliary bits are now counted. Duplicate each entire row list. Every name appears in at least two rows, with its default truth in the first position if true. For the repeated \(F\), the two slot groups each span both copies, so ordering occurrences first by slot and then by row never makes successive occurrences lie in one row.

## Exposing a port without losing the tag multiplicity

Apply the [successor split](../experiments/linear_positive_triples_on_a_programmable_prism.py) to each list. Order the resulting rows by the three partitions, with true slot first and the original guard occurrence preferred among false slots. Apply the split again, this time cycling through the three row classes. Both steps preserve solutions bijectively. In one nine-site block the first two classes make the three slot vectors \(X,U,V\) a permutation matrix. At slot \(j\) the third row is
\[
        (Y_j,V_{j+1},U_{j-1}),\qquad Y_j=X_{p(j)}
\]
using local cyclic indices for the tags and the global successor for \(p\).

For each dedicated rail row of zero-based index \(i\), take the pure \(X\)-row of its first split. This is block \(3i\) of the second split, in its first class of blocks. Expose the third check at slot 1 there, index \(9i+1\). These exposed positions are on distinct three-cycles. Each block has at most one slot on any of the touched cycles taken together. Indeed each occurrence belongs to one first-class triple, and every second- or third-class triple of the first split contains just one pure \(X\) name. The two other slots of each block are therefore on fully tested cycles.

Keep only odd occupancy at the unexposed third checks. If the one of \(X\) is at \(h\), the orientation \(U_{h+1}=V_{h-1}=1\) requires \(Y=X\) by parity. The reversed orientation puts two tags into slot \(h\) and no tags elsewhere, requiring \(Y_j=1\) at every tested slot. Thus \(X_j\le Y_j\) at each tested slot. On a fully tested cycle these inequalities force equalities. Every block has two such slots, so the reversed orientation would require two ones of \(X\). Only the canonical orientation remains. The other two equalities around each touched cycle imply the missing equality. This proves that private odd checks, and hence also private exact checks, give all original matchings with the original multiplicities. The [Lean theorem](../lean/PrismColorMarginals.lean) `PrismColorMarginals.projected` proves this implication and its converse from the endpoint, three-cycle, spacing and clean-slot hypotheses. The geometric realization of those hypotheses is the preceding argument.

The dedicated row has states 100 or 010, with \(F=0\). The exposed triple is consequently \((s,1-s,0)\). On the left and right replace the exposed triples by
\[
  (Y_L,V_R,U_R),\qquad (Y_R,V_L,U_L).
\]
Each is a color of total degree three. Together they enforce equality of the two ports. The endpoints remain disjoint between halves. The two tag sites already shared their original third row, and the incoming site is from the opposite half. Linearity is preserved. On the right the ordered incidences of either crossing color depend only on that one port bit. Hence any marginal seeing fewer than \(k\) crossing colors sees fewer than \(k\) data bits even if it is told the guard. No internal label list or internal-row responses are included in this interface.

There are \(2k+3\) original left rows and \(5k-1\) right rows before duplication. Two splits give a linear cubic quotient on \(162(7k+2)\) labels. To require the prescribed order of three-cycles, split the joined rows once more by class, putting the common default first and keeping the guard in the second slot of the first row. The guard still reads source number 4. The final number of service blocks equals the number of quotient labels.

The only change in the original rows is the last output complement in both right copies. In each copy three successors change, at the constant \(T\), the last \(\bar g\) before insertion, and the moved output itself. All six changed slots are default true. They permute the first entries of six third-class triples. On splitting by class, moving a name among third-class positions changes both the predecessor leading into it and the image leading out, giving twelve changes. None touches the exposed positions in first-class blocks. The same doubling in the last split gives 24. No position changes its default truth.

## Law and verification boundary

Grant the registered [logical and named lift count](linear-three-use-prism-services-with-a-fixed-default-and-two-unmeasured-names.md#physical-weights-and-the-conditional-consequence). Each complete matching contributes \(2^V3^{U+3}2^{29N-r}\) physical floor words for \(V\) source sites, \(U\) spare edges, \(N\) bundles and lane rank \(r\), with one selected old shore. It has the prescribed XOR with the same output polarity in both instances. Thus the normalized floor probabilities are \(2/3\) and zero. At the registered temperature each moves by at most \(2^Nw^{2N+31}<1/12\) for \(0<w<2^{-7}\). The two target probabilities stay more than \(1/2\) apart. One law based only on the identical messages cannot be within total variation \(1/4\) of both. This comparison neither needs nor supplies a new physical parser.

The [second checker](../experiments/check_high_order_marker_marginals_on_linear_prism_colors.py) enumerates entire named matching supports with Z3, enforcing the endpoint partitions and only the private odd checks. It blocks every found support and requires UNSAT at exhaustion. These are computational checks without a separately checked UNSAT certificate. At \(k=2,3,4,5\) the right matchings numbered \(3,5,9,17\) on both signs, with \(7,37,176,794\) agreeing lower-order marginal tables. It tests every left/right compatibility and every completed service lift and inverse. The old global parity decision returned rank cap at minimum ranks \(544,783,1022,1261\). The component decision gave “nonaffine or over cap” in all eight cases. These are one-matching callers. Neither is a count oracle. A representation that retains the guard and its data parity suffices here, as does the unrestricted [full table](../experiments/shared_color_completions_at_the_prism_marker.py) when its cost is paid. Only the smaller cases above were run through that general table.

From the repository root with Python 3, NetworkX, NumPy, Z3 4.15.4, and Lean 4.19.0 run

```sh
OPENBLAS_NUM_THREADS=1 python3 -Bu experiments/check_marker_marginals_across_repeated_color_joins.py
OPENBLAS_NUM_THREADS=1 python3 -Bu experiments/check_high_order_marker_marginals_on_linear_prism_colors.py
lean --trust=0 -DwarningAsError=true lean/PrismColorMarginals.lean
```

Signed sources are `a6797bb8`, `f86b3955` and `b6b7eb59` respectively. All three printed Lean axiom checks are empty. The SAT enumerations, compiler indexing and transfer to the registered law are outside that formal claim.
