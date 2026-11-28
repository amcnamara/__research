# Exact winding transport near twice the circumference

Given **one** exact trivial-sector draw on the four-row torus, a polynomial-time randomized editor with expected polynomial bit cost produces the exact twisted native law at \(t=2^{-256}\). Its hard budget is

\[
                 (2+1/90)w+41
\]

axis-edge changes on every draw, for every \(w\ge3\). Conversely, at any hard budget \((2-1/256)w+O(1)\), a single target record has more probability than its entire accessible source neighborhood for all sufficiently large \(8\mid w\). Even a polynomial number of trivial candidates cannot preserve that target marginal. The exact coupling question at \(2w+O(1)\) remains between these bounds. At the finite widths three and four the minimum radii are seven and ten. The lower bound concerns exact equality of the laws; the earlier bound through \((1+127/512)w\) establishes exponential reverse importance moment. [Earlier native repair bound](periodic-native-words-at-the-adaptive-winding-radius.md) · [Printed full-law model](cold-clause-histograms-in-the-periodic-winding-sector.md)

## Moving mass toward lower energy

Use one four-bit spin column per horizontal position and fix its first spin at the origin to zero, identifying the two global lifts. For sector \(s\) the vertical defect mask is \(\nu_s(z)_i=z_i\oplus z_{i+1}\oplus s{\bf1}_{i=3}\). Horizontal defects at the next join are \(z_j\oplus z_{j+1}\). Let \(D_s\) count all such axis defects, and write

\[
 L_0(y)=D_0(y),\qquad L_1(x)=D_1(x)-w,\qquad
 m_s(v)=t^{L_s(v)}/\bar Z_s .
\]

There are \(M=2^{4w-1}\) pinned words in each sector. Both \(\bar Z_s\) are at least one and at most \(8(1+t)^{4w}\). The upper bound comes from the row sums of the normalized sixteen-column transition matrix and the factor one half for global spin reversal. The two sector partitions and exact pinned draws take polynomial bit work by periodic transfer. Cross-sector edit distance is \(D_1(x\oplus y)\). [Exact sector transfers and native lifts](fluctuating-winding-walls-on-the-cold-four-row-torus.md)

Call a record high if \(L_s>w/2\). Each high record \(v\) has a polynomially computable opposite-sector parent \(P(v)\) within the claimed budget with

\[
                       L_{1-s}(P(v))\le L_s(v)-w/60 .                 \tag{1}
\]

Two low records in opposite sectors are within \(2w\) of each other because their total axis weight is at most \(2w\). Write \(b=91/90\) and \(B=\lceil bw\rceil+20\) for the parent construction.

For a high source \(y\), take initially the target with the same spin columns. It differs by one straight seam of length \(w\). Its excess is a sum of nonnegative charges \(s_j=|\nu_1(y_j)|-1+|y_j\oplus y_{j+1}|\), bounded by six each, with total at most \(D_0(y)\). Setting target columns to zero on an interval spends these charges on edits and saves them from the target excess, apart from at most four per boundary join in either total. If the total charge is at most \(B\), clear the whole word. Otherwise take a prefix with charge in \([B,B+6]\). Both cases give (1) within the budget.

For a high target \(x\), let \(v=w^{-1}\sum_j|\nu_1(x_j)|\in[1,3]\), \(k_j=|x_j\oplus x_{j+1}|\), and \(L=D_1(x)-w\). Choose a straight crossing row maximizing its number \(m\) of vertical target defects. Let \(g\) be its constant height and \(\delta'=2(1-m/w)\). Then \(\delta'\le\delta=2-v/2\in[1/2,3/2]\). The tentative source \(x\oplus g\) is at distance \(w\) and has energy \(L+\delta' w\).

Build a second source \(z\) consisting entirely of uniform four-bit columns. Start its sign at zero. Toggle its sign at an even number

\[
             k=2\left\lfloor\frac{(\sum_j k_j-3w)_+}{8}\right\rfloor
\]

of joins with \(k_j=4\), taking the first such joins. There are enough since \(\sum_j k_j\le3w+\#\{j:k_j=4\}\). A selected join changes four target defects into zero edits when comparing to \(z\). At column \(j\) put

\[
 c_j=|\nu_1(x_j)|-1+k_j-4{\bf1}_{j\ {\rm selected}},\qquad
 s_j=c_j+2{\bf1}_{\text{crossing row absent in column }j}.
\]

On switching from \(x\oplus g\) to \(z\) these are the additional distance and the source-energy saving, when the join takes both endpoints from the chosen alternative. All charges are nonnegative, \(c_j\le6\), and \(\sum s_j=C+\delta' w\) for \(C=\sum c_j=L-4k\). The uniform sign changes ensure \(C\le(6-2\delta)w+8\), since the remaining charged horizontal total is below \(3w+8\). If \(C\le B\), use \(z\) throughout. Its energy is \(L-C\), and \(C>w/2\) since either \(k=0\) or the remaining charged horizontal total is at least \(3w\).

If \(C>B\), there is a cyclic interval of cost at most \(B+12\) and saving at least \(B(C+\delta'w)/C\). Arrange the columns as contiguous intervals of lengths \(c_j\) on a circle of circumference \(C\), placing each zero-cost column at its boundary point. A uniformly positioned arc of length \(B\), expanded to whole columns, includes every column with probability at least \(B/C\). Its two endpoint columns add at most twelve cost. Consecutive zero-cost columns can all be included when their point is reached. The maximizing discrete interval is computable with two pointers. Use \(z\) on it and \(x\oplus g\) elsewhere. The two mismatched choices at its boundary joins cost at most eight additional edits or eight in source energy. The distance is at most \(w+B+12+8\le(2+1/90)w+41\).

Relative to the original excess \(L\), the energy decrease is at least \(B-\delta'w(1-B/C)-8\). For \(C>B\) substitute the larger \(\delta\) in the negative term. Replacing \(C\) in the resulting lower bound by \((6-2\delta)w+8\), and then omitting its final eight, costs at most \(8b\delta/(6-2\delta)^2<2\) in the term with numerator \(bw\delta w\). The extra 20 units in \(B\) pay for this and the boundary charge. Finally the function

\[
              b-\delta+\frac{b\delta}{6-2\delta}
\]

decreases for \(1/2\le\delta\le3/2\), since \(6b<9\). At \(3/2\) it equals \(3(b-1)/2=1/60\). This proves (1) on the whole high set. A global complement after either construction restores the pin without changing any defect. [Parent maps and interval implementation](../experiments/near_double_width_winding_transport.py)

## Sampling the exact coupling

For \(w\ge16\), every child \(u\) and its parent \(v\) satisfy

\[
 M\,m(u)/m(v)\le4(1+t)^{4w}2^{(4-256/60)w}
             \le4\,2^{-w/4}\le1/4 .
\]

Here \(m\) denotes the atom mass in the record's own sector. On the bipartite graph of the two sectors, assign each high vertex's remaining mass to its parent in decreasing order of excess. Incoming mass at \(v\) is at most \(\sum_{u:P(u)=v}m(u)\le m(v)/4\), because there are only \(M\) candidate children. Residual masses are therefore nonnegative. After matching all high vertices, the remaining masses on the two low sets have equal totals. Match them by the product of their normalized residual laws. Every edge of this transport pays the claimed hard radius.

The following implementation samples the conditional transport for a specified source without listing either sector. At a vertex \(v\), draw one uniformly random pinned candidate \(u\) from the opposite sector. If \(u\) is a high child with parent \(v\), accept it provisionally with the integer-computable probability \(M m(u)/m(v)\). Keep it if an independent application of this same incoming-child test at \(u\) returns no child. By induction in decreasing excess, the probability of choosing \(u\) is exactly its residual mass divided by \(m(v)\). Upon a recursive call the excess rises by at least \(w/60\), so the depth is at most 481. At a high source with no chosen child emit its parent. At a low source with no chosen child, draw independent exact target records until one is low and its incoming-child test returns none. Each attempt succeeds with probability at least \((3/4)(1-2^{-124w})>1/2\) since \(m_s\{L_s>w/2\}\le 2^{4w-1}t^{w/2}\). The only unbounded retry has bounded mean. Every comparison uses integers of polynomial bit length.

For \(3\le w<16\) the replica transport below already fits the same budget. After obtaining target defects, draw a fair overall spin and the \(48w\) independent fair pads. The remaining diagonal differences are forced. This gives every original native word its exact target probability, with no edits charged to freely chosen lifts. The distance guarantee is on the two specified axis-edge defect records. [Full generator](../experiments/near_double_width_winding_transport.py) · [Printed native scopes and loss](cold-clause-histograms-in-the-periodic-winding-sector.md)

## A fast wall and the lower transport bound

Order the eight one-defect spin heights as \((0,1,3,7,15,14,12,8)\). For \(8\mid w\) take the target \(x_j\) at position \(3j\bmod8\). Each join changes three horizontal bits and there is one vertical defect per column, so \(L_1(x)=3w\). For a trial source \(y\), put \(d_{\rm edit}=D_1(x\oplus y)\). The following integer action is nonnegative on every closed source word:

\[
                       2D_0(y)+3d_{\rm edit}-12w\ge0 .               \tag{2}
\]

For a finite certificate use the 128 states \((j\bmod8,y_j)\). An arc carries twice the source column-plus-join energy plus three times its edit column-plus-join energy, minus twelve. The checker relaxes integer vertex potentials from zero, then verifies all 2,048 reduced arc costs are nonnegative. The potentials cancel on closed paths. If \(K\) has entries \(16^{-\text{reduced cost}}\) on those arcs, the exact positive vector \(u=K^8{\bf1}\) satisfies \(Ku\le(8/3)u\). This proves the stronger counting bound

\[
  \sum_y t^{[2D_0(y)+3d_{\rm edit}-12w]/2}\le128(8/3)^w .
\]

Indeed \(\sqrt t\le1/16\) and the sum is bounded by the entire nonnegative periodic trace, with all roots and phases. The computed vector bounds every diagonal entry of the powered matrix by \((8/3)^w\).

At radius \((2-\eta)w+C\) the source mass in the target's ball is consequently at most \(128(8/3)^w t^{(3+3\eta/2)w-3C/2}\), using \(\bar Z_0\ge1\). The target atom has mass at least \(t^{3w}/[8(1+t)^{4w}]\). At \(\eta=1/256\) the ratio is exponentially small because \((8/3)^2(1+t)^8<8\). A union over polynomially many source marginals preserves this shortage. Exact output would require the entire target atom to be supplied by its ball, proving the claimed lower bound. [Reduced costs and Perron certificate](../experiments/check_exact_winding_transport.py)

## A second exact coupling and the finite periods

For a simpler all-width editor, take the caller's trivial draw \(y\) and draw one independent exact twisted auxiliary \(x\). In their symmetric difference choose a minimum-cardinality subset \(F\) that is flat and has the twisted periods. The difference itself is feasible. Compute \(F\) by sixteen-state periodic shortest paths with the two subset constraints on each column and join. Choose ties as a deterministic function of the difference. Exchange the edges of \(F\) between the replicas. Each transferred edge was occupied by exactly one replica, so the sum of native axis energies is preserved. Exchanging the replica names returns to the original ordered sectors. The transformation is an involution since the difference is unchanged. It preserves the product of the exact sector laws, hence the switched word coupled to the original \(y\) has the exact twisted marginal.

On the dual square torus the edge set \(F\) has even degree at all vertices. Its cycle space injects into the two binary torus periods. Any nonzero element in the kernel could be deleted, contradicting minimality. For \(v\) incident vertices and \(c\ge1\) components this gives \(|F|-v+c\le2\), hence \(|F|\le4w+1\). Its parity is \(w\bmod2\), so even widths have the sharper \(4w\). This bound is attained for \(8\mid w\) by the zero source paired with the fast wall above. That wall uses a single horizontal dual edge in each column and three vertical dual edges connecting the next crossing. It is one simple cycle visiting all \(4w\) dual vertices. It contains no smaller twisted record. Even a difference-preserving exchange that merely preserves the pair's total energy must stay inside that difference on this input, since the source is empty. This prices the worst case of this replica method. [Shortest exchange and native sampler](../experiments/replica_exchange_on_four_row_winding_records.py)

At finite width one can solve the exact transportation problem on symmetry orbits. Horizontal and vertical translations and reflections act on the actual axis deficits of each sector. A vertical translation in spin coordinates includes the sign change on wrapping the twisted boundary. Pin each transformed word by global complementation. Between a source and target orbit draw an allowed edge when one pair lies within the requested radius. Symmetry makes its bipartite relation regular on each side. An integer flow with node masses equal to the true normalized orbit weights is sufficient and necessary. Given a particular source, choose its destination orbit by its flow row, then uniformly among its accessible members. At an infeasible radius the residual cut supplies an explicit collection of target orbits whose neighborhood has insufficient mass.

| Width | Source and target orbit counts | Largest ruled-out distance of the correct parity | Minimum exact radius at \(t=2^{-256}\) |
|---:|---:|---:|---:|
| 3 | 88, 62 | 5 | 7 |
| 4 | 787, 663 | 8 | 10 |

At width four a single orbit already rules out \(2w\). The sixteen target records represented by \((14,15,1,0)\) have energy twelve. Their radius-eight neighborhood contains respectively \(2,176,472,944,1028,256\) source records of energies \(8,10,12,14,16,18\), and no others. The target orbit mass starts at \(4t^8\) and the available source mass at \(2t^8\); the checker compares the complete normalized integers at the printed activity. At radius ten the orbit flow saturates both marginals exactly. This finite cut allows a width-independent additive term in the open question. [Exact finite transport and cut extraction](../experiments/exact_transport_of_four_row_winding_records.py)

The clean checks cover all 2,048 shortest difference masks at width three, 350 literal replica involutions, 72,022 energy-lowering parents, 4,000 weighted cyclic intervals, all 4,096 atom capacities in a finite residual transport, and complete native draws from both the finite and growing editors. The capacity controls include the small incoming-child branch of the exact sampler. [Reproduction suite](../experiments/check_exact_winding_transport.py)
