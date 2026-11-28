# Exact target mass around the fast winding paths

On the connected four-row torus at \(t=2^{-256}\), let \(w=8m\). Partition the axis record into \(m\) successive eight-join tiles starting at the printed origin. A tile is regular if all nine of its endpoint and interior columns are single-crossing heights and every join changes three spins. The sign of each height step is free. Write \(A\) for the twisted records with at most \(K=\lfloor m/2048\rfloor\) exceptional tiles, on which the target columns are arbitrary.

There is a polynomial-time one-trivial-input editor with hard radius
\[
                           2w-2\lfloor m/4096\rfloor
                       \le (2-1/16384)w+2
\]
whose output gives **every record in \(A\) its exact target probability**, including every native lift. For an entirely regular output the hard radius improves to \(2w-4\lfloor m/800\rfloor\le(2-1/1600)w+4\). The residual output lies outside \(A\), where the generator makes no marginal guarantee. In particular all subsets of \(A\) satisfy the exact transport capacity inequality at the stated radius. This includes the fixed fast path whose single atom rules out unrestricted exact transport through \((2-1/256)w+O(1)\). The theorem here supplies a simultaneous partial transport at a larger radius, with independent choices of direction and a positive density of exceptional tiles. The unrestricted threshold at \(2w+O(1)\) remains open. [Whole-law bounds](exact-winding-transport-near-twice-the-circumference.md)

## Seven disjoint sources per regular tile

Order the ground heights as \((0,1,3,7,15,14,12,8)\). The local target path has eight possible initial heights and \(2^8\) sequences of steps by \(+3\) or \(-3\) on this cycle. Its twisted excess, including the first but excluding the last vertical column, is 24. For each of the 2,048 local paths assign seven distinct source blocks with zero columns at both endpoints. The assignments of all paths are disjoint. The following two tables are used on predetermined sets of tiles.

| Table | Maximum source energy | Maximum axis distance | Feasible path and source pairs | Distinct source blocks | Minimum and maximum choices per path |
|---|---:|---:|---:|---:|---:|
| Ordinary | 24 | 16 | 520,704 | 80,888 | 15, 495 |
| Compressed | 32 | 12 | 744,224 | 218,848 | 190, 570 |

These finite statements have reproducible integer certificates. Enumerate the seven internal source columns by a depth-first traversal. For each suffix, current source column and remaining edit budget, compute the minimum remaining source energy by the sixteen-state recurrence over all next columns, requiring zero at the far endpoint. Retain a prefix only if it can finish within both budgets. A signed rotation advancing the initial target height by one rotates every source nibble by one. For each table, order target paths by increasing number of choices, breaking ties by initial height index and then step mask. For each path take the first seven unused candidate words in order of increasing incidence count, breaking ties by the packed seven-nibble integer. The checker recomputes the menus and verifies all 28,672 selected blocks against the literal energies, distances and unique assignments. [Finite menus and editor](../experiments/transporting_all_speed_three_winding_records.py)

For an exceptional tile with endpoint columns \(a,b\), choose deterministically a ground column \(h\) minimizing \(|a\oplus h|+|b\oplus h|=d\). Its source has zero endpoints and internal columns \(x_j\oplus h\). The edit difference has ground height \(h\) on the seven internal columns. Its cost is \(|\nu_1(a)|+7+d\le14\). Compared with the target excess, the source vertical energy increases by at most two at each internal column and decreases by \(|\nu_1(a)|-1\) at the initial column. The horizontal increase at the two boundary joins is at most \(d\). The total source energy increase is thus at most \(14-(|\nu_1(a)|-1)+d\le18\). Both constants follow by checking the 256 possible endpoint pairs. For specified endpoints and source, the target interior is recovered by XOR with the same \(h\). The need for an exceptional-table allowance already appears on the nine columns \((5,0,14,3,8,15,1,12,7)\). Their target excess is 25 and the least source energy at distance 16 with zero endpoints is 30.

## Reserving every required atom

Use \(c=\lfloor m/800\rfloor\) compressed tiles if there are no exceptions and \(c=\lfloor m/4096\rfloor\) otherwise, always taking the first \(c\) tiles. An exceptional tile uses its own rule irrespective of position. A target \(x\in A\) with \(k\) exceptions has exactly \(7^{m-k}\) assigned source words. The zero source endpoints concatenate without any energy or distance correction. For every such source \(y\),
\[
                 D_0(y)-L_1(x)\le18k+8c.
\]
Ordinary, compressed regular and exceptional tiles respectively cost at most 16, 12 and 14 edits. Every one of the first \(c\) tiles saves at least two edits. With no exceptions all \(c\) save four.

Given the pinned source \(y\), pick a uniform subset of at most \(K\) exceptional positions from the \(N=\sum_{j=0}^K\binom mj\) possibilities. At each guessed position pick uniformly its two four-bit target endpoints. This determines at most one complete target. Check that every source seam is zero, decode the regular tiles from their disjoint menus, check that the exceptional tiles really are exceptional, and require compatible neighboring endpoints, periodicity and the first-spin pin. For a valid guess, emit \(x\) with probability
\[
 p=N256^k\frac{\bar Z_0}{\bar Z_1}
                   \frac{t^{L_1(x)-D_0(y)}}{7^{m-k}}.               \tag{1}
\]
The sector partitions \(\bar Z_s\) use excess energies relative to the respective ground levels. Their ratio is at most \(2(1+t)^{32m}\) since there are four pinned straight twisted words and the trivial normalized trace is at most \(8(1+t)^{4w}\).

For \(k>0\), bound \(N\le2^{m/128}\) by expanding \((1+1/2048)^m\) and using \((1+1/2048)^{2048}2^{11}<2^{16}\). With \(32\log_2(1+t)<1/1000\) and \(\log_2 7>14/5\), the per-tile exponent above the factor two in (1) is at most
\[
 \frac1{1000}+\frac1{128}+\frac8{2048}
       +256\left(\frac{18}{2048}+\frac8{4096}\right)
       -\frac{2047}{2048}\frac{14}{5}<-\frac1{32}.
\]
Here \(m\ge2048\). For \(k=0\) the corresponding exponent is less than \(-1/5\) using \(c\le m/800\). The widths \(m\le5\) have \(N=1,c=0\) and directly satisfy \(2(1+t)^{32m}/7^m<1\). Thus (1) is a valid probability at every width.

For fixed assigned \((y,x)\), the probability of guessing the correct subset and endpoints is exactly \(1/(N256^k)\). Multiplying (1) by that probability and the source atom leaves \(m_1(x)/7^{m-k}\). Summing over all assigned sources supplies exactly \(m_1(x)\). On every unused outcome insert a straight seam into the given source, keeping its pinned columns. If the resulting target has \(j\le K\) exceptional tiles, flip one interior spin of each of \(K+1-j\) distinct regular tiles. Either adjacent horizontal join then has even size, so every chosen tile becomes exceptional. This fallback is outside \(A\) and costs at most \(w+4(K+1)\), inside the stated global cap. Restore the uniform spin lift and all \(48w\) fair pads. All coin probabilities, menu decodes and periodic partition calculations have polynomial bit cost. [Native lift](fluctuating-winding-walls-on-the-cold-four-row-torus.md)

The reproduction includes literal probabilities at widths eight through twenty-four, 48 complete native rows checked against the printed clauses, 35 regular concatenations, and exceptional joins at widths 16,384, 32,768 and 65,544. It includes consecutive exceptions sharing a nonground endpoint. [Full checks](../experiments/check_transporting_all_speed_three_winding_records.py)
