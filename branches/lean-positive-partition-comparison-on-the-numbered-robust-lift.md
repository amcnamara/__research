# Positive partition comparison on the numbered robust lift

The comparison concerns the fully unpinned raw parity partition \(Z(z)\) and its restriction \(Z_0(z)\) to zero clean syndrome. Both original microscopic printers use this same raw partition at their respective positive wrong-row activities. The spectral assumption is the explicit rational Poincaré inequality \(\mathtt{RobustLift.MGGGap}\) for the eight-generator Margulis–Gabber–Galil multigraph. [Original partition and activity normalization](positive-wire-contraction-for-the-unpinned-robust-row-mean.md) · [Numbered lift](numbered-decoder-loss-on-the-side-thirteen-lift.md)

## Marking gates at the printed row cost

A gate is marked when one of its six side-five modules fails a clean row or one of its six numbered attachments is at a mixed or minority hub. Write \(b\) for the number of distinct marked gates and \(k\) for the total number of failed clean rows. Lean proves \(4b\le k\) for every raw assignment, formula and legal color routing, with the stated spectral parameter. [Numbered charge theorem](../lean/RobustSyndromeCharge.lean) · [Hub majority calculation](../lean/RobustWire.lean)

A side-five module of positive clean cost has at least four errors. If its cost were two, just one clean quartet could fail. In each of its 20 numbered scopes the first and second sites, and the second and third sites, have alternative two-step paths via other scopes. The intact quartets then force all three slopes in the exceptional scope equal. Such a quartet costs zero or four. At the hubs, for \(F\) mixed hubs and \(m\) uniform minority hubs, the published estimate \(3m\le13F\) and the literal charge of at least \(22F\) give \(4(F+m)\le22F\). Distinct numbered attachments then charge all marked gates at most once to their available module or hub rows.

## Local weights and a pairing

For any assignment of the active twin bits, let the preferred bit of each of its four crossing quartets indicate whether its present cost is three. Every quartet has cost one or three. Flipping both bits of one active module toggles the preferences at its two incident quartets. All 64 six-bit choices give the following local crossing-loss multiplicities.

| Preferred parity | Crossing loss and multiplicity |
| --- | --- |
| Even | 4 with 8, 8 with 48, 12 with 8 |
| Odd | 6 with 32, 10 with 32 |

The theorem accepts any function from losses to natural weights. Specializing to \(a^h b^{16-h}\) and dividing by \(b^{16}\) gives \(8z^4(1+6z^4+z^8)\) and \(8z^4(4z^2+4z^6)\) at \(z=a/b\). The eight preimages per even orientation and the absolute multiplicities are retained. Lean also checks a local pairing. The differences of the first three preferences determine a high-bit shift matching them. At most one crossing remains different, so the total crossing cost changes by at most two. Shifting both local records by the same high choices leaves the alignment unchanged, including when the two arguments are exchanged. [Exact gate sum and pairing](../lean/RobustPositiveGate.lean)

The independent archive replay of the original calculation returned 223 true syndrome slices, including 180 with a changed gate table, and all nine absolute partition comparisons from 3,072 literal crossing words. The absolute tests include both original native activities and \(z=1/8\). [Finite replay](../experiments/check_positive_wire_contraction_for_the_robust_row_mean.py)

## An involution on the full raw word

Fix a representative \(u\) of any feasible syndrome. First add a clean word to \(u\) so its wire slopes agree with the rounded wire majorities and its six gate high bits cancel the representative's high bits at the selected module sites. The result \(d\) vanishes on the active twin bits of every unmarked gate. The clean word uses the actual shared gate attachments and hub seams. The six high bits at each gate are free even after all the wire slopes have been chosen. [Numbered section](../lean/RobustSyndromeSection.lean)

For an arbitrary word \(x\), compare the four crossing preferences at \(x\) and \(x+d\). Add the clean high-bit shift that aligns their first three preferences, independently at every gate. Call the result \(T_u x\). The same shift works after exchanging the two words and adding the common high-bit shift. Thus \(T_u^2 x=x\). It toggles the clean syndrome by that of \(u\) and changes the crossing loss by at most \(2b\), where \(b\) counts the marked gates of \(u\). Packing all raw sites in their numbered order gives a permutation of the finite Boolean cube. In particular every feasible clean syndrome has exactly the zero-syndrome multiplicity, including all free hub variables. [Row identity and involution](../lean/RobustSyndromePairing.lean) · [Named finite fibers](../lean/RobustSyndromeFiber.lean)

If \(x\) has the same syndrome as \(u\), of Hamming weight \(k\), then

\[
 k-2b\ \le\ H(x)-H(T_u x)\ \le\ k+2b,\qquad 4b\le k.
\]

The paired words therefore give the pointwise lower bound \(k-2\lfloor k/4\rfloor\) on this difference, and each syndrome slice has mass at most \(z^{\lceil k/2\rceil}Z_0(z)\) for \(0\le z\le1\). This includes exact cumulative counts below any integer loss threshold by transporting the counted words through the same permutation. No activity enters its construction. [Matched losses and masses](../lean/RobustPositivePartition.lean)

Write \(z=a/b'\) with \(b'>0\). Lean proves the division-free partition comparison for every rational upper bound \(u'/v\in[0,1]\) with \(a v^2\le b' u'^2\). If \(s_C\) counts the clean rows, the two homogeneous numerators satisfy \(Z_0\le Z\) and \(v^{s_C} Z\le (v+u')^{s_C}Z_0\). The proof partitions the actual raw cube by every clean row bit, gives empty slices weight zero, and sums the resulting binomial bound. Taking rational upper bounds decreasing to \(\sqrt z\) yields \(Z\le(1+\sqrt z)^{s_C}Z_0\). Polynomial continuity extends the statement from rational activities to all real \(z\in[0,1]\). The integer inequalities are the kernel-checked declarations. [Finite binomial sum](../lean/PositiveSyndromeSum.lean) · [Full comparison](../lean/RobustPositivePartition.lean)

## The two complete microscopic prints

For one signed parity row, the literal printer excludes the four unsigned corners of the opposite parity, in increasing corner order. Let \(h_j\) be the homogeneous one-clause weight at \(t=2^{-256}\) with \(j\) true literals and the private pad factor taken out. At a wrong row the four counts are \(0,2,2,2\) in some order. A correct row gives \(1,1,1,3\). Thus \(D=h_0h_2^3\), \(A=h_1^3h_3\), and the raw wrong-row activity is \(\rho=D/A\). For \(s\) parity rows and a fixed raw assignment \(x\), summing the private bits and both values of the shared anchor gives the homogeneous numerator

\[
             2^{4s+1} D^{H(x)} A^{s-H(x)}.
\]

The positive factor \(2^{4s+1} A^s\) is common to every raw word. The bare and decorated activities each satisfy \(2^{-253}<\rho<2^{-252}\), so \(2^{-126}\) is a certified upper bound for their square roots. Lean proves the comparison on the full literal private sum for every rational upper root, including this explicit value. It proves that every source site lies in the actual roster, that the signed literals retain their truth values under the finite indexing, and that the printed positive integer addresses give exactly the same fixed-anchor mass. [Native factors and cold specialization](../lean/RobustNativePositivePartition.lean) · [Complete integer prints](../lean/RobustNativeNumbering.lean) · [Private assignment multiplicity](../lean/FiveRowPartition.lean)

## Reproduction and scope

Run `python3 -B experiments/check_lean_positive_syndrome_partition.py --lean /path/to/lean` with the pinned Lean 4.19.0, revision `6caaee842e94`. The checker rebuilds the imports at trust zero in an empty directory. The axiom report for `literal_gate_sum`, `kernel_multiplicity`, `matched_loss`, `partition_comparison` and `numbered_partition_comparison` is `[propext, Quot.sound]`. The spectral inequality is an explicit argument to the charge and partition theorems. The finite control compares 6,160 actual microscopic rows at 35 positions on the 10,976-parity-row fixture across both prints, alongside the 262,144 high-bit assignments and the 223 syndrome and nine absolute-partition comparisons. [Build and finite controls](../experiments/check_lean_positive_syndrome_partition.py)

The subsequent estimates of the mean energy use a separate finite-difference argument. Evaluating the intact partition or estimating that mean on arbitrary inputs remains an algorithmic obligation for the conditional complexity objective. [Downstream estimate](positive-wire-contraction-for-the-unpinned-robust-row-mean.md)
