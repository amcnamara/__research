# The common binary guard marginal on reordered matching covers

On the paired covers, acquiring the common binary guard word suffices to sample every remaining register of the native positive split-matching law exactly. The conditional sampler works for arbitrary order inside each clause batch, including orders with linear native treewidth. The unnormalized mass of each supplied guard word is computable in polynomial time. At the original inverse temperature \(256\), on the explicit square order the **guard marginal itself** has exponentially small affinity with products across every balanced partition of whole recovered cells. The lower bound survives arbitrary conditional completion. A geometric model with sublinear interaction range has exponential reverse cost even if it knows all the signed clauses.

The guard word consists of the \(n+m\) binary copies of the one global guard, in emitted variable-check and clause order. Every other binary and every ternary register is marginalized in the lower bound. The input is the actual typed, signed incidence table. Its \(B=16\) clause batches have \(2t\) clauses apiece, \(n=6t\), and the explicit square has \(t=q^2\) cells. The proof of the marginal bound uses two ingredients unavailable from a rank bound on the joint law alone: the summed two-by-two guard wire and the conditional mixing of the remaining geographic cell chain. [Positive split law and acquisition](exact-weighted-matching-sampling-on-recovered-guard-cover-cells.md) · [Full native cut theorem](balanced-cuts-of-the-native-thermal-matching-guard.md) · [Conditional implementation](../experiments/binary_guard_marginal_on_reordered_matching_covers.py)

## Absolute clamped masses and complete samples

Read the three named entries of each clause, for \(3m\) forward queries before ordinary computation. Recognize the four-site components in the first two roles and reconstruct the cell successor from the home and shifted third-role batches. The public variable and clause order identifies every guard emission. Fix a word \(h\) on its true binary copies. The factor compiler sums each ternary according to its three signed positions, then sums the eight private binary copies and thirteen packet tables within each clause, retaining all reverse conditional weights. Substitute the fixed guard values in **every** remaining table, retaining constants. [Original acquisition, private summation and integer normalization](exact-weighted-matching-sampling-on-recovered-guard-cover-cells.md#the-native-integer-calculation)

Every remaining external register belongs to an old variable gate or to an old occurrence. The first two variable roles stay in their cell. For each of the two third-role names of a home cell, the wire goes once from the home batch interval to the shifted interval and once back. Those two names give exactly four intercell wires per geographic seam. All other body factors are internal. The order used for the global guard can be arbitrary, since its clamped wire tables are now scalars. There are \(6B+6=102\) free external binary registers per cell at \(B=16\). An order sweeping the recovered cycle has induced width at most \(3\cdot102\), by the two-boundary path argument. If \(f\) supplied guard positions are left free, put them last in the elimination order. The width increases by at most \(f\). The executable also tests a sparse order and uses the less expensive of the two measured profiles.

Let \(L\) be the full sum of possible term costs and \(E\) the true disagreement energy. Elimination returns
\[
 I(h)=\sum_{x:\,H(x)=h}2^{\beta(L-E(x))},\qquad
 Z(h)=2^{-\beta L}I(h).
\]
The exact conditional score of \(x\) is \(2^{\beta(L-E(x))}/I(h)\) when its guard agrees, and is zero otherwise. Reversing the sampled binary buckets, filling private copies and sampling each original ternary returns the entire labeled matching. Exact integer comparison or the existing lazy integer enclosures use polynomial expected fair-bit time. At fixed \(B,\beta\) the bound is polynomial in the number of clauses for every supplied \(h\), also with \(f=O(\log m)\). Unnormalized guard weights and their ratios on different words are therefore available before a sampler for the free guard is known.

For any guard proposal \(Q_H\), every completion \(Q(\cdot\mid h)\) satisfies the exact decomposition
\[
 C(\pi,Q)=\sum_h \frac{\pi_H(h)^2}{Q_H(h)}\,
                      C(\pi(\cdot\mid h),Q(\cdot\mid h)).
\]
A missing positive atom has infinite cost. Each conditional moment is at least one; the executable completion attains equality term by term. Exact complete sampling, or obtaining a polynomial reverse moment, thus reduces to acquiring the corresponding guard marginal on these reordered covers. The algorithm for \(Z(h)\) supplies clamped weights without requiring the free normalizer.

## The two positive wires

Put \(d=2^{-\beta}\), with \(\beta\ge1\). At a wire of weight \(w\), the actual start and end bits preferred by its three ternary labels are \((1,1),(0,0),(0,1)\). Summing the labels, in start-by-end order, gives
\[
 W(v)=\begin{pmatrix}1+v+v^2&1+2v\\2v+v^2&1+v+v^2\end{pmatrix},\qquad
 v=d^w,\qquad \det W(v)=(1-v^2)^2 .
\]
This includes the wrapping packet, whose numeric position labels may be permuted. Write \(Z_{\rm body}(h)\) for the partition after deleting the common guard's directed wires and its clause unaries, with guard values fixed at their remaining logical contacts. The exact unnormalized guard law is
\[
 Z(h)=Z_{\rm body}(h)\prod_{\text{clause guards }i}d^{1-h_i}
                      \prod_{\text{cyclic }i}W(d)_{h_i,h_{i+1}}.           \tag{1}
\]
Both \(Z\)'s in (1) use physical, unscaled weights. Changing only one guard bit alters one weight-one logical contact in \(Z_{\rm body}\). At fixed remaining registers its likelihood ratio belongs to \([d,1/d]\). Summing private registers preserves that interval and gives a positive multiplier depending only on the emitting cell.

Group the remaining binary variables within each cell into a finite state. One may first sum all ternaries and the eight private copies per clause. The four intercell wires in each seam use \(v=d^8\). All cell-local factors, including dependence on \(h\), are positive. After dividing each crossing table by its maximum, the product across a seam is between \(\alpha\) and one, where
\[
 \alpha=\left(\frac{d^8(2+d^8)}{1+2d^8}\right)^4\ge d^{32}.             \tag{2}
\]
When measuring a cell conditional on the two boundary states of an open interval, the next-state kernel has rows proportional to \(F(x,y)g(y)\) for the seam factor \(F\in[\alpha,1]\) and some positive future weight \(g\). Every row minorizes the common law proportional to \(g\) with mass \(\alpha\). Thus changing one fixed endpoint at distance \(b\) alters the center's total variation by at most \((1-\alpha)^b\). Reverse the interval to change the other endpoint. Any two exterior fields agreeing on the open neighborhood of radius \(b\) give center laws within \(2(1-\alpha)^b\), by mixing over their boundary states. This argument allows arbitrary values of all other guard bits and all positive local fields. It is used here for the body with all guard bits specified.

## Many direct marginal contacts on every whole-cell cut

Fix any partition with at least \(t/3\) cells on each side. In each of the first four batches one copy of cell \(u\) is immediately followed by a copy of \(f(u)\), for the four positive Margulis maps. The degree-eight spectral estimate gives at least \(3t/20\) directed-map contacts crossing the cut, with multiplicities. The cells are numbered \(qx+y\) around their recovered cycle. Across all four maps, at most \(8bq\) nonloop arcs have cyclic geographic distance less than \(b\) if \(q\ge b\). A horizontal move keeps \(y\), so its nonzero distance is at least \(q\). For each vertical map a short arc requires \(2x+c\bmod q\) to be within \(b-1\) of zero on the \(q\)-cycle. Each such residue has at most two preimages \(x\) and each \(x\) has \(q\) choices of \(y\). [Four map formulas and spectral input](balanced-cuts-of-the-native-thermal-matching-guard.md#locating-all-the-private-registers)

If \(q\ge128b\), one batch retains at least \(3t/160\) long crossing arcs. Choose one and exclude all later arcs with either endpoint within distance \(b-1\) of either chosen cell. Also exclude the preceding and following pair positions in that batch. There are at most \(10b\) exclusions including the chosen arc, since each cell is one source and one target of the permutation. This gives
\[
 r\ge 3t/(1600b)                                                        \tag{3}
\]
crossing pairs. All \(2r\) guard positions lie in distinct cells at pairwise geographic distance at least \(b\). On the actual guard ring the only edges between selected positions are the \(r\) intended ones. This choice is computable from the named rows and the supplied cut. [Separated-pair extraction](../experiments/binary_guard_marginal_on_reordered_matching_covers.py)

Pin all the **other guard bits**, leaving the hidden body summed. Set the selected bits initially to zero, giving \(h^0\). For each selected site \(i\), take the individual body ratio \(a_i=Z_{\rm body}(h^0\oplus e_i)/Z_{\rm body}(h^0)\). It lies in \([d,1/d]\). Flip a desired subset of the \(2r\) bits successively. The current one-bit ratio is the expectation of the same cell-local multiplier as \(a_i\). Other selected changes have remained outside its radius-\(b\) open neighborhood. By (2), the two expectations differ by at most \(2d^{-1}(1-\alpha)^b\). Each is at least \(d\), so the absolute change of the logarithm is at most \(2d^{-2}(1-\alpha)^b\). Uniformly in the desired subset \(T\),
\[
 \left|\log \frac{Z_{\rm body}(h^0\oplus{\bf1}_T)}{Z_{\rm body}(h^0)}
                     -\sum_{i\in T}\log a_i\right|
       \le 4r d^{-2}(1-\alpha)^b.                                       \tag{4}
\]
In (1) each exterior incident wire of a selected endpoint has a fixed neighbor. Combining that one wire, its clause unary and \(a_i\) produces a two-value field with minimum/maximum at least \(d^3/3\). Each pair retains the exact directed \(W(d)\) between its two bits. Normalize each pair's four entries to sum to one and call their product \(P_*\). Normalizing (4) shows that the true selected conditional law has pointwise ratio to \(P_*\) between \(\exp(\pm8r d^{-2}(1-\alpha)^b)\).

For one pair, scale each endpoint field to maximum one. The product of its two field entries is at least \(d^3/3\). The unnormalized pair sum is at most 12. Its normalized entrywise square-root matrix \(A\) obeys
\[
 |\det A|^2\ge\Delta,\qquad
 \Delta=\frac{d^6(1-d^2)^4}{9\cdot36\cdot144}.                          \tag{5}
\]
Indeed the two products of diagonally opposite entries of \(W\) differ by \((1-d^2)^2\), and the sum of their square roots is at most six. The squared singular values of \(A\) sum to one, so its leading squared value is at most \(1-\Delta\).

Choose a fixed integer \(b\ge2\) with \((1-\alpha)^b\le\Delta d^2/32\). The program computes a sufficient integer using \(e^{-u}\le2^{-u}\). At \(\beta=256\) its value has 8,200 binary digits. Thus the uniform asymptotic estimate has a very small explicit exponent. The maximum Hellinger affinity of \(P_*\) with any product between the two chosen sides is at most \((1-\Delta)^{r/2}\), by multiplying operator norms of the square-root matrices. From (4) the true selected conditional has affinity at most
\[
 \exp(4r d^{-2}(1-\alpha)^b)(1-\Delta)^{r/2}\le e^{-\Delta r/4}.
\]
A full product across the geographical cut remains a product after the other guard bits are pinned. Summing the bound against the square roots of the exterior guard marginals costs at most one. This proves the guard marginal claim on **every** balanced whole-cell partition, uniformly in the full signed input information granted to the proposal on this explicit family.

## Consequences for candidate generators

For a mixture with weights \(z_i\), let each guard component have ordinary matrix rank \(s_i\) on its own whole-cell balanced cut. The same formula applies to local measurements of a pure state with Schmidt rank \(s_i\) there. Positive row-basis domination in the ordinary case, or Cauchy–Schwarz on Schmidt components, costs a factor \(\sqrt{s_i}\) in affinity. Root subadditivity of a mixture and \(C\ge H^{-2}\) give, for **any** full completion,
\[
 C(\pi,Q)\ \ge\ \frac{\exp(\Delta r/2)}
                         {(\sum_i\sqrt{z_i s_i})^2}.                      \tag{6}
\]
This excludes polynomial mixtures of polynomial-bond trees whose leaves are whole geographic guard cells. Each component can have its own tree. On a contiguous half cut, a cyclic nonnegative factor law of geographic range \(R<t/4\) has rank at most \(2^{76R}\). Indeed at most \(2R\) left boundary cells participate in crossing factors and each has 38 guard bits. Fix their values and the table factors. Therefore a polynomial mixture of such guard proposals incurs exponential cost for \(R=o(t)\), and polynomial cost requires linear range in at least one component. A table on all cells gives the matching linear-order range bound as a representation. Its efficient normalized generation remains open. [Rank and measured-state inequalities](balanced-cuts-of-the-native-thermal-matching-guard.md)

On the connected gap-hard extension, the previous six-contact identity bounds the ratio of the marked marginal to the standalone square in both directions by \(2^{20\beta}\), even after arbitrary evidence on the SAT exterior. Projection preserves that comparison for the common guard bits emitted within the square. Thus the affinity obstruction and (6) transfer with at most \(2^{10\beta}\) in affinity and \(2^{20\beta}\) in the moment denominator. The exact completion above is on the pure paired cover. Filling the unknown SAT exterior is a separate acquisition task. A separate variable-check/clause-check determinant gives a linear range requirement in the emitted order and extends the square lower bound to every balanced partition of individual guard bits. [Thermal incidence after the hidden sum](literal-incidence-in-the-emitted-binary-matching-guard.md) [Complete SAT transfer and complementary pins](full-gap-hard-sat-inputs-for-the-native-matching-guard.md)

## Checks on the actual native law

The signed literal trace, which carries the old ring states in emission order, verified 40 absolute clamped partition comparisons at \(\beta=1,256\), including partial guards and sums over all sixteen words on a one-clause print. Thirty-eight actual complete matchings were decoded and independently rescored. At square sides two, three and four, all 1,102 directed guard wires agreed with their literal three-term tables at \(\beta=0,1,4,256\). The body had exactly 116 intercell contacts over the three prints and four on every seam. The geographic order had measured boundary eight and width sixteen at all three sizes. At \(\beta=0\) the wire has rank one, as the uniform native law requires.

On the complete 128-clause side-two print, freeze all guard bits other than positions 32 and 33 to one (zero-based emission order). Certified interval elimination at \(\beta=256\) gave four clamped integer masses with bit lengths 2,710,861, 2,711,117, 2,711,117 and 2,711,628. Their conditional cross odds lie strictly between \(2^{254}\) and \(2^{256}\). Dividing by the direct wire cross odds leaves a factor between \(1/2\) and two. The two complete 2,248-ternary draws had energies two and zero and agreed with their supplied guard words. These are finite original-strength comparisons. The 57 packing controls used the actual printed maps at small sizes and an indexed side-256 geometry, with 35,965 pairs over its three tested cuts. Run `python3.13 -B experiments/check_binary_guard_marginal_on_reordered_matching_covers.py`. [Executable native and geometric controls](../experiments/check_binary_guard_marginal_on_reordered_matching_covers.py)

Lean 4.19.0 checks the directed integer determinant, the short-arc budget, the retained-pair count and the log normalization surcharge given their named bounds. All four declarations use `propext` and `Quot.sound`. Run `lean CommonGuardMarginal.lean` in the pinned directory. The hidden-cell contraction, marginal affinity bound and algorithmic conclusions are proved in the text. A general efficient constructor for the actual guard word, or either consequence of the external premise \(P=\mathrm{BQP}\), is still open. [Formal arithmetic](../lean/CommonGuardMarginal.lean)
