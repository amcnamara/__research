# Sparse signed clauses for the loss of a regular completion

Let a nonempty proper ternary formula have \(s\) clauses, \(b\) occurring variables and loss \(V(z)\) on its named assignment \(z\). Contracting the fixed paths in its \(94s\)-vertex regular-completion construction gives a new proper ternary formula with \(96s\) clauses on \(b+27s\) bits. For each specified \(z\), the minimum number of failed rows in **either complete five-row print** of this new formula is exactly \(2V(z)\). Every named physical word projects to a \(z\) satisfying this lower bound. These claims allow arbitrary settings of the shared anchor and all private bits. The older dense fixed half-clique print admits an unconditional twelve-failure word. [Marked paths and the dense comparison](preserving-signed-clause-loss-over-regular-permission-completions.md) · [Numbered pointwise minimum](lean-pointwise-loss-for-both-five-row-printers.md)

## Printing the comparisons

The graph has \(24s\) fixed paths, each joining two terminals. Give each path a bit at its first end, choosing the lower numbered terminal first. Its second end has the same bit plus the path length modulo two. This colors every fixed edge properly. Keep the \(b\) variable-switch and \(3s\) merger-switch bits. On a switch of mode \(x\), edge \(A_iB_{i+\delta}\) is selected exactly when \(x=\delta\). For each such optional edge print two clauses. One forbids \(x=\delta\) with both terminal colors zero, and the other forbids \(x=\delta\) with both one. Substitute the signed wire bits at the terminals into these clauses.

The two wire names in every test are distinct. A wire returning within a switch joins two \(A\)'s or two \(B\)'s. Other wires go between distinct switches. In particular, the two successive false-to-test connections within a clause have different variable names by properness. Each wire occurs eight times and each switch appears twice per optional edge. All names are sign balanced. There are \(48s\) optional edges, half selected under each setting.

The raw loss is the number \(e_a\) of monochromatic selected edges. Fix a legal factor \(F\). Each ring of \(F\) uses \(l\) selected edges alternating with \(l\) fixed paths. Let \(p\) be the parity of its original graph length. A set of bad selected edges is realizable on the ring exactly when its cardinality is \(p\bmod 2\). Propagating the color around the ring gives both orientations. Consequently its minimum loss is \(p\). Summing gives \(e_a\ge\#\mathrm{odd}(F)=2d(F)\). For every \(z\), the constructive merger settings give \(d(F)=V(z)\), and one bad selected edge per odd ring realizes equality. The numbered pointwise minimum extends this word in linear time at either specified anchor. Conversely, arbitrary helpers incur at least the raw loss. Relative to the \(96s\) raw rows, a \(3s/32\) original loss gives a \(1/512\) raw loss fraction. [Shared-variable routing theorem](preserving-signed-clause-loss-over-regular-permission-completions.md) · [Literal extension](../experiments/zero_loss_moments_on_the_printed_five_row_source.py)

## Exact native weights and the registered gap

Write \(H_j(t)\) for the single-row thermal table with \(j\) true source literals at physical activity \(t\). Its mass at fixed anchor is \(2H_j\). Let \(e_i\) count monochromatic *unselected* optional edges. For a selected edge the two truth counts are \((1,1)\) when proper and \((0,2)\) up to order otherwise. For an unselected edge the corresponding counts are \((2,2)\) and \((1,3)\). Summing all private bits and both anchors, the mass of each individual mode/color word is exactly
\[
 K\,a^{e_a}u^{e_i},\qquad
 K=2^{96s+1}(H_1^2H_2^2)^{24s},\quad
 a=\frac{H_0H_2}{H_1^2},\quad u=\frac{H_1H_3}{H_2^2}.
\]
At \(t=2^{-256}\), rational substitution gives \(2^{-253}<a<2^{-252}\) and \(4/5<u\le1\) on both printers. The bare value has \(13/16<u<5/6\). For the decorated printer \(u=1\) at every activity. Its true-literal transfer has two identical entries \(4(1+t)\), so summing over any one true slot removes the closing parity dependence and \(H_1,H_2,H_3\) form a geometric progression. [Literal tables and partition identity](the-full-five-row-partition-and-its-quartic-parity-bound.md) · [Decorated truth-count statistic](puncturing-cubic-frequencies-on-the-decorated-native-printer.md)

On YES, the full partition sum is at least \(K(4/5)^{24s}\) from one optimum named word and its complete microscopic mass. On NO, if every original word loses at least \(3s/32\), the full sum is at most \(K2^{30s}a^{3s/16}\). The same upper bound controls the mass of all such high-loss original words on a YES input. Since \((5/4)^3<2\), the ratio to the public YES floor is below \(2^{-37s/4}\). Thus a constant-factor physical partition approximation or a sampler within total variation \(1/4\) decides the original perfect-completeness gap with bounded error. For sampling, decode the named original bits and count failed original clauses. The reduction, threshold and decoding run in polynomial time. A uniform BQP implementation for this family would put NP in BQP and, under the external premise \(P=BQP\), prove \(P=NP\). Constructing that implementation remains open. [Håstad, Theorem 6.5](https://johanhastad.se/optimalinap.pdf)

## Eliminating the decorated mergers and all color bits

At fixed modes the decorated conditional sum divided by \(K\) is the product over rings of
\[
       C_{l,p}(a)=(1+a)^l+(-1)^p(1-a)^l.
\]
The two orientations and the parity-restricted mismatch subsets prove this formula. One can draw those subsets by the two-state suffix recurrence for even and odd subset masses, choose fair ring orientations, and draw the native helpers from their literal conditional tables. Exact rational arithmetic and random bits cost expected polynomial time at positive rational activity. Two one-clause factors of the same deficit one already give distinct values of the product at raw activity \(1/3\), namely \(35031246438400/31381059609\) and \(31152354099200/31381059609\). The useful conditional information includes the ring lengths. [Exact native private completion](../experiments/winding_at_signed_five_row_junctions.py)

In fact it suffices to fix only the original \(b\) bits. To see locality despite their shared switches, keep a fixed variable mode and inspect one mirrored occurrence. Its live even-indexed \(A\) pair is matched to its own good or bad \(B\) pair. Each of the other \(B\) pairs is matched to an odd-indexed \(A\) pair whose only fixed wire joins its two twins. It induces a reflected return of the same length at that \(B\) pair. If an index wraps across the boundary of the two copies, both ends of this reflected return are exchanged. The return remains the same unoriented path. Thus all rings, including the unmarked ones, split among the clauses. Each clause has the ring lengths and parities of the isolated positive three-variable cell with the same ordered literal truth values \(\tau\) and the same three merger settings. This argument uses the absence of unselected-edge interactions.

For each of its eight local merger choices multiply the corresponding \(C_{l,p}(y)\) and sum to obtain \(W_\tau(y)\). The native partition at fixed original \(z\) is **exactly** \(K\prod_g W_{\tau_g(z)}(a)\). Draw the three merger bits of each clause independently with these eight weights, then perform the ring and private draws above. This supplies an exact full conditional sampler and an absolute conditional score, even on an original assignment violating every clause. To sample with all variables free one still needs the correct law of \(z\).

The table gives the first two coefficients of the degree-at-most-24 polynomials in increasing lexicographic order of the three truth bits. All odd coefficients vanish, as the number of odd rings in the cell is even. All coefficients are nonnegative integers and sum to \(2^{27}\).

| Coefficient | 000 | 001 | 010 | 011 | 100 | 101 | 110 | 111 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Constant | 0 | 64 | 64 | 64 | 64 | 64 | 64 | 64 |
| Quadratic | 8,448 | 13,312 | 10,240 | 11,520 | 7,936 | 9,984 | 8,448 | 9,472 |

These integers follow by the finite computation that traverses the \(94\)-vertex cell under each of 64 switch words and convolves its factors with coefficients \(2\binom lj\) for \(j\bmod 2=p\). This includes the factor of two per ring. At zero temperature the number of perfect decorated physical words is \(K(0)64^s\) times the number of satisfying named original assignments. At the registered positive temperature, \(W_{000}(a)/64<133a^2<2^{-496}\) and \(1\le W_{\tau\ne000}(a)/64<1+209a^2\). Indeed the remaining coefficients contribute at most \(2^{21}a^4\) after division by 64. Relative to the YES floor \(K64^s\), the NO bound and the YES mass at original loss at least \(3s/32\) are below \(2^{-43s}\), using \(b\le3s\) and \((1+209a^2)^2<2\).

The bare printer already fails this conditional product test at \(t=0\). On the all-ones assignment to one positive clause all 64 minimum merger/color words have \(e_i=12\). On two copies sharing the three original names, their 4,096 minimum words have inactive histogram \(1024,2048,1024\) at \(e_i=20,24,28\). Hence the true score exceeds the product of the two local scores by \((u^{-2}+u^2)^2/4>1\) at \(u=13/16\). The two-printer cold gap above includes this interaction.

## Reproduction

Run the checker from the repository root with Python, NumPy and NetworkX. It compares the shared-variable ring decomposition with the actual expanded graph, sums the original numbered helper assignments, scores full named words and checks the inactive counterexample directly. [Wire printer and conditional algorithms](../experiments/sparse_signed_clauses_for_regular_completion_loss.py) · [Literal reproduction](../experiments/check_sparse_signed_clauses_for_regular_completion_loss.py)
