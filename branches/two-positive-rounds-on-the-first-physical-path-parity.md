# The first physical parity under two strictly positive rounds

Fix any original admissible path strengths \(a,J,K\). On the unsigned path with 24 outputs per edge, let \(z_i\) denote edge \(i\)'s parity. Use the printed signed occurrence expanders, 42-edge guarded clause cells and padding from the first-edge construction. Give **every violated table in either round the same weight \(0<\eta\le1\)**. A satisfied table has weight one. The first round is a partition into affine tables of arity at most three. The second is the fixed matching of consecutive parities. Every parity word has positive weight. There are no further observations or pins. [Table printer and original construction](a-fixed-soft-matching-reads-sat-with-expander-copies.md)

There is an explicit rational \(\eta_*(a)>0\) such that, for \(0<\eta\le\eta_*(a)\), the first edge is even on YES and odd on NO with error at most
\[
                      (2^{20}-9)^{-1}+2^{-58m}<1/4.
\]
Here \(m\) is the source clause count after divisibility padding. The bound holds for all input sizes and all legal private-edge orders at the fixed strengths. A second result prices the dependence on \(a\). If \(\eta\ge2^{-43}\), every parity is odd with probability below \(1/4\) on **any** two disjoint-table rounds of this form on the unsigned path. For every fixed \(\eta>0\) the largest possible odd marginal tends to zero as the legal body repetition \(a\) tends to infinity.

## A weighted cut on the actual half-edges

For \(m=32r\) original gap clauses there are \(t=2m+r\) guarded clauses and at most \(4m+1\) logical variables. With each occurrence locally supplied its literal truth, the clean cell uses 18 odd parities for a satisfied clause and 42 for a violated clause. Every wrong-switch assignment costs at least \(r\) more violated clauses than one correct assignment. A cloud for a logical variable has maximum degree three, a different terminal for each occurrence, an even number \(e\) of internal edges, and expansion \(h=1/130\). Each internal edge is a pair of physical parities with the same sign offset at both ends. Exactly half the edges use each offset. Uniform phase contributes exactly \(e\) odd bits. The printer uses \(k=342t\) path edges, with \(\sum e\le150t\). The first coordinate is the terminal of the first positive switch occurrence. [Balanced cloud, expansion and coherent weights](a-fixed-soft-matching-reads-sat-with-expander-copies.md#a-balanced-occurrence-graph-with-degree-at-most-three)

After softening a cloud table, give **each of its incident coordinates** its own bit \(s_p=z_p\oplus\sigma_p\), where \(\sigma_p\) is the printed offset. This includes the original clause terminal. For the two halves of each internal cloud edge keep a unit-weight edge. Within each cloud table of size two connect its two bits by a unit-weight edge. Within a table of size three connect its bits by a triangle of edge weight \(1/2\). Cut weight means the sum of edge weights with unequal endpoint bits. A mixed triple cuts exactly two triangle edges. Thus for every actual parity word the total weighted cut equals the number of violated cloud tables plus the number of disagreeing internal matching pairs. This accounts for the single penalty on a mixed triple. No fractional penalty is printed.

The new graph has maximum degree three, since a half has at most two neighbors in its own table and at most one internal matching partner. A terminal half connects to the cell through its existing physical coordinate. Across the clouds there are at most \(2\sum e+3t\le303t\) half-spins. Their weighted expansion is at least
\[
                          h'=\frac1{3(1+4/h)}=\frac1{1563}.
\]
Indeed, for a set of halves with weighted boundary \(b\), let \(P,F,E\) count partial, full and empty original vertex tables. Each partial table contributes at least one unit to \(b\), so \(P\le b\). The smaller of the full and empty vertex sets in the original cloud has boundary at least \(h\min(F,E)\). Its edges directly to the opposite type have total count at most \(b\). At most \(3P\) others meet partial tables. Therefore \(\min(|S|,|S^c|)\le3(P+\min(F,E))\le3(1+4/h)b\). This proof applies to degree-two subdivisions and to signed cloud tables because it counts cuts of their offset-corrected bits.

## Coordinates for every clause word

Keep the literal disjoint tables and the 21 physical matching pairs inside every 42-bit clause. Represent each of its seven variable-side triple tables by two flags, \(v_1\oplus v_2,\ v_1\oplus v_3\). Either nonzero flag pair counts as **one** failed table, with three nonzero choices. There are four more flags recording violations of the four local odd checks, three actual terminal bits and 21 matching-disagreement flags. These 42 affine coordinates biject with all \(2^{42}\) parity words. To see surjectivity, write each \(v_j\) as the label's \(v_1\) plus its known triple flag. Each \(c_j\) is then this \(v_j\) plus its matching flag. The three singleton terminals fix three label values. The last three local odd-check rows express the three pair labels in terms of the triple label, and the remaining row determines that label. This argument permits arbitrary right sides on the four checks.

Affine linearity makes the physical edit cost of changing a coordinate independent of its ambient word. For a grouped triple change take the XOR of the inverse columns for the flags that differ. Substitution in the preceding local equations gives the complete edit counts below. [Exact inverse matrix](../experiments/check_soft_copy_clause_coordinates.py) · [Grouped changes and arbitrary-word round trips](../experiments/two_positive_rounds_on_expander_copies.py)

| Change at fixed other coordinates | Hamming changes of physical parities |
| --- | --- |
| One grouped triple, any different flag pair | 2, 16, 20, 22 with multiplicities 6, 3, 6, 6 over the 21 nonzero differences |
| One local odd check | 24, 18, 18, 18 |
| One terminal bit | 24 each |
| One of the 21 matching flags | 1, 17, 19, 23 with multiplicities 6, 3, 6, 6 |

Every unrestricted full parity word is specified uniquely by its cloud half-spins, the clause flags apart from the terminals, and the full padding word. The half-spin at each terminal specifies that cell coordinate. In the padding allow **all 16 words per four-edge pad**, including violations of either former hard complement. In every comparison fix the complete padding, with its actual odd count and all of its costs in both rounds. This common contribution cancels.

## Physical costs for the majority and for the first half-spin

For a complete parity word \(z\), let \(W(z)\) sum all its original microscopic weights before applying either new round. The tilted parity mass is exactly \(W(z)\eta^{B(z)}\), with \(B\) counting the actual failed tables and matching pairs. In each homogeneous selector chart \(b\), its unweighted parity mass has the form \(C_b q_b^{|z|}D_b(z)\), with \(0<q_-\le q_b\le q_+\le2^{-89}\). Here \(q_-\) and \(q_+\) are the two extrema of the rational odd-over-even reference odds. For a single changed parity \(|\log D_b(z)-\log D_b(z')|<1/500\), uniformly over the entire exterior. One can also toggle one named output within that parity's 24-copy bundle, keeping all other microscopic letters, at ratio at most \((342/341)^{9a}\) in either direction. Thus, for Hamming distance \(d\),
\[
   W(z)/W(z')\le L^d,\quad
   L=\min\big\{(342/341)^{9a},\,2/q_-\big\},\qquad
   \eta_*=(2^{-20}L^{-24})^{1563}.
\]
The second bound in \(L\) follows chartwise from \(e^{1/500}<2\), then by summation over charts. Both \(L\) and \(\eta_*\) are rational and depend only on the fixed body repetition. [Microscopic comparison and one-edge chart correction](a-finite-copy-penalty-erases-the-first-path-readout.md#local-physical-comparison-at-every-original-strength)

Round each cloud to the majority of all its half-spins, ties toward zero. Fix a majority assignment \(x\) and padding. Its coherent word has all clouds uniform and all local clause flags zero. It has \(18t+24V(x)+\sum e+|z_{\rm pad}|\) odd coordinates, where \(V(x)\) counts the violated guarded clauses. For an arbitrary word in the sector let \(S\) be its minority halves. Let \(v,c,\ell\) count the nonzero grouped-triple, odd-check and cell-matching flags. The excess failed-table count is at least \(h'|S|+v+c+\ell\). Each internal half changes one parity, each terminal half changes 24 cell parities when flags are fixed, and these are the only two types of halves. Relative to the coherent word the total edit distance is bounded by \(24|S|+22v+24c+23\ell\).

Sum the resulting weight ratios over all minority subsets and clause flags, allowing all subsets even if they violate the sector majority rule. Uniqueness of the coordinates accounts for multiplicities. The sector's total mass divided by its coherent mass is between one and
\[
 (1+\eta^{h'}L^{24})^{303t}
 (1+3\eta L^{22})^{7t}
 (1+\eta L^{24})^{4t}
 (1+\eta L^{23})^{21t}
 \ \le\ \exp(349t\,2^{-20})<2^{m/100}.
\]
For every wrong switch majority, its coherent word has at least \(24r\) extra odd edges relative to the same chosen correct assignment at that padding. The full physical unnormalized envelope compares two such words by at most \(Fq_+^{24r}\), with \(F<2^{k/200}\). Summing over the at most \(2^{4m+1}\) assignments, then over pads, gives wrong-majority probability at most \(2^{4m+1+k/200+m/100-89\cdot24r}<2^{-58m}\). [Full physical envelope](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

Let \(*\) be the first terminal half, so \(z_1=1-s_*\) on every parity word. If it has the minority bit, flip its whole connected minority component \(D\) and keep every local clause flag fixed. This removes exactly the weighted boundary of \(D\), at least \(h'|D|\), from the failed-table count. The physical edit cost is at most \(24|D|\). At fixed \(D\) the map is injective by the clause coordinates and it preserves the majority sector and padding. A rooted connected \(j\)-set in this degree-three graph has a canonical spanning-tree tour of \(2j-2\) steps, so there are at most \(9^{j-1}\) possible sets. For any sector and padding the total probability that the actual terminal differs from its majority is at most \(\sum_{j\ge1}9^{j-1}2^{-20j}=(2^{20}-9)^{-1}\). Adding the wrong-majority probability gives the asserted first-edge readout under the full physical law.

## A necessary penalty scale

Fix any exterior parity word and consider the physical odds for making one named parity odd. In every chart they lie between \(e^{-1/500}q_-\) and \(e^{1/500}q_+\). Summing chart masses preserves the same interval. Each physical parity enters at most one table per round. Toggling that bit therefore changes the total two-round likelihood ratio by a factor in \([\eta^2,\eta^{-2}]\), for \(0<\eta\le1\). This works for any preferred table entries at any such scopes. The resulting conditional odd odds satisfy
\[
   e^{-1/500}q_-\eta^2\ \le\
       \frac{\Pr(z_i=1\mid z_{-i})}{\Pr(z_i=0\mid z_{-i})}
        \ \le\ e^{1/500}q_+\eta^{-2}.
\]
The same odds bounds hold unconditionally by summing over the common exterior index. There is also a direct lower bound \(\min_b\Pr(z_1=b)\ge(1+L\eta^{-2})^{-1}\) from flipping only the first parity. Its physical matched partner can retain either value. For \(\eta\ge2^{-43}\), the upper odds are at most \(e^{1/500}/8<1/3\). To obtain odd probability at least \(3/4\) on any input one must have \(\eta^2\le e^{1/500}q_+/3\). In the original compiler \(q_+\le96(2559/2560)^a\). Arbitrarily large \(a\) are legal after choosing \(K\) for the resulting incidence constants. Consequently the positive threshold in the first theorem is fixed with the compiler strengths. No one positive \(\eta\) works for all of these repetitions. [Original parameter choices](interior-selector-marginal.md) · [Parity odds](sat-from-affine-observations-on-the-physical-xor-path.md#physical-weights-of-complete-syndromes)

Each round alone is a product of likelihood tables on disjoint sets of at most three path parities. In the existing single-round algorithm multiply each reference and marked parity pattern term by its table weight before summing or drawing. At a fixed work word this factor is the same in both selector backgrounds, so the pointwise minority bound survives summation. Closed block masses still do not depend on the free parents, and the marked blocks have the same incidence sets. The original expansion rate, chart selection and exact full completion therefore apply. In scoring a full atom multiply its original weight by its actual table factors before dividing by the tilted partition. The joint marginal studied here requires both rounds simultaneously. A uniform bounded-error quantum estimator to additive \(1/4\) for that marginal would put SAT in BQP, which would give \(P=NP\) under the external premise \(P=BQP\). Constructing such an estimator remains open. [Single-round marked tables, activity bounds and completion](sampling-disjoint-tables-of-physical-path-parities.md)

Run `python3 -B experiments/two_positive_rounds_on_expander_copies.py`. The checker round-trips 1,000 unrestricted local words, tests all grouped edit columns, verifies 5,674 weighted cuts and checks 2,817,120 actual printed table entries across 48 full repairs. The erased rooted components contain 137 half-spins in total. It also checks 512 positive marked-table sums by independent enumeration of six underlying output bits. [Reproducer](../experiments/two_positive_rounds_on_expander_copies.py)

The entry `from_soft_block_clauses` accepts the printed path, the disjoint round's preferred tables, and its rational mismatch weight. It produces exact full draws and relative partition and atom scores for that single round. Run `python3 -B experiments/check_soft_disjoint_path_parity_tables.py`. Five miniature partitions were compared to direct literal syndrome sums. Ten of 20 scored full draws violated a preferred table. The exhaustive-count fallback agreed with two independently clamped counts, and both chart masses agreed at a relabeled 6,599-clause entry point. [Positive single-round implementation](../experiments/soft_disjoint_path_parity_tables.py) · [Physical draws and scoring controls](../experiments/check_soft_disjoint_path_parity_tables.py)
