# The XOR of repeated strict two-qubit Pauli lines

Let \((A,B,Q)\) be a uniform ordered triple of distinct nonzero commuting two-qubit Pauli directions with \(Q=A+B\). There are 90 such triples. For \(r\) independent triples, write \(\omega=\prod_i(-1)^{\kappa(A_i,B_i)}\), where \(P_aP_b=(-1)^{\kappa(a,b)}P_{a+b}\) in the canonical Hermitian section. For arbitrary real functions \(f(A),g(B)\) in \([-1,1]\), including functions of the entire \(r\)-tuples, define \(t_Q=\mathbb E[\omega f(A)g(B)\mid Q]\). Then
\[
 \mathbb E_Q t_Q^2\ \le\ (181/200)^{r/4},\qquad
 \sup_{|h|\le1}\big|\mathbb E\,\omega f(A)g(B)h(Q)\big|
 \ \le\ (181/200)^{r/8}.
\]
This prices the single aggregate XOR needed by the folded SAT construction. The elementary Hilbert–Schmidt calculation for three-qubit factors gives an upper bound \((5/3)^r\) on this two-qubit second moment. The exact single-factor three-role bias is \(3/5\). A coupled two-factor table below exceeds its square. [Three-qubit filter](rounding-products-of-contextual-lines-on-the-folded-sat-test.md) · [Single-factor orbit calculation](recovering-hidden-tensor-factors-on-growing-width-sat-stars.md)

## Six contexts inside the actual ninety

Write the high two bits of a Pauli label for the \(X\) exponents and the low two bits for the \(Z\) exponents. Use the following square.
\[
 \begin{pmatrix}4&8&12\\2&1&3\\6&9&15\end{pmatrix}.
\]
Its rows and columns are commuting lines. Assign cell \((i,j)\), with indices starting at zero, to role \(k=j-i\bmod3\), and give it letter \(i-k\bmod3\). Each role sees three fixed, distinctly labelled cells. Reading the three roles in order on a random row or column gives a uniform permutation of \(0,1,2\). The six Pauli signs in row-then-column order are \(+,+,+,+,+,-\). Switching the signs at cells 2, 3 and 6 in row-major order starting at zero makes all six products the sign of the letter permutation. More intrinsically a cell switch flips its two incident contexts, and the incidence map of the connected \(K_{3,3}\) hits every even sign change. The product of all six signs is negative for both conventions.

For each factor choose a uniform symplectic frame and transform the square with its Hermitian section phases. Symplectic transitivity on ordered independent commuting pairs gives the full uniform 90-question law. The certificate also counts all 4,320 frame-context choices. Each ordered question appears 48 times with exactly the canonical product sign after the three one-role sign switches. Giving the frame to the three readers separately in each factor preserves an upper bound on their coupled correlations. Given \(Q\) and the frames, the third player's letter tuple is determined. Jensen in the conditional distribution of the frames therefore bounds \(\mathbb E_Q t_Q^2\) by the average squared conditional bias of permutation questions. The sign changes on the first two roles fold into their functions. The remaining sign is fixed given \(Q\) and the frames and squares to one. This comparison directly controls the second moment, including rare pivot directions.

## A conditional-square proof for the signed law

We use the conditional gluing operation in §3.1 and the first three choices of shared roles in Appendix A of Braverman and Minzer's October 21, 2026 preprint, version 1. Their parallel repetition theorem prices winning all the coordinates. Here the signed expectation tests the XOR of the targets. The tensor calculation and the final two-team estimate supply the quantitative bound for that operation. [Braverman and Minzer, §§3.1–3.3 and Appendix A](https://arxiv.org/html/2610.30455v1#A1)

Write a finite question law as a probability \(p(x)\) and a signed mass \(w(x)\), with \(|w|\le p\). For a subset \(I\) of roles form a new law on two copies \(a,b\) of the complementary roles. Its probability and signed mass are
\[
 p'(a,b)=\sum_{u:p_I(u)>0}\frac{p(u,a)p(u,b)}{p_I(u)},\qquad
 w'(a,b)=\sum_{u:p_I(u)>0}\frac{w(u,a)w(u,b)}{p_I(u)}.
\]
Order the remaining roles first by copy, then in their previous order. For any product of bounded functions on the roles, condition on \(u=x_I\), discard the shared factors by Cauchy–Schwarz and square the remaining conditional expectation. The squared absolute correlation is at most the new correlation with the copied complementary functions. This computation tensorizes exactly under independent coordinates, even though each role function may depend on every coordinate.

Begin with \(p=1/6,\ w=\operatorname{sgn}(\pi)/6\). Glue successive zero-based role sets \(\{2\},\{3\},\{1,4\}\). The first gluing **equals** \(\mathbb E_Q t_Q^2\) for the permutation law and the two copied functions. The next two give upper bounds by Cauchy–Schwarz. The resulting question laws have respectively 12, 48 and 255 atoms, with eight roles at the last step. As a separate check, two further gluings with \(\{0,2,3\}\) and then all ten roles have signed masses of \(\ell^1\) norm \(17/18\) and \(14/15\). The complete three-stage law already admits a sharper two-team estimate.

Give roles \(1,2,4,6\) to the first team and the other four to the second. Each team may answer with any one bounded function of all its questions. In a connected component \(C\) of the bipartite support let \(p_x,p_y\) be the unconditioned marginals and put \(M_{xy}=w(x,y)/\sqrt{p_xp_y}\). For all components \(\|M\|_{\rm op}\le1\) by Cauchy–Schwarz applied to the unsigned law. Conditional on \(C\), the identical normalization gives an upper bound \(\|M\|_{\rm op}\) for the signed correlation of two bounded functions. Component labels are visible to both teams. Condition on the \(r\) labels and tensor the normalized matrices. Their operator norms multiply, and averaging the bounds over the labels gives \((\sum_C p(C)\|M_C\|_{\rm op})^r\).

| Left and right sizes | Components | Mass of each | Certified norm bound |
|---|---:|---:|---:|
| \(1,1\) | 12 | \(1/288\) | 1 |
| \(1,1\) | 12 | \(1/240\) | 1 |
| \(7,7\) | 3 | \(11/120\) | 1 |
| \(12,12\) | 3 | \(19/90\) | \(17/20\) |

For each last component, with \(D_x=\operatorname{diag}(p_x)\), \(D_y=\operatorname{diag}(p_y)\) and \(W=(w(x,y))\), the rational matrix \((17/20)^2D_x-WD_y^{-1}W^\top\) has twelve strictly positive successive Schur pivots. All entries are specified by the six permutation signs and the three gluing sets above. The checker generates the components directly, with 36 positive rational pivots in total. Thus the one-coordinate weighted upper bound is \(11/30+(19/30)(17/20)=181/200\). Taking the fourth root for the two inequalities after the first conditional square proves the claimed second-moment bound. One further Cauchy–Schwarz gives the aggregate XOR estimate. [Exact rational reconstruction](../experiments/check_aggregate_xor_on_strict_two_qubit_lines.py)

## A paired response that constructs a passing SAT word

For two axes \(a,b\in\{1,\ldots,15\}\), let \(U(a,b)=(-1)^{\text{bit }15(a-1)+b-1}\) of the following integer, with least significant bit zero-indexed.

    0x1d60764c313d9288024f0f9a4b7f126558063cd65aa3b9e3ab33acebb

On two independent strict lines use the same \(U\) in each of the three roles. Directly summing all 8,100 tests gives signed correlation \(4116/8100=343/675\), exceeding \((3/5)^2\). This is a concrete witness found by alternating sign maximization. Its optimality is open. For a pair of pivot directions \(q,z\), multiply its conditional two-exterior sum by \(U(q,z)\). Among the 225 pairs the 36-term signed sums and their multiplicities are as follows.

| Signed sum | 4 | 8 | 12 | 16 | 20 | 24 | 28 | 32 | 36 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Pivot pairs | 6 | 12 | 36 | 72 | 51 | 12 | 18 | 12 | 6 |

In particular the exact second moment is \(199/675\). A single leftover factor uses the all-positive section, with conditional absolute bias 1 at six points and \(1/3\) at the other nine.

**Arbitrary proper formulas with the supplied tensor table.** Suppose every named literal carries its signed tensor of \(r\) two-qubit Paulis. Every signed row has product \(-I\) and every factor displays a strict line in every row. Split the coordinates into pairs and a possible singleton. In each coordinate take a fresh uniform Clifford frame, including its Hermitian section signs. On every name multiply the section signs, its named sign, the responses \(U\) of the pairs, and the single leftover response \(+1\). Symplectic transitivity sends any ordered input line to a uniform ordered line. Consequently every row has correct-minus-incorrect parity bias
\[
 B_r=(343/675)^{\lfloor r/2\rfloor}(3/5)^{r\bmod2}.
\]
For any phase-wrong row a uniform global binary character distributes the four wrong-parity corners uniformly, because its first two directions are linearly independent. Expected actual OR loss is \(s(1-B_r)/8\). To fix the frames deterministically, first maximize the conditional signed score over the 720 choices of the left frame of a pair. Compute its conditional contribution from the mean over the 90 possible ordered right lines. Then maximize over the 720 right frames against the now fixed transformed left lines. All future pairs and a possible singleton have the same positive mean at each row, so this maximization preserves the lower bound on the final sum. A singleton uses its one-frame conditional score. Apply the existing conditional-character algorithm to the resulting named bits. The work is polynomial in the displayed input and \(r\). [Executable deterministic constructor](../experiments/coupled_two_qubit_tables_for_strict_pauli_lines.py)

At three factors the guaranteed loss is \(391s/4500\). At four it is \(42247s/455625<3s/32\). This eight-qubit procedure works on arbitrary occurrences of strict lines, including adversarially correlated rows. Locally degenerate lines give a different distribution and the universal four-factor bound above uses the strictness assumption.

**The complete folded source.** Use the paired \(U\) directly on every signed exterior and choose each pivot by actual minimum bank loss. Condition on its pivot tuple and pivot sign. The independent signs of the old pair copies make the expressed literal marginals fair. Their signed product correlation is the product of the pointwise biases of the pairs and the leftover single factor, up to a common pivot sign and a reversal between the two banks. This follows by multiplying the two displayed exterior signs. Their product contains the literal signs, the pivot sign, and the prescribed canonical product phase. The original literal signs cancel in the two expressed bits. The operator row signs and line draws are independent across all positions even after conditioning on the old indexed tuple. The critical counts have exactly the two binomial laws in \(g(t)=\mathbb E\min\{\operatorname{Bin}(15,(1+t)/4),\operatorname{Bin}'(15,(1-t)/4)\}/30\).

Writing \(g(t)=\sum_{j=0}^{15}c_jt^{2j}\), the exact complete core score of the emitted word per clause is
\[
 \sum_{j=0}^{15} c_j
       (\mathbb E t_{\rm pair}^{2j})^{\lfloor r/2\rfloor}
       (\mathbb E t_{\rm single}^{2j})^{r\bmod2}.
\]
The following decimal displays come from exact rational comparisons.

| Factors | 8 | 9 | 10 | 11 | 12 |
|---|---:|---:|---:|---:|---:|
| Paired word and cheapest pivot | .09276494 | .09337036 | .09356275 | .09374446 | .09380262 |

All \(r\le11\) pass. The score exceeds the cutoff for 12 and 13 and hence for all larger \(r\), separately on the even and odd subsequences, by the monotonicity of \(g\) as the absolute bias decreases. At eleven the margin exceeds \(5.5\cdot 10^{-6}\), so sufficiently dilute connectors preserve passage. At and above twelve these complete cores include genuine YES cases where this reader misses the verifier despite a perfect honest assignment. On the original-degree lift the particular coherent exterior copies reproduce each prescribed slot's output. Recompute the pivot minima on their actual stars. Raw signed socket matchings and the admissible same-type switches preserve the base row types. The earlier regular construction's small connector allowance also preserves the eleven-factor strict margin. This argument for a coherent word uses the preserved types; the general soundness proof below also charges incoherent clone words. [Original regularization](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md)

## The genuine gap at a fixed number of the smallest contextual factors

At fixed \(r\) the reduced printer draws \(Q_i\) uniformly from 15 nonzero directions and independently chooses one of the six strict first directions through each \(Q_i\) per slot. All digits have constant alphabet size and exact finite weights. Copy indices, old query signs, fresh common pivot sign, row-by-row signs and honest projection are those of the complete folded SAT printer. For the odd part of two arbitrary signed-name tables use the conditional-square bound at the start of this note. Jensen over the actual old pair records gives \(\mathbb E_Q t_{v\sigma Q}^2\le(181/200)^{r/4}\) separately at every original pivot and bank \(v,\sigma\). For the even part fix the two direction tuples and polarize the old folded signed form. This supplies the inherited TV allowance \(\xi\le2^{-53}\) including collisions. The bank signs have a shared pivot flip and can have unequal magnitudes. Apply the parent full-square and tilted inequalities in exactly that model. [Original even-part and signed-law proof](the-folded-sat-gap-with-a-public-fixed-width-pauli-realization.md) · [Kernel-checked normal two-bank coefficient](kernel-checking-the-two-bank-native-loss-on-the-public-pauli-gap.md)

Write \(\mu=g(0)\), let \(H_0\) be the fair two-tilt base mass, and use the original costs \(z,u,D\), with \(D=3{,}571{,}320\). The normal and tilted secant constants satisfy \(C<0.15548\) and \(C_H<0.023235\). For **280** two-qubit factors the complete NO loss per row is at least
\[
 \mu-0.15548(181/200)^{70}-2^{-54}
 >3/32+1.04\cdot10^{-5}.
\]
Allow sufficiently small connector dilution within this margin. At **896** factors the signed-socket exponent per pivot, after union over all signed copies, is bounded below by
\[
 30(3/32+10^{-12})\log z
 -\log\!\left(H_0+0.023235(181/200)^{224}+u^{30}2^{-53}\right)
 -60\log(2)/D >4.1\cdot10^{-13}.
\]
The checker uses outward rational logarithms. The original polynomial replication absorbs conditioning on the prescribed signed pool sizes. The sparse, separated same-type repairs and the one-sided fallback remain applicable. In a connector there are at most two prescribed axes per local factor. Their simultaneous perpendicular in the four-dimensional binary symplectic space has at least four points. Removing zero and the at most two prescribed axes leaves a valid strict pivot. All fresh local rows extend to distinct commuting points; choose named signs and private Boolean bits as in the parent connector. The fallback uses two fixed distinct commuting axes on its shores and their product at the pivots. Both transformations preserve perfect YES, balanced literal counts and the 30-row star structure. The randomized second transformation also retains the original degree and logarithmic ordinary girth. The register widths are 560 and 1,792. These are sufficient factor counts.

On supported, signed tuples from the genuine five-occurrence folded test, the four-factor deterministic word lost 33 of 600 clauses. The disguised bare and decorated prints each had the same 33 losses on 11,400 and 15,000 physical clauses respectively, against the common cutoff \(56.25\). At eleven factors the paired and pivot-repaired word scored 126 on both physical prints, against 135. The two high-width fixtures checked 5,280 named microscopic masks and their honest words. These finite samples exercise the printer and scorer. The complete rational score and the NO guarantee concern the weighted input laws. [Independent literal scores and rational certificates](../experiments/check_coupled_two_qubit_words_on_the_folded_sat_gap.py)

Producing one strict native word on all genuine YES images at either hard count would decide SAT in BQP if the production is uniform quantum polynomial time with bounded error. The conditional implication \(P=NP\) would then use the external premise \(P=\mathrm{BQP}\). A general production procedure is still missing.
