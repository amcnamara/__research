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
