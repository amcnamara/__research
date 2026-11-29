# The cost of drawing the ends of a weak grid bond independently

Consider the known, signed one-cell-high physical row of \(3m\) four-corner cells at \(a=200000,\ J=k_s=190\), with both matching observations. Write \(B=bg\gamma^2\) for the actual reward on a connector and \(u\) for the certified single-cell oscillation of the residual log weight. All probabilities include both selector phases. Reveal every third cell and then the remaining adjacent pairs in a fixed order. Each chart can choose its separator law and its two current endpoint laws from the entire prefix. It must draw the two current cells independently given that prefix. It can complete the microscopic variables arbitrarily while preserving its cell word. [Physical row and atom bounds](strong-connectors-on-free-physical-grid-corridors.md#full-second-moment-after-separating-the-two-ends-of-each-bond)

For \(u\le B\le1\), every such mixture with weights \(w_j\) has full reverse second moment
\[
 C\ \ge\ \frac{\exp(2^{-24}mB^2)}{(\sum_j\sqrt{w_j})^2}.
\]
A single chart implemented by independent calls to the exact pinned sampler achieves \(C\le\exp(9mB^2)\). These give matching order in the exponent for one chart. For polynomial-size menus the necessary and sufficient scale for polynomial moment in this range is \(mB^2=O(\log(m+1))\). At the registered calibration the lower bound with a positive rate extends down to \(b=36\,438\,880\,179\,317\,305\,245\,696\,000\,000\,001\). This integer is a sufficient threshold using only the one-cell error estimate. Pricing two-spacer covariances in the indexed order extends the quadratic comparison to one printed repetition. [All-repetition proof](separating-physical-grid-pairs-at-one-repetition.md)

## The pair law after a prefix

Let \(p\) be the next pair law at a fixed separator word and prefix. In the leading reward, all remaining pairs are independent at these separators. Thus \(p(x,y)\) is proportional to its leading pair mass times
\[
 F(x,y)=\sum_z h(z)\exp E(x,y,z),
\]
where \(z\) comprises the later pairs, \(h\) is the same positive weight for all \(x,y\), and \(E\) is the full physical residual. Changing one cell changes each summand by a factor in \([e^{-u},e^u]\). The same bounds hold for \(F\). Its log cross odds on any two rows and columns therefore have magnitude at most \(2u\). This argument also gives total oscillation at most \(2u\) over the whole table.

Each of the two leading connector bonds has mixed log difference at most \(2B\). Hence every pair table has absolute log cross odds at most \(D=4B+2u\). The four maximizing orientations of the two cells identified in the corridor proof have signed leading log cross odds \(4B\), and each of their four leading probabilities is at least \(e^{-6B}/256\). In the full law the same face has log cross odds at least \(d=4B-2u\) and each of its four atoms is at least \(\alpha=e^{-6B-2u}/256\). These statements hold at every prefix and for every allowed signing.

## A four-atom affinity bound

Suppose a table \(p\) on two finite alphabets contains a \(2\times2\) face with each entry at least \(\alpha\) and cross odds at least \(r^2>1\), after ordering the two columns. Define
\[
 \psi(r)=\frac{1+r-\sqrt{(r-1)^2+4}}2.
\]
For every product table \(q\), its affinity \(A(p,q)=\sum\sqrt{pq}\) satisfies \(1-A(p,q)^2\ge\alpha\psi(r)^2\).

Indeed, product amplitudes are unit rank-one matrices. The greatest inner product with the entrywise square-root matrix of \(p\) is its largest singular value, attained with nonnegative singular vectors. The residual squared Frobenius error of a best rank-one approximation is at least the same error restricted to the face, its smaller squared singular value. Divide the face amplitude matrix by \(\sqrt\alpha\). Its entries are at least one. Divide each row by its minimum, then each column by its minimum. These diagonal contractions can only decrease the smaller singular value and preserve the cross ratio. Every row and column now contains a one. The favorable diagonal gives the form \(\bigl(\begin{smallmatrix}a&1\\1&b\end{smallmatrix}\bigr)\) with \(a,b\ge1\) and \(ab=r'\ge r\). For fixed \(r'\) the determinant is fixed, and the largest Frobenius norm occurs at \(a=1,\ b=r'\) or the reverse. The smaller singular value is then \(\psi(r')\ge\psi(r)\).

The coefficient is sharp given only the face floor and odds whenever \(\alpha(3+r^2)\le1\). Take the scaled amplitude face \(\sqrt\alpha\bigl(\begin{smallmatrix}1&1\\1&r\end{smallmatrix}\bigr)\) and append one row along its positive leading right singular vector to fill the remaining squared norm. This preserves the smaller squared singular value. Leading singular vectors on each side realize the optimal product affinity on the filled table.

For \(d>0\), apply the bound with \(r=e^{d/2}\) to every next pair. Summing backwards and then over the separators gives an affinity of at most \((1-\alpha\psi(r)^2)^{m/2}\) for a single chart. Square-root subadditivity costs a factor \(\sum_j\sqrt{w_j}\) for a mixture. Hölder's inequality gives \(C\ge A^{-2}\) for the cell word, and marginalization can only reduce \(C\). In particular
\[
 C_{\rm full}\ge \frac{\exp(m\alpha\psi(e^{2B-u})^2)}{(\sum_j\sqrt{w_j})^2}\qquad (B>u/2).
\]
For \(u\le B\le1\), \(\psi(e^B)\ge(1-e^{-B})/2\ge B/4\) and \(\alpha\ge e^{-8}/256\), giving the stated \(2^{-24}\) coefficient. With \(g=6/[21325(1024^{191}-1)]\) and \(\gamma^2>1-2^{-209}\), exact rational substitution gives
\[
 \left\lfloor \frac{u}{2g(1-2^{-209})}\right\rfloor+1
 =36438880179317305245696000000001 .
\]
[Original residual calibration](repeating-the-connectors-on-the-frustrated-physical-grid.md)

## An implementable upper bound

Draw the separators from the target by retaining them from one exact draw. At each pair let \(q(x,y)=p_X(x)p_Y(y)\) at the current prefix. Obtain the two marginals by making two independent exact draws with the same pinned cells and retaining a different endpoint from each draw. Finally draw the physical conditional with every cell pinned. This uses \(2m+2\) calls to the expected-polynomial corridor sampler, for every \(1\le b\le H\). All intermediate free-cell graphs have maximum degree two.

For fixed \(x\), the ratio \(R(y)=p(y\mid x)/p_Y(y)\) has maximum-to-minimum ratio at most \(e^D\). Indeed \(p_Y\) is a convex combination of the conditional rows, and every row has cross odds with the row \(x\) bounded by \(e^D\). Write \(l=\min R,\ h=\max R\). Under \(p_Y\), the ratio has mean one and \(\mathbb E R^2\le h+l-hl\) by \((h-R)(R-l)\ge0\). At fixed \(h/l=t\) the quadratic on the right is at most \((1+t)^2/(4t)\). Thus \(\sum_{x,y}p(x,y)^2/q(x,y)\le\cosh^2(D/2)\). Backward summation bounds the product over the pairs, and the exact separator and completion laws cancel, giving
\[
 C_{\rm full}\le\cosh^{2m}(2B+u)\le\exp\!\left(m(2B+u)^2\right).
\]
The last inequality follows by integrating \(\tanh t\le t\). In particular the sampler realizes the claimed quadratic upper rate using exact microscopic completion. [Sampler and finite checks](../experiments/small_signal_corridor_pairs.py)

## A stronger rate when the connectors are strong

On the same row, at \(1\le\beta=bg\le64\), every chart mixture above satisfies
\[
 C_{\rm full}\ \ge\ \exp(m e^{-2\beta}/128)/(\sum_j\sqrt{w_j})^2 .
\]
The dependence on \(\beta\) follows by choosing a face that changes different corners of the two cells. In northwest, northeast, southeast, southwest order, the four maximizing states of a cell with sign \(s\) have the form \((S\oplus s,S,S,Q)\), of internal reward \(9A\) with \(A=Hg\gamma^2>63\). All other states have reward at most \(6A\). On a horizontal pair the upper joining bond prefers \(S_L=S_R\), the lower \(S_L\ne Q_R\).

Fix the left cell's \(Q_L\) to satisfy its outer bond if present. Use \(S_L=i\) for row \(i\) and \(Q_R=1-j\) for column \(j\). If the two outer bonds on the right agree in their preferred \(S_R\), choose that value. If they split or are absent, choose \(S_R\) opposite the left outer vote on \(S_L\) when that vote exists, and arbitrarily otherwise. Both diagonals now lose at most two of the available connector bonds. Indeed the lower joining bond and the outer vote on \(Q_L\) are satisfied. If the right votes agree both are satisfied, leaving at most the two votes on \(S_L\) unsatisfied. If they split, they cost one, and the upper joining bond and left outer vote on \(S_L\) cost exactly one between them when both exist. At a missing boundary the same choices cost at most two. Switching columns at fixed row loses precisely the lower joining bond.

Let \(p_{ij}\) be the full pair probabilities on the selected face. The two internal normalizers, bounded in units of the maximum by \((4+12e^{-3A})^2\), and the possible connector rewards give
\[
 p_{ii}\ge\frac{e^{-2B-2u}}{(4+12e^{-3A})^2},\qquad
 \frac{p_{i,1-i}}{p_{ii}}\le e^{-B+u}.
\]
The factors involving \(u\) follow from the one-cell and two-cell comparisons for \(F\) above, even after integrating unrevealed pairs. Factor the amplitude face as \(\operatorname{diag}(\sqrt{p_{00}},\sqrt{p_{11}})(I+T)\), with \(T\) off-diagonal. The operator norm of \(T\) is at most \(e^{(-B+u)/2}\). The least singular value of \(I+T\) is at least \(1-\lVert T\rVert\). For \(\beta\ge1\), \(B-u>0.96\), \(e^{0.48}>8/5\), \(e^{-2u}>0.99\), and \((4+12e^{-3A})^2<17\). Consequently the squared least singular value exceeds \(e^{-2\beta}/128\). Apply the face and mixture argument to all \(m\) pairs. Independent checks cover 8,712 signed separator settings, including both ends, and 26,136 comparisons with a revealed or marginalized perturbation. [Asymmetric face checks](../experiments/check_asymmetric_corridor_faces.py)
