# Independent intervals of Fano articulation bits have a sharp thermal cut budget

Take the connected, unshared chain of \(k\) ordinary 228-row Fano blocks. Give a full native raw word \(x\) mass proportional to \(\eta^{f(x)}\), where \(f\) counts failed NAE triples and \(0\le\eta\le1\). At zero use the uniform law on perfect words. A proposal chart may partition the \(k+1\) raw articulation bits into intervals, use an arbitrary joint law within each interval and complete the entire native word arbitrarily. Its articulation marginal must factor across its own intervals.

For a fixed partition with \(d\) cuts, the **exact minimum full reverse second moment** is
\[
       \left[1+\left(\frac{1-t}{1+t}\right)^2\right]^d ,               \tag{1}
\]
where \(t\) is the ratio of equal-endpoint to opposite-endpoint partition sums of one printed block. For a whole-draw mixture of \(R\) charts with different partitions, each cutting at least \(d\) edges, the full native moment satisfies
\[
             C(P,Q)=\sum_x P(x)^2/Q(x)
                 \ \ge\ \frac{\exp[d(1-\eta)^2/675]}{R}.              \tag{2}
\]
Conversely the chart attaining (1) has \(C\le\exp[d(1-\eta)^2/4]\). Thus \(d(1-\eta)^2=O(\log k)\) is the threshold for the existence of a polynomial-size mixture of polynomial moment under this cut requirement. It includes size-dependent temperatures. The proof prices the full native raw law. The compiled selector and ternary ring has a separate exact block-order sampler at its original strengths. [Physical block-order construction](sampling-the-physical-fano-chain-in-block-order.md)

## The contrast of the original 228 rows

Let \(A(\eta),B(\eta)\) count weighted fillings with a specified equal or opposite pair of endpoints. Complement symmetry makes these the two entries of a symmetric two-state transfer. With the endpoint bits fixed there are \(2^{136}\) possible interiors. At zero the counts are \(257\cdot5^{24}\) and \(512\cdot5^{24}\). The native finite-temperature entries obey
\[
 \frac{257}{512}\le t=\frac{A}{B}\le1,\qquad
          \frac25(1-\eta)\le1-t\le\frac7{10}(1-\eta).                 \tag{3}
\]
The ratio is strictly increasing up to one. Alternating the gauge of the articulations turns the preferred opposite relation into equality. In this gauge the first bit is fair and the \(k\) disagreements are independent with odds \(t\). Conditional on all articulation bits, the private blocks are independent and can be drawn from their fixed-size exact conditional tables.

Here is a finite integer certificate for (3). Homogenize the weight by giving each passing row weight \(1+X\) and each failing row weight \(X\). Write the two resulting degree-228 polynomials as \(\sum a_jX^j,\sum b_jX^j\). The old weights are recovered at \(X=\eta/(1-\eta)\) by multiplying by \((1-\eta)^{228}\). Set \(g_j=b_j-a_j\) and \(g_{-1}=0\). The reproducible contractions verify
\[
\begin{split}
 &g_0=255\cdot5^{24},\quad g_{227}=2^{135},\quad
       g_{228}=0,\quad g_j>0\quad(0\le j<228),\\
 &a_{j+1}b_j\ge a_j b_{j+1}\quad(0\le j<228),\\
 &2 b_j\le 5(g_j+g_{j-1}),\qquad 10(g_j+g_{j-1})\le7 b_j
                                    \quad(0\le j\le228).
\end{split}                                                           \tag{4}
\]
All \(b_j\) are positive. In the middle line 226 inequalities are strict. Hence the ratios \(a_j/b_j\) are increasing in the weak sense, with a strict increase between some indices. Increasing \(X>0\) strictly increases their mean with weights \(b_jX^j\), by pairing the larger and smaller indices in the derivative. The top coefficients are both \(2^{136}\). The last line bounds the ratio of \((1+X)\sum g_jX^j\) to \(\sum b_jX^j\). Since \(1/(1+X)=1-\eta\), this proves (3), including the endpoints by continuity. The high-temperature asymptotic is \(1-t=(1-\eta)/2+O((1-\eta)^2)\).

Both contractions use the integer base \(X=2^{365}\). Each coefficient for a fixed endpoint pair is bounded by \(2^{136}\binom{228}{j}<X\), so its exact value is the corresponding digit. The first computation eliminates the 138 original source bits in the published 228-row expression tree, with the endpoints retained and all pin factors equal to one. The second groups by the four copies of each of the six types. A Fano packet on coherent ports has loss histogram \((5,6,0,4,0,0,1)\); a mixed packet has ten words of loss one, five of loss two and one of loss four. Multiply these packet sums within each type. For each core edge \(xy\) sum its four-copy edge word \(z\), multiplying its four primary rows and all six shifted-helper sums. Finally sum the three four-copy core words around the triangle, retaining the two endpoint bits. These two orders give the same 916 coefficients. [Literal block and perfect counts](sampling-the-physical-fano-chain-in-block-order.md#counting-the-shared-bit-refresh) · [Independent contractions and coefficient inequalities](../experiments/thermal_fano_articulation_bands.py)

## Minimizing over every law inside the intervals

It suffices first to use the articulation marginal. Marginalization decreases \(C\) by Cauchy–Schwarz, and completion by the target conditional attains equality. In a chart \(Q=\prod_I q_I\), a missing articulation word forces infinite cost. Otherwise replace each factor by the normalized geometric mean of \(q_I(x)\) and \(q_I(-x)\), using signs for bits. Its normalization factor \(Z_I\) is at most one. The target is invariant under common reversal. For the resulting \(Q'\),
\[
   C(P,Q')=\Big(\prod_I Z_I\Big)
     \sum_x\sqrt{\frac{P(x)^2}{Q(x)}
                     \frac{P(x)^2}{Q(-x)}}\ \le C(P,Q).
\]
In every symmetrized interval, its first sign is fair conditional on its internal disagreements. The first signs of the different intervals are independent. Given their internal disagreements, changing coordinates from those interval signs to the initial sign and the \(d\) cut disagreements is bijective. All the cut disagreements are therefore independent fair bits. Each contributes \(2(1+t^2)/(1+t)^2\) to \(C\). The remaining factors are reverse moments on internal disagreement vectors and are each at least one. Choosing the true internal disagreement laws gives equality and the complete native draw stated in (1). The same formula holds for the coherent cost law of a printed \(K_{2,3}\) path: each successive pair of classes uses two packets on one shore and three on the other, with loss exactly one for disagreement. For that law the edge odds are the Gibbs activity itself. [Unit packet interaction](high-load-port-choices-on-the-fano-chain.md)

## Mixtures with arbitrary interval biases

Number the cut edges of a chart from left to right and keep the first, fourth, seventh and so on. There are \(m=\lceil d'/3\rceil\) kept edges for \(d'\ge d\) actual cuts. No two of their endpoint pairs touch by a path edge, and every proposal interval contains at most one kept endpoint. Pin all other articulation bits. At any record of positive proposal mass the conditional proposal factors over all \(2m\) endpoints. The target factors over the \(m\) pairs by its path law. Each target pair has entries proportional to \(u_x t^{[x\ne y]}v_y\). The possible outside-neighbor field vectors \(u,v\) are \((1,t),(t,1),(1,1)\), including the free path ends.

Let \(S\) be the entrywise square root of one normalized target pair. Its Frobenius norm is one. Its determinant is \((1-t)\sqrt{u_0u_1v_0v_1}/Z\), where \(Z\le2(1+t)\). Both field products are at least \(t\), so
\[
          \det S\ge\frac{t(1-t)}{2(1+t)}
                        \ge\frac{1-t}{6}\ge\frac{1-\eta}{15}.
\]
The squared singular values sum to one and have product \((\det S)^2\). The smaller one is at least this product. Consequently the affinity with any product of two binary laws is at most \(\|S\|_{\rm op}\le\sqrt{1-(1-\eta)^2/225}\). Multiply over pairs and average over the pinned record by Cauchy–Schwarz. This gives the same \(m\)-fold upper bound on the unconditioned chart affinity.

For \(Q=\sum_j w_jQ_j\), the affinity \(H(P,Q)=\sum\sqrt{PQ}\) is at most \(\sum_j\sqrt{w_j}H(P,Q_j)\). Hölder gives \(C(P,Q)\ge H(P,Q)^{-2}\). Using \(m\ge d/3\) proves (2), with the sharper denominator \((\sum_j\sqrt{w_j})^2\). The upper estimate follows from (1), (3), and \(t\ge1/2\). The mixture can choose its cuts and all its internal probability tables using the entire printed instance. A shared adaptive draw of successive interval orientations uses different information; the exact Markov construction passes the preceding sign across every cut.

The checker also verifies 192 exact cut moments, 972 conditional product affinities including hard one-site pins, and 72,960 native row scores for the coherent cost path. [Reproducer](../experiments/thermal_fano_articulation_bands.py)

    python3 -B experiments/thermal_fano_articulation_bands.py
