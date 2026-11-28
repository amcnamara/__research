# Two exterior contacts in one released Fano packet

Consider the connected native chain of \(k\) original 228-row Fano blocks. Release the middle-core copy \(p=b_0\) of each block, pin every other body bit, and give each failed native NAE row a fixed rational weight \(0<t<1\). In each released group put two of its three cubic sharing incidences in one of its three packets, one in a second packet and none in the third. The underlying sharing graph can be any connected simple cubic graph. Each edge identifies two exterior spins with either sign. All private and shared exterior pins are allowed.

The joint native law of the released bits and all exteriors has a polynomial-time pointwise sampler and a randomized relative approximation scheme for its partition. In fact it has an exact expected-polynomial sampler. This includes \(t=1/8\). A proposal that separates the two same-packet contacts into independent sides at linearly many stars has exponentially large native second moment even with arbitrary conditional filling and polynomially many such components. The conclusions concern the native row weights with the stated body pins. [Printed body and its 26-row released groups](thermal-fano-sampling-with-released-physical-ports.md) · [Fixed-body winding construction](thermal-sampling-of-signed-fano-exteriors.md)

## The three-terminal table

Undo the individual literal signs in a packet. Let \(j\) be the number of ones on the two fixed siblings of the released port \(p\), and \(d\) the weight of the four exterior bits. Expanding the six native NAE tests gives the integer loss
\[
 L(p,d)=\binom{d+p}{2}+(j-3)(d+p)+6-2j+(1-j)p .
\]
For example, the three ports head the three perfect matchings of the exterior \(K_4\). The constant part at \(d=0\) is \(6-2(j+p)\), each exterior one changes its three linear terms by \(j+p-3\), and each occupied exterior pair adds one. This proves the formula in intrinsic packet coordinates. The table is thus a positive unary on \(p\) times a symmetric five-spin sequence \(h_s\) with \(h_dh_{d+2}/h_{d+1}^2=t\).

In the packet with the two contacts \(x,y\), pinning one of its other two exteriors restricts or shifts the sequence. Summing it replaces \(h_d\) by \(h_d+h_{d+1}\), which preserves log-concavity. More generally, if \(h_dh_{d+2}\le r h_{d+1}^2\) for consecutive triples and \(r\le1\), then \(f_d=a h_d+b h_{d+1}\), \(a,b\ge0\) with \(a+b>0\), satisfies
\[
 \frac{f_df_{d+2}}{f_{d+1}^2}
 \le r+(1-r)^2\frac{AB}{(A+B)^2}
 \le R(r):=\frac{(1+r)^2}{4},\qquad A=a h_{d+1},\quad B=b h_{d+2}.
 \tag{1}
\]
Indeed the cross term uses \(h_dh_{d+3}\le r^2h_{d+1}h_{d+2}\). The ternary table \(F(x,y,p)\) after those two private pinnings or sums is log-concave in total weight up to unary factors and coordinate complements. Its four complementary products consist, up to permutation and a common factor, of \(h'_0h'_3\) once and \(h'_1h'_2\) three times, with the former at most the latter.

Write \(z\) for the third contact. Its singly exposed packet, the completely private packet and the eight pinned-neighbor body tests of \(p\) give a positive two-by-two table \(K(p,z)\). Every one of the 26 original rows occurs in exactly one factor. With arbitrary sign choices incorporated in the indices, the actual boundary table is
\[
 H(x,y,z)=\sum_p F(x,y,p)K(p,z). \tag{2}
\]
For a ternary table \(D\), windability is equivalent to the largest of its four complementary products \(D(w)D(\bar w)\) being at most the other three combined. Each product may be indexed by the representative with \(x=0\). This set of four-vectors is a cone closed under permutations. For (2), expand \(H(w)H(\bar w)\) over the two internal bits \(p,q\). The \(p=q\) part has equal entries for both \(z\)'s at each \(y\), so it belongs to the cone. In the \(q=1-p\) part put \(p=z\oplus e\). For fixed \(e\) the coefficient \(K(e,0)K(1-e,1)\) is independent of \(x,y,z\), and the remaining product is a permutation of the complementary-product vector of \(F\). This proves the ternary winding condition under every allowed pin. A further boundary pin leaves arity at most two. [Ternary characterization and half-edge mixing theorem, McQuillan](https://arxiv.org/abs/1301.2880)

Multiplying the reduced tables gives the exact boundary weights. Draw each released port given the boundary, using its two terms in (2). Then fill each packet from its conditional six-row table. A prescribed defect at one half-edge costs at most three failed rows at that endpoint for every hidden filling. The previous half-edge sampler therefore applies with \(H_2/H_0\le\binom m2t^{-6}\) for \(m\) free boundary bits and at most \(228k\) failed rows. With the published dyadic precision it gives relative pointwise error \(\epsilon\) in time polynomial in \(k,\log(1/\epsilon)\) at fixed \(t\). Sequential pinning gives the native partition FPRAS. [Explicit schedules and reconstruction](thermal-fano-sampling-with-released-physical-ports.md#sampling-counting-and-finite-controls)

## A moment bound for separated contacts

Fix \(z\) when it is free. Equation (2) sums \(p\) with two positive coefficients after the two private exteriors have been summed or pinned. Applying (1) at most three times shows the \(x,y\) conditional cross odds, in the packet's gauges, are at most
\[
 r_* = R(R(R(t)))<1 .
\]
In particular \(r_*=141160258369/274877906944\) at \(t=1/8\). Pinning or complementing other bits and multiplying either exposed contact by a unary factor preserve this bound in the chosen gauges.

Let a single proposal component have boundary law \(Q_L Q_R\) for a supplied partition of all free shared edges. Its conditional law of the remaining native variables is arbitrary. Suppose \(s\) stars have both same-packet contacts free, one on each side of this cut. Choose at least \(s/10\) of these centers at mutual graph distance at least three, since each radius-two ball in a cubic graph has at most ten vertices. Condition on every boundary edge except those two contacts at each chosen center. The closed radius-one neighborhoods are disjoint. The native boundary law now factors into independent pairs. Each of the two other endpoint stars of one pair supplies a positive unary on just one of its bits. Simplicity of the sharing graph ensures these endpoint stars are distinct.

For the normalized two-by-two table \(P\) of a pair, each bit has conditional probability at least \(\alpha=t^6/(1+t^6)\) of either value. Flipping its physical edge changes at most six rows for every fixed hidden filling, and averaging preserves the conditional bound. Thus every pair atom is at least \(\alpha^2\). If \(M_{ij}=\sqrt{P_{ij}}\), in the intrinsic gauges
\[
 |\det M|=\sqrt{P_{01}P_{10}}\,(1-\sqrt{P_{00}P_{11}/(P_{01}P_{10})})
 \ge \alpha^2(1-\sqrt{r_*}).
\]
The squared singular values sum to one, so the larger is at most \(1-c_t\), where \(c_t=\alpha^4(1-\sqrt{r_*})^2>0\). After this conditioning the proposal still factors across the cut, allowing arbitrary dependence among bits within each side. Its affinity to the native pair product is at most the operator norm of the tensor product of the \(M\)'s. This is at most \((1-c_t)^{s/20}\). Cauchy–Schwarz on the exterior extends the same bound to the full boundary laws. Marginalization can only increase affinity.

For a mixture with weights \(w_i\) and at least \(s\) separated stars in each component, subadditivity of the square root and \(C(\pi,Q)=\sum\pi^2/Q\ge(\sum\sqrt{\pi Q})^{-2}\) give
\[
 C(\pi,Q)\ \ge\ (1-c_t)^{-s/10}/\bigl(\textstyle\sum_i\sqrt{w_i}\bigr)^2 . \tag{3}
\]
The cut and the selected centers may differ by component. For a concrete connected layout, put both cycle incidences of each even cycle-plus-antipodes graph in the repeated packet and its antipodal edge in the single-contact packet. Put alternating cycle edges on opposite sides, with arbitrary sides for the antipodal edges. Every star is split. The result includes the product of the **true native one-edge marginals** followed by exact conditional filling. More generally, for independent edge proposals and any unpinned cubic wiring, a random cut splits on average half the stars. Conditional expectations choose such a cut deterministically. For every fixed \(t<1\), (3) gives exponential loss to this class even though exact joint generation is possible.

## The exact cost of true one-edge marginals

There is a homogeneous example where (3) can be priced more closely. Take the positive cycle-plus-antipodes wiring on \(k=2\ell\ge4\) blocks with both cycle contacts in the \(012\) packet and the antipodal contact in \(013\). In each block supply zero to all body bits except \(b_2,b_3,z_{ab,0},z_{bc,0}\), which are one, and release \(b_0\). Every one of its eight body tests passes for either value. In the \(012\) packet pin the two private bits to opposite values. In \(013\) pin two private bits to opposite values and leave the last private bit free. Pin two zeros and two ones in \(023\). All other ordinary packet exteriors can remain free.

The two exposed packets both have opposite siblings. With two opposite private pins their remaining three-bit table has entries proportional to \((t,1,1,t)\) in order of total weight. Summing the extra private spin in \(013\) yields the two-by-two table with diagonal \(1+t\) and off-diagonal \(2\). The balanced completely private packet is independent of \(p\) at its supplied word. With \(x,y\) the two cycle bits and \(z\) the antipodal bit, (2) is proportional to \(2+t+t^2\) when \(x=y=z\), to \(1+3t\) when \(x=y\ne z\), and to \(3+t\) when \(x\ne y\). At \(t=1/8\) the resulting eight integer weights are
\[
 (137,88,200,200,200,200,88,137).
\]
All boundary one-edge marginals equal \(1/2\) by simultaneous complementation.

Draw every boundary edge independently from its true marginal, then reconstruct the ports and private exteriors from their exact conditionals. For the four-state transfer on rail spins define
\[
 T_r[(a,b),(c,d)]=\sum_{z=0}^1 H(a,c,z)^r H(b,d,z)^r,\qquad
 Z_r=\operatorname{tr}(T_r^\ell S),
\]
where \(S\) exchanges the two rail spins at the seam. Splitting the original cycle into two semicircles explains this exchange. Summation over all \(3\ell\) edge bits gives the exact complete native moment \(8^\ell Z_2/Z_1^2\). The positive Perron vector is invariant under simultaneous complementation and rail exchange. It is constant on the two classes of equal and unequal rail spins. Summing each transfer row over these classes gives
\[
 B_1=\begin{pmatrix}106513&90000\\90000&104112\end{pmatrix},
 \qquad B_2=\begin{pmatrix}3612244897&2121040000\\2121040000&3490694272\end{pmatrix}.
\]
The dominant Perron projection has twisted trace one. Writing \(\rho\) for spectral radius, the cost per native block therefore has limit
\[
 \lim_{k\to\infty} C^{1/k}=\frac{\sqrt{8\rho(B_2)}}{\rho(B_1)}
 \ \in\ (1.09073,1.09074).
\]
Squaring integer root enclosures for the two quadratic eigenvalues certifies the displayed interval. The four-block moment is \(536614396080081299488/363316352260451370561\); the 128-block moment lies between \(67284\) and \(67285\).

## Exact expected-polynomial native generation

For \(m\le10\) enumerate the coherent boundary words and sample from their exact rational weights. For larger \(m\), set \(\eta=2^{-m-4}\). Use one trial of the published rounded half-edge schedule at relative accuracy \(\eta/8\), restarting at zero until a coherent endpoint occurs. Write \(A\) for the resulting boundary law and \(\pi\) for the target. With \(D=1+\lceil\binom m2t^{-6}\rceil\), the stationary coherent mass is at least \(1/D\), and every conditional coherent atom is at least \(2^{-m}t^{228k}\). All hidden fillings have the same number of choices at every boundary. The one-trial variation error from the schedule is at most \((\eta/8)2^{-m}t^{228k}/(4D)\), including its grid rounding. Dividing the upper bound on each atom by the lower bound on coherent mass gives \(A(u)\le(1+\eta/8)\pi(u)\). The mean number of trials is at most \(2D\).

With probability \(1-\eta\) use this endpoint. On the remaining coin sample the positive rational residual \([\pi-(1-\eta)A]/\eta\). To compute \(A\), propagate an integer probability vector for the prescribed \(T\) steps from zero. There are exactly \(2^m(1+\binom m2)\) allowed half-words. Pad unused step randomness so two index choices and an acceptance coin cost precisely \(3b\) random bits at grid width \(b\). A transition row is counted by iterating over the \(O(m^2)\) pairs of indices and using integer lengths of their grid intervals. The common trajectory denominator \(2^{3bT}\) has polynomial bit length. At the end normalize the coherent entries. Target weights of coherent words are independent sums of literal native powers; their denominators divide the denominator of \(t\) raised to \(228k\). Combining the two integer vectors gives exact residual weights with polynomial bit length. The exceptional work is \(2^m\operatorname{poly}(k)\), paid for by its coin. Given the resulting exact boundary, the constant-size port and packet reconstructions use exact rational categorical choices. This application of the rare correction uses the computable finite-time law of the actual winding chain. It applies to the earlier certified concentrated and dispersed layouts as well. [Finite-time correction theorem, Göbel, Liu, Manurangsi and Pappik](https://arxiv.org/abs/2410.00882)

## Reproducible controls

The checker groups 466,560 raw pairs of packet pin profiles by their literal tables at five temperatures. For each distinct pair it checks all four winding inequalities coefficient by coefficient for every positive released-port field. It also checks both conditional cross-odds quadratics on the entire positive half-line. On actual signed cubic images, 24 complete generated words have the correct conditional factorization into their original NAE weights. Summing the native boundary law agrees with the twisted transfer on all 4,672 boundary words of the four-, six- and eight-block homogeneous controls. The finite-time evaluator agrees with exhaustive random tapes for 16,896 individual transitions and 4,096 two-step trajectories. Four forced draws exercise both sides of the rare correction on an abstract table and on an actual pinned four-block body. [Released-port sampler](../experiments/thermal_fano_released_ports.py) · [Exact finite-time correction](../experiments/perfect_fano_winding.py) · [Native, transfer and random-tape checks](../experiments/check_two_contact_fano_sampling.py)
