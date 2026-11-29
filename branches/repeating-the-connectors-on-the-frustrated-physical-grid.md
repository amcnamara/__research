# The four-corner heat bath on the repeated-connector grid

Repeat every edge between four-corner cells of the known, fully frustrated physical grid \(b\) times. Keep the original strengths \(a=200000,\ J=k_s=190\), the two observed matchings, and the internal multiplicities \(4H,4H,H,H\). Put \(\theta=3/(1024^{191}-1)\), \(g=2\theta/21325\), \(H=\lceil64/g\rceil\) and \(\beta=bg\). Define \(z_*\) as the positive root of \(2z^3+3z-1=0\). The value

\[
                \beta_*=\operatorname{arctanh} z_*
                \in(0.3237662561591645,\,0.3237662561591646)
\]

locates the crossing of the **full physical single-cell Dobrushin row sum** to within \(2^{-200}\) in \(\beta\).

* For \(\beta\le\beta_*-2^{-200}\), the full law conditional on any pins of whole cells has a polynomial expected time exact sampler in the explicit printed length. It fills all named Booleans and ring colors and has relative second moment one.
* For \(\beta_*+2^{-200}\le\beta\le gH\), an interior cell has influence row sum strictly greater than one. A \(3\)-by-\(3\) array of cells with its four corner cells pinned suffices. The same five free cells can be embedded in arbitrarily large grids. The conclusion concerns the one-step influence criterion.
* At every \(1\le b\le H\) the exact sampler still works when each free cell has at most one free neighbor. The high-coupling example uses four free neighbors.

A separate comparison of conditional variances gives the same whole-cell heat bath spectral gap at least \(1/(64f)\) through \(bg=2/5\), with \(f\) free cells, and extends the exact sampler beyond the one-step crossing. [Spectral gap from subcell updates](a-spectral-gap-beyond-single-cell-contraction-on-the-frustrated-grid.md)

The proof uses the actual normalized sixteen-state conditionals summed over both selector majorities. Near the crossing there are two coherent strong-path orientations and a free fourth corner. Their two independent spin conditionals give an explicit influence calculation with a uniform error. [Original physical grid and exact correction](full-known-order-sampling-on-frustrated-physical-grid-cells.md) · [Repeated-connector sampler](../experiments/repeated_connectors_on_the_physical_grid.py)

## The error on each cell at the original strengths

Write \(k\) for the number of cells, \(c\) for the number of intercell edges before repetitions, \(K\) for the number of path parities, and \(N\ge121K\) for the selector count. For an \(s\)-by-\(t\) rectangle of cells, \(c=2[s(t-1)+t(s-1)]\). The literal printer allocates \(3+\deg_w(v)\) complementary rail pairs at each corner. Each of the \(b\) repetitions has its own rail pair at either end and the original two crossed mate rewards. Thus

\[
            K=24k+4(10Hk+bc),\qquad L_i\le24+40H+16b\le24+56H.
\]

Here \(L_i\) counts the parities in a cell. Both matching observations together select exactly one feasible parity word of weight \(K/2\) per four-corner word. Changing a layout sign acts as a corner gauge on the leading reward. Repetitions preserve all elementary frustrations. The public path length and cell rectangle determine \(b\) whenever there is a connector. [Indexed signed rail construction](../experiments/relative_readouts_on_frustrated_grids.py) · [Matching observations](relative-readouts-on-frustrated-physical-grids.md)

Let \(W\) be the full physical mass and \(S\) the number of satisfied signed rewards with their multiplicities. The active one-spacer contribution is \(g\gamma^2 S\) plus a constant. Put \(\lambda=(2559/2560)^a<2^{-112}\), \(d=(1-\lambda)/(1+\lambda)\). The original parity derivative at \(p=2\lambda/(1+\lambda)^2\) simplifies using \(1-2p=d^2\) to

\[
 \gamma=\frac{96\lambda p'(1-2p)^{23}}{1-(1-2p)^{48}}
        =\frac{48}{\sum_{j=0}^{47}d^{2j-47}}.
\]

Pairing opposite exponents gives \(\gamma\le1\). Every pair sum is at most \(d^{-47}+d^{47}\), hence \(\gamma\ge2d^{47}/(1+d^{94})\). Consequently \(1-\gamma^2\le2(1-d^{47})^2\le2(94\lambda)^2<2^{-209}\). Write \(A=gH\gamma^2\) and \(B=bg\gamma^2\), so \(63<A<65\). This cancellation permits a threshold in the literal repetition parameter \(bg\). [Native parity derivative](planar-joins-on-the-physical-xor-path.md#a-change-of-physical-order-that-prices-a-failed-control)

For \(R=\log W-g\gamma^2S\) let \(\Delta_i\) denote any two-value difference in the sixteen states of cell \(i\). Define \(u\) to bound \(\sup|\Delta_iR|\), and \(v\) to bound \(\sum_{j\ne i}\sup|\Delta_i\Delta_jR|\). Repeat the original rooted expansion with \(L=56H+24\). For the same host rates \(\xi,\zeta,\theta\) and \(T=(1024/7)\zeta L(120\xi+1008a\theta)\), valid bounds are

\[
 u=2T+240L\xi+4(3/5)^{121\cdot24},\qquad
 v=8T+480L\xi+8(3/5)^{121\cdot24},\qquad
 40u+2v<2^{-1800}.                                             \tag{1}
\]

The physical host remains the single-edge path host after the allocation of extra parities. A polymer of size \(s'\) reads at most \(2s'\) cells, so the summed mixed oscillations of terms of size at least two cost \(8T\). Singleton selectors cost \(480L\xi\) on the mixed row. Singleton spacers give the displayed signed reward on every repeated edge. The last terms of (1) cover the difference between the full two-majority weight and the unconstrained active gas, including the sum over the other cells using \(N\ge121\cdot24k\). All counts apply after whole-cell pins. The final inequality is an integer/rational substitution. [Original rooted estimate and phase correction](full-known-order-sampling-on-frustrated-physical-grid-cells.md#summing-the-influence-on-an-entire-cell)

For cells \(i,j\), let \(C_{ij}\) be the supremum of total variation between their cell-\(i\) conditionals over two exteriors differing only at \(j\). Comparing the leading and full conditionals at a fixed exterior costs at most \(e^u-1\le2u\) in TV. Each adjacent coefficient changes by at most \(4u\). For nonneighbors the leading mixed difference vanishes and \(\sum C_{ij}\le2v\) there. Thus an entire row differs from its leading counterpart by at most \(16u+2v\), uniformly over the grid. A neighbor joined by two connector edges has leading mixed log range at most \(4B\), hence \(C_{ij}^{\rm lead}\le\tanh B\). Indeed a likelihood ratio of mean one with a range bounded multiplicatively by \(e^m\) has TV at most \(\tanh(m/4)\), by maximizing over its two endpoints. In particular, if there are \(D\) free neighbors, the full row is at most \(D\tanh\beta+2^{-1800}\).

## Computing the interior row

Gauge the central cell so the two strong rewards prefer \(Y=P=F\). Call their common spin \(S_0\in\{-1,1\}\), and write \(Q\) for the fourth spin. The internal score is \(9H\) on each of these four assignments. The other twelve have internal score at most \(6H\). At any exterior the probability of leaving the four assignments under the leading law is at most \(3e^{-3A+8B}\). For \(B\le3/5\) it is below \(2^{-259}\). Restricting to these four assignments changes each neighboring coefficient by at most twice that probability. Together with (1), the full interior row differs from the row on the four assignments by less than \(2^{-250}\).

Conditionally on the neighboring spins, \(S_0\) and \(Q\) on these four assignments are independent. Each adjacent connector gives a field \(+B/2\) or \(-B/2\) to one of them. Six connectors touch \(S_0\) and two touch \(Q\). The north and east neighbors each control two fields at \(S_0\). Each has TV influence exactly \(z=\tanh B\), attained by canceling the other four \(S_0\) fields and changing both controlled signs. All exterior assignments used here occur with positive probability. Neighbor cells have sixteen admissible values, so either of their touching corners can be set independently.

Each of the south and west neighbors controls one field at either spin. Put \(y=e^{2B}\), \(p_m=y^m/(1+y^m)\). On reversing both controlled signs one can orient the spins so their plus probabilities increase from \((p_m,p_n)\) to \((p_{m+1},p_{n+1})\), where \(-3\le m\le2\) and \(n=-1,0\). Changing a single sign has TV at most \(p_1-1/2\). The likelihood-ratio maximizing event for increasing Bernoulli product laws is an upward set on two bits. It can test one bit, their conjunction, or their disjunction. Complementing both bits and interchanging the two endpoints reduces the disjunction to the conjunction. For the latter the larger difference is attained with \(n=0\) because both changes \(p_0-p_{-1}\) and \(p_1-p_0\) agree. The coefficient is therefore \(\max_{-3\le m\le2} T_m\), with

\[
 T_m=p_{m+1}p_1-p_m/2 .
\]

The case \(m=0\) already exceeds the one-bit difference for \(B>0\). For \(y>1\), comparing two consecutive differences gives \(T_{m+1}\ge T_m\) exactly when \(y^{m+2}\le2y+1\). Hence \(T_1\) is maximal whenever \((1+\sqrt5)/2\le y\le1+\sqrt2\). This contains the entire interval \(0.249\le B\le1/3\). In this range the four-state row obeys

\[
      2z+2T_1-1 = \frac{2z^3+3z-1}{1+z^2}.                     \tag{2}
\]

For every \(B\) the left side is still a lower bound on that row minus one. This extremum is a sum of separate suprema over the other neighbors for each changing neighbor, as in the Dobrushin definition.

When \(\beta\le1/4\) the simpler \(4\tanh\beta\) bound suffices, since \(e^{1/2}<33/20\). Up through \(\beta_*+2^{-200}<1/3\), a physical boundary cell with at most three neighbors satisfies the same upper bound from (2) as a bulk cell: \(2z+2\max T_m\ge3z\) since \(T_0\ge z/2\). For \(\beta\ge1/4\) in this interval, \(B\ge0.249\). On \(0\le B\le3/5\), differentiation of the right side of (2) in \(B\) gives

\[
 \frac{(1-z^2)(2z^4+3z^2+2z+3)}{(1+z^2)^2}>1
\]

using \(z<3/5\). Below \(\beta_*-2^{-200}\) these bounds give a uniform physical row sum less than \(1-2^{-201}\). For \(\beta_*+2^{-200}\le\beta\le3/5\), \(B\ge\beta(1-2^{-209})\) in the lower side of (2) makes the physical bulk row strictly exceed one.

## Larger couplings and free neighbor counts

For \(\beta\ge3/5\) we have \(B>0.59\). Consider varying the north neighbor. Choose the remaining exterior to cancel both fields at \(F,Q\), leaving a field \(+B/2\) at \(Y\) and \(-B/2\) at \(P\). The two north assignments give either a single field \(+B\) at \(Y\) or a single field \(-B\) at \(P\). In the leading internal zero-field law, write \(\rho=\mathbb E[YP]\) with spins in \(\{-1,1\}\). Spin-flip symmetry gives a difference \((1+\rho)\tanh B/2\) between the two probabilities of \(Y=+1\). The internal zero-field law has \(\Pr(Y\ne P)\le3e^{-3A}\). Varying the east neighbor gives the same bound with \(P,F\). The two actual physical coefficients alone therefore sum to at least

\[
                   2(1-3e^{-3A})\tanh B-8u>1.
\]

The other four corner cells of a \(3\)-by-\(3\) array may be permanently pinned. Every test uses changes only in the four immediate neighbors of its unpinned central cell. The same construction works with all more distant cells pinned, independently of the growing side length.

If the maximum degree \(D\) of the free-cell adjacency graph is at most one, \(D\tanh\beta+2^{-1800}<1\) throughout \(b\le H\). Indeed \(1-\tanh\beta\ge e^{-2\beta}\ge e^{-130}>2^{-200}\). The same degree bound gives computable extended ranges for \(D=2,3\). This accounts for physical interactions beyond the pinned neighbors by the aggregate remainder in (1).

## Exact physical sampling and finite checks

For the random-site heat bath on \(f\) free cells let \(s_0\) be an integer upper bound on \(1/(1-\max_i\sum_j C_{ij})\). Coupling at a common random site gives a recursion for the mismatch probability of each cell. The maximum of these probabilities shrinks by a factor at most \(1-1/(s_0 f)\) per step. The total variation from any start is thus at most \(f e^{-t/(s_0 f)}\). This uses a row sum even when the TV coefficients are asymmetric.

The log weight span for all sixteen choices at a fixed exterior is at most \((10H+8b)g+u<1171\). Every atom conditional on any pins of the other cells is therefore at least \(2^{-4096}\), by sequential averaging. At the certified burn-in

\[
 t=s_0 f\big(4096 f+B_0+\lceil\log_2 f\rceil+4\big)
\]

the endpoint law from a uniform start has pointwise relative error below \(2^{-B_0-3}\). The existing exact cell-update chart race works at the new complete syndromes. With \(B_0=h+16f+16\) for \(h\) native Booleans, the rare positive integer correction computes the exact endpoint and target masses with probability \(2^{-B_0}\), and the fixed-syndrome sampler fills all native variables afterwards. The additional factor \(s_0\) is bounded uniformly in the two certified ranges; polynomial expected work in the printed length follows from the same integer-size estimate. At zero or one free cell the exact conditional draw suffices directly. In the sampler the repeated printer keeps the row-major cell rectangle public and reads \(b\) from its actual path length. [Finite correction and native filling](full-known-order-sampling-on-frustrated-physical-grid-cells.md#a-physical-heat-bath-and-an-exact-finite-correction) · [Physical sampling entry point](../experiments/known_order_frustrated_grid_sampler.py)

The signed-row checker compares 46,080 exact sixteen-state and restricted conditional TV pairs over all exterior assignments on two gauges at finite rational reward weights. The corresponding full finite rows include \(0.9993086372\) and \(1.0372805059\). It checks 25 indexed geometries at original \(H\), 3,792 signed rail addresses, 80 complete miniature matching syndromes and all 4,096 free-site subsets of a rectangular control. Substitution at the original strengths certifies (1), the gamma bound and both ends of the \(2^{-200}\) interval. At \(\beta\) rounded down from \(0.32\), the implemented sweep factor is 90. The existing native checker separately verifies sixteen literal masses and three named full draws on its miniature ring. The original 1,928-bit path multiplicity is tested through indexed geometry and rigorous bounds. [Reproduction](../experiments/check_repeated_connectors_on_the_physical_grid.py)
