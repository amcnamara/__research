# Exact physical sampling on the four-corner frustrated grid

For every known layout of the neutral 24-copy grid at its original fixed strengths, there is an expected-polynomial-time exact draw of the full physical law conditional on the two matching observations. The draw fills all named Boolean variables and all ring colors. Whole four-corner cells may also be pinned arbitrarily. The class includes the grids with repeated signs used for row interrogation. The running time is measured in the length of the explicit physical input. The constant path multiplicity has 1,928 binary digits. [Frustrated grid and native observations](relative-readouts-on-frustrated-physical-grids.md) · [Sampler](../experiments/known_order_frustrated_grid_sampler.py)

## Physical weights on the sixteen cell states

Use \(a=200000,\ J=k_s=190,\ \theta=3/(1024^{191}-1),\ g=(2/21325)\theta\) and \(H=\lceil64/g\rceil\). There are \(k=\ell^2\) disjoint cells on a \(2\ell\)-by-\(2\ell\) grid. Their two internal paths have edge multiplicities \(4H,4H\) and \(H,H\). Intercell grid edges have multiplicity one. A corner \(v\) has \(3+\deg_w(v)\) complementary pairs of path parities. The first observation opposes the two parities of every pair. On the offset pairs the second observation also forces opposition, since the number of ones is already fixed. Consequently a choice \(x\in[16]^k\) specifies exactly one complete path syndrome \(z(x)\). It has \(K/2\) odd sites among \(K\ge24k\) path parities. The known named path and one anchor parity per corner recover this map by traversing the two matching layers. Each cell uses at most \(L=40H+40\) path parities and has at most eight incident intercell edges.

Let \(W(x)>0\) be the integer native mass at this syndrome, summed over both selector majorities, all work variables, all parents, and all colors. There are \(N\ge121K\) selectors. With \(A_1\) the constant homogeneous active weight and \(Z_1(x)\) the active polymer partition before the majority check, the fixed-syndrome comparison gives
\[
    |\log W(x)-\log A_1-\log Z_1(x)|\le2(3/5)^N.                  \tag{1}
\]
The constant includes the physical scale. This comparison applies separately at each complete syndrome of weight \(K/2\). Imposing the offset matching only restricts which such syndromes occur. [Fixed-word comparison including the passive chart](drawing-fractional-powers-of-physical-matching-orientations.md#the-dominant-phase-at-every-orientation)

In the cluster expansion of \(\log Z_1\), the sum of all one-spacer singleton terms is a constant plus
\[
                              g\gamma_1^2 S_\sigma(x),
\]
where \(S_\sigma\) counts the satisfied signed edge rewards with multiplicity. True buffers isolate unused work occurrences. Their total singleton weight is constant on this syndrome slice. The complete crossings of the two rails give the displayed coefficient for every edge. Here \(0<\gamma_1<2\). Indeed, for \(\lambda=(2559/2560)^a\le2^{-96}\) and \(p=2\lambda/(1+\lambda)^2\), the coefficient is \(96\lambda p'(1-2p)^{23}/[1-(1-2p)^{48}]\). Its denominator is at least \(96p(1-2p)^{47}\), \(\lambda p'/p\le1\), and \((1-2p)^{-24}<2\). [Literal crossing identity](signed-pair-interactions-from-physical-row-order.md) · [Parity derivative](planar-joins-on-the-physical-xor-path.md#a-change-of-physical-order-that-prices-a-failed-control)

## Summing the influence on an entire cell

A physical selector has majorizing rate \(\xi=2^{-96(2J/5-5)}\) and a spacer has rate \(\theta\). A connected marked component \(C\) has activity in \([0,\prod_{v\in C}r_v]\) after the half-selector cap on each component. Its normalized activity reads the syndromes whose physical zones it touches. An untouched edge has parent-independent parity reference mass. The joins for shared parents therefore preserve this locality. Each host vertex is in the zones of at most two path parities. For the union \(D_i\) of the zones of cell \(i\), write \(d_i=\sum_{v\in D_i}r_v\). The one-edge inventory gives
\[
 \max_v\sum_{w\in N[v]}r_w\le\zeta
 =1204\xi+[8072a+\max(2016a,(32J+1010)a+2)]\theta,\qquad
 d_i\le L(120\xi+1008a\theta).
\]
This estimate allows strong paths inside the cell to have all their prescribed physical repetitions. [One-edge host and local rates](a-sat-bit-on-bounded-neutral-matching-cycles.md#repeating-the-physical-interaction) · [Shared-parent read sets](drawing-fractional-powers-of-physical-matching-orientations.md#influence-across-two-orientation-bits)

For a list of polymers with connected incompatibility graph let \(s\) be the sum of their sizes, with multiplicity. Write \(m_{\mathcal C}\) for the absolute activity majorant multiplied by the absolute connected-graph coefficient, including the list factorial. It is independent of the orientations. For any rates \(q\) of closed-neighborhood sum \(\zeta_q\le1/64\), the rooted tree bound gives
\[
           \sum_{\mathcal C\text{ touching }D_i}s\,m_{\mathcal C}(q)
           \le 2\sum_{v\in D_i}q_v/(1-8\zeta_q).
\]
It follows by rooting a spanning incompatibility tree at a polymer touching \(D_i\), bounding rooted connected supports with ordered trees, and absorbing \(s\) into the size fugacity \((3/2)^s\). Apply it to \(q=r/(64\zeta)\), which multiplies a term of size \(s\) by \((64\zeta)^{-s}\). Since \(64\zeta<1\), the size-at-least-two part satisfies
\[
          T_i:=\sum_{\mathcal C\text{ touching }D_i,\ s\ge2}s\,m_{\mathcal C}(r)
                     \le (1024/7)\zeta d_i .                         \tag{2}
\]
The extra factor \(\zeta\) makes (2) effective even though \(H\) is of order \(1/g\). [Rooted tree estimate and convergence](drawing-fractional-powers-of-physical-matching-orientations.md#influence-across-two-orientation-bits)

Let \(M_{ij}=\sup|\Delta_i\Delta_j\log W|\), where the supremum includes all exteriors and any two values of each of the two sixteen-state cells. The matrix is symmetric. A term touching \(D_i\) can read at most \(2s\) cells. Its four corner values contribute at most four times its majorant to each mixed difference. Thus the total nonsingleton contribution to \(\sum_{j\ne i}M_{ij}\) is at most \(8T_i\). A singleton selector touches at most one further cell, costing at most \(480L\xi\) over the row. For singleton spacers the entire signed reward table is available. Internal edges depend only on cell \(i\), and a unit connector has mixed difference at most \(2g\gamma_1^2\le8g\). The term (1) costs at most \(8(k-1)(3/5)^N\le8(3/5)^{121\cdot24}\), since \(N\ge121\cdot24k\). Hence
\[
          \sum_{j\ne i} M_{ij}
          \le8T_i+480L\xi+64g+8(3/5)^{121\cdot24}<2^{-1800}.      \tag{3}
\]
For a single-cell difference the \(10H\) internal edges do contribute. They give instead
\[
          \sup|\Delta_i\log W|
          \le 4g(10H+8)+2T_i+240L\xi+4(3/5)^{121\cdot24}<2624.    \tag{4}
\]
Both final inequalities follow by substitution of integers and rational numbers. Every individual cell value therefore has full conditional probability at least \(e^{-2624}/16>2^{-4096}\). Averaging preserves that floor when only a prefix of cells is known.

## A physical heat bath and an exact finite correction

Changing only cell \(j\) changes the range of log likelihood ratios of cell \(i\)'s normalized conditional by at most \(M_{ij}\). Their minimum is nonpositive and their maximum nonnegative. Total variation is consequently at most \(e^{M_{ij}}-1\le2M_{ij}\). By symmetry (3) bounds the column sums as well. Pin any collection of whole cells, leaving \(f\) free. Couple two random-site heat baths by choosing the same free site and maximally coupling its two conditionals. Telescoping over the disagreements and summing column influences bounds the next expected Hamming distance by the current distance times \(1-1/(2f)\) per step. Coupling to stationarity bounds the total variation from any start by \(f e^{-t/(2f)}\). Every atom of the pinned law \(\pi\) has mass at least \(2^{-4096 f}\) by (4). At
\[
           t=2f(4096f+B+\lceil\log_2 f\rceil+4)                       \tag{5}
\]
the endpoint law \(A\) from a uniform start obeys \(|A(x)/\pi(x)-1|\le2^{-B-3}\).

To implement one exact update at a fixed exterior, form the sixteen fully specified syndrome words. Each has two fixed-word gas charts. Choose one of these 32 pairs with probability proportional to its homogeneous prefactor times its gas partition, then draw its marked support. The existing vacancy-probability race has expected polynomial work for these 32 gases on the single-edge host. Keep the draw when the resulting selector majority is the chart's canonical majority, with ties assigned to the passive chart. The excessive support tail costs at most \(2^{-N}\) of the homogeneous prefactor per chart. On acceptance the sixteen choices have exactly their full native mass ratios. When the sum of host rates is at most \(1/2\), an equivalent implementation draws the marked support from independent Bernoulli variables of odds \(r_v\), thinning each actual component by its activity divided by \(\prod r_v\). The shared envelope works for all charts. The empty support already gives constant acceptance for this version. [Exact chart race](../experiments/known_parent_xor_gas.py) · [Physical fixed-syndrome gas and completion](observing-the-parity-of-the-physical-xor-outputs.md)

For \(f=0\) return the pins and for \(f=1\) use one exact update. Otherwise let \(h\) count all native Boolean sites and set \(B=h+16f+16,\ \eta=2^{-B}\). With probability \(1-\eta\) return the ordinary chain endpoint from (5). With probability \(\eta\) draw from \([\pi-(1-\eta)A]/\eta\), a positive probability law by (5). Its exact integer evaluation is as follows.

Enumerate the \(16^f\) native masses \(W_x\) by summing native Boolean assignments and contracting the ring's three-color matrices. This costs at most \(2^{h+4f}\operatorname{poly}(n)\) bit operations, for printed length \(n\). For each update row \(u\) (a free site and its exterior), put \(s_u=\sum_{x\in u}W_x\) and \(D=f\prod_u s_u\). The heat-bath matrix has common denominator \(D\). Start the endpoint vector with all numerators one and common denominator \(16^f\). A step takes the numerator sum on each row, multiplies it by \(D/(fs_u)\), and adds this times \(W_x\) to entry \(x\) of a fresh vector for every \(x\in u\). After \(t\) steps let \(v_x\) be the entries and \(U=16^fD^t\). Sample the rare branch with integer weights
\[
                2^B W_x U-(2^B-1)v_x\sum_y W_y .
\]
Their sum is \(U\sum_yW_y\). The weights \(W_x\) have polynomial bit length. The products and vectors use integers of at most \(16^f\operatorname{poly}(n)\) bits since \(t\) is polynomial. Schoolbook integer arithmetic takes at most \(2^{12f}\operatorname{poly}(n)\) bit operations for the vector propagation and final draw in expectation. Multiplication by \(\eta\) pays for both exceptional computations. Completing the chosen syndrome with the fixed-word physical sampler now returns the exact full word. Its reverse second moment is one. [Exact finite correction for physical orientation laws](drawing-fractional-powers-of-physical-matching-orientations.md#a-polynomial-pointwise-burn-in) · [Integer implementation](../experiments/known_order_frustrated_grid_sampler.py)

## Thermal errors and the row-query upper bounds

Exactly eight of the sixteen corner states make the wrong opposite-corner reading. By (4) every prefix of readings has conditional error probability at least \(p_-=2^{-4093}\). The native repair gives the corresponding upper bound \(p_+=2^{-40}\). Sequential coupling with independent uniforms sandwiches the mistake count between binomial variables of rates \(p_-\) and \(p_+\). In particular the physical mass of at least \(p_-k/2\) errors is at least \(1-e^{-p_- k/8}\). A generator placing mass at most \(\delta_k\) on that event has full second moment at least \((1-e^{-p_- k/8})^2/\delta_k\), for arbitrary later completion. This quantifies the cost of always writing the locally preferred sign, even when every sign has been read. [Uniform upper error probability](relative-readouts-on-frustrated-physical-grids.md#a-conditional-physical-bound-for-each-cell)

In the public grid family a guessed sign vector determines every named row. Generate that instance locally and use the exact draw above. Whenever the guess is right with probability \(h_0\), the unconditional full proposal dominates \(h_0\) times the true law. Thus the one-member upper moments \(2^{k-T}\) and \(2^k/\sum_{j\le T}\binom kj\) for \(k\) independent repeated signs and \(T\) classical or coherent reads, respectively, have expected-polynomial work in the physical input length. No extra true-row probes occur during completion. For the coherent guess, prepare the uniform register of integers below the Hamming-ball volume by postselecting the comparison on the next power of two, before any queries. Its expected trial count is below two. Reversible subset unranking, the \(T\) native phase calls and Hadamards implement the known interrogation circuit. In particular \(\lceil k/2\rceil\) coherent queries give a full physical moment at most two. [Query protocols and lower bounds](interrogating-the-order-of-a-frustrated-grid.md)

The checker substitutes the original rates exactly, checks the connected log coefficients of a three-site gas, reconstructs the sixteen-state correction against rational Markov propagation, forces both correction branches on a stationary three-cell control with its middle cell pinned, and follows the two matching layers after changes of corner gauge. On a 347-row two-copy miniature an independent literal transfer computes all sixteen masses. They satisfy the native count enclosures. Three full draws, including a pinned cell, rescore on the original rows with 91 Boolean values and 1,388 colors. A separately relabeled 13,002-row fixture checks all sixteen syndrome maps with the full 24 copies per edge. The original 1,928-bit multiplicity enters the rational bounds and indexed geometry. [Reproduction](../experiments/check_known_order_frustrated_grid_sampler.py)

    python3 -Bu experiments/check_known_order_frustrated_grid_sampler.py
