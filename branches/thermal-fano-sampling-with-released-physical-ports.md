# Releasing physical body ports in the native Fano thermal law

One can release one named body port per block of the printed Fano chain and sample it jointly with **all** exteriors at each fixed rational penalty \(0<t<1\). This holds on the earlier degree-four sharing family, including its cubic expanders, and on a second family where three separate packets carry the three edges of an arbitrary simple cubic sharing graph. For every word \(z\) consistent with the supplied values the sampler satisfies \((1-\varepsilon)\pi(z)\le q(z)\le(1+\varepsilon)\pi(z)\). The time is polynomial in the input size and \(\log(1/\varepsilon)\). The native partition has a fully polynomial randomized approximation scheme. On the second family there are private exterior pins that break the winding condition exactly when \(t<3-2\sqrt2\). [Fixed-body sampling theorem](thermal-sampling-of-signed-fano-exteriors.md) · [Printed block and cubic expander family](shared-exteriors-of-fano-nae-packets.md)

## The physical copy and its full neighborhood

Use the original 228-row block with four copies per type. Release copy \(b_0\) of the middle triangle core in every block. It is site 5 in the original block numbering. The chain joins the other two core types at their index-zero copies. Thus in the unpermuted \(k\)-block input the released names are \(137j+5\), \(0\le j<k\). They occupy \(k\) of \(23k+1\) distinct physical port sites, or \(k\) of \(41k+1\) total body sites including helpers. There are \(228k\) literal native rows even after pairwise exterior identifications.

Each released bit \(p=b_0\) belongs to **three** Fano packets, on sibling index sets \(012,013,023\). Each packet has two native rows containing \(p\). There are also two primary rows and six shifted-helper rows containing \(p\). Every other body bit is supplied, and none of these eight rows touches a second released bit. The 14 native occurrences are handled by using the **same bit** in all three packets and in all eight body rows. A separate equality tensor of arity three would already fail the winding condition. Its complementary support words \(000,111\) have positive product, while flipping any block of size one or two makes both words leave that support. [Original 228 rows and port incidences](a-strict-gram-obstruction-on-a-linear-nae-core.md)

For a value of \(p\), let \(U_p=t^{\ell_p}\) count the loss of its eight pinned-neighbor body rows. Group its three six-row packets and those eight body tests into one 26-row factor. Its four-site exterior quartets are mutually disjoint within the group. A free shared site in one quartet can also occur in one other group or one ordinary packet. A boundary variable is a shared site which is still unpinned. Sum the released bit and all private exterior variables of this group. Its resulting boundary table is exactly
\[
 H(x)=\sum_{p=0}^1 U_p \prod_{j=1}^3
             \sum_{y_j}t^{L_j(p,x_j,y_j)} .                                \tag{1}
\]
Here \(x_j\) contains the shared values on its packet, and \(y_j\) ranges over its private fillings respecting any pins. Fixed shared values have also been inserted in \(L_j\). Equations (1) for different released ports, the remaining ordinary packet tables, and the constant body weight multiply to the exact marginalized native weight. This gives the correct shared-site measure even around a frustrated cycle. Given that boundary, choose \(p\) according to its two terms and draw each quartet from the corresponding positive table. The operation reconstructs the original 26 rows, including private values whose two possible \(p\)'s have different normalizers.

## Sharing through a single incident packet

Suppose every unpinned boundary site of one group is in the same one of its three packets. The other two packet sums and \(U_p\) give a strictly positive coefficient for each \(p\). Undo the local signs on the remaining packet. If \(d\) of its four exterior bits are one and \(j\) of its two fixed sibling ports are one, its native loss is
\[
 L_p(d)=\binom d2+(j-3)d+6-2j+p(d-2).
\]
This follows by expanding the six NAE indicators, or from \(1+B^2/8+SB/4\) with exterior sign sum \(B=2d-4\) and port sign sum \(S=2(j+p)-3\). An individual five-bit packet with one free port has a complete antiferromagnetic five-vertex interaction and unary fields. In (1) the other two incident packets price that physical port as well. The resulting four-bit table before its own private bits are summed is
\[
          h_d=A u^d t^{\binom d2}(1+\lambda t^d),\qquad A,u,\lambda>0.
\]
It is strictly log-concave. With \(v=\lambda t^d\), the sign of \(h_d^2-h_{d-1}h_{d+1}\) is the sign of
\[
       (1+v)^2-t(1+v/t)(1+vt)=(1-t)[1+(1+t)v+v^2]>0 .
\]
A pin restricts or shifts the sequence. Summing a private bit replaces it by \(h_d+h_{d+1}\), which preserves log-concavity. Indeed, after expanding the difference of squares the cross term is \(h_dh_{d+1}-h_{d-1}h_{d+2}\ge0\), besides the two original log-concavity differences. The arity-at-most-four winding decomposition from the fixed-body theorem therefore applies under arbitrary private and shared pins.

In the original expander construction the selected middle-core packet has sibling indices \(012\). Use its four distinct exteriors for the incident edges of any simple graph of degree at most four. Every released \(b_0\) lies in that packet. The other two incident packets have private exteriors, as (1) requires. This supplies an extensive release on sharing graphs of unbounded treewidth with arbitrary signed edges. All supplied body values are allowed, including inconsistent sibling copies.

## Sharing a different exterior bit from each packet

Now let each of the three incident packets contribute one boundary bit. This permits a distinct packet for each edge incident to a vertex of any simple cubic graph on the blocks. For the concrete cycle-plus-antipodes family (\(k\) even), put each directed cycle edge in packet \(012\) at its tail and \(013\) at its head, and each antipodal edge in packet \(023\) at both ends. The original block chain is still present. Exterior identifications can carry either sign. Distinct blocks meeting on an edge of the simple graph have at most one shared exterior, and all active ports belong to the nonarticulation middle cores. This preserves linearity of the native row supports.

After summing the private spins of each incident packet, its table on \(p,x_i\) is a positive two-by-two matrix. By complementing its exterior bit when needed, its cross odds \(r_i=M_{00}M_{11}/(M_{01}M_{10})\) can be taken at most one. Removing positive unary factors on the exposed bits gives the three-bit table
\[
                H(x)\ \propto\ 1+\lambda \prod_{i=1}^3 r_i^{x_i},
                       \qquad \lambda>0.                                    \tag{2}
\]
Here the proportionality allows a separate one-variable factor at each boundary site. These factors multiply all products \(H(x)H(\bar x)\) by the same constant. The physical value of \(\lambda\) incorporates all eight body rows as well as the three conditional packet weights.

A positive three-bit function is windable exactly when its largest complementary product is at most the sum of its other three complementary products. To see necessity, take the winding decomposition of a word and its complement. Each partition has a singleton. Charge its nonnegative term to the product reached by flipping one designated singleton. The charged terms are present in the decompositions at the other three complement classes. For sufficiency let the four products \(h_u\) label the four antipodal classes, with sum \(D\). Partition a circle of circumference \(D\) into four consecutive arcs of lengths \(h_u\). Translation by \(D/2\) sends each arc off its own interior if \(\max h_u\le D/2\). The overlap lengths give symmetric coefficients \(a_{uv}\ge0\) with zero diagonal and row sums \(h_u\). For a class \(u\), the coordinate taking it to \(v\) is unique. Give the partition with that singleton and the other two coordinates paired weight \(a_{uv}\). Flipping either block sends the complement class to \(v\) and preserves that weight. On disagreement sets of sizes at most two, one block suffices. This proves the test and supplies its decomposition. [General winding condition and ternary characterization](https://arxiv.org/abs/1301.2880)

Write \(R=\prod_i r_i\). For a subset \(S\) of set bits, the complementary product in (2) is \(1+\lambda^2 R+\lambda(r_S+r_{\bar S})\). The empty/full product is largest, since \(1+R-r_S-r_{\bar S}=(1-r_S)(1-r_{\bar S})\ge0\). Each singleton product is at least \(r_i\) times that maximum. Thus \(\sum_i r_i\ge1\) suffices for every body field. More precisely, the criterion for **all** \(\lambda>0\) is
\[
          4\sqrt R+\sum_i r_i+\sum_{i<j}r_i r_j\ \ge\ 1+R.                 \tag{3}
\]
This follows by minimizing \(\lambda^{-1}+\lambda R\) in the difference between the two sides of the complementary-product inequality.

When each packet's three private bits remain free, the local cross odds always exceed \(1/3\), even as \(t\) tends to zero. To compute them, take the two fixed sibling ports equal first. In the common majority frame the two marginal weights for their coherent packet are
\[
 A_0=4+3t+t^3,\quad A_1=1+3t+3t^3+t^6.
\]
For their mixed packet the corresponding weights are \(B_0=2t(3+t),\,B_1=tA_0\). Each expression just sums the eight allowed fillings at the named bit. With equal fixed siblings the smaller cross odds are \(2(3+t)A_1/A_0^2\). With opposite siblings the two mixed profiles are reversals of one another and the smaller odds are \([A_0/(2(3+t))]^2\). Both are at most one by log-concavity of the five-bit sequence after three private sums. For the lower bounds the two numerator comparisons have nonnegative coefficients:
\[
\begin{aligned}
6(3+t)A_1-A_0^2&=2+36t+9t^2+46t^3+12t^4+17t^6+6t^7,\\
3A_0^2-4(3+t)^2&=12+48t+23t^2+24t^3+18t^4+3t^6 .
\end{aligned}
\]
Consequently every such group passes (3) at every temperature, with arbitrary signs, arbitrary pinned body values and all shared-edge pins. Pinning a shared bit reduces the boundary arity to at most two, where any positive table is windable.

For arbitrary private pins, the same cross odds always lie in \([t,1]\). Up to unary weights, the two free bits \(p,x_i\) are exchangeable in their local five-bit clique. Pinning and summing the other bits preserves log-concavity in their weight \(d=p+x_i\), giving the upper bound. For the lower bound the resulting sequence has the form \(c u^d t^{\binom d2} A(t^d)\), where \(A\) is a polynomial with nonnegative coefficients from the other fillings. Cauchy–Schwarz gives \(A(1)A(t^2)\ge A(t)^2\). The left side minus the right side of (3) increases in each \(r_i\in(0,1]\), so it suffices to test \(r_1=r_2=r_3=t\). With \(s=\sqrt t\), it holds exactly when \(s+s^{-1}\le1+\sqrt3\), by factoring the resulting cubic in \(s+s^{-1}\). This gives an all-private-pin dispersed sampler for
\[
 t\ge \left(\frac{1+\sqrt3-\sqrt{2\sqrt3}}2\right)^2.
\]
The rational complementary-product check in the implementation also accepts individual pinned stars below this sufficient threshold.

## An exact obstruction from the literal pinned neighborhood

Use the positive cycle-plus-antipodes wiring above. Set all supplied body bits to zero except the index-zero edge copies \(z_{ab,0},z_{bc,0}\) in each block, which are one. The two primary rows of \(b_0\) have opposite fixed bits. In each of the six shifted helper rows, the negative edge-copy literal has value one and its helper is zero. Hence all eight body tests pass for either released bit.

In each incident packet leave its shared bit \(x_i\) free. Of the two rows headed by \(p\), one is \(\operatorname{NAE}(p,x_i,y_i)\), and the other is \(\operatorname{NAE}(p,z_i,w_i)\). Pin \(z_i=0,w_i=1\). Give \(y_1=0,y_2=y_3=1\). These are separate private bits, so the pins are simultaneously valid in every cell. Toggling \(p\) from zero to one changes the native loss by \(\sum x_i-1\). At \(p=0\), the pinned 26-row factor is a product of unary functions of the three remaining bits. The result after summing \(p\) is exactly a product of unaries times \(1+t^{\sum x_i-1}\). The three nonextreme complementary products are equal, and the ratio of the extreme product to each is \((t+t^{-1})/2\). The ternary condition therefore fails precisely for \(t<3-2\sqrt2\). At \(t=1/8\) this ratio is \(65/16>3\).

This also disproves windability of the fully exposed twelve-terminal star at those \(t\), because windability is preserved by pinning. Directly summing the nine private bits in the unpinned dispersed graph changes the three-terminal table and yields the positive result above. With all nine bits pinned the threshold just exhibited is sharp over **all** such pins and any supplied body word on the three-wire geometry. After gauges its three cross odds are \(t\), and \(\lambda=t^\ell\) for an integer \(\ell\) because all scalar factors are single literal weights. The minimum of \(\lambda^{-1}+\lambda t^3\) occurs at \(\ell=-1\) or \(-2\). Substitution gives \((1+t)(t^2-6t+1)\le0\) as the worst-case success condition. The lower bound concerns the winding representation of this exposed factor. Its native positive weights still define a valid sampling problem.

## Sampling, counting and finite controls

Use one edge for each remaining boundary site. Grouped and ordinary packet factors have positive winding decompositions in the cases above. Ordinary packets retain log-concavity after their private sums. To correct a single inconsistent half-edge at its designated endpoint costs at most three original rows for every hidden filling, since one exterior lies in only three rows of that packet. Summing the fillings preserves this same multiplicative bound. For \(m\) free boundary sites and the two-disagreement chain this gives \(H_2/H_0\le {m\choose2}t^{-6}\). The number of local hidden fillings is independent of the boundary word. If their product is \(C\), all half-word weights lie between \(Ct^{228k}\) and \(C\). Use the fixed-body mixing schedule with this energy bound. Each coherent boundary word has probability at least \(2^{-m}t^{228k}\). Choosing variation error smaller than \(\varepsilon/4\) times this lower bound gives pointwise error \(\varepsilon/4\). The same sequential counting argument uses the finite-energy lower bound \(t^6/(1+t^6)\) on every next boundary bit. Its zero-word numerator is now the product of **summed** tables, including the constant body weight. [Mixing and relative-counting bounds](thermal-sampling-of-signed-fano-exteriors.md#a-pointwise-sampler-and-relative-counting-on-the-original-exteriors)

For reconstruction there are at most \(2^{13}\) fillings per group and at most 26 literal row costs. Every feasible conditional choice of a released port or quartet therefore has probability at least \(t^{26}2^{-13}\). With \(D\) total reconstruction choices, use dyadic precision at least \(13+26\lceil\log_2(1/t)\rceil+\lceil\log_2(32(D+1)/\varepsilon)\rceil\). Rounding a categorical grid interval changes its probability by at most one grid unit. The product of these conditional relative errors and the boundary error gives the stated \((1\pm\varepsilon)\) joint bound for \(0<\varepsilon\le1\). The partition estimate has relative error \(\varepsilon\) with requested confidence, using time polynomial in \(1/\varepsilon\) and the log inverse failure probability. The residual body bits are supplied. [Joint sampler and partition estimator](../experiments/thermal_fano_released_ports.py)

The checker prices all 26 original rows on the pinned counterexample. It compares the recovered full-word probability, before the dyadic rounding, with the product of the literal native weights divided by the same partition. Across both layouts it verifies 20 joint full words, 3,584 direct star fillings and all 3,840 designated two-edge repairs. Separate controls check 224 pinned native boundary weights, 432 local branch odds and 540 asymmetric field/odds mixtures. [Exact native controls](../experiments/check_thermal_fano_released_ports.py)

    python3 -B experiments/check_thermal_fano_released_ports.py
