# Three-lead junctions on cold native Fano graphs

At \(t=1/64\) the pinned native NAE law on the following family has an exact expected-polynomial sampler, with full reverse second moment one. Take a simple connected cubic bipartite incidence graph with \(n\) vertices on each shore. Print an original 228-row Fano block for each vertex, with the standard pinned chain articulations. Release its one middle port. At a vertex on the first shore put one shared exterior in each of the three packets at that port. A vertex on the second shore uses two exteriors in one packet, one in another and none in the third. All three leads go to distinct first-shore vertices. Other packet exteriors are private. Weight a complete native word by \(t\) for each failed original row.

On the second shore use the realizable balanced junction pins below. All first-shore body values, first-shore private pins, ordinary packet pins, further shared-lead pins and signed identifications are allowed. Released first-shore ports can also be conditioned to any supplied values. The graphs can have growing treewidth. The same executable accepts more general junction pins when its measured one-site influence sums are below one. The theorem gives a size-independent margin for the stated balanced family. [Original dispersed packets](eliminating-exteriors-on-dispersed-cubic-fano-ports.md) · [Two-terminal replacement result](separating-cold-dispersed-fano-stars-by-native-bridges.md)

## The literal three-port factor

Write \(p_v\) for a first-shore port. Its eight incident body rows give the unary \(U_v(p_v)\). Each of its three packets gives the matrix \(M_i(p_v,x_i)\) obtained by summing the six native rows over its private exteriors at a fixed shared bit \(x_i\). All signs are in physical coordinates. A shared pin fixes its column. For a second-shore block let \(x,y\) be the two contacts on the same packet and \(z\) the other contact. Pin its local body as in the balanced native example. In the original gauges set copies \(\mathrm{copy}(1,2),\mathrm{copy}(1,3),\mathrm{copy}(3,0),\mathrm{copy}(4,0)\) to one with the other fixed local body bits zero. Pin opposite private bits in each exposed packet, leaving the extra private bit of the single-contact packet free. Give the unexposed packet two zero and two one exterior pins. The two exposed packets have opposite sibling ports. Summing the three packets and the eight body rows over the one released junction port gives, up to a positive computable scalar and contact complements,
\[
 H(x,y,z)=\begin{cases}
 A=2+t+t^2 &x=y=z,\\
 B=1+3t &x=y\ne z,\\
 C=3+t &x\ne y .
 \end{cases}
\]
In these gauges the repeated packet has the weight sequence \((t,1,1,t)\) on its two contacts and the port. The singly exposed packet gives a matrix with diagonal \(1+t\) and off-diagonal \(2\). Their contraction gives the displayed entries. [Native pins and six-row derivation](two-exterior-contacts-in-one-released-fano-packet.md#the-exact-cost-of-true-one-edge-marginals)

For each junction take its **absolute** table \(H_f\), including its scalar. Its effective ternary factor is
\[
 E_f(p_1,p_2,p_3)=\sum_{x_1,x_2,x_3} H_f(x_1,x_2,x_3)
                          \prod_{i=1}^3 M_{fi}(p_i,x_i).
 \tag{1}
\]
Restrict every shared pin in this sum. Each \(E_f\) prices 44 original rows, namely the junction's 26 rows and three six-row packets from distinct first-shore stars. The absolute port mass is \(W(p)=D\prod_v U_v(p_v)\prod_f E_f(p_{\partial f})\), with \(D\) the mass from the fixed body rows and the ordinary packet sums. This counts every original row once even when two junctions have several neighbors in common. Conditional on \(p\), draw each junction's three shared bits with exactly the weights in (1), restore its released port and private packet words, then restore the first-shore and ordinary packet words on their native conditionals. Pinned shared bits carry their actual local weights on both ends.

## Two different influences at a junction

For a positive binary table let \(d=L_{00}L_{11}/(L_{01}L_{10})\) and \(c(L)=|\sqrt d-1|/(\sqrt d+1)\). This is the Lipschitz constant of its binary log-odds map. It is also the maximum change of a Bernoulli probability under an odds multiplication by \(d\). Matrix multiplication composes log-odds maps, so \(c(L_1L_2)\le c(L_1)c(L_2)\). The six-row dispersed packet bound, valid for every fixed sibling and every allowed private pin or sum, is \(c(M_i)\le r=(1-\sqrt t)/(1+\sqrt t)=7/9\). A pin on its wire kills that interaction. [Half-edge bounds](thermal-fano-sampling-with-released-physical-ports.md#sharing-a-different-exterior-bit-from-each-packet)

Put arbitrary nonnegative weights \(u,v\), of positive sum, on the third terminal of \(H\). For the repeated pair \(x,y\) the binary diagonals are \(uA+vB,uB+vA\) and both off-diagonals equal \((u+v)C\). Their cross odds lie between \(AB/C^2\) and \((A+B)^2/(4C^2)<1\). For the pair \(x,z\) the cross odds are
\[
       \frac{(uA+vC)(uC+vA)}{(uB+vC)(uC+vB)} .
\]
They lie in \([1,A/B]\). The upper inequality after cross multiplication reduces to \(uv(A-B)(C^2-AB)\ge0\). The same calculation holds for \(y,z\). Terminal complements permute or invert the ratios. Hence the two influence bounds before the endpoint matrices are
\[
     s=\frac{C-\sqrt{AB}}{C+\sqrt{AB}}<0.350,\qquad
     w=\frac{\sqrt A-\sqrt B}{\sqrt A+\sqrt B}<0.163 .
\]
Both strict rational comparisons follow by squaring positive quantities at \(A=8257/4096,B=67/64,C=193/64\).

After conditioning or applying any incoming message at the remaining dispersed port, its endpoint matrix supplies just the nonnegative unary used above. The other two endpoint matrices multiply the resulting pair on its left and right. Thus the influence paid by a factor from a repeated-packet neighbor is at most \(r^2s\) across \(x,y\), and \(r^2w\) across either of the other two pairs. If several junctions involve the same ordered pair of dispersed ports, condition on the other ports. Their odds multipliers multiply. The probability change is at most the sum of the single-factor changes by telescoping, since each bound allows any background odds.

Each incident factor therefore contributes at most \(r^2(s+w)\) to the row sum at either repeated-packet endpoint, and \(2r^2w\) at the single-packet endpoint. Here \(w<s\). Summing its three factors, the Dobrushin influence row at every site is bounded by
\[
             \alpha\le 3r^2(s+w)<14/15 .
 \tag{2}
\]
The exact numerical right-hand expression before the rational bound is approximately \(0.929434\). The third lead remains free in this estimate.

On an incidence tree the two-child factor-to-port odds message is the ratio of the two weighted sums of (1) over its other ports. Its partial derivative in either child's log odds is bounded by the corresponding \(r^2s\) or \(r^2w\), also with the other child carrying an arbitrary message. Going up one whole generation after removing the parent factor uses at most two factors. The maximum change of a cavity log odds contracts by \(2r^2(s+w)<5/8\). Any fixed Boolean boundary yields finite messages one generation inward by positivity. Each free port in the interior has absolute log odds at most \(14\log(1/t)\), since it touches at most fourteen native rows, also when its parent packet is removed. This gives uniform exponential decay of the root response to arbitrary signed outer boundary conditions.

## Exact draws on cyclic graphs

Build each one-site heat bath by enumerating its at most \(2^6\) neighbor words. The executable uses the actual rational probabilities, including the measured fields. Run a common random-scan update with one random threshold for all possible current words. When a neighbor is still unknown, calculate the range of the heat-bath probability over its possible values. A site remains unknown after its update with probability at most the sum of the influences of its unknown neighbors. Thus after \(L\) steps from a completely unknown word the chance that any of \(m\) unpinned sites is unknown is at most \(m\exp[-(1-\alpha)L/m]\). Starting at progressively earlier times and reusing the same later maps gives a perfect draw. The doubled replay costs \(O(m\log(2m)/(1-\alpha))\) expected local maps. Each site's threshold is sampled on the exact common denominator of its finite table. Dispersed port pins just delete sites from the update schedule. Completing by (1) gives the full native law. [Contraction, common maps and native completion](../experiments/three_lead_native_fano_junctions.py)

The same sampler gives a relative randomized partition approximation. At each of \(n\) successive sites estimate its conditional bit probability by fresh exact pinned draws to additive \(\epsilon/(16n)\), with failure probability at most \(\delta/n\). Choose the empirical majority bit and keep its empirical conditional mass. On the simultaneous good event every chosen mass and its true value are at least \(7/16\). Their products differ by a factor between \(\exp(-\epsilon/4)\) and \(\exp(\epsilon/4)\). Dividing the computable \(W(p)\) at this word by the empirical product approximates the full partition within relative \(\epsilon\). Sample selection can be adaptive because the probability bound holds at each fixed prefix.

The printed checks include the eight-block cube \(K_{4,4}\) minus a perfect matching and a fourteen-block signed cyclic incidence graph. They compare the 44-row local sums to every entry of (1), reconstruct full native atoms, exercise shared pins and enumerate every common-map interval on the two cube fixtures. Interval messages on their unfolded incidence trees test actual outer boundaries. [Literal checks and tree messages](../experiments/check_three_lead_native_fano_junctions.py)

    python3 -B experiments/check_three_lead_native_fano_junctions.py
    python3 -B experiments/check_cubic_fano_port_marginal.py
