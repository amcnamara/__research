# Three-lead junctions on cold native Fano graphs

At \(t=1/64\) the pinned native NAE law on the following family has an exact expected-polynomial sampler, with full reverse second moment one. Take a simple connected cubic bipartite incidence graph with \(n\) vertices on each shore. Print an original 228-row Fano block for each vertex, with the standard pinned chain articulations. Release its one middle port. At a vertex on the first shore put one shared exterior in each of the three packets at that port. A vertex on the second shore uses two exteriors in one packet, one in another and none in the third. All three leads go to distinct first-shore vertices. Other packet exteriors are private. Weight a complete native word by \(t\) for each failed original row.

On the second shore use the realizable balanced junction pins below. All compatible first-shore body values, first-shore private pins, ordinary packet pins, further shared-lead pins and signed identifications are allowed. Released first-shore ports can also be conditioned to any supplied values. The graphs can have growing treewidth. The same executable accepts more general junction pins when its measured one-site influence sums are below one. The theorem gives a size-independent margin for the stated balanced family. [Original dispersed packets](eliminating-exteriors-on-dispersed-cubic-fano-ports.md) · [Two-terminal replacement result](separating-cold-dispersed-fano-stars-by-native-bridges.md)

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

Keeping the same native pins, the sampler also works at every fixed rational \(1/84\le t<1\). To see the monotonicity of \(s,w\), observe that \(A/B\) has derivative \((t-1)(3t+5)/B^2\), and \(C^2/(AB)\) has negative logarithmic derivative since \(2/C<3/B\) on this interval. The endpoint coefficient \(r\) also decreases, and \(C\ge A\ge B\) gives \(s\ge w\). Integer square-root enclosures give \(3r^2(s+w)<0.9998\) at \(1/84\) and a value greater than one at \(1/85\). The latter locates the limit of this sufficient bound. The exact row-sum test can still succeed for individual colder instances.

On an incidence tree the two-child factor-to-port odds message is the ratio of the two weighted sums of (1) over its other ports. Its partial derivative in either child's log odds is bounded by the corresponding \(r^2s\) or \(r^2w\), also with the other child carrying an arbitrary message. Going up one whole generation after removing the parent factor uses at most two factors. The contraction coefficient for a cavity log odds is at most \(2r^2(s+w)\), two thirds of the preceding row-sum bound. Hence it is below \(2/3\) for \(1/84\le t<1\) and below \(5/8\) for \(1/64\le t<1\). Any fixed Boolean boundary yields finite messages one generation inward by positivity. Each free port in the interior has absolute log odds at most \(14\log(1/t)\), since it touches at most fourteen native rows, also when its parent packet is removed. This gives uniform exponential decay of the root response to arbitrary signed outer boundary conditions.

## Exact draws on cyclic graphs

Build each one-site heat bath by enumerating its at most \(2^6\) neighbor words. The executable uses the actual rational probabilities, including the measured fields. Run a common random-scan update with one random threshold for all possible current words. When a neighbor is still unknown, calculate the range of the heat-bath probability over its possible values. A site remains unknown after its update with probability at most the sum of the influences of its unknown neighbors. Thus after \(L\) steps from a completely unknown word the chance that any of \(m\) unpinned sites is unknown is at most \(m\exp[-(1-\alpha)L/m]\). Starting at progressively earlier times and reusing the same later maps gives a perfect draw. The doubled replay costs \(O(m\log(2m)/(1-\alpha))\) expected local maps. Each site's threshold is sampled on the exact common denominator of its finite table. Dispersed port pins just delete sites from the update schedule. Completing by (1) gives the full native law. [Contraction, common maps and native completion](../experiments/three_lead_native_fano_junctions.py)

The same sampler gives a relative randomized partition approximation. At each of \(n\) successive sites estimate its conditional bit probability by fresh exact pinned draws to additive \(\epsilon/(16n)\), with failure probability at most \(\delta/n\). Choose the empirical majority bit and keep its empirical conditional mass. On the simultaneous good event every chosen mass and its true value are at least \(7/16\). Their products differ by a factor between \(\exp(-\epsilon/4)\) and \(\exp(\epsilon/4)\). Dividing the computable \(W(p)\) at this word by the empirical product approximates the full partition within relative \(\epsilon\). Sample selection can be adaptive because the probability bound holds at each fixed prefix.

The printed checks include the eight-block cube \(K_{4,4}\) minus a perfect matching and a fourteen-block signed cyclic incidence graph. They compare the 44-row local sums to every entry of (1), reconstruct full native atoms, exercise shared pins and enumerate every common-map interval on the two cube fixtures. Interval messages on their unfolded incidence trees test actual outer boundaries. [Literal checks and tree messages](../experiments/check_three_lead_native_fano_junctions.py)

    python3 -B experiments/check_three_lead_native_fano_junctions.py
    python3 -B experiments/check_cubic_fano_port_marginal.py

## Independent incoming estimates on the same native law

Take \(n=8m\) dispersed vertices indexed modulo \(n\). Junction \(i\) attaches its repeated leads to \(i,i+1\), and its single lead to \(i+3\). The graph is connected, cubic and bipartite. Each pair of dispersed vertices occurs together in at most one junction, since the three positive offsets \(1,2,3\) are distinct and less than \(n/2\). Use positive identifications, the balanced junction and the realizable dispersed pins with \(U=(t,1)\) and \(M=((t,1),(t,t))\) in row order. Leave all shared contacts free. Both shores have growing size. The full exact sampler above applies. [Native dispersed pins](cold-counting-hardness-on-dispersed-cubic-fano-ports.md#the-field-from-one-pinned-body-row)

There are two independent-message obstructions here. First take the marginal on the \(n\) dispersed ports. For every \(i=0,8,\ldots,n-8\) keep \(p_i,p_{i+1}\) and condition on all other dispersed bits. No junction touches two of these pairs. All incident factors apart from the selected junction give unaries. In lexicographic input order, its entries \(2^{30}E/H_{\rm scale}\) are
\[
 (2285137985,\ 54558977,\ 86564993,\ 2421185,\ 86564993,\ 2421185,\ 2421185,\ 74498).
\]
Here \(H_{\rm scale}\) is the common scalar of the literal junction and endpoint packets relative to \(H\) and \(M\). At either value of \(p_{i+3}\) the pair cross odds are below \(3/4\). Write the unnormalized conditional pair as \(((1,X),(Y,dXY))\). To bound \(X,Y\), sum the other two leads of any incident junction at its other port values. The resulting ratio of the weights of its two wire values is in \([1/3,3]\), since the ratio of the largest to the smallest entry of \(H\) is below three. With such a ratio \(R\), the dispersed packet contributes to the port-one odds \(t(R+1)/(tR+1)\). Consequently, for any other dispersed word, both port-one odds lie between \(64(4/193)^3>1/1800\) and \(64(4/67)^3<1/70\). This applies to \(X,Y\) with their partner pinned to zero.

For the normalized pair \(P\), the squared determinant of the matrix \((\sqrt{P_{ab}})_{ab}\) is
\[
 \frac{XY(1-\sqrt d)^2}{(1+X+Y+dXY)^2}
       > \beta_p=\frac{1}{414720000}.
\]
Its squared singular values sum to one. Thus its squared largest singular value is at most \(1-\beta_p\). Conditional on the other port bits, the true law of the selected pairs factors. Any proposal that is a product **across a cut separating each selected pair** has conditional affinity at most \((1-\beta_p)^{m/2}\), by the operator norm of the tensor product. Dependence within either side is unrestricted. Sum over the exterior with Cauchy–Schwarz to get the same affinity bound before conditioning.

Second take the marginal on all \(3n\) shared wires. At each of the same \(m\) junctions keep its two repeated leads and condition on the other wires. Their dispersed endpoints are distinct across the full list. After summing the dispersed ports, every remaining dispersed factor touching the list is unary. Each retained pair has cross odds exactly \(AB/C^2<1/4\) at either third-wire value. Changing any one retained wire multiplies the adjacent dispersed factor by a number in \([t,1/t]\) and the junction by a number in \([1/3,3]\). Each bit value thus has conditional probability at least \(1/193\), even after marginalizing its partner. Both off-diagonal pair atoms are at least \(193^{-2}\). Its squared determinant exceeds \(\beta_x=1/(4\cdot193^4)\). The same product affinity proof applies across a cut separating these wire pairs.

In either case polynomial mixtures of independent per-bit draws, even from the true one-bit marginals followed by arbitrary joint completion, incur exponential full second moment. More precisely, for weights \(w_j\) and components having the stated cut property on the respective marginal,
\[
      C_{\rm full}\ \ge\ \frac{(1-\beta)^{-m}}{(\sum_j\sqrt{w_j})^2}.
\]
This uses subadditivity of the square root and \(C\ge(\sum\sqrt{\pi Q})^{-2}\). All claims in this section concern the original pinned 228-row blocks.

The finite optimum over **all independent dispersed-port laws** can also be enclosed tightly. In logit coordinates \(\theta_i\), its log cost is the sum of \(\sum_i\log(1+e^{\theta_i})\) and \(\log\sum_p \pi(p)^2 e^{-\sum_i\theta_i p_i}\). Both are convex. Cyclic invariance and averaging the logits over shifts give a homogeneous minimizer. To evaluate a common success probability \(q\), let \(V(a,b,d)=64^a\,2^{30}E(a,b,d)/H_{\rm scale}\). The eight-state transfer from \((a,b,c)\) to \((b,c,d)\) uses \(V(a,b,d)\). Its \(n\)-step trace gives the scaled normalizer \(Z\). Squaring \(V\) and dividing each entry by \(q^a(1-q)^{1-a}\) gives a second trace \(Z_2\), with \(C(q)=Z_2/Z^2\). The diagonal terms with \(a=1\) give the corresponding one-port marginals. If \(u_2\) is that marginal under the squared transfer, the derivative of \(\log C\) in the common logit is \(n(q-u_2)\). Directed-rounding trace bounds and bisection enclose the unique minimizer. The positive transfers also enclose its cost on the entire final bisection interval.

With \(n=1{,}048{,}576\) the product of the true port marginals costs \(1.89028\) to \(1.89029\), and the best independent law costs \(1.88995\) to \(1.88996\). At \(n=16{,}777{,}216\) these costs exceed \(26{,}572\) and \(26{,}498\), respectively. Exact completion given the ports realizes these marginal costs as full costs. The sixteen-block control checks every native port mass against the transfer. [Transfer and directed finite enclosures](../experiments/independent_messages_on_fano_junctions.py)

    python3 -B experiments/independent_messages_on_fano_junctions.py
