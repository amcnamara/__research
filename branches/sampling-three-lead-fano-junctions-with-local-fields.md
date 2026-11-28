# Cold three-lead Fano sampling with arbitrary junction fields

At \(t=1/64\), changing the four fixed private exteriors of each three-lead junction from two zeros and two ones to any pattern preserves efficient **exact full native sampling** on every simple connected cubic bipartite incidence graph. Those four exteriors may also be partly or wholly free. There is a deterministic fully polynomial relative approximation scheme for the absolute native partition. The graph can have unbounded treewidth, the sharing signs can be frustrated, and every junction can have a different field. Reusing the balanced reconstruction at 1,024 imbalanced junctions already costs a full reverse moment above 2,542, even if the proposal can choose the joint wire law.

Use the original 228-row blocks, fixed chain articulations, one released port on each shore and the two exposed packet pin profiles of the balanced construction. The first shore disperses its three leads among three packets. The second shore puts two in one packet and one in another. The supplied first-shore body values, private pins, further wire pins, and any conditioning on first-shore ports are unrestricted subject to the original layout. The full output includes every released port and exterior. The proof works by deleting one ternary interaction while retaining the exact joint distribution of its other two ports on the residual graph. Recursive calls encounter at most two remaining interactions per port. [Balanced construction and native reconstruction](three-lead-junctions-on-cold-native-fano-graphs.md) · [Related computation-tree methods for hypergraphs](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2016.45)

## The field in the literal rows

Write \(h\) for the released port on the second shore and \(x,y,z\) for its three wires, with \(x,y\) in the same packet. In the local gauges of the balanced construction, the two exposed native packets contribute
\[
 R_h(x,y)=t^{\mathbf1\{x=y=h\}},\qquad
 L_h(z)=\begin{cases}1+t&z=h,\\2&z\ne h.\end{cases}
\]
The remaining private packet involves \(h\) in exactly two rows, one for each pair of a matching of its four exteriors. If their pinned Hamming weight is \(j\), the number of \(11\) pairs minus the number of \(00\) pairs is \(j-2\) in every matching. Hence their port-one to port-zero likelihood ratio is \(t^{j-2}\), up to complementation of the local gauge. Their other rows and the fixed body fields give the appropriate absolute prefactors. Summing any free private spins still gives a positive unary in \(h\). In fact the following bound holds for **every** relative unary \(\lambda\in[0,\infty]\) on \(h\). The endpoints mean a pinned hidden value at the level of the contracted table.

After summing the endpoint private bits, the interaction on the three dispersed ports \(a,b,c\), up to its known common scalar, is
\[
 E(a,b,c)=\sum_{x,y,z}M_1(a,x)M_2(b,y)M_3(c,z)
        \big[R_0(x,y)L_0(z)+\lambda R_1(x,y)L_1(z)\big].                 \tag{1}
\]
Each \(M_i\) comes from six original NAE rows. The actual implementation uses the absolute native factors, preserving every scalar including contributions of ordinary packets. For a supplied port word the remaining junctions and packet words have the exact local reconstruction of the balanced model evaluated at their actual pins. [Literal contraction code](../experiments/three_lead_native_fano_junctions.py)

## Deleting a factor with two correlated children

Fix a root port \(v\) and an order of its incident factors. To compute its odds, multiply its unary odds by one quotient per factor \(f\). In that quotient remove \(v,f\), fix \(v=1\) in its earlier incident factors and \(v=0\) in its later ones. The quotient is
\(\mathbb E_\mu E(1,X,Y)/\mathbb E_\mu E(0,X,Y)\), for the common residual law \(\mu\) on the two other ports. Multiplying cancels consecutive partition functions. Factors with an already pinned argument give the binary version of this identity. The law \(\mu\) can correlate \(X,Y\) arbitrarily.

Choose an order \(X,Y\) for the children and a reference root value \(a_0\). Reweight the residual law by the unary \(u(y)=E(a_0,0,y)\) and divide each factor entry by \(u(y)\). In this tilted residual law compute the odds for \(X\) and the two odds for \(Y\) conditional on \(X=0,1\). These are three lower-dimensional recursive queries. The numerator and denominator are now the respective expectations of \(E(a,X,Y)/u(Y)\) in the tilted law. This gives the original quotient, including when the two children lie on a cycle.

For a positive ratio \(d\), use \(c(d)=|\sqrt d-1|/(\sqrt d+1)\). Multiplication of binary odds by \(d\) changes their probability by at most \(c(d)\), as follows by maximizing the difference of the two fractions. Put \(r_{xy}=E(1,x,y)/E(0,x,y)\). Set
\[
 G=\max_{y,z}c(r_{0y}/r_{1z}),\qquad W=\max_x c(r_{x0}/r_{x1}),\qquad
 D_a=c\!\left(\frac{E(a,0,0)E(a,1,1)}{E(a,0,1)E(a,1,0)}\right).
\]
Choose \(a_0\) minimizing \(D_a\). The log factor quotient as a function of the three input log odds has sum of absolute partial derivatives at most
\[
                         G(1+2D_{a_0})+W.                              \tag{2}
\]

To see this, let \(P_a\) be the joint two-child law after multiplying the tilted residual law by \(E(a,x,y)/u(y)\). The derivative in the log odds of \(X\) is \(P_1(X=1)-P_0(X=1)\). For each \(x\) the ratio of the two conditional factor expectations is a weighted mean of \(r_{xy}\). The absolute derivative is thus at most \(G\). Write \(q_x\) for the tilted residual probability of \(Y=1\) given \(x\), and \(q_{ax}\) for that probability under \(P_a\). The derivative in its conditional log odds is
\[
 P_1(x)(q_{1x}-q_x)-P_0(x)(q_{0x}-q_x).
\]
The difference \(|q_{1x}-q_{0x}|\) is at most \(W\). The reweighting makes \(q_{a_0,0}=q_0\) and bounds \(|q_{a_0,1}-q_1|\) by \(D_{a_0}\). Add and subtract the term with marginal \(P_{1-a_0}(x)\) and conditional \(q_{a_0x}\). Summing over \(x\) gives at most \(W+2G D_{a_0}\), which proves (2). For a two-port factor the log derivative is bounded by the single coefficient \(c(E_{00}E_{11}/(E_{01}E_{10}))\). These bounds hold under all other fields, including fields created earlier in the recursion.

## A rational certificate for every local field

For every native table (1) at \(t=1/64\), every root has an order with (2) **strictly below \(12/25\)**. The coefficient of every binary slice is below the same bound. For a repeated-wire root take the other repeated-wire port first. For a single-wire root take either repeated-wire port first. A binary slice with that root uses either a cross ratio included in \(G\), with the same remaining terminal value on its two sides, or a cross ratio included in \(W\).

Here are the complete finite parameters of the certificate. For each six-row endpoint enumerate the four choices of its shared exterior, the four sibling words, and three states for each of the other three exteriors (free, zero or one). Sum the literal \(t\)-weights in each cell. Divide each row by its own common integer factor, allow a column complement and quotient by row interchange. A fixed wire gives two equal point-mass rows after normalization. These 432 pin profiles yield 20 canonical endpoint matrices including the two fixed-wire matrices. Positive row scalings and site complements leave the certificate invariant when the reference root value is chosen as above. Thus all \(20^3\) endpoint triples suffice. Complementing \(h,x,y,z\) covers reciprocal fields.

On \(0\le\lambda\le1\) each of the eight entries is affine in \(\lambda\). Up to a common factor its two coefficients are obtained from repeated-pair entries 1 for \(x=y=h\) and 64 elsewhere, and single-wire entries 65 for \(z=h\) and 128 elsewhere. For a field interval let \(l_i,h_i\) be its endpoint entries. Every cross ratio \(E_iE_j/(E_kE_l)\) lies between the smallest and largest of the three coefficient ratios from the products
\[
 l_i l_j,\quad l_i h_j+h_i l_j,\quad h_i h_j
\]
and the three corresponding denominator products. This follows by expanding in the nonnegative quadratic Bernstein basis. The maximum of \(c\) on a ratio interval is at an endpoint. Take maxima for \(G,W\), the smaller upper bound over the two reference values for \(D_{a_0}\), and bisect the field interval until (2) is below \(12/25\). The checker rounds \(\sqrt{\min(d,1/d)}\) down at 16 fractional bits using integer square root, then rounds the resulting upper bound on \(c\) up to the same grid. All 16,000 profile and root tests finish in 16,208 certified intervals, deepest subdivision 10. Their largest rational upper value is \(257606117/536870912<12/25\). [Exhaustive integer certificate](../experiments/check_deleting_three_port_fano_junctions.py)

## Deterministic counting and exact full draws

Every query below the root has lost the factor that called it. Even when factors share two neighbors, at most two other original factors remain incident to that port. Restricting earlier factors only removes arguments. At a terminal call return odds one, or the exact unary if no interactions remain. The possible absolute log odds of a terminal site are bounded by its original absolute unary log odds plus the sum over its at most three incident factors of \(\log(\max E/\min E)\). Each factor either remains, is restricted, or contributes at most one auxiliary unary from one of its rows. No branch can charge the same factor twice at a site. Conditional summation preserves these one-site odds bounds. Call their maximum \(B\).

At depth \(d\), the root log-odds error is at most \((3/2)B(24/25)^d\). This follows from (2) by the mean value theorem, with at most three factors at the root and two at all subsequent sites. Depth equal to the number of free ports is exact. Binary probabilities and their complements have log error at most the log-odds error. Sequential conditioning at depth \(O(\log(n(B+1)/\delta))\) therefore gives a computable rational proposal with \(|\log(q(p)/\pi(p))|\le\delta\) for every word. The tree has at most nine children per call, with constant arity rational arithmetic at each node. The total bit length also grows by at most a constant factor per level times polynomial input overhead, giving polynomial bit cost in the input length and \(1/\delta\).

For a fixed port word \(p_0\) extending the supplied pins, \(W(p_0)/q(p_0)\) estimates the absolute pinned partition within \(e^{\pm\delta}\). Use \(\delta=\epsilon/2\) for relative error \(\epsilon\le1\). With \(\delta=1/8\), an envelope for every \(W(p)/q(p)\) is \(2W(p_0)/q(p_0)\). Accept a proposal with the exact rational probability \(W(p)q(p_0)/(2W(p_0)q(p))\). The expected number of trials is at most \(2e^{1/8}\). Restoring all the private bits at their native conditionals gives the exact full law. [Three-port deletion implementation](../experiments/deleting_three_port_fano_junctions.py) · [Binary deletion and rejection argument](eliminating-exteriors-on-dispersed-cubic-fano-ports.md)

## Exponential costs of retaining the balanced law

Suppose a proposal chooses all wires by any joint law but restores the released ports of \(m\) imbalanced junctions independently given the wires with their balanced conditional probabilities. It may complete the other bits arbitrarily. Conditional on the wires the target ports are also independent. For a balanced junction the odds \(d=R_1(x,y)L_1(z)/(R_0(x,y)L_0(z))\) lie between \(d_*=t(1+t)/2\) and \(1/d_*\). A one-pin imbalance multiplies them by \(t\) or \(1/t\). The exact conditional reverse moment for one port is
\[
     1+\frac{d(1-\lambda)^2}{(1+\lambda d)^2}.
\]
Complementation reduces to \(\lambda=t\). The excess increases up to \(d=1/t\) and then decreases. Its smaller endpoint value is \(b=2113413120/274946068609\) at \(d_*\). Multiplying the conditional moments and summing the wire marginal gives \(C_{\rm full}\ge(1+b)^m\), with \(2542<(1+b)^{1024}<2543\). For actual conditional excesses \(b_j(w)\), the minimum over all wire laws with this reconstruction and exact remaining completion equals \(\big[\sum_w\pi(w)\sqrt{\prod_j(1+b_j(w))}\big]^2\) when only those \(m\) ports use the balanced conditional. Cauchy–Schwarz gives the minimum and its attaining wire weights.

There is also an obstruction on the **dispersed port marginal alone**. Use the positive circulant whose junction \(i\) meets \(i,i+1,i+3\), \(8\mid n\), with the standard homogeneous dispersed endpoints. Set the private quartet at every junction to three zeros and one one. For a positive ternary table write \(O(E)=\prod_{\rm even}E/\prod_{\rm odd}E\). Direct evaluation in the displayed native gauges gives \(1.18<O(E_{\rm new})<1.19\), \(1.06<O(E_{\rm bal})<1.07\), and \(O(E_{\rm new})/O(E_{\rm bal})>11/10\). The contrast is unchanged by any positive factor on at most two of the three sites.

Retain the three neighbors of every eighth junction and fix the other dispersed ports. No factor touches two of the retained triples, including across the seam. Every other junction meets at most two sites of any retained triple. Each target conditional triple thus has cubic odds \(O(E_{\rm new})\). Each of its eight atoms is at least \(a=t^{42}/8\), since flipping the three dispersed ports at a fixed completion changes at most their 42 incident native rows. The same bound survives summation. A chart using balanced junction factors and arbitrary positive unary and pair corrections **within the original factor scopes** has cubic odds \(O(E_{\rm bal})\), and its conditional triples also factor independently.

For a target triple \(P\) and such a chart triple \(Q\), if \({\rm TV}(P,Q)<a/2\), every chart atom exceeds \(a/2\). Consequently the difference of log cubic odds is at most \(4{\rm TV}(P,Q)/a\), by the mean value bound for the eight log probabilities. This difference exceeds \(\log(11/10)>1/11\), so in every case \({\rm TV}(P,Q)\ge a/44\). Their squared affinity is at most \(1-(a/44)^2\). Multiplication over the \(n/8\) triples, then Cauchy–Schwarz on the exterior, bounds the affinity before conditioning. A mixture with weights \(w_j\) and any further completion therefore satisfies
\[
 C_{\rm full}\ \ge\ \frac{[1-(a/44)^2]^{-n/8}}{(\sum_j\sqrt{w_j})^2}.
\]
This prices an unchanged balanced dispersed marginal even with arbitrary exact reconstruction at the new private pins. The two obstructions concern different retained variables.

The old single-site heat-bath test genuinely fails on a 3,192-row input. Take seven sites per shore and offsets \(0,1,3\). At junction \(i=4\) use first-shore offsets \(0,3\) for the repeated packet. The other junctions use offsets \(0,1\). Use a positive identification on each repeated wire and a negative one on each single wire. Every private quartet has three zeros and one one. On dispersed block zero, set \(\mathrm{copy}(4,0)=0\) in the standard fixture, giving native body losses \(2,0\) for its two port values. All three of this port's incident factors use it as a repeated endpoint and its six neighbors are distinct. Its exact sum of single-site heat-bath influences lies between \(1.4013\) and \(1.4014\). The public sampler takes the factor-deletion branch on this input and restores the original native rows, including with this port pinned.

The literal replay also checks all 64 private-quartet/sibling cases, 60 two-child identities including correlated backgrounds, 6,656 hidden assignments, 27 exact deletion odds, 56 prefix word masses, 12 fully reconstructed native words, six deterministic counts and 128 paired wire conditionals. [Native fixtures and checks](../experiments/check_deleting_three_port_fano_junctions.py)
