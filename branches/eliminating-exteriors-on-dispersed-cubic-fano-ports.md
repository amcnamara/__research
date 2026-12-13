# Exact sampling after eliminating the shared Fano exteriors

At native penalty \(t=1/8\), the dispersed cubic Fano family admits an exact expected-polynomial-time sampler with one released middle-core port per block and all remaining legal exterior bits free. It allows every supplied body word, arbitrary private or shared exterior pins and any signs on the sharing edges. In particular it samples the nine-private-pin example whose three-terminal complementary-product ratio is \(65/16\). The reverse second moment on the complete pinned native word is one. [Printed blocks, release geometry and ternary obstruction](thermal-fano-sampling-with-released-physical-ports.md#an-exact-obstruction-from-the-literal-pinned-neighborhood)

## The port marginal with all one-site fields

Use the original chain of \(k\) blocks of 228 rows and a supplied simple cubic sharing graph on the blocks. Each of the three packets incident to its released port \(p_v\) shares one exterior bit with a distinct neighbor's incident packet. Every other packet has private exteriors. In the packet at end \(v\) of edge \(e\), sum the weights of its six literal NAE rows over the private exterior fillings consistent with local pins. Denote the resulting positive matrix by \(M_{ve}(p_v,x_e)\), using the *physical* shared bit in both endpoint matrices. Local signs are already included. For an unpinned edge the port interaction is
\[
           K_e(a,b)=\sum_{x=0}^1 M_{ve}(a,x)M_{we}(b,x).
\]
A pinned shared bit gives one unary factor to each endpoint. A contact-free packet incident to \(v\) contributes its entire exterior sum to the same unary \(U_v\). Include in \(U_v(a)\) the penalty on all eight body rows meeting the released port. The fixed body rows and ordinary packet sums give a constant \(D\). Thus the exact native mass with a given port word and every legal exterior summed is
\[
               W(p)=D\prod_v U_v(p_v)\prod_{e=vw} K_e(p_v,p_w).           \tag{1}
\]
After drawing the ports, draw each free shared bit independently using the two terms of its own edge sum. Given the ports and shared bits, sample each private quartet from its native packet table. These choices include all variables and only use constant-size tables. [Literal packet sums and eight body rows](thermal-fano-sampling-with-released-physical-ports.md#the-physical-copy-and-its-full-neighborhood)

For a positive two-by-two matrix \(M\) write \(d(M)=M_{00}M_{11}/(M_{01}M_{10})\) and
\[
       c(M)=\frac{|\sqrt{d(M)}-1|}{\sqrt{d(M)}+1}.
\]
Its action on log odds is \(f_M(z)=\log[(M_{10}+M_{11}e^z)/(M_{00}+M_{01}e^z)]\). Differentiation and maximization over \(e^z>0\) give \(\sup|f'_M|=c(M)\), attained at \(e^z=\sqrt{M_{00}M_{10}/(M_{01}M_{11})}\). Matrix multiplication composes these maps, and transposition preserves \(c\). The binary NAE packet calculation gives \(t\le\min(d(M_{ve}),1/d(M_{ve}))\le1\) for any fixed siblings and any pins or sums of the three private bits. It follows that
\[
      c(K_e)\le c(M_{ve})c(M_{we})\le
      \eta,\qquad \eta=\left(\frac{1-\sqrt t}{1+\sqrt t}\right)^2.       \tag{2}
\]
In terms of rational comparisons the two cross odds of every \(K_e\) are at most \((1+t)^2/(4t)\). An edge pin removes the interaction. [Proof of the half-edge cross-odds bounds](thermal-fano-sampling-with-released-physical-ports.md#sharing-a-different-exterior-bit-from-each-packet)

## An exact joint draw from coupled heat-bath updates

Fix every neighbor of \(v\) except \(w\). Changing \(p_w\) multiplies the conditional odds at \(v\) by \(d(K_{vw})\) or its reciprocal. Over all positive initial odds the largest change of the resulting Bernoulli probability is exactly \(c(K_{vw})\). Thus the sum \(\alpha\) of the single-neighbor influences in the worst row is at most \(3\eta\). The literal fields can also be retained and the exact maximum over the at most eight neighbor words evaluated directly. At \(t=1/8\) we have \(\sqrt t>1/3\) and \(3\eta<3/4\). The same uniform argument gives \(\alpha<1\) for every \(t>7-4\sqrt3\).

For a random-site heat-bath update choose a uniform port and one common uniform variate for all its possible neighbor words. Retain at each site either its determined value or the set \(\{0,1\}\). Replace the chosen site's set by the image of the Cartesian product of the current neighbor sets. This update encloses the images of **all** initial port states, including on frustrated signed graphs. The chance that the chosen site remains uncertain is at most the sum of the influences of its currently uncertain neighbors, by telescoping the conditional probabilities between two fillings. If \(m_j\) is the largest single-site uncertainty probability after \(j\) updates, then
\[
           m_{j+1}\le [1-(1-\alpha)/k]m_j .
\]
From a completely unknown initial state the chance any site is still uncertain at time \(L\) is at most \(k\exp[-(1-\alpha)L/k]\).

Generate iid update maps in the past and double the horizon until their common image at time zero is a single port word. Each extension reuses all later maps. The output has the stationary law: a stationary initial state at any earlier start passes through precisely these maps and agrees with the unique image whenever the maps coalesce. Equivalently, at each deterministic horizon couple the stationary chain to the returned value on the coalescence event, whose complement tends to zero. Summing the geometric-horizon tails gives \(O(k\log(k+1)/(1-\alpha))\) expected update evaluations after preprocessing. All local probabilities are rational. A common uniform rank below the least common multiple of their denominators realizes a complete update map exactly. Restoring the native exterior conditionals in (1) finishes the sample. [Propp and Wilson's coupling from the past](https://www.math.cmu.edu/~af1p/Teaching/MCC17/Papers/propp_wilson.pdf) · [Summary states for signed systems](https://arxiv.org/abs/cond-mat/0005132)

The checker forms all 23,328 signed series compositions of the literal endpoint tables at \(1/8\). Exactly 504 reach the cross-odds bound in (2). On the printed four-block graph it sums 3,072 complete pinned words, checks 192 port conditionals and 2,052 regions of coupled update maps. Thirty reconstructed samples, including scrambled gauges, inconsistent supplied siblings and partial exterior pins, reproduce the literal atom weight after all conditional factors are multiplied. [Exact port sampler](../experiments/cubic_fano_port_marginal.py) · [Literal controls](../experiments/check_cubic_fano_port_marginal.py)

    python3 -B experiments/check_cubic_fano_port_marginal.py

## Exact draws and deterministic relative counts below the single-site contraction range

For each fixed rational
\[
                    t>17-12\sqrt2,\qquad 0<t<1,
\]
the same arbitrarily signed and pinned native families admit both an exact expected-polynomial sampler and a deterministic relative approximation to their partition. This condition is equivalent to \(2\eta<1\), or \((1+t)^2<36t\). In particular it applies at \(1/32\). We use the one-child deletion identity for a binary marginal and count paths after deleting a parent. [Related computation-tree method for independent sets](https://doi.org/10.1145/1132516.1132538)

Let \(v\) have remaining neighbors \(w_1,\ldots,w_d\), and let \(h_v\) be its current unary odds, including the fields induced by earlier pins. Remove \(v\). For the \(j\)-th child, earlier neighbors acquire the field \(K_{vi}(1,\cdot)\), later neighbors acquire \(K_{vi}(0,\cdot)\) and the current neighbor receives no field from this edge. Let \(R_j\) be its exact odds in the resulting graph. Telescoping the partition ratio from all parent-zero factors to all parent-one factors gives
\[
        R_v=h_v\prod_{j=1}^d
        \frac{K_{vj}(1,0)+K_{vj}(1,1)R_j}
             {K_{vj}(0,0)+K_{vj}(0,1)R_j}.
\]
At each child the parent has been deleted, so its remaining degree is at most two. An isolated vertex has its exact unary odds. At truncated leaves use odds one. In any of these recursions a port flip changes at most its original eight body tests and two rows per incident packet. An edge removed earlier contributes either its single fixed-neighbor field or no factor. Every retained endpoint summand still has port-flip ratio in \([t^2,t^{-2}]\). The log odds at a leaf therefore have absolute value at most \(D_0=14\log(1/t)\), including under arbitrary previously fixed ports.

By (2) each internal edge propagates a log-odds error by a factor at most \(\eta\). With depth \(L\ge1\), the root error is at most \(3\cdot 2^{L-1}\eta^L D_0\). Each of the two log conditional probabilities is 1-Lipschitz in log odds. Scoring or sampling all \(k\) ports successively, including the fields from each selected prefix, gives a rational proposal \(q\) with
\[
               e^{-\delta}\le q(p)/\pi(p)\le e^\delta
\]
on every word using \(L=O_t(\log(k/\delta))\). Recursing through the entire residual graph is exact if it empties sooner. The finite binary tree has polynomially many nodes. The rational messages have polynomial bit length: products of constant-size local factors across the computation tree give their numerator and denominator partition sums after clearing denominators. A rational dyadic lower bound on \(\sqrt t\) gives a computable upper bound on \(2\eta\) strictly below one. The implementation also bounds \(D_0\) by \(14\lceil\log_2(1/t)\rceil\).

For \(0<\varepsilon\le1\), set \(\delta=\varepsilon/2\) and return \(W(0)/q(0)\). The exact zero-word identity gives relative error at most \(\varepsilon\) in the full pinned native partition. The running time is polynomial in \(k\) and \(1/\varepsilon\) at fixed \(t\). For an exact sample, fix \(\delta=1/8\), draw and score a word using \(q\), and accept it with probability
\[
                  \frac{W(p)q(0)}{2 W(0)q(p)} .
\]
It is a valid rational probability because \(e^{1/4}<2\). Accepted port words have law \(\pi\), with acceptance probability \(q(0)/(2\pi(0))\ge e^{-1/8}/2>2/5\). Reconstruction from (1) then gives an exact full native draw. The constant-accuracy deterministic calculation suffices even for exponentially light words.

On signed four- and eight-block graphs, 810 exact prefix odds agreed with enumeration, and all 816 scored atoms obeyed their pointwise envelopes. Two of the six measured depths truncated before exhausting the graph. All 272 atom scores on those two instances differed from the exact probabilities, and the rational rejection envelope still enclosed every atom. [Deletion, relative counting and exact rejection](../experiments/counting_cubic_fano_port_words.py) · [Prefix and envelope checks](../experiments/check_fano_port_deletion.py)

    python3 -B experiments/check_fano_port_deletion.py

## A signed family with persistent boundary effects at lower temperature

The nine published private pins give an explicit antiferromagnetic two-spin law. Take a connected simple cubic graph with a perfect matching. At each vertex let its matching edge use the packet whose companion \(y\) is pinned to zero. The other two packets have companion one. Identify every shared exterior across its edge with the opposite sign. Keep the published supplied body values, which make the eight body rows pass for either port. All ordinary packet exteriors may remain free.

In local positive literal coordinates, the two rows headed by the released \(p\) are \((p,x,y),(p,z,w)\) with \(z=0,w=1\). The two other heads are zero. Their four rows charge exactly \([x=0]+[y=0]\) violations. Thus up to a constant independent of both exposed bits the endpoint matrices, with rows \(p=0,1\) and columns \(x=0,1\), are
\[
       M_0=\begin{pmatrix}t^2&1\\t&1\end{pmatrix},\qquad
       M_1=\begin{pmatrix}t&1\\t&t\end{pmatrix}.
\]
On an edge of type \(i\), its two endpoints have the same type and sum opposite local exterior values. Their interaction is a constant times \(g_i^{p+q}\lambda^{[p=q]}\), where \(s=\sqrt t\), \(g_0=1/s\), \(g_1=s\), and \(\lambda=2s/(1+t)\). Multiplying the three incident unary factors leaves the uniform field \(s\). Hence (1) is exactly proportional to
```math
                       s^{\sum_v p_v}\lambda^{\#\{vw:p_v=p_w\}}.        \tag{3}
```

For arbitrarily large regular tree neighborhoods, take two copies of the finite degree-three rooted tree of radius \(R\). Index their equally many leaves cyclically. Join leaf \(i\) in the first copy to leaves \(i,i+1\) in the second. The result is simple, connected and cubic for \(R\ge1\). Build the same matching from the root downward in both copies, assigning one child to each internally unmatched vertex. Match the remaining corresponding leaf pairs across the copies. The printed Fano block chain and all 228 rows per block are retained. Pinning the released ports at distance \(R\) from the first root screens its interior from the rest of this graph.

For equal boundary messages, the message odds of an interior vertex with two children satisfy
\[
           f(x)=s\left(\frac{1+\lambda x}{\lambda+x}\right)^2 .
\]
The root has the same expression with exponent three. The decreasing map \(f\) sends zero and infinity to finite positive values. Alternating its action on the two extremal endpoints gives nested intervals converging to its extremal two-cycle. Any nonconstant two-cycle lies within every interval. Conversely, distinct limiting endpoints supply a nonconstant two-cycle. All boundary words are bracketed by the two homogeneous leaf assignments because each update decreases in each child's message.

Write the two candidate odds as \(a^2,b^2\), and \(c=\sqrt s\). They obey \(b(\lambda+a^2)=c(1+\lambda a^2)\) and the exchanged equation. Subtract, divide by \(a-b\) when distinct, and add the equations. This gives
\[
 a+b=\frac{c(1-\lambda^2)}{\lambda(1+s\lambda)},\qquad
 ab=\frac{\lambda+s}{1+s\lambda}.
\]
Conversely these two positive symmetric functions solve the two equations whenever the quadratic has distinct real roots. Its discriminant has the sign of
\[
        (1-t)^4-16t(1+3t)(3+t).
\]
Consequently the extremal root probabilities have a persistent positive difference precisely for \(0<t<t_*\) on these tree balls, where \(t_*+t_*^{-1}=26+8\sqrt{13}\) and \(0<t_*<1\). This follows by dividing the polynomial by \(t^2\). At equality the extremal limits agree. For the concrete penalty \(t=1/64\), \(f(1/6)\ge15/19\) and \(f(15/19)\le1/6\). Applying the root's three-child formula to these two endpoints gives a difference **greater than one half** after conversion to probabilities, at every radius. This concerns sensitivity to distant pins on this family. The exact-sampling and counting results above cover \(t=1/8\).

## The cost of separating two lists of released ports at one eighth

Even at \(1/8\), conditional dependence across the shared edges matters for a proposal. In any graph of (3) choose an induced matching by greedily taking an edge and discarding every edge incident to either endpoint or any of their neighbors. Each choice removes at most 18 of the \(3k/2\) edges. Thus there are \(m\ge k/12\) disjoint pairs whose induced graph consists of just the chosen edges. Condition on all other released ports. Equation (3) makes the target a product of two-port tables. If the two endpoints respectively see \(i,j\) ones among their two exterior neighbors, the unnormalized table after dividing by its 00 entry is
\[
  \begin{pmatrix}1&b_j\\ b_i&\lambda^2 b_i b_j\end{pmatrix},
  \qquad b_i=\frac{(1+t)^3}{8t}(\lambda^2)^i .
\]
For the normalized table \(P_{ij}\) let \(V_{ij}\) be its entrywise square root. Its squared singular values sum to one and their product is
\[
 (\det V_{ij})^2 =
 \frac{(1-\lambda)^2 b_i b_j}{(1+b_i+b_j+\lambda^2b_i b_j)^2}.
\]
At \(1/8\), \(\lambda^2=32/81\) and \(1-\lambda>1/3\). Using \(1/9\) in the numerator and taking the minimum of the nine rational cases gives \(236196/92256025>399/160000\). Hence \(\|V_{ij}\|_2^2\le399/400\).

Place one endpoint of every chosen edge in each of two lists. Within a chart, assume these entire lists are independent after conditioning on the other released ports. The chart may have arbitrary dependence inside each list, any exterior marginal and any completion to the native sites. Conditional affinity is at most the spectral norm of the tensor product of the \(V_{ij}\), since the two chart square-root marginals are unit vectors. Summing over the exterior and using Cauchy–Schwarz retains the bound \((399/400)^{m/2}\). For chart weights \(w_j\), the square-root triangle inequality and \(C\ge H^{-2}\) now give
\[
                C_{\rm native}\ge
                \frac{(400/399)^{k/12}}{(\sum_j\sqrt{w_j})^2}.
\]
Polynomial menus with this common conditional separation therefore have exponential cost on a family where the correlated exact sampler has cost one.

The checker uses only the nine private pins per block on the colder examples. It verifies the closed port weight for 2,084 assignments on actual doubled trees of radii one through three, both root probabilities at each radius, and 121 rational discriminant identities. It also checks all nine two-port bounds at \(1/8\) and induced matchings on seven graphs. [Native tree balls, port weights and matching controls](../experiments/cold_boundaries_on_cubic_fano_ports.py)

    python3 -B experiments/cold_boundaries_on_cubic_fano_ports.py
