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
