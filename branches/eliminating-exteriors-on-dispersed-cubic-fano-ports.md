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
