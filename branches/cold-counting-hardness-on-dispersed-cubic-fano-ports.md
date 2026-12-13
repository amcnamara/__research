# Counting at low temperature on dispersed cubic Fano graphs

At the fixed rational penalty \(t=1/64\), a fully polynomial randomized approximation scheme for the pinned native partition on the dispersed cubic Fano family would imply \(\mathrm{NP}=\mathrm{RP}\). A classical polynomial-time word generator with polynomial reverse second moment on every instance would have the same consequence. At \(t=1/8\) the family has an exact expected-polynomial-time sampler and a deterministic relative count. The temperature in these statements is the penalty per failed original NAE row. [Positive algorithm and tree recursion](eliminating-exteriors-on-dispersed-cubic-fano-ports.md)

## The field from one pinned body row

Given a simple cubic graph \(G\), print one original 228-row block per vertex, joining consecutive blocks at their usual pinned articulation. Release the middle port \(p\) in each block. Assign its three incident packets to the three edges in any order and identify each shared exterior with opposite sign at its two endpoints. In each packet give the private companion of the shared bit value one. Give the other two private exterior positions values zero and one as in the literal dispersed construction. All three packets now have the same endpoint matrix on \(p,x\), in local literal coordinates. Direct evaluation of their six rows gives
\[
 M=\begin{pmatrix}t&1\\t&t\end{pmatrix}.
\]

Pin the body as in the tree example, with one change in every block. Set local site \(13=\mathrm{copy}(3,0)\) to zero. Before the change each of the eight body rows touching \(p\) passed at both port values. Of those rows only \((1,p,13)\) reads the changed site, and its other two entries are now both zero. It contributes the port weight \(t^{1-p}\). The two sibling ports in each of the three packets stay at their original values. Every other row involving site 13 has all its body variables fixed, or belongs to an ordinary packet with a fixed body. Its contribution enters a computable constant. This choice removes the perfect-matching hypothesis from the earlier signed construction.

Set \(s=\sqrt t\) and \(\lambda=2s/(1+t)\). Summing the shared bit with opposite literal signs gives the matrix
\[
 K=\begin{pmatrix}2t&t(1+t)\\t(1+t)&2t^2\end{pmatrix},\qquad
 K_{ij}=s(1+t)s^{i+j}\lambda^{[i=j]}.
\]
The three incident factors contribute \(s^{3p}\) at each vertex. The body row contributes \(t^{1-p}\), leaving the field \(s^p\) after removal of the constant \(t\). Thus the exact native mass at a specified port word is
```math
 W(p)=C_G\,s^{\sum_v p_v}\lambda^{\#\{vw\in E(G): p_v=p_w\}}.
```
One can compute \(C_G=W(0)/\lambda^{|E(G)|}\) by evaluating every ordinary packet at the supplied body, summing its at most four private exteriors and multiplying the edge and body factors. This works with all ordinary exteriors free or all of them pinned. At \(t=1/64\), \(s=1/8\) and \(\lambda=16/65\) are rational with polynomial total bit length in these products. The port marginal is exactly the homogeneous antiferromagnetic Ising law on \(G\).

## Consequences for counting and verified draws

In the spins \(\sigma=2p-1\) the Ising parameters are \(\beta=\tfrac12\log\lambda<0\) and \(B=\tfrac12\log s\). The two-child tree recursion has distinct extremal limits when
\[
 (1-t)^4>16t(1+3t)(3+t),
\]
as established by the two-cycle calculation. This strict inequality holds at \(1/64\). Sly and Sun's Theorem 2 applies to this pair \((\beta,B)\) on degree-three graphs. A relative approximation to the native partition gives one for the Ising partition by dividing by the computable scale. Fixed spin-convention factors can also be computed to relative precision in polynomial time. The construction works on each cubic component, and the pinned articulations connect the printed blocks even when the input has several components. [Tree calculation](eliminating-exteriors-on-dispersed-cubic-fano-ports.md#a-signed-family-with-persistent-boundary-effects-at-lower-temperature) · [Sly and Sun, Theorem 2](https://arxiv.org/pdf/1203.2602)

The same conclusion holds at any fixed rational \(t\) satisfying the strict tree inequality. Here \(s\) and \(\lambda\) lie in a fixed quadratic extension and their positive powers in the normalization admit polynomial-time relative enclosures. The interval between the tree threshold and the general deletion bound \(t>(3-2\sqrt2)^2\) remains open for the full pinned class.

The simple-graph restriction can be imposed in the gadget selection. Sly and Sun start from the bipartite double cover of the cubic configuration model. Its base is simple with probability bounded below. Their local tree, expansion and terminal estimates used to select the gadget hold with probability tending to one at fixed error and number of terminals (Lemma 3.1, Proposition 4.2 and equation (4.4), using positivity of each limiting terminal atom). One can require simplicity in the same finite search. The finitely many removed edges have distinct endpoints with probability tending to one. Reconnecting each terminal once across distinct gadget copies then gives a simple cubic graph. [Sly and Sun, Sections 3–4](https://arxiv.org/pdf/1203.2602) · [Janson's configuration-model simplicity theorem](https://arxiv.org/abs/math/0609802)

For the sampling consequence, retain the Max-Cut verifier in the same reduction. Write \(H\) for the cubic Max-Cut input with \(m\) vertices, \(Y\) for the phase bits of the constant-size Ising blocks replacing them, and \(B_H\) for the optimal cut. Equations (4.5) and the conditional-weight comparison in the proof of Lemma 4.3 give constants \(\Theta>\Gamma>0\). Up to a scale independent of \(Y\), the mass for each \(Y\) is between \((1-\epsilon)^{2m}\) and \((1+\epsilon)^{2m}\) times \((\Theta/\Gamma)^{2k\,\mathrm{cut}_H(Y)}\), with \(k\) the fixed number of connections in their construction. Comparing at most \(2^m\) words to a maximum cut shows that the target probability of a loss of at least \(\delta m\) from \(B_H\) is at most
\[
 \left[2\left(\frac{1+\epsilon}{1-\epsilon}\right)^2
           (\Gamma/\Theta)^{2k\delta}\right]^m .
\]
For any fixed \(\delta>0\), choose \(k\) large enough to make the bracket less than one. The gadget and its phase readout are then fixed and the reduction takes polynomial time. [Sly and Sun, Section 4](https://arxiv.org/pdf/1203.2602)

Take \(\delta\) strictly below the additive gap per vertex in the NP-hard cubic Max-Cut approximation problem. Reading the port bits and the gadget phases yields a cut whose size is directly checkable. On YES the event \(A\) that it exceeds the NO threshold has target probability \(1-e^{-\Omega(m)}\). On NO no cut exceeds the threshold. For a proposal \(Q\) on complete native words with \(C=\sum_x P(x)^2/Q(x)\), Cauchy–Schwarz gives \(Q(A)\ge P(A)^2/C\). A known polynomial bound permits polynomially many independent verified trials. A sampler within \(1/4\) in total variation gives constant success on YES. These implications apply to classical generators, giving \(\mathrm{NP}=\mathrm{RP}\), and to uniform quantum generators, giving \(\mathrm{NP}\subseteq\mathrm{BQP}\). Constructing such a quantum generator on this family remains an additional hypothesis for the project's conditional objective. [Cubic Max-Cut hardness](https://doi.org/10.1016/S0304-3975(98)00158-3)

## Literal controls

The checker compares 544 native port masses with the Ising formula, with the ordinary exteriors both summed and pinned. On the tetrahedron it also scores all 1,024 complete words under the pins, directly on all 912 original rows. The 16-vertex fixture has a central vertex joined by three bridges to three subdivided tetrahedra. Each odd lobe needs its unique bridge in every perfect matching, and all three bridges meet at the central vertex. The same field and every edge matrix hold there. [Native rows, absolute masses and bridge fixture](../experiments/check_cold_cubic_fano_hardness.py)
