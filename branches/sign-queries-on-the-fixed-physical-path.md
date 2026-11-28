# How many path signs must be read before emitting a physical source word?

On an \(n\)-edge path let \(h_i\) be the hidden sign and let \(E_i=x_{i-1}\oplus x_i\oplus h_i\) be the actual source error. Print the two padded implications for each signed equality, with the repeated literal in the two trailing slots. Fix the selector allocation, slot order and ternary wiring independently of the signs. At the original compiler parameters put \(p=2\lambda/(1+\lambda)^2\), the homogeneous active error probability. Uniformly over all signings \(h\) and all such legal layouts, the full physical law satisfies
\[
 \Pr_{\pi_h}\!\left\{\sum_i E_i\notin[7pn/8,\,9pn/8]\right\}
 \le 8e^{-pn/1000}+2e^{-N/2},\qquad n\ge16,                           \tag{1}
\]
where \(N=\lceil\sqrt{3n+1}\rceil^2\) counts selectors.

A sampler may read at most \(n-k\) signs adaptively before emitting the source word and use an ideal physical conditional afterwards. For all sufficiently large \(n\), \(1\le k\le n\), some signing then has
\[
           C(\pi_h,Q_h)\ \ge\ \frac9{16}
           \exp\!\left(\frac{(k-9pn/4)_+^2}{2k}\right).                 \tag{2}
\]
Thus any fixed unread fraction above \(9p/4\) incurs exponential full physical cost. The necessary bound is within a factor \(9/8\) of the sharp homogeneous active threshold \(2p\). A parameter-dependent improvement is given below. Whether the active threshold is also attainable on the full ring remains open. [Active query theorem](thermal-query-threshold-on-a-signed-equality-path.md) · [Padded implications and physical compiler](sampler-counterexamples.md#a-connected-source-with-two-concentrated-phases)

## Summing the two charts with a quadratic minority correction

Let \(a\) be the body repetition, \(J\) the selector coupling multiplicity and \(\rho\) the ratio of the upper and lower bridge factors. Write \(u=\lambda\rho^{2a}\), \(v=\lambda\rho^{-2a}\) and \(p_z=2z/(1+z)^2\). A Boolean word with \(V\) body failures differs from the all-true pattern at \(aV\) private body edges and at most the one probe. Deleting the adjacent bridges gives
\[
     \rho^{-2}U_*v^V\le \lambda^VU\le\rho^2U_*u^V .
\]
Every signing on a path has two solutions, so \(U_*\) is available for all of them. At homogeneous active penalty \(z\), summing the two private gates of an edge gives \((1+z)(1+z^2)\) on a correct edge and \((1+z)2z\) on an error. The root is fair, all errors are independent with probability \(p_z\), and the active partition is \(2^{N+1}(1+z)^{3n}\). At passive selectors, each nonzero source, gate or reward bit pays a distinct failure, whence \(Z_0(z)\le(1+z)^{2N}\). [Bridge and minority-selector comparison](interior-selector-marginal.md)

The loopless square Margulis multigraph has degree at most eight and minimum degree at least four, counting multiplicities. On each axis at least one of the two shifts is nonzero at the vertex, providing both an incoming and an outgoing incidence. For a grid of side \(s\), take the first \(l=\lfloor s/2\rfloor\) columns. The shifts \(2j\) and \(2j+1\) together take each residue twice through the row indices. The horizontal boundary has \(4l(s-l)\) edges and the vertical generators stay in the set. Thus an expansion lower bound \(h_{\rm sel}\) is at most \(4(s-l)/s<3\) for \(s\ge3\). The compiler's \(Jh_{\rm sel}-5\ge1\) forces \(J\ge3\).

Fix the nonselector bits. For each connected minority component \(A\), changing it from its homogeneous majority word costs at least \(J|\partial A|-5|A|\) body failures. This is at least \(|A|\) by expansion, and at least two for a singleton by the minimum degree. Different components have no edge between them and the work-clause bound adds over sites. Assign each component to its least vertex. At any root, at most \(8^{2(j-1)}\) connected sets of size \(j\) can be recorded, by traversing a spanning tree twice. Allowing arbitrary records independently at every root only enlarges the sum. At penalty \(u\) the total minority factor, in either chart and at each fixed source word, is at most
\[
 \left(1+u^2+\sum_{j\ge2}64^{j-1}u^j\right)^N\le e^{66Nu^2}.         \tag{3}
\]
Here \(u\le2^{-95}\). Charging the singleton at its own energy removes a term of order \(Nu\) that would obscure concentration on the thermal scale.

For any set \(A\) of error counts, bound the two chart numerators at \(u\) using (3) and the denominator by its homogeneous active contribution at \(v\). Since \(N\le4n\) for \(n\ge16\) and \(\rho^4\le4\), this gives
\[
 \pi_h\{\textstyle\sum E_i\in A\}\le
 4e^{n\xi}\Pr\{\operatorname{Bin}(n,p_u)\in A\}+2e^{-N/2},
 \qquad
 \xi=264u^2+3\ln\frac{1+u}{1+v}.                                      \tag{4}
\]
For the passive term use \(2^{-N}(1+u)^{2N}e^{66Nu^2}\le e^{-N/2}\). All projections in (4) are onto actual source errors in the physical model.

## Constants and the error event

The \(M\) private edges include \(2aJ\) edges for each nonloop selector edge. Hence \(M\ge4aJN\ge12aN\) and the compiler's bound \(M\le D_0N\) gives \(D_0\ge12a\). The original choice \(\rho^{D_0}\le1.01\) implies
\[
 \rho^{2a}\le1.01^{1/6}\le 1+1/600,\quad
 u-v\le\lambda/300,\quad p\le p_u\le601p/600 .
\]
With \(\lambda\le2^{-96}\), (4) has \(\xi\le 51p/10000\), by \(\ln(1+u)-\ln(1+v)\le u-v\) and \(p\ge1.99\lambda\).

For an upper binomial tail at \(x\ge p_u\), the Chernoff rate is at least \((x-p_u)^2/(x+p_u)\). The lower-tail rate is at least \((x-p_u)^2/(2p_u)\). These follow by bounding the Bernoulli log moment generating function by \(p_u(e^\theta-1)\) and optimizing in \(\theta\). At \(x=9p/8\) and \(x=7p/8\), respectively, both rates exceed \(7p/1000\). Applying (4) to the union of the two tails proves (1).

For the sharper original-parameter bound, take \(x_*>p_u\) solving \(D(x_*\Vert p_u)=\xi\), where \(D\) is binary divergence with natural logarithms. Equation (1)'s rate comparison shows \(x_*<9p/8\), and strict convexity gives \(D'(x_*\Vert p_u)>0\), with the derivative taken in its first argument. For any constant \(b>\ln(32)/D'(x_*\Vert p_u)\), the physical event \(\sum E_i\le nx_*+b\) has probability at least \(3/4\) for all sufficiently large \(n\), by (4) and the full binomial Chernoff bound.

## The unread signs

Give the signs independent fair values and fix the sampler's random coins. Pad each transcript to \(n-k\) distinct reads, ignoring any extra replies. Given this transcript the source output is fixed and the \(k\) unread signs are still independent fair bits. The total number of source errors is at least their \(\operatorname{Bin}(k,1/2)\) count. Averaging over the coins and transcripts shows that for some signing the proposal probability of \(\sum_iE_i\le9pn/8\) is at most the fair-binomial lower tail at that threshold. Equation (1) gives physical probability at least \(3/4\) on the same signing for large \(n\). Cauchy–Schwarz on this event and the fair-binomial Chernoff bound prove (2), including for randomized adaptive reads and arbitrary physical completions. With the sharper event one may replace \(9pn/4\) by \(2nx_*+2b\). The averaging uses the public layout fixed before the hidden signs are drawn.

The finite check reconstructs 960 signed active error layers, compares all 128 one-edge source and selector configurations, and enumerates 267 minority sets and 158 connected records on small selector grids. It also verifies all unread-error counts in 192 adaptive transcripts. [Reproducer](../experiments/physical_signed_path_queries.py)

    python3 -B experiments/physical_signed_path_queries.py

## A stricter cap for a pointwise likelihood guarantee

Let \(D(\pi_{h,X},Q_{h,X})=\max_x\pi_{h,X}(x)/Q_{h,X}(x)\). For some signing, every sampler leaving at least \(k\) signs unread on each draw has
\[
 D(\pi_{h,X},Q_{h,X})\ \ge\ \tfrac18\,2^k e^{-n\xi}(1-p_v)^n .
\]
Indeed, on the event \(A_h\) that every raw edge difference equals its sign, a fixed output correctly specifies every unread sign. Under the same fair-sign transcript argument, some \(h\) has \(Q_{h,X}(A_h)\le2^{-k}\). For every \(h\), the homogeneous active contribution alone gives unnormalized physical mass at least \(\rho^{-2}U_*2^{N+1}(1+v)^{3n}(1-p_v)^n\) to \(A_h\). The whole physical partition is at most \(\rho^2 U_*e^{66Nu^2}\bigl[2^{N+1}(1+u)^{3n}+(1+u)^{2N}\bigr]\) by (3). The second summand is bounded by the first since \((1+u)^2<2\). Using \(N\le4n\) and \(\rho^4\le4\) gives \(\pi_{h,X}(A_h)\ge e^{-n\xi}(1-p_v)^n/8\). Dividing the two event masses proves the claim, which also lower-bounds the maximum likelihood ratio on any full physical completion.

In particular \(k\ge1.46pn\) forces exponential growth of the maximum ratio at every permitted original strength for fixed \(p>0\). Here \(p_v\le p\), \(-\ln(1-p)\le1.001p\) in the stated parameter range, and \(1.46\ln2>1.001+0.0051\). The [scorable capped sampler](scoring-a-capped-physical-path-sampler.md) attains a bounded maximum ratio at \(k=\lceil pn\rceil\) on its specified layout and strengths. For a guarantee only on the importance second moment, the all-correct event enters with its physical probability squared; the \(9p/4\) necessary bound above uses the much larger typical event.
