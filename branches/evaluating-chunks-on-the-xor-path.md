# Prefix probabilities on the fixed-strength repeated XOR path

Consider the physical IS ring on the connected path with \(k\) independent differences and 24 output copies per difference. Output sites are ordered by block. A proposal specifies tables for the next public chunk, of at most \(g=O(\log k)\) sites, and may complete the other physical variables from their exact conditional. Let \(\lambda\le2^{-96}\) be the original body penalty, \(a\) the body repetition, and \(\rho\) the bridge ratio. Put \(u=\lambda\rho^{2a}\), \(v=\lambda\rho^{-2a}\), and \(p=2v/(1+v)^2\). At every permitted original strength and every legal layout, a proposal with the conditional independence below has full relative second moment
\[
                  C(\pi,Q)\ge \frac{\exp(kp^{2/3}/2)}{64R}.              \tag{1}
\]

There may be \(R\) latent charts with input-dependent weights. Write \(L\) for the chart and \(F_j\) for all emitted blocks before block \(j\). In each block let \(X,Y,Z\) be its first three copies. The sole restriction on their joint output law is \(X\perp Z\mid(Y,F_j,L)\) under the proposal. The transition tables at every reachable history, later copies and chart posteriors may depend on the printed clauses. A sampler fitting the two-copy conditional in each chart and retaining the last copy satisfies this condition. The bound applies even if the charts and their transition probabilities have been retuned for the full physical instance. [Path and finite-menu benchmark](refreshing-terminal-laws-on-the-xor-path.md)

## An evaluable rule that uses the previous outputs and updates the phase odds

The isolated active chart draws a fair phase for each block and flips each copy with probability \(b=2\lambda/(1+\lambda)^2\). The exact marginal of any two copies therefore has fair bits and disagreement probability \(2b(1-b)\). Use a fair first bit and this exact two-bit conditional after the previous *emitted* copy inside the block. The resulting chart \(q_1\) is a two-state Markov chain in each block. Use the exact isolated passive product \(q_0\), with one-bit odds \(\lambda\). The isolated phase weights \(w_i\) are proportional to
\[
 H_1=2^{N+k+1}(1+\lambda)^{120k},\qquad
 H_0=(1+\lambda)^{25k+1+N}[(1+\lambda)^3(1+\lambda^2)]^{24k},
\]
where \(N\) is the selector count. For each possible next chunk \(z\) after the actual prefix \(s\), evaluate
\[
                 q(z\mid s)=
                 \frac{\sum_{i=0}^1 w_i q_i(sz)}{\sum_{i=0}^1 w_i q_i(s)} .
\]
All prefix factors are rational with polynomial bit length. Enumerating the \(2^g\) labels costs polynomial time. Choose a label and use product point-mass writes on its chunk. The process has exactly the stated chart mixture as its output law, so (1) applies with \(R=2\). Exact conditional completion gives the same moment as on the output marginal. [Homogeneous normalizers and literal gate factors](causal-polymer-rejection.md#the-two-reference-distributions)

Strictly positive product writes can also implement this table exactly. Fix a rational \(\tau>0\) below every possible single-bit transition probability in these two charts, including both bit values. Every entry of a length-\(l\le g\) chunk table \(w\) is at least \(\tau^g\). Let each labelled write have independent flip probability \(e=\tau^g/(8g)\) and binary channel \(B_e\). Choose label probabilities \(B_e^{-\otimes l}w\). They sum to one by column stochasticity and are positive. Indeed \(\|B_e^{-1}-I\|_\infty=2e/(1-2e)\), so the tensor expansion gives \(\|B_e^{-\otimes l}-I\|_\infty\le(1-2e)^{-l}-1\le 4ge\), using \((1-2e)^l\ge1-2le\). The resulting emitted table is exactly \(w\). The matrices have polynomial dimension and all operations are rational.

## A physical lower comparison on defective words

Let \(\nu_p\) draw independent fair block phases and flip each copy independently with probability \(p\). At any Boolean word with \(V\) body violations, at most \(aV+1\) private controls differ from the all-true pattern. Deleting the incident bridges on each side of the comparison gives
\[
 \rho^{-2}U_*v^V\le\lambda^VU\le\rho^2 U_*u^V .
\]
Here \(U_*\) is the clean bridge factor after integrating the ternary ring. Restrict the physical numerator at a fixed output to all-active selectors. In the lower comparison its sum is \(\rho^{-2}U_*2^{N+k+1}(1+v)^{120k}\nu_p(w)\). Indeed each copy has integrated correct and incorrect weights \((1+v)^3(1+v^2)\) and \((1+v)^3\,2v\), with two vertex preimages per difference vector. The full partition is at most \(4U_*2^{N+k+1}(1+u)^{1656k}\) by the minority-selector and packet sums, and \(\rho^2\le2\). Dropping the numerator factor \((1+v)^{120k}\ge1\) gives the pointwise comparison
\[
                     \pi_{\rm out}(w)\ge
                     \frac{\nu_p(w)}{8(1+u)^{1656k}}.                 \tag{2}
\]
The lower reference keeps thermal copy errors. [Bridge comparison and original upper partition bound](sampler-counterexamples.md#transferring-the-uniform-code-to-the-physical-ring)

## Isolated errors force cost even after a chart update

Use natural logarithms and write \(h\) and \(D\) for binary entropy and relative entropy in nats. Under the comparison law \(T_f\), independently in each block draw a fair bit and repeat it on all sites except the second, where it flips with probability \(0<f<1\). Thus \(X=Z\), \(I_{T_f}(X;Z\mid Y,F_j)=h(f)\), and (2) implies
\[
 D(T_f\Vert\pi_{\rm out})
 \le k[D(f\Vert p)-23\ln(1-p)]+\ln8+1656k\ln(1+u).
\]
For the divergence to \(\nu_p\), retaining the latent fair phase on both sides costs one Bernoulli divergence and 23 no-flip likelihoods per block. Marginalizing the phase can only reduce divergence.

Extend \(T_f\) by the proposal posterior of \(L\) given the whole output. If a tested word is missing under \(Q\), the conclusion holds with infinite moment. Otherwise this extension leaves \(D(T_f\Vert Q_{\rm out})\) equal to the joint divergence. Its chain rule first reveals \(L\), then whole blocks. In each conditional block the proposal factors the first and third copies given the second. Projection onto the three copies and the conditional divergence chain rule give a cost at least \(I_{T_f}(X;Z\mid Y,F_j,L)\) averaged over the extended histories. The chain rule for mutual information gives
\[
 I(X;Z\mid Y,F_j,L)
 \ge I(X;Z\mid Y,F_j)-I(L;X\mid Y,F_j)
 \ge h(f)-I(L;\text{block }j\mid F_j).
\]
Summing over blocks charges the shared chart at most \(I(L;\text{all blocks})\le\ln R\). Thus \(D(T_f\Vert Q_{\rm out})\ge kh(f)-\ln R\) even though the posterior can depend on every observed output.

For any comparison law \(T\), Jensen's inequality on its support gives
\(\ln C(P,Q)\ge D(T\Vert Q)-2D(T\Vert P)\). Apply this to the output marginal and use monotonicity of \(C\) under projection. The maximum of \(h(f)-2D(f\Vert p)\) equals \(3\ln(p^{2/3}+(1-p)^{2/3})\), attained at \(f=p^{2/3}/(p^{2/3}+(1-p)^{2/3})\). Consequently
\[
 \ln C(\pi,Q)\ge -\ln(64R)+
 k\big[3\ln(p^{2/3}+(1-p)^{2/3})+46\ln(1-p)-3312\ln(1+u)\big].
\]
The compiler has \(\rho^{2a}\le2\), so \(\lambda/2\le p\le2\lambda\) and \(u\le4p\). For \(p\le2^{-95}\), \(p^{2/3}+(1-p)^{2/3}\ge1+p^{2/3}/2\). The positive term in brackets is at least \(3p^{2/3}/4\). The other two terms cost at most \(92p+13248p\le p^{2/3}/4\). This proves (1). The comparison gives explicit realizable prefixes on which a middle copy differs from its agreeing neighbors. Their contribution to second moment survives their low physical probability.

## What full-prefix transfer can compute

For the *exact homogeneous* active chart, the posterior odds of phase one in an unfinished block with \(s\) ones in \(l\) writes are \(((1-b)/b)^{2s-l}\). After the prefix \(10\), the next copy is fair. After \(00\), its one probability is \(b+(1-2b)b^2/[b^2+(1-b)^2]\). Both prefixes end in zero. Computing the full physical chart needs to sum the nonhomogeneous selectors and the ternary ring as well.

At the sufficiently strong fixed constants of the strip regeneration theorem, every pinned prefix partition admits a deterministic relative approximation. Restrict the alphabet in each source slice to words satisfying its pins. Its positive transfer entries retain the same fixed lower and upper bounds on the surviving rows and columns. The backward messages, refresh minorization, component weights, and minority bound relative to each pinned empty chart therefore have the same uniform estimates. An entirely pinned slice has a singleton alphabet. Count both positive chart gases to relative error \(O(1/k)\), including the exponentially small majority correction, or enumerate the bounded small instances. Normalizing their summed estimates for the next chunk makes each emitted probability at least \(1-O(1/k)\) times its true physical conditional. Over at most \(24k\) chunks this gives constant likelihood ratio and bounded moment. The computations take polynomial time for \(g=O(\log k)\). [Strip partition estimates and their parameter choices](regeneration-blocks-for-physical-cycle-sampling.md)

For a check at the original strengths, pin every copy on an increasing initial run to zero. In the active homogeneous path the two-state vertex transition on that run has disagreement probability \(d\) with odds
\[
             \frac d{1-d}=\left(\frac{b}{1-b}\right)^{24}
                          =\left(\frac{2\lambda}{1+\lambda^2}\right)^{24}.
\]
Both row sums are constant and the unpinned suffix has a constant backward message by spin symmetry. Any common refresh minorization has probability \(\varepsilon\le2d\le2(2\lambda)^{24}\), by summing the coordinatewise row minima. The cited construction requires \(z=(1-\varepsilon)^B/[1-(1-\varepsilon)^B]<1\) for its block length \(B\). Bernoulli's inequality forces \(B>1/[4(2\lambda)^{24}]\). Its host graph joins each block package to at least \(B\) distinct variable-pin selectors reading its unpinned vertex bits, so its degree bound \(D_{\rm host}\ge B\) on arbitrarily long runs.

For example choose the legal \(J=15\), using selector expansion \(h\ge2/5\) and work bound five. On even side lengths the vertical half of the square Margulis graph has boundary equal to the vertex count of the whole graph. The vertical generators preserve the half. The two horizontal shifts \(2j,2j+1\) together take each residue twice across the row indices \(j\), giving the stated boundary. Hence every valid lower expansion bound \(h\le2\). Even side lengths occur at arbitrarily large \(k\) since the selector side is \(\lceil\sqrt{121k+1}\rceil\), which is even for odd square \(k\). The published scalar bound \(q_{\rm sel}=\lambda^{Jh-b_0}\) with work count \(b_0\ge0\) is at least \(\lambda^{30}\). Its condition \(D_{\rm host}^2q_{\rm sel}<1/2\) fails, since \(B^2\lambda^{30}>2^{-52}\lambda^{-18}\). This tests the stated expansion criterion on a legal original parameter choice. A polynomial evaluator using the full emitted history at every original-strength layout remains open.

The checker reconstructs chart chunk probabilities and their posteriors, tests the entropy charge with output-dependent chart posteriors, and verifies the pinned vertex transfers and selector half cuts. [Reproducer](../experiments/pinned_xor_chunk_evaluator.py)

    python3 -B experiments/pinned_xor_chunk_evaluator.py
