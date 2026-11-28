# Energy measurements at infinite temperature hide the protected thermal pair

Consider the bounded-degree, zero-field Ising graph in the protected-edge SAT reduction, with \(m\) original clauses and inverse temperature \(\log 2\) at the decision. Write \(P=b_u b_v\) for its marked product. Subtract the known marked penalty \(d(P)=d_0(1-P)/2\) from the printed energy and call the remainder \(X\). The endpoints have distance \(L=\Omega(\log m)\) in this remaining graph. Under the **uniform spin law**, let \(\mu_+,\mu_-\) be the probability laws of \(X\) conditioned on the two signs of \(P\). On the integer-energy construction,
\[
                  \|\mu_+-\mu_-\|_{\mathrm{TV}}
                          \le \exp[-\Omega((\log m)^2)] .
\]
This holds on every input. The suppression comes from the original private reward bits whose references also participate in the physical expander. An earlier result obtained histogram smoothing with a separate quadratic-size path in the cut-count reduction. [Protected-edge construction](thermal-parity-at-the-exact-interaction-order.md#a-marked-ferromagnetic-edge-with-a-long-isolated-edge-taylor-expansion) · [Path reservoir](a-fixed-cut-shell-for-the-named-pair.md#why-the-unconditional-energy-histogram-loses-the-distinction)

## A real-time bound for small frequencies

Let \(G\) be a field-free Ising graph with pair strengths \(J_e\), maximum degree \(D\) counting multiplicities and \(X=c-\sum_e J_e b_i b_j\). Put \(\lambda=\max_e|\tan(t J_e)|\) and \(s=2 D^2\lambda\). For real \(t\) sufficiently close to zero that the cosines are nonzero and \(s\le1/3\),
\[
     |\mathbb E_0[P\, e^{itX}]|
            \le 2\sum_{j\ge L}s^j .
\]
Here and below \(\mathbb E_0\) denotes the independent fair-spin law. To verify the bound, put \(w_e=-i\tan(tJ_e)\) and expand the normalized trace as \(e^{itc}\prod_e\cos(tJ_e)\) times the sum \(Z_G\) of \(\prod_{e\in F}w_e\) over even edge sets. With \(P\) in the trace the required boundary is \(\{u,v\}\).

For every induced subgraph and site \(x\), one has \(|Z_G/Z_{G-x}-1|\le1/2\). Induct on its site count from the empty graph. A nonempty occupied component \(F\) containing \(x\) has \(j\) edges, all degrees even, and at most \(j+1\) sites. Its contribution uses \(Z_{G-V(F)}\) on the remaining sites. Relative to \(Z_{G-x}\) this factor has modulus at most \(2^j\) by successive vertex deletions in smaller graphs. The number of rooted connected \(j\)-edge sets is at most \(D^{2j}\), since each has a closed walk traversing its doubled edges whose visited edge set recovers it. Summation gives \(\sum_{j\ge1}s^j\le 1/2\). This also proves the denominators are nonzero. In the marked sum the component of \(u\) must contain \(v\), so \(j\ge L\). Dividing by \(Z_G\) now costs at most \(2^{j+1}\) for the remaining partition factor. The stated inequality follows for the marked-to-unmarked ratio. The unmarked physical trace has modulus at most one, giving the same bound for the marked trace itself.

## The native reward leaves suppress the remaining frequencies

In the integer graph take its \(Qm\) selector reward bits. Each leaf occurs in one old two-bit penalty \(s_i b\) with its own private reference \(r\). Given the absolute parent and reference spins, this contribution is identically zero for an inactive gate. For an active gate it takes values zero and one on the two equally likely leaf spins. Other energies are independent of this leaf after fixing its neighbors. Integrating the leaves and taking absolute values removes the exterior phases. Under the original uniform law the activity bits are independent fair coins conditional on all their parent spins, since each uses its own fair reference. The references need not be independent in the Gibbs measure. As neither marked endpoint is a reward leaf,
\[
    |\mathbb E_0[P\,e^{itX}]|
       \le \left(\frac{1+|\cos(t/2)|}{2}\right)^{Qm}.
\]
For \(m^{-1/3}\le |t|\le\pi\) this is at most \(\exp[-\Omega(m^{1/3})]\). Below that cutoff the small-frequency bound is \(O((C m^{-1/3})^L)\) with fixed \(C\). The supremum over the whole fundamental interval satisfies the claimed superpolynomial estimate.

Specifically, \(a_x=\mathbb E_0[P\,\mathbf1_{X=x}]\) is the Fourier coefficient of this marked trace at integer energy \(x\). Both signs of \(P\) have probability \(1/2\), so the desired total variation distance equals \(\sum_x |a_x|\). Each coefficient is bounded by the supremum just proved. The energy range is \(O(m)\) with fixed couplings, so summing over its linearly many levels preserves the estimate. The same argument works on any fixed rational lattice using its full fundamental interval.

## Consequences for measurement and conditioning

Write \(\delta=\|\mu_+-\mu_-\|_{\rm TV}\). In the experiment measuring both exact energy and marked parity on the maximally mixed state, one may replace \(P\) by a fresh fair sign independent of \(X\), and then report \(X+d(P)\) as the full energy. This changes the joint law by \(\delta/2\). The same statement holds for a flat coherent state with measurements diagonal in \((X,P)\), including measuring the energy by phase estimation. Classical postprocessing, arbitrary real-time tests of these commuting quantities and \(k\) independent runs have total statistical error at most \(k\delta/2\). For states storing the square roots of the two conditional energy histograms the trace distance is at most \(\sqrt{2\delta}\), by the classical fidelity bound. Measuring a supplied nonuniform state, inspecting the scalar spectrum for other information, or coherently mixing spin words gives different experiments.

A shell consequence does not depend on the accuracy of any particular phase-estimation implementation. Put \(c(x)=\mathbb E_0[P\mid X=x]\) on occupied levels. Its mean absolute value under the uniform energy law is exactly \(\delta\). Thus \(\Pr_0(|c(X)|\ge a)\le\delta/a\). At the decision temperature, reweighting by \(e^{-\beta X}\) yields a marked mean of magnitude at least a fixed \(b>0\) on both answers, by inverting the exact add-edge formula in the reduction. This reweighting preserves \(c(x)\) within each level. Consequently the set \(\{|c|\ge b/2\}\) has probability at least \(b/(2-b)\) in that Gibbs energy law. Any acceptance rule using only \(X\) that attains conditional marked mean of magnitude \(a\) from uniform input accepts with probability at most \(\delta/a\), since \(|\mathbb E_0[P\,h(X)]|\le\delta\) for \(0\le h\le1\). This locates the missing resource in a direct energy-filter preparation. Producing the thermal sign from the input graph remains open. [Exact histogram controls](../experiments/energy_measurements_of_the_protected_thermal_pair.py)
