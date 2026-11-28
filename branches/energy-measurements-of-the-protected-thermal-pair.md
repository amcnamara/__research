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

## Weak walls, two known ground words and the full expander overlay

Choose the permitted weak ferromagnetic wall strength \(\varepsilon=1/q\) for a sufficiently large fixed **odd** integer \(q\). The same histogram theorem holds on the protected family with its two public ground words, and on the simultaneous variant with a linear energy cost for Hamming distance to those words. These use the original selector rewards and the additive weak expander interactions of the reduction. The even-order parity-block lift inherits the joint histogram as well, since every base word has the same number of fillings. [Construction and ground-state scopes](thermal-parity-at-the-exact-interaction-order.md#supplying-the-entire-ground-ensemble-and-two-tractable-temperature-ranges)

First retain just the weak penalties on existing pair edges. A selector reward leaf is adjacent to its absolute selector parent \(p\) and private reference \(r\), with one wall on each incident edge. If \(p=-r\), the old reward gate is active and the two walls together cost \(\varepsilon\) for either leaf orientation. The absolute difference of the two leaf energies is 1. If \(p=r\), the gate is inactive and the difference becomes \(2\varepsilon\). Other terms at the parent or reference have no effect on either difference. The same integration as above yields
\[
 |\mathbb E_0[P e^{itX}]|
 \le \left(\frac{|\cos(t/2)|+|\cos(t/q)|}{2}\right)^{Qm}.
\]
The energy lattice is \(q^{-1}\mathbb Z\). On the fundamental interval \([-\pi q,\pi q]\) the two absolute cosines simultaneously reach one only at zero, since \(q\) and 2 are coprime. The base in the display is \(1-\Omega(t^2)\) near zero and bounded away from one off any fixed neighborhood there. This supplies the required \(\exp[-\Omega(m^{1/3})]\) bound outside \(|t|<m^{-1/3}\).

For the further overlay on \(s^2=O(m)\) base sites use its printed degree-eight Margulis multigraph. All but \(O(s)\) vertices have eight distinct nonself neighbors. Indeed the horizontal offsets are \(\pm2j,\pm(2j+1)\) and the vertical offsets are \(\pm2i,\pm(2i+1)\). A coincidence or a zero within either list requires one of finitely many one-coordinate congruences with nonzero coefficient of magnitude at most four, each of which has at most four solutions modulo \(s\) (ignoring finitely small \(s\)). Horizontal and vertical nonzero offsets cannot coincide. Since \(Qm\) grows linearly, \(\Omega(m)\) selector reward leaves lie at such regular sites for any labeling.

For each such leaf form its closed overlay star together with its old parent and reference. The sets have bounded size. Each site occurs in boundedly many of them, since the overlay has degree eight, each parent owns at most \(Q\) of these leaves and each reference is private. Greedy selection gives \(\Omega(m)\) disjoint sets, ensuring both that the selected leaves are nonadjacent and that their local environments are independent under the fair input law. For each selected leaf both of the following environments have probability at least \(2^{-10}\). Require four positive and four negative overlay neighbors and either prescribe \(p=r\) or prescribe \(p=-r\). The eight neighbors are distinct, and at most two of them coincide with the prescribed parent and reference, leaving enough free signs for balance. There are at most ten environment spins. Balanced overlay neighbors add the same weak energy in either leaf orientation, preserving the two old energy differences. This argument counts an overlay edge as an additional term when it shares endpoints with a pre-existing wall, as in the additive construction.

Condition on the other spins, integrate the chosen leaves, take absolute values and average over their disjoint environments. With \(K=\Omega(m)\) chosen leaves this gives
\[
 |\mathbb E_0[P e^{itX}]|\le
 \left(1-2^{-10}\big[1-|\cos(t/2)|\big]
         -2^{-10}\big[1-|\cos(t/q)|\big]\right)^K .
\]
The same lattice argument proves the frequency estimate. This applies when the marked selector and reference are chosen at logarithmic distance after the overlay is in place. Subtract their entire direct marked penalty in defining \(X\). All other strengthening and overlay terms remain. The two-word ground ensemble and the Hamming margin describe the full marked Hamiltonian as proved in the linked construction.
