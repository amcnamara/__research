# Full physical sampling at a consistent XOR expander cut

On the printed Margulis XOR source, observe every edge output and leave every parent unknown. Suppose the observed outputs agree with some parent assignment. At **every original fixed choice of the compiler strengths** and every private-edge order, the conditional law of all named Boolean variables and all microscopic colors has an exact expected-polynomial-bit-time sampler. The unnormalized observed mass, the probability of the observations, and the probability of any completed atom or full parent word admit deterministic relative approximation in time polynomial in the printed length and inverse precision.

For \(n\) parent vertices, rejection from the exact unobserved law requires at least \(2^n e^{-n/256}/3\) draws in expectation. Every proposal with an independent product law on the parents has full relative second moment at least \(2^{n+1} e^{-n/128}/9\), including arbitrary biases computed from all the observations and arbitrary physical completion. The exact sampler has relative second moment one. These conclusions concern the connected, single-output-per-edge body. The parent law with the original SAT checks present remains a separate question. [Printed source and free-output sampler](sampling-the-printed-xor-expander-at-original-strengths.md)

A retained expander also allows a positive fraction of the outputs to remain free. A spectral certificate on just the observed edges suffices. [Partial observations and microscopic completion](physical-xor-sampling-with-an-extensive-set-of-free-outputs.md)

## Recovering the two active assignments

Let \(G\) have \(n=s^2\) parent vertices and \(m\le4n\) edges. The four forward generator lists omit loops and retain all other occurrences, including parallel edges. Take \(s\ge2\). There are \(n+m\) source bits and \(4m\) source clauses. The compiler has \(n+5m\le N\le64m\le256n\) selector sites and \(M\) private pairs. For one observed output \(o_e\) on parents \(u,v\), the signed gate table has the form \(h_u\oplus h_v\oplus c_e\). Its guard rows and tails determine the parent identifiers, the output name, and \(c_e\) after an arbitrary relabeling. Propagating \(g_u\oplus g_v=o_e\oplus c_e\) along a tree and testing every remaining occurrence yields the two assignments \(g,\bar g\). Fix the one with its first decoded bit zero as \(g\). [Gate parser and reconstruction](sampling-the-printed-xor-expander-at-original-strengths.md#recovering-the-two-homogeneous-input-laws)

Write \(\lambda=(2559/2560)^a\le2^{-96}\), \(t=2\lambda/(1+\lambda^2)\). At a homogeneous active selector, summing the four private gate bits of an observed packet gives \(A=(1+\lambda)^3(1+\lambda^2)\) when the observed parity is correct, and \(At\) when it is wrong, in common true-letter units. Three tails are automatically true. The other contributes \(1+\lambda^2\) or \(2\lambda\). At a homogeneous passive selector the packet gives \(A\lambda^{o_e}\) for every parent pair. The parent pins cost \(\lambda\) per one-bit in the passive sector and always hold in the active sector. Each reward gives \(1+\lambda\) passively or \(2\) actively. The isolated neutral probe has equal total at either setting.

Use three reference assignments. The passive reference has all parents zero. The two active references have parents \(g,\bar g\). Let \(E_0,E_1,E_2\) be their homogeneous closed-spacer masses, including the sums of all allowed internal words in each group and omitting one common physical scale. Then
\[
 E_1=E_2=E,\qquad E_0/E=\big[(1+\lambda)/2\big]^N \lambda^{\sum_e o_e}\le1 .
\]
For a set \(D\) of parents reversed from a reference, the ratio of homogeneous group products is \(p_0(D)=\lambda^{|D|}\) passively and \(p_1(D)=p_2(D)=t^{|\partial_G D|}\) actively.

The looped degree-eight graph has normalized nonconstant spectral radius at most \(5\sqrt2/8\). Deleting loops leaves all cuts and the graph Laplacian unchanged. The centered indicator gives \(|\partial_G D|\ge (8-5\sqrt2)|D|(1-|D|/n)>(2/5)|D|\) for \(0<|D|\le n/2\). Hence each active parent contributes an envelope \(r=2^{-38}\), since \(t\le2^{-95}\). The implementation can verify the sufficient strict Laplacian gap \(4/5\) directly from the decoded multigraph. On constants \(5L_G-4I+4\mathbf1\mathbf1^\top\) has eigenvalue \(4n-4\), and on their orthogonal complement it has eigenvalues \(5\mu-4\). Its leading minors are tested by fraction-free symmetric elimination. Integer entries and minors have polynomial bit length. [Formalized Margulis spectral bound, theorem mgg_numerical_radius](https://isa-afp.org/browser_info/current/AFP/Expander_Graphs/Expander_Graphs_MGG.html)

## Local contributions of changed parents, selectors and spacers

For chart \(i\) let \(b=0\) passively and \(b=1\) actively, and write \(h\) for its reference reversed on \(D\). A set \(S\) reverses selectors from \(b\), giving \(\tau\). A set \(T\) opens microscopic spacers. Integrating the right endpoint gives the physical scale \(\Gamma=[(W^{K+1}-1)/(3W)]^M\) and a factor \(1+\theta f_j\) for each spacer, where \(W=1024,\ \theta=3/(W^{K+1}-1)<\kappa/W,\ \kappa=3/(W^K-1)\), and \(0\le f_j\le1\). The marked factor uses both incident left colors and the control of its outgoing private pair. This includes the printed shift. Write \(Z_l(\tau,h)\) for the isolated group mass including its fixed output. Dividing a fixed marked coefficient by \(\Gamma E_i\) gives exactly
\[
 p_i(D)\,\theta^{|T|}
 \prod_l \frac{Z_l(\tau,h)}{Z_l(b,h)}
 \ \mathbb E_{\tau,h}\prod_{j\in T} f_j .
 \tag{1}
\]
The expectation samples the isolated group words and pair colors independently across groups. The group ratio uses the **changed** parents in both its numerator and denominator. Therefore the homogenized parent cut factor is charged exactly once. [Right-color identity and group tables](obtaining-the-physical-parents-on-the-printed-xor-path.md)

Let the zone of a group consist of its selector sites and the spacers touching its letters. Form a clique on each such zone. Add one vertex for every parent, joined to every object in the zones of the groups reading that parent. Join parents that share a source edge. Given an occupied set of these three kinds of vertices, take its connected components. Every changed selector and marked spacer touching a group lies in one component. Every changed parent read by this group belongs to that same component when the group has a physical mark. A group with no physical mark has group ratio one and no color expectation. Unchanged parents are fixed at the chart reference. Also, two changed parents sharing a source edge always lie in the same component, so the cut size is additive over the parent sets from distinct components. These facts factor (1) over components even at a dispersed order.

Define a component's activity by its value of (1) with the other objects absent. Give it activity zero if it contains more than \(N/2\) changed selectors, or actively more than \(n/2\) changed parents. For any surviving component and every fixed compatible parent and work word, changing its selectors costs \(J|\partial S|\) equality violations and recovers at most \(5|S|\) work violations. The original selector expansion assumption gives \(J|\partial S|-5|S|\ge |S|\). The neutral probe cancels in the isolated total. Summing preserves this pointwise bound. Thus the component activity is at most
\[
       \lambda^{|S|}\theta^{|T|}\rho_i^{|D|},
       \qquad \rho_0=\lambda,\quad \rho_1=\rho_2=r .
 \tag{2}
\]

A physical object has at most 13 selectors and \(\max(84a,(32J+44)a+2)\) spacers in its closed physical neighborhood. It reads at most four parents through its incident groups. A parent incident to \(d\le8\) output packets sees at most \(5d+1\le41\) selectors, \((42d+2)a\le338a\) spacers and \(d+1\le9\) parents including itself. Every individual repetition has been counted. For selector square side \(q\ge7\), the \(4q^2-4q\) nonloop equality occurrences and \((1+\kappa)^{D_0}\le1.01\), \(D_0\ge M/N\), imply \(aJ\kappa\le7/4800\). Therefore the total rate in every closed neighborhood is at most
\[
  9\,2^{-38}+41\,2^{-96}+
  \left(338+\frac2{96}\right)\frac{7}{4800W}<\frac1{2048}.
\]
Here \(a>96,\ J\ge1\). The physical neighborhood estimate follows by inspecting the group or groups at a given selector or spacer. Parent incidences add only new parent vertices to these physical neighborhoods. [Detailed physical incidence counts](sampling-the-printed-xor-expander-at-original-strengths.md#the-neighborhood-bound)

## Full normalization and exact generation

Within a chart, sum the compatible collections of components with their local caps. Assign a global selector tie to the passive chart. For active parents use the \(g\) chart on ties and the nearer reference elsewhere. Every physical parent and selector word then appears exactly once with its canonical chart and all its spacer subsets. Canonical words satisfy every component cap. A discarded collection must have at least \(N/2\) selector flips or actively at least \(n/2\) parent flips. The unrestricted product of the envelopes obeys
\[
 \log \mathcal B
 = \log\big[(1+\lambda)^N(1+\theta)^M(1+r)^n\big]
 \le N\lambda+M\theta+nr < n/256 .
 \tag{3}
\]
Indeed the spacer assumption and Bernoulli's inequality yield \(M\kappa\le .01N\). Use \(N\le256n\) and \(\theta<\kappa/W\). Summing (2) on the discarded sets bounds their total in units of the empty chart by \(\mathcal B(2^N\lambda^{N/2}+2^n r^{n/2})<2^{-n}\). The empty collection has weight one, so the same bound controls the discarded fraction among all collections satisfying the local caps.

Use the weighted insertion-ratio recursion on each gas. An activity of support size \(k\) requires at most \(2|T|\le2k\) specified left colors and 16 allowed gate words per observed output group. The parents are fixed by the component's membership. Thus \(9^k\operatorname{poly}(L)\) operations suffice for printed length \(L\). For a birth proposal, thin by \(p_i(D)/\rho_i^{|D|}\), then by the isolated group ratio divided by \(\lambda^{|S|}\). Draw touched groups and their needed left colors and test each \(f_j\). This yields activity divided by the product of all its object rates, using expected polynomial bit time even for a large component. All weights in these operations are rational. A dyadic rate at least \(t^{2/5}\) and at most \(2^{-38}\) is obtained from \(k=\lfloor\log_2(1/t)\rfloor\) as \(2^{-\lfloor2k/5\rfloor}\). The existing recursion and exact birth/deletion coupling apply because the rate sum is below \(1/8\), the unweighted degree is fixed by the compiler constants, and the displayed small- and large-component evaluations meet their cost conditions. [Weighted recursion and exact coupling](physical-xor-tables-with-the-parents-supplied.md#deterministic-relative-evaluation)

For relative precision \(\epsilon>4\,2^{-n}\) approximate the three gas sums with individual relative error at most \(\epsilon/4\), multiply by \(\Gamma E_i\), sum, and account for the \(2^{-n}\) discarded fraction in the lower bound. At finer precision the \(2^{O(n)}\) compatible Boolean words can be enumerated with a three-state matrix trace for each. This is polynomial in \(1/\epsilon\). Dividing the observed mass by the existing unobserved scorer gives the cut probability. A specified full parent word likewise has a computable observed mass by the known-parent conditional. A completed atom has its integer local weight directly. Using relative precisions \(\epsilon/4\) in the quotients gives the claimed relative scores. [Unobserved scorer](sampling-the-printed-xor-expander-at-original-strengths.md) · [Known-parent conditional](physical-xor-tables-with-the-parents-supplied.md)

For an exact chart choice let \(Z_i\) denote its gas partition. Delete one host vertex at a time and write \(p_{ij}\) for its exact vacancy probability at deletion \(j\). Then \(\prod_j p_{ij}=1/Z_i\). Coarse insertion-ratio enclosures give rational upper bounds \(U_{ij}\) on \(p_{ij}\) with \(p_{ij}/U_{ij}\) separated from one by an inverse-polynomial gap and within \(1-O(1/H)\) of one, where \(H\) is the sum of the three host sizes. Propose chart \(i\) with weight \(E_i/\prod_jU_{ij}\). For every other chart \(l\), independently test all the scaled vacancy coins with probabilities \(p_{lj}/U_{lj}\), using exact induced-host samples. The accepted chart weights are proportional to \(E_iZ_i\), and the expected number of trials is bounded by a constant. Draw that gas exactly. If either majority rule fails, restart chart choice. By (3) this also takes a bounded expected number of trials. The parents are now fixed by the chosen reference and the occupied parent vertices. The known-parent kernel at the observed outputs fills the selectors, individual gates, rewards, private endpoints and every spacer interior. Its uniform expected-polynomial cost gives the full-law result. [Scaled vacancy coins](physical-xor-tables-with-the-parents-supplied.md#exact-draws-within-one-chart)

## Rejection and independent parent proposals

Each active empty term alone contributes \(\Gamma E\) to its exact parent assignment. Equations (2) and (3) bound the whole observed partition by \(\Gamma(E_0+2E)\mathcal B\). Both \(g\) and \(\bar g\) therefore have conditional probability at least \(e^{-n/256}/3\). For a product proposal \(Q\) on parents,
\[
 \sqrt{Q(g)Q(\bar g)}=\prod_v\sqrt{Q_v(0)Q_v(1)}\le2^{-n}.
\]
Apply Cauchy–Schwarz separately on the two disjoint gauge events under any full completion. Their reciprocal proposal masses sum to at least \(2/\sqrt{Q(g)Q(\bar g)}\). This gives \(C(\pi,Q_{\rm full})\ge2^{n+1} e^{-n/128}/9\), with infinite cost if the proposal misses either event. A shared choice of parent orientation can change the product calculation.

In the free-output body, the homogeneous active term summed over all parents and outputs is \(\Gamma E\,2^n(1+t)^m\). It lower bounds the full free partition. Consequently the probability of any particular consistent cut word is at most \(3e^{n/256}2^{-n}(1+t)^{-m}\), giving the rejection bound.

The reproducer checks 66,064 cuts, 1,056 signed rational weights, 112 marked physical traces, 2,478 printed neighborhoods, 2,272 literal clauses and 300 mixed supports. It checks normalized parent and observation masses on the original one-packet control, and draws complete atoms with directly enumerated parent weights there. A second integer-table control multiplies each true nonprobe letter by \(2^{100}\) to exercise the entire three-chart sampler on a small host satisfying the contraction bound. Exact integer traces check the completed atoms under each control. The original-strength theorem uses the bounds above. [Sampler](../experiments/consistent_xor_expander_cut.py) · [Reproducer](../experiments/check_consistent_xor_expander_cut.py)

    python3 -B experiments/check_consistent_xor_expander_cut.py
