# Edge-dependent independent bonds on joined equality expanders

Consider the two joined Margulis equality expanders at the original fixed compiler strengths, with \(n=2L^2\) source spins, \(8\mid L\), and \(0<t=2\lambda/(1+\lambda^2)\le2^{-95}\). In a proposal component start at either global solution, close edge \(e\) independently with probability \(\sigma_e\), then give each retained component a fair independent spin. The entire vector \((\sigma_e)\) may depend on the clauses. Allow the passive source product as another component and any completion to the other physical variables.

There are constants \(\kappa(t)>0\) and \(c_0=(31/32)^2/(1+\sqrt2)^2\) such that a mixture with weights \(w_j\) has full physical second moment
\[
        C(\pi,Q_{\rm full})\ \ge\
        \frac{c_0\exp(\kappa(t)n)}{(\sum_j\sqrt{w_j})^2}
\]
for all sufficiently large \(L\). In particular every polynomial number of components gives exponential cost. Even if the mixture weights depend on every clause, each component must fix its bond probabilities before its independent draws. [Physical source family](sampler-counterexamples.md#one-color-sweep-misses-opposite-phases-in-two-connected-regions) · [Common-probability result](retuned-cluster-bonds-on-joined-expanders.md)

## Four star products and four pair odds

Use a commuting square with corners \(u,H_0u,H_0H_1u,H_1u\), where \(H_j(x,y)=(x+2y+j,y)\). Choose an unmatched square such that each corner has eight distinct neighbors and no edge joins two of those neighbors. Its four central edges are simple. The opposite corner \(w=H_0H_1u\) is distinct from \(u\) and all its neighbors. The bounded affine collision count applies at each of these four corners because they are bijective functions of the start. All but \(O(L)\) starts per region have the required local geometry before removing matching endpoints. Those endpoints exclude at most \(4L^2/64\) starts per region. Thus at least \(n/2\) square starts remain for large \(L\). [Torus geometry and collision proof](retuned-cluster-bonds-on-joined-expanders.md#the-local-graphs-in-the-printed-family)

For an isolated star centered at \(x\) in this square, prescribe zero on its neighbors and one on every vertex outside the star adjacent to it. All edges leaving the star then disagree under either value at \(x\). Put \(z_e=\sigma_e/(2-\sigma_e)\). The conditional odds of a one at \(x\) are
\[
                         K_x=\prod_{e\ni x} z_e .
\]
Indeed each agreeing leaf edge adds a factor \(1-\sigma_e/2\) to the one-color probability of the smaller tree, whereas flipping \(x\) forces every incident edge to close.

For an adjacent pair \(x,y\), take the patch \(G\) consisting of those vertices and their fourteen external neighbors, again prescribing zeros on those neighbors and ones on the adjacent outside shell. Reveal whether \(x,y\) are aligned. Let \(O_{xy}\) be the odds of \(11\) versus \(00\) when aligned. If \(G'\) deletes the fourteen disagreement edges, then
\[
        O_{xy}=\left(\prod_{e\in\partial\{x,y\}}z_e\right)
               \frac{\mathbb E2^{-\ell(G'_A)}}{\mathbb E2^{-\ell(G_A)}} .
\]
Here \(\ell\) denotes cycle rank, and the expectations have independent edge retentions \(1-z_e\). To derive the formula, in the one-color factor \(\mathbb E2^{-K(A)}\) replace \(K(A)\) by the number of vertices minus \(|A|\) plus \(\ell(A)\). After extracting \(2^{-|V|}\), an agreeing edge contributes the factor \(\sigma_e+2(1-\sigma_e)=2-\sigma_e\). Its reweighted retention probability is \(2(1-\sigma_e)/(2-\sigma_e)=1-z_e\). The common exterior cancels as all edges leaving the patch disagree. There are at most 64 internal edges. The ratio of expectations is therefore at most \(2^{64}\). In particular
\[
                  O_{xy}\, z_{xy}^{\,2}\le 2^{64}K_x K_y .
\]
The identity for \(O_{xy}\) is meaningful even at zero or one edge probabilities whenever the exterior has positive proposal probability. If a forced open edge crosses the prescribed shell, that shell never occurs in the component. [Bond expansion](retuned-cluster-bonds-on-joined-expanders.md#conditional-odds-under-the-common-tuning)

In a second star test at \(u\), add its opposite square corner \(w\) to the first patch and prescribe zero there as well. Prescribe one on all adjacent vertices outside the enlarged patch. With \(u=1\) the agreeing graph is a forest: the eight neighbors have no edges among themselves, \(w\) joins some of them by simple edges, and \(u\) is isolated. With \(u=0\) the agreeing graph contains the square whenever all four of its edges are retained. Thus the new odds \(K'_u\) satisfy
\[
        K'_u\ \ge\ \frac{K_u}{1-\frac12\prod_{e\in\square}(1-z_e)} .
\]

For every choice of the edge probabilities, at least one of the following occurs.

- An isolated star has \(K_x<(5/7)t^8\) or \(K_x>(7/5)t^8\).
- An isolated adjacent pair has \(O_{xy}<t^{14}/2\).
- The enlarged star has \(K'_u>(7/5)t^8\).

To prove the last case when the first two fail, use the pair upper bound on each side. Since \(K_x,K_y\le(7/5)t^8<2t^8\), \(z_{xy}^2\le2^{67}t^2\). All four \(z_e\) on the square are at most \(2^{34}t\). The product \(\prod(1-z_e)\) is at least \(1-4\cdot2^{34}t>48/49\). The new odds are therefore greater than \((5/7)t^8/(1-24/49)=(7/5)t^8\). This finite incompatibility permits compensating increases and decreases of individual edge probabilities.

## From component-specific tests to the full physical moment

Let \(P\) be the source law conditional on the active selector majority. At either star exterior the physical odds are within \(g_1=(101/100)^{27}(396/379)\) of \(t^8\) as a multiplicative factor. The physical aligned-pair odds are within \(g_2=(101/100)^{51}(396/364)\) of \(t^{14}\). The same source pin and incident gate counts apply when adding \(w\) because it is fixed and nonadjacent to \(u\). These uniform conditional bounds include all other source values and the physical bridges. The active-majority mass is at least \(31/32\). [Pin, gate and bridge estimates](retuned-cluster-bonds-on-joined-expanders.md#the-physical-comparison-at-the-same-exterior)

The following table gives probability bounds, after converting from odds. Each row gives a test with different accepting and rejecting sides of its threshold. A high star includes the enlarged star.

| Failed local test | Physical probability bound | Count threshold | Component probability bound |
|---|---:|---:|---:|
| Low star | \(\ge(29/40)t^8\) | \((23/32)t^8\) | \(\le(5/7)t^8\) |
| High star | \(\le(11/8)t^8\) | \((69/50)t^8\) | \(\ge(139/100)t^8\) |
| Low aligned pair | \(\ge(27/50)t^{14}\) | \((13/25)t^{14}\) | \(\le t^{14}/2\) |

For example, the first physical bound uses \(1/(g_1+t^8)>29/40\), and the pair bound uses \(1/(g_2+t^{14})>27/50\). A high star's component bound uses \((7/5)/(1+7t^8/5)>139/100\). In each row both probabilities are separated from the threshold by at least \(t^{14}/512\). The passive product satisfies the high-star component bound since its one probability is \(\lambda/(1+\lambda)\).

All prescribed sites for a test are within graph distance four of the square start. Greedily pack starts at distance at least nine. With \(B=1+9\sum_{i=0}^{7}8^i\), each choice removes at most \(B\) candidates, so the packing has at least \(n/(2B)\) elements. For a given component assign one failed test to every packed square, with deterministic ties, and select a most frequent table row. At least \(n/(8B)\) disjoint test patches follow this row, with a designated star or pair in each. The selections can depend on the component.

A patch is eligible when its prescribed exterior occurs and, for a pair, when its centers are aligned. The all-zero centers and their prescribed exterior use at most 160 vertices. In the physical active-majority source law either value of any vertex has full conditional probability at least \(t^9/3\) by the arbitrary-neighborhood one-bit odds estimate. Hence each specified local pattern has probability at least \(\beta=(t^9/3)^{160}\) given any earlier disjoint patch records. With \(M\ge n/(8B)\) selected tests, the target probability of fewer than \(\beta M/2\) eligible patches is at most \(e^{-\beta M/8}\). [Uniform physical conditional odds](interior-defects-after-a-joined-cluster-sweep.md#a-physical-conditional-odds-estimate)

Define \(E_j\) for this component to require at least \(\beta M/2\) eligible patches and the empirical defect rate on the physical side of the table threshold. For pairs, expose alignment along with the exterior while keeping eligible orientations hidden. The complete conditional bounds survive averaging over unrevealed orientations, so an ordinary exponential-moment bound for bounded successive indicators gives
\[
 P(E_j^c)\le 2e^{-\kappa n},\qquad Q_j(E_j)\le e^{-\kappa n},\qquad
 \kappa=\frac{\beta t^{28}}{8\cdot512^2 B}.
\]
Specifically Hoeffding's tail bound is \(\exp[-2N(t^{14}/512)^2]\) with \(N\ge\beta n/(16B)\) eligible patches. A zero-probability proposal record contributes zero. For the passive component use the high-star row on any fixed packed group.

For \(R\) components, their intersection \(E=\bigcap_j E_j\) satisfies \(P(E)\ge1-2R e^{-\kappa n}\) and \(Q_X(E)\le e^{-\kappa n}\). This directly gives exponential full cost for every subexponential \(R\). The stated weight-sensitive bound follows also from \(H(P,Q_j)\le\sqrt{P(E_j^c)}+\sqrt{Q_j(E_j)}\), square-root subadditivity under mixing, and \(C(P,Q_X)H(P,Q_X)^2\ge1\). The physical source marginal dominates \((31/32)P\) pointwise. Projection can only decrease the full second moment.

With an unrestricted menu, sample a full \(q=2\) random-cluster bond word as the label, force its retained and closed edges with probabilities zero and one, and recolor. This gives the exact *active* spin law. The exponential-menu control accounts for the scope of the mixture bound and its physical moment is a separate question. [Bond identity and exact active sampling](omitted-cycle-rank-and-exact-active-sampling.md)

The exact checker finds 14,264 eligible squares on five tori, including 11,944 at side 128. It evaluates 135 inhomogeneous patch odds, including compensated star products, deterministic choices and all four possible failures (counting the enlarged star separately). On the tested unicyclic enlargement it verifies the exact odds for every bond vector. The sixteen active spin atoms of the deterministic-label FK control and all physical margins pass as rational identities or inequalities. [Reproducer](../experiments/edge_specific_cluster_squares.py)
