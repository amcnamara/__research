# Fair pivots from shared random and quantum sources on the compact SAT image

**Theorem, November 29, 2026 UTC.** Use the actual compact distinct-contact SAT reduction at \(\eta=2^{-25}\), with \(s\) ordinary clauses, \(P=s/30\) pivots and maximum original exterior-component row count \(w=O_\eta(\sqrt{\log(s+3)})\). A sampler may read the full signed print, output one **marginally fair** bit at each pivot, then optimize every exterior and microscopic variable. The following upper bounds on its strict passage probability hold on every nontrivial reduced input, including perfect YES.

| Source of the pivot vector | Upper bound |
| --- | --- |
| Arbitrary functions of independent random sources, each source read by at most 630 pivots | \(\exp(-4\cdot10^{-10}s)\) |
| Independent bipartite quantum sources, one local observer per pivot, arbitrary joint measurements at each observer | \(\exp(-0.00025958s)\) |
| The same quantum network followed by \(P/20\) informed pivot edits | \(\exp(-0.00000958s)\) |
| Depth at most five of disjoint two-qubit gates per layer, product input, one measured output wire per pivot | \(\exp(-2.2\cdot10^{-7}s)\) |
| Depth at most seven, even with \(0.004P\) subsequent informed edits | \(\exp[-\Omega_\eta(s/\log(s+3))]\) |

In the classical case a local read count as large as 9,450 is allowed by a second estimate below. Its tail depends separately on how many original components use one source. Thus a single pivot may consume arbitrarily many independently initialized registers, and its value can be determined once other pivots are known. Earlier adaptive-noise bounds assumed a conditional probability floor at each write. Here the single-site condition is only on the output marginal of each eligible proposal. A shared choice between different eligible sources or arbitrary selection from \(T\) attempts costs at most the union bound over the attempts. If individual branches are biased and only their mixture is fair, the shared selector is itself a resource in this theorem. [Earlier conditional-noise model](enumerating-every-exterior-component-in-the-balanced-sat-reduction.md) · [Product priors and actual grouped budgets](sharing-a-verifier-loss-budget-across-compact-exterior-components.md)

## A whole-word estimate with dependent outputs

For an exterior word \(y\) its demanded rows have both exterior literals false. Write \(\tau_C\) for the minimum number of demanded rows of component \(C\), \(m_C,n_C\) for its row and exterior-site counts, \(\tau=\sum_C\tau_C\) and \(n_E=\sum_Cn_C\). The original signed estimates give
\[
    (1/4-18\eta)s\le\tau\le s/4,\qquad n_E\le40\eta s .
\]
Write \(f_C(z)\) for the true optimum at raw pivots \(z\), \(F(z)=\sum_C f_C(z)\). Distinct contacts within each \(C\) and at most fifteen occurrences of either sign at any pivot hold exactly. [Original compact clauses and estimates](choosing-compatible-local-words-on-the-complete-balanced-printer.md)

For nonnegative one-output functions suppose the law satisfies
\[
   \mathbb E\prod_v g_v(Z_v)\le \prod_v(\mathbb E\,g_v(Z_v)^K)^{1/K}.       \tag{1}
\]
Classically this holds by Finner's generalized Hölder inequality if each independent seed is used at most \(K\) times. One can also prove it by ordinary Hölder in one source at a time, including a constant factor of one for unused capacity. Renou et al., Theorem 2, gives (1) with \(K=2\) for independent **bipartite** quantum sources, arbitrary graph, private state preparation and a joint local measurement at each node. Choose their fractional independent weight \(1/2\) at every node. Local settings and the association of nodes to pivots may depend on the printed instance. The network measurement has no communication or additional shared common cause. The classical read-family large-deviation theorem uses the same product-space structure. The closest earlier project application used hidden literal-sign symmetry to price trial rules on a different physical family. [Finner, Annals of Probability (1992)](https://doi.org/10.1214/aop/1176989534) · [Gavinsky, Lovett, Saks and Srinivasan, Random Structures & Algorithms (2015)](https://doi.org/10.1002/rsa.20532) · [Renou et al., Theorem 2 (2019)](https://arxiv.org/abs/1901.08287) · [Earlier connected sampler comparisons](sampler-counterexamples.md)

Choose any \(\tau\) demanded rows at fixed \(y\). Pivot \(v\) contributes \(X_v\in\{u_v,v_v\}\) according to its two signed multiplicities in this choice. The total squared range is at most \(15\tau\), because \((u-v)^2\le15(u+v)\). For a marginal floor parameter \(\lambda\le1/2\), put \(H_\lambda=\sum_v(\lambda-\min(\Pr(Z_v=0),\Pr(Z_v=1)))_+\). The mean total is at least \(\lambda\tau-15H_\lambda\). In (1) take \(g_v=\exp[-t(X_v-\mathbb E X_v)]\) and apply the scalar bounded-variable exponential moment estimate. The logarithm of the resulting product is at most \(Kt^2(15\tau)/8\). Optimizing \(t\) and taking the union over exterior words gives
\[
   \Pr(F\le D)\le
   \exp\!\left[n_E\ln2-
         \frac{2(\lambda\tau-15H_\lambda-D)_+^2}{15K\tau}\right].          \tag{2}
\]
A pivot edit saves at most 15 even after exact completion. For \(\gamma P\) informed edits take \(D=(3/32+\gamma/2)s\). At fair bits (2) gives the first three table entries. If each quantum observer produces a private group of at most \(b\) pivot bits, apply (1) at observers to the sum of their local contributions. Cauchy–Schwarz inflates the total squared range by at most \(b\), so the same formula holds with effective \(K=2b\). In particular, 315 outputs per observer still give exponential failure at the fixed precision.

## Original components give a stronger local test

On each component suppose (1) holds on its pivot names with parameter \(K_C\). Let \(r\) be an exponent for (1) on the **component costs** \(f_C\) as single real-valued variables. For independent classical sources take \(K_C\) to be the maximum number of distinct pivots in \(C\) reading one source, and \(r\) the maximum number of distinct components meeting its output pivots. A global read bound \(K\) gives \(r\le30K\), irrespective of the number of inputs feeding a single pivot.

At fixed local exterior word choose \(\tau_C\) demanded rows. These belong to **distinct** pivots. The mean active count is at least \(\lambda\tau_C-h_C\), where \(h_C\) may charge all below-floor signed row deficits in the component, with \(\sum_C h_C\le15H_\lambda\). The squared ranges now sum to \(\tau_C\). For \(t>0\), bound \(\exp(-t f_C)\) by the sum over \(2^{n_C}\) exterior words of the exponentials of their negative selected active counts. Apply (1), take logarithms and use Jensen. Minimizing the resulting bound on \(-\mathbb E f_C\) over \(t\) gives
\[
   \mathbb E f_C\ge \lambda\tau_C-h_C
                   -\sqrt{K_C\tau_C n_C\ln2/2}.
\]
It also holds at \(\tau_C=0\). With \(\bar K=\sum_C K_C n_C/n_E\), summation gives
\[
 \frac{\mathbb EF}{s}\ge\lambda(1/4-18\eta)-15H_\lambda/s
                                 -\sqrt{5\eta\bar K\ln2}.                 \tag{3}
\]
At fair bits the right side exceeds \(3/32\) by more than \(0.000090\) at \(\bar K=9400\), or \(0.0000077\) at 9450. A source can reach many pivots globally and only one in each component. At \(\bar K=1\) the margin exceeds \(0.03092\).

Every \(f_C\) takes values in \([0,m_C/4]\), since a fair choice of exterior bits loses at most one quarter of the active rows in expectation. If the right side of (3) exceeds \(3/32+\gamma/2\) by \(a>0\), use (1) at component level and the same exponential moment bound to get
\[
 \Pr(\text{strict passage after }\gamma P\text{ edits})
       \le \exp[-32a^2s^2/(r\sum_C m_C^2)]
       \le \exp[-32a^2s/(rw)].                                         \tag{4}
\]
In particular for a fixed positive margin even \(rw=o(s/\log s)\) rules out polynomially many attempts. The loss in (4) is evaluated on one assignment to every shared pivot. Equations (3) and (4) use separate facts about within-component dependence and across-component concentration.

## Local quantum circuits

Measure one designated wire per pivot after \(d\ge1\) layers of disjoint one- or two-site unitary gates, starting from a product state. Additional product ancillas and local output measurements are allowed. Group the registers just after the first layer into independent states, one per first-layer gate or idle register. The backward cone of a measured pivot meets at most \(2^{d-1}\) such blocks, and each first-layer block can influence at most \(2^d\) outputs. Join two measured wires if their backward supports meet a common block. A color class of disjoint supports has a joint product measurement law. Hölder across color classes proves (1) with any proper color count, since functions multiply independently within each class. Greedy coloring uses
\[
                       K_d=1+2^{d-1}(2^d-1)
\]
colors. Apply (2) at \(K_5=497\). For local means use \(K_C\le K_7=8129\), giving a fair excess greater than \(0.00227\) in (3). For (4) color components whose pivot cones meet a common first-layer block. Each component touches at most \(w2^{d-1}\) such blocks and each block reaches at most \(30\cdot2^d\) components. Taking \(r=1+w2^{d-1}(30\cdot2^d-1)\) proves the depth-seven bound, including the \(0.004P\) edit allowance. Independence follows from disjoint product supports for the full readout of a color class. Entanglement within a first-layer pair is included. Global classical feedforward that changes many output pivots must be counted separately. At any fixed depth or fixed classical read budget, sufficiently smaller **fixed** compiler error also gives the obstruction, since the last error in (3) tends to zero.

On reduced YES, the full Gibbs target at \(t=2^{-256}\) has probability at least \(1-2^{1-8s}\) on the native passing event, on both printers. Minimizing over all exterior and microscopic bits at fixed decoded pivots gives \(F\). Each bound \(p\) above therefore gives full importance second moment at least \((1-2^{1-8s})^2/(Tp)\) for arbitrary selection among \(T\) eligible attempts and arbitrary remaining conditional completion. A general quantum verifier-word constructor remains open. The finite controls check 259 product-moment inequalities with nonlinear overlapping private sources, the rational constants, and 125 moment inequalities in a triangle of three independent Bell pairs. The joint local measurement in that example gives signed pair mean \(16/25\) and signed triple mean \(27/125\). [Literal and quantum contraction checker](../experiments/check_correlated_fair_pivot_bounds.py)
