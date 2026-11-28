# Interior defects after one collective sweep on joined equality expanders

Use the fixed-strength positive spin ring from two \(m\)-vertex Margulis equality expanders joined by a matching of \(m/64\) edges. Write \(n=2m\), let \(\lambda\le2^{-96}\) be the body penalty, and put \(t=2\lambda/(1+\lambda^2)\). A proposal may mix in any proportions the exact passive source product, with one-bit odds \(\lambda\), and one ordinary Swendsen–Wang sweep at active odds \(t\) started from either global satisfying word. Its completion on all other physical variables is arbitrary. For all sufficiently large \(n\),
\[
                  C(\pi,Q_{\rm full})\ \ge\ \frac{\exp(nt^8/3200)}{36}.
\]
All parameters of the ring stay at the original fixed strengths. The exponent is positive at each such strength. The earlier opposite-region word and parity checkerboard each have small projected contribution when both proposal weights are constant. The event below observes local defects in regions where the neighbors of a vertex agree. [Source, bond law and earlier tests](sampler-counterexamples.md#one-cluster-sweep-on-the-two-joined-expanders)

## A physical conditional odds estimate

Condition the physical law on the active selector majority, an event of probability at least \(31/32\) on this satisfiable family, and let \(P\) be its source marginal. Fix the other source bits arbitrarily. For a vertex \(v\) of degree \(d\), counting parallel edges, let \(\tau\) be the ratio of the active Ising weights for two candidate values at \(v\), with the second value in the numerator. Their conditional odds under \(P\) are between \(2\tau/3\) and \(3\tau/2\).

To see this, first require the selector of the source pin at \(v\) and the selectors of the two padded clauses on every incident edge to be active. Call this event \(G_v\). At fixed nonselector Boolean values the probability that a specified selector belongs to the minority, conditional on the active majority, is at most \(\zeta/(1-\Delta^2\zeta)\le1/(99\Delta^2)\). The connected-minority-component comparison holds at every choice of the nonselectors, so it still holds conditional on a complete source word. The selector expander has maximum degree \(\Delta\ge2\). Since \(d\le9\), a union bound gives
\[
             P_{\rm joint}(G_v\mid X=x)\ge1-19/396 .
\]
Here \(P_{\rm joint}\) is the full law conditioned on the same majority. [Minority-component bound at fixed nonselectors](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

At fixed selectors in \(G_v\), keep the remote Boolean values fixed and sum over the private gate bits of the \(2d\) incident clauses. In the isolated model each pair of clauses yields a constant on agreement and that constant times \(t\) on disagreement. The active source pin contributes the same weight for both bits. Hence the odds after this sum are exactly \(\tau\). Across all local gate choices and both center values, at most \((10d+1)a\) private controls can vary, where \(a\) is the number of private edges per body clause. Each source clause uses five body clauses. The positive integrated bridge factor therefore varies by a ratio at most \(\rho^{2(10d+1)a}\). [Paired gate weights](sampler-counterexamples.md#a-connected-source-with-two-concentrated-phases) · [Local bridge comparison](interior-selector-marginal.md#is-bridge-controlled-edges-on-a-single-positive-ring)

The specified compiler has \(\rho^{D_0}\le1.01\) and \(D_0\ge6a\). For the latter, singleton selector cuts give degree at least the expansion constant \(h\). The \(2J\) equality clauses per selector edge alone require at least \(aJhN\) private edges on \(N\) selectors. The total is bounded by \(D_0N\) and \(Jh\ge B+1=6\) in the compiler. Thus the bridge ratio is at most \(1.01^{31}\). Summing over remote choices in \(G_v\) preserves the two ratio bounds. Restoring the exceptional selector configurations costs at most a further factor \(396/377\) in either direction because the good-event lower bound holds at **both** center values. The rational inequality \(1.01^{31}(396/377)<3/2\) proves the physical odds estimate.

When all neighbors of \(v\) have one common spin, call the opposite center value a defect and set \(\tau_v=t^{d}\). On this family \(4\le d\le9\). The physical conditional defect probability lies between \(5\tau_v/8\) and \(3\tau_v/2\), since \(2\tau_v/(3+2\tau_v)\ge5\tau_v/8\) at \(\tau_v\le1/10\).

## Conditional defect rates of the proposals

For a prescribed word \(x\), the one-sweep law is \(Q_{\rm sw}(x)=t^{E(x)}F(G_x)\), where \(E(x)\) counts disagreement edges, \(G_x\) consists of the agreeing edges, and \(F(G)=\mathbb E[2^{-K}]\) under independent bond retention \(1-t\) with \(K\) connected components. At a defect with monochromatic neighbors, \(v\) is isolated in \(G_x\). Correcting the defect adds its \(d\) edges to the agreeing graph. For every fixed set of remote bonds, opening any one of these edges merges at least two clusters. All \(d\) stay closed with probability \(t^d\). Hence \(F\) increases by at least a factor \(2-t^d\), and the conditional defect odds are at most \(\tau_v/(2-\tau_v)\). The conditional defect probability is at most \(\tau_v/2\). This includes parallel edges and either initial orientation. [One-sweep bond identity](sampler-counterexamples.md#one-cluster-sweep-on-the-two-joined-expanders)

The passive product gives defect probability at least \(\lambda/(1+\lambda)\ge3\tau_v\) for either neighbor spin. Here \(\tau_v\le(2\lambda)^4\) and \(\lambda\le2^{-96}\). Each of these one-bit probability bounds persists if only a subset of the exterior source bits is fixed, provided the neighbor configuration in question is known. This follows by averaging over the other bits.

## An event observable on the source word

Remove the \(n/64\) endpoints of the joining matching from the set of possible centers. Each remaining vertex has degree at most eight, so the induced multigraph has a greedy proper coloring in at most nine colors. Within a color class, the spins of all neighbors of its centers are exterior to the class, including any matched neighbors. After observing this exterior, retain the centers whose neighbors are monochromatic. Let \(g\) be their number, \(S=\sum_v\tau_v\) over these centers, and \(Z\) their number of defects. The set of centers, the values that count as defects, and \(S\) are all determined by the exterior. Define \(D\) to be the event that at least one class has
\[
                    g\ge n/10,\qquad 9S/16\le Z\le 2S .
\]

In a class with \(g\ge n/10\), we have \(S\ge nt^8/10\). Reveal its retained centers successively. At each step the physical conditional chance of a defect is between \(5\tau_v/8\) and \(3\tau_v/2\), the sweep chance is at most \(\tau_v/2\), and the passive chance is at least \(3\tau_v\). The exponential moment of the sum is bounded in the corresponding direction by multiplying the one-step Bernoulli bounds. The usual multiplicative Chernoff estimates apply with the sum of the individual bounds as mean, allowing different degrees within a class. In units of \(S\), the upper-tail exponent for the sweep at \(9S/16\) is at least \(1/272\). The two physical tails outside the interval have exponents at least \(1/320\) and \(1/14\). The lower-tail exponent for the passive product at \(2S\) is at least \(1/6\). These use \(\mu\delta^2/(2+\delta)\) for the upper tail and \(\mu\delta^2/2\) for the lower tail.

It remains to show that \(P\) typically has a large class of eligible centers. The active-majority numerator at any source word is bounded above by its homogeneous active weight times the uniform selector and bridge overhead. Its phase denominator contains the homogeneous active all-zero word. Consequently
\[
 P(E(X)>n/32)\le R^{16n}2^n t^{n/32}\le 2^{-n/2},\qquad R=40501/40000 .
\]
The last inequality uses \(R^{16}<2\) and \(95/32-2>1/2\). Every vertex whose neighbors are nonmonochromatic is incident to at least one disagreeing edge. On the complementary low-cut event at least \(n-n/64-2E(X)\ge59n/64\) unmatched vertices have monochromatic neighbors. Some color has \(g\ge59n/576>n/10\). [Active weight and phase normalization](sampler-counterexamples.md#the-mixed-word-in-the-full-physical-law)

Put \(\varepsilon=\exp(-nt^8/3200)\). A union bound over the nine classes gives
\[
 P(D)\ge1-2^{-n/2}-18\varepsilon,\qquad
 Q_{\rm sw}(D)\le9\varepsilon,\qquad Q_{\rm passive}(D)\le9\varepsilon.
\]
Thus the full physical source marginal has \(\pi_X(D)\ge(31/32)P(D)\ge1/2\) for all sufficiently large \(n\). Any mixture of the two components has \(Q_X(D)\le9\varepsilon\) for \(\varepsilon=\exp(-nt^8/3200)\). Applying Cauchy–Schwarz to this single projected event proves the claimed full second-moment lower bound. Repeated sweeps, different bond odds, and source-dependent choices between spins have different conditional laws.

The checker tests 1,536 exact one-sweep conditional odds, including parallel bonds. A finite selector-cycle control checks all sixteen orientations and neighbor patterns of a two-edge star after summing the actual padded clause gates and rewards. It checks 512 fixed-gate minority bounds with a synthetic joint bridge multiplier of span at most \(65/64\). It also verifies the coloring and coverage on 72 words of the indexed Margulis family and the analytic constants by exact arithmetic. The physical theorem uses the compiler's bridge ratio on every ring ordering. [Reproducer](../experiments/joined_cluster_passive_interior.py)
