# The information cost of correlated bonds on joined expanders

On the two joined Margulis expanders at the original fixed strengths, a single fair cluster recoloring needs order \(n/B\) nats of bond dependence or shared seed entropy to achieve full physical relative second moment at most \(B\). Here \(n\) counts source spins and \(1\le B\le \exp(c_t n)\) for a positive strength-dependent constant \(c_t\) and sufficiently large \(n\). For the homogeneous active spin target the order \(n/B\) is attainable throughout this range.

Fix the input. With probability \(1-a\) draw the exact passive source product. On the bond branch of probability \(a\), draw a discrete seed \(J\) with conditional weights \(w_j\). Given \(j\), draw a retained edge set from an arbitrary joint bond law \(\nu_j\) and independently give each of its connected components a fair spin. Allow any conditional completion to the physical configuration. Write \(\nu_j^\otimes\) for the product of the one-edge marginals of \(\nu_j\). Using natural logarithms, set
\[
 S=a H(J),\qquad T=a\sum_j w_j D(\nu_j\Vert\nu_j^\otimes).
\]
Both costs are zero if the bond branch is unused. The divergence in the summand is the total correlation of the retained edge indicators. For a finite vector it equals the sum of the marginal entropies minus the joint entropy. The entropy of the branch choice is free. [Watanabe, 1960](https://bitsavers.org/pdf/ibm/IBM_Journal_of_Research_and_Development/041/ibmrd0401H.pdf)

**Theorem.** Let \(\epsilon=2e^{-\kappa(t)n}\) from the edge-specific star and square tests, and put \(L=\log(1/\epsilon)\). For \(L\ge16\) in the range of that theorem and \(1\le B\le e^{L/4}\),
\[
             C(\pi,Q_{\rm full})\le B
             \quad\Longrightarrow\quad S+T\ \ge\ \frac{L}{16B}.
\]
In particular, one may first average over an arbitrary internal randomization, including a continuous collection of edge tunings. For the resulting joint mask law \(\nu\) on the bond branch, \(aD(\nu\Vert\nu^\otimes)\ge L/(16B)\). With conditionally independent bonds, the theorem gives the same bound on \(aH(J)\). There is also a sequential interpretation. If at most \(d_j\) edges at seed \(j\) can depend on earlier edges in a fixed draw order, then \(D(\nu_j\Vert\nu_j^\otimes)\le d_j\log2\) because the entropy chain rule charges at most one bit of mutual information at each such edge.

## A finite intersection of source events

Let \(P\) be the physical source law conditional on the active selector majority. The physical source marginal satisfies \(\pi_X\ge(31/32)P\) pointwise. For each product bond profile \(\nu_j^\otimes\) the four-star and enlarged-star construction supplies a source event \(D_j\) with \(P(D_j^c)\le\epsilon\) and recolored product probability at most \(\epsilon\). The passive product has its own such event \(D_0^{\rm pas}\). The constants are uniform, including for deterministic bonds. [Edge-specific tests and probability estimates](edge-specific-bonds-on-joined-expanders.md#from-component-specific-tests-to-the-full-physical-moment)

Keep the indices \(I=\{j:w_j\ge e^{-L/2}\}\). There are at most \(e^{L/2}\) of them. Set \(E=D_0^{\rm pas}\cap\bigcap_{j\in I}D_j\). Thus \(P(E)\ge1-2e^{-L/2}\), so \(\pi_X(E)\ge1/2\). Cauchy–Schwarz on the full configurations above \(E\) gives \(Q_X(E)\ge1/(4B)\).

If \(a\sum_{j\notin I}w_j\ge1/(8B)\), each such seed has self-information greater than \(L/2\) and \(S\ge L/(16B)\). Otherwise consider draws in \(E\) that used either the passive branch or a seed in \(I\). Their proposal mass is \(u\ge1/(8B)\). Compare with a reference generator that keeps the seed law, branch probability, passive product and coloring rule, and replaces each \(\nu_j\) by \(\nu_j^\otimes\). The joint event has reference mass \(v\le\epsilon\). By the chain rule before recoloring and data processing through the observable, \(T\) is at least the binary divergence \(d(u\Vert v)\). Using \((1-u)\log(1-u)\ge-u\) gives
\[
 T\ge d(u\Vert v)\ge u\big(\log(u/\epsilon)-1\big)
 \ge \frac{1}{8B}\left(\frac{3L}{4}-\log8-1\right)
 \ge \frac{L}{16B}.
\]
The bound also holds if the reference event has mass zero, by the support convention for divergence. This argument keeps the \(1/B\) factor when \(B\) grows faster than \(n\).

## Sharp order for the homogeneous active law

The same source-event estimates hold for the exact homogeneous active Ising target \(P_{\rm act}\). Its singleton odds at both exteriors are exactly \(t^8\), its aligned-pair odds are \(t^{14}\), and either spin at a site of degree at most nine has conditional probability at least \(t^9/(1+t^9)\). These bounds satisfy the physical-side thresholds and eligibility estimate in the edge-specific proof. One can therefore use \(P_{\rm act}\) directly in the intersection argument with domination factor one.

For the upper bound let \(F\) be the exact two-state random-cluster bond law whose fair recoloring gives \(P_{\rm act}\). Let \(U\) be uniform on all \(2^m\) bond masks, where \(m=|E(G)|=O(n)\). With \(\theta=1/B\), use the bond law \(\nu=(1-\theta)U+\theta F\). Its spin law dominates \(\theta P_{\rm act}\), giving \(C(P_{\rm act},Q_X)\le B\). The product of the marginals minimizes divergence to a product law because \(D(\nu\Vert U)=D(\nu\Vert\nu^\otimes)+D(\nu^\otimes\Vert U)\). Convexity in the first argument now gives
\[
        D(\nu\Vert\nu^\otimes)\le D(\nu\Vert U)
        \le \theta D(F\Vert U)\le \frac{m\log2}{B}.
\]
This realizes the order bound with a constant seed. It also gives \(D(F\Vert F^\otimes)=\Theta(n)\) on this graph family at fixed strength by taking \(B=1\). [Exact bond and spin identity](omitted-cycle-rank-and-exact-active-sampling.md#the-omitted-dimension-bounds-rejection)

Alternatively, let the seed choose the uniform branch or name the entire random-cluster mask on the branch of weight \(\theta\). The bonds are independent conditional on that seed, including on a deterministic mask. The entropy is at most \(h(\theta)+\theta m\log2=O(n/B)\) since the binary entropy satisfies \(h(\theta)\le\theta(1+\log(1/\theta))\) and \(\log B=O(n)\). These upper bounds are distributional constructions using the exact active bond law. For the full physical target this argument establishes a necessary information cost. [Exact finite controls](../experiments/correlated_bond_information.py)

The checker verifies both active upper constructions on 24 rational mixtures, including 704 bond atoms and 448 spin atoms. Twelve separate finite-alphabet examples exercise the two cases of the information lower bound with certified rational bounds on logarithms. The joined-expander separation itself comes from the uniform source-event theorem above. [Reproducer](../experiments/correlated_bond_information.py)
