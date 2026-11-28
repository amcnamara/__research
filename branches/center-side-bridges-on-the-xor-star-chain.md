# Repairing the centers and bridges of a chain of XOR stars

On the balanced chain of \(k\) three-leaf XOR stars, the placement of the bridge outputs changes the leading clean edit threshold. Put every internal bridge output on the side of its two centers. For polynomial mixtures of independent-across-cut draws, followed by at most \(r\) changes to printed bits, the leading threshold is a computable constant \(\rho\) satisfying
\[
  2(\sqrt2-1)+1/512\ \le\ \rho\ \le\ 1-\frac{3(3-2\sqrt2)}{16}.
\]
The endpoints are approximately \(0.8303802\) and \(0.9678301\). For every fixed \(\epsilon>0\), \(r\le(\rho-\epsilon)k\) forces exponential clean reverse second moment. At \(r=\lceil\rho k+1/2\rceil\), a polynomial mixture has moment at most \(2(r+1)\). The threshold admits finite transport bounds of width \(1/(2m)\) from a segment of \(m\) stars. The simpler rational construction below uses eight components and at most \(31k/32+O(1)\) edits for polynomial cost. The leaf-side placement has leading threshold \(1/2\). Restricting edits to outputs on the center-side placement raises the threshold to \(3/2\). [Source, cut and earlier thresholds](source-edits-on-a-chain-of-xor-stars.md) The lower endpoint uses the incompatibility between two near-optimal center predictions and their parity. [Adjacent-pair bound](adjacent-xor-transport-gap.md)

The clean law \(\mu\) draws the \(4k\) vertex bits independently fairly and sets every printed XOR output correctly. The cut exchanges the roles of the left and right sides halfway down the path. Each component may depend on the entire input and correlate all its bits on each side. The editor sees the whole draw. Write \(C(\mu,Q)=\sum_x\mu(x)^2/Q(x)\), with infinite cost for a missing target atom.

Each positive rate of independent output noise strictly lowers the edit density sufficient for polynomial cost on this cut. Noisy pair and bridge comparisons give a positive lower bound for every error rate below one half. [Thermal chain theorem](noisy-center-side-edits-on-the-xor-star-chain.md)

## A construction using both neighboring bridges

In each half, select alternate interior centers starting with the second position. Let \(s\) be the number selected in the two halves together, so \(s=k/2+O(1)\). Each selected site owns its center and two distinct incident bridge outputs. On that half's center side write one bit \(A_i\) in all three positions, with independent \(A_i\sim\mathrm{Bern}(1/3)\). Set all other tentative centers and bridge outputs to zero, including the between-half bridge on its legal side.

On each leaf side choose fair independent desired centers at all unselected positions and draw all private leaves fairly. For each selected \(i\), draw a tentative leaf prediction \(B_i\) with probability \(1/4\) of one if both neighboring centers are zero, and \(1/2\) otherwise. At every unselected site take \(B_i\) equal to its desired center. Print each private output as its leaf XOR \(B_i\). All these draws are independent across the cut. Conditional on the unselected centers, the separate tentative picks on each side are independent across selected positions.

At a selected site with two zero neighbors, take the desired center to be \(Z_i=A_i\lor B_i\). Its probability of zero is \((2/3)(3/4)=1/2\). At every other selected site take \(Z_i=B_i\). Thus the entire desired center vector is uniform, independently of the leaves. Repairing its word costs the number of incorrect initial centers, bridge outputs and private outputs. If that cost exceeds \(r\), emit the initial word. A clean initial word already has \(A_i=B_i=Z_i\) at each selected site and has the desired centers everywhere else, so every failure emits an unclean word.

In the two-zero case the relevant three center-side bits and three private outputs cost \(3{\bf1}_{A_i\ne B_i}\) in all. Its mean is \(5/4\). In each other neighbor context the three center-side predictions each cost \(1/2\) on average and the private outputs are correct. All uncovered centers and bridges have fair desired values. The mean edit count before capping is therefore
\[
      M=k-\tfrac12-\tfrac{s}{16}.
\]
Alternatively take both eligible Bernoulli biases to be \(1-1/\sqrt2\), with that same bias for \(A_i\) throughout. The eligible cost becomes \(3(\sqrt2-1)\), and \(M=k-1/2-3s(3-2\sqrt2)/8\). Both constructions preserve the full clean word law before capping.

Mix uniformly over the eight translations that add a period-three binary mask to the centers. Translate private outputs by their center mask and bridge outputs by the XOR of their endpoint masks. These translations preserve printed distances and each component's product structure. Conditional on a desired word, each local mean uses at most three consecutive centers. They have all eight patterns across the translations. Each single-center or adjacent-pair term also receives a uniform translation. Thus the conditional mean averaged over the menu is \(M\) for *every* clean word. At \(r=\lceil M\rceil\) integer Markov gives success at least \(1/(r+1)\) pointwise and \(C\le r+1\). At \(r\ge M+2\sqrt{k}\) one translation has conditional mean at most \(M\). Given the desired centers, its selected-site costs are independent in \([0,3]\) and the remaining cost is fixed. Their variance is at most \(9s/4\le9k/8\). Chebyshev gives success above \(1/2\) in that translation, hence \(C\le16\). The rational version generates a draw in linear time. Convolving the conditional cost distributions evaluates each clean atom in polynomial time.

## A finite formula for the leading threshold

For one segment of \(m\) stars write \(\partial z\) for its \(m-1\) adjacent parities and \(d\) for Hamming distance. On the center side retain only the tentative centers \(a\) and bridge outputs \(b\). On the leaf side retain the three words \(v_j\) of recovered centers, each obtained by taking leaf XOR private output. For a desired center word \(z\) define
\[
 f_m((a,b),v,z)=d(a,z)+d(b,\partial z)+\sum_{j=1}^3 d(v_j,z).
\]
Each wrong recovery requires a distinct change at its leaf or its private output. The displayed cost is attainable by retaining all leaves. Let \(v_m\) denote the minimum expected \(f_m\) over all joint laws of \((U,V,Z)\) with \(U=(a,b)\) independent of \(V=(v_1,v_2,v_3)\) and \(Z\) exactly uniform. The coupling of \(Z\) to the two inputs is unrestricted. The feasible set is compact. One may restrict \(V\) to three copies of one word by replacing each coordinate of its three predictions with the conditional modal bit of \(Z\) given \(V\). This preserves independence and weakly reduces mean cost.

Restricting a longer experiment to two subsegments, or concatenating two independent optimizers with a fresh fair bridging guess, gives
\[
   v_m+v_l\le v_{m+l}\le v_m+v_l+\tfrac12,\qquad
   \frac{v_m}{m}\le \rho=\lim_{l\to\infty}\frac{v_l}{l}
             =\sup_l\frac{v_l}{l}\le\frac{v_m+1/2}{m}.
\]
For the limit, tile long intervals by segments of fixed length \(m\), bounding their final remainder by a constant depending on \(m\). The lower inequality gives the supremum formula and the upper one gives the stated error. To compute a finite \(v_m\) to arbitrary accuracy, grid the two input probability simplices and solve the ordinary transport problem from each product to the uniform target. Rounding each input law to denominator \(N\) changes their product in total variation by at most \((2^{2m-1}+2^m)/N\) using the modal reduction. A maximal coupling changes mean cost by at most \(5m\) times that error. This formula gives certified accuracy without assuming an efficient large-\(m\) optimization.

For the upper bound at the threshold, use optimal transports on the two halves, independent fair leaves, and one independent fair guess for the between-half bridge. Generate each desired half from its conditional transport given its two tentative words. The uncapped mean is at most \(\rho k+1/2\). At the stated integer cap the unconditional probability of success is at least \(p=1/(r+1)\). Translating by a uniform \(k\)-bit center mask gives mean success at least \(p\) conditional on each desired center word. A polynomial fixed list of translations suffices. For a fixed word the success \(X\in[0,1]\) in one random translation satisfies \(\mathbb E e^{-X}\le\exp(-(1-e^{-1})p)\) by convexity. With \(L=\lceil8(k+1)/p\rceil\) independent translations, the chance that their average falls below \(p/2\) is at most \(e^{-(1/2-e^{-1})Lp}<2^{-k}\). Take a union bound over all center words. The independent leaves have the same success probability. Some list therefore gives \(Q(x)\ge (p/2)\mu(x)\) at every clean word. This existence result permits size-dependent transport tables.

## Why arbitrary within-side dependence obeys the same rate

For one edited component let \(h=\sum_x\sqrt{\mu(x)Q(x)}\). When \(h>0\), tilt its output to probability \(\sqrt{\mu Q}/h\) and keep its conditional experiment given the output. Under this tilted law the divergence of the full desired centers from uniform plus the mutual information of the two original sides is at most \(d_0=-2\log h\). This follows by adding the output divergence from \(\mu\) and the tilted-experiment divergence from the original experiment, then projecting each one. The edited output under the tilt is always clean. All logarithms below are natural. [Affinity tilt and conditional information argument](sparse-repair-xor-expander.md#the-independent-label-problem)

Partition each half into consecutive blocks of size \(m\) and one possible shorter block. Given the current transcript, if any local input pair has mutual information above \(\eta>0\), reveal both of its local words. Choose the first eligible block deterministically. The mutual-information chain rule charges at least \(\eta\) in expected remaining side information per reveal, since the two revealed words are functions of opposite sides. The expected count is at most \(d_0/\eta\). The prefix-free transcript \(T\) has entropy at most \(5m(\log 2)d_0/\eta\), using a fixed \(5m\)-bit encoding per reveal. At stopping, every block's local pair has conditional mutual information at most \(\eta\). The sum of the blocks' conditional target divergences from their respective uniform words, averaged over the transcript, is at most \(d_0+H(T)\) by the entropy chain rule.

In a block of size \(b\le m\), condition on a transcript. Couple its input pair to the product of its two marginals, and independently given the old triple couple its target to uniform. The two replacement marginals now meet the defining constraints of \(v_b\). Pinsker's inequality and \(0\le f_b\le5b\) show that the old expected cost is at least
\[
      v_b-5b\big(\sqrt{\eta/2}+\sqrt{D_b/2}\big),
\]
where \(D_b\) is this transcript's target divergence. Ignoring between-block edges, summing, and using Cauchy–Schwarz gives
\[
 r\ \ge\ \rho k-\tfrac12(k/m+2)
      -5k\sqrt{\eta/2}
      -5\sqrt{km\,d_0(1+5m(\log2)/\eta)/2}.
\]
Here \(v_b\ge\rho b-1/2\) even for the shorter blocks. For \(r\le(\rho-\epsilon)k\), take \(m\) sufficiently large and then \(\eta\) sufficiently small, both fixed in \(k\). This gives \(d_0\ge c_\epsilon k\) for all large \(k\). Subadditivity of the square root bounds the affinity of a mixture of \(R\) components by \(\sqrt R\max h\). Hölder gives \(C\ge h_{\rm mix}^{-2}\), proving the exponential converse for polynomial \(R\).

## Two disjoint families of printed predictions

Dedicate one private leaf per star to the center and one additional leaf to each internal bridge incident to that center. The center test compares \(a_i\) with its dedicated recovery. For an internal bridge compare \(b_i\) with the XOR of its two endpoint recoveries from the dedicated leaves. All tests use disjoint printed bits. Every wrong decoded bit relative to its desired value costs at least one change on its own side. The desired values in the \(m\) center tests are individually fair, as are those in the \(m-1\) bridge tests. For independent input bits and a fair desired bit the minimum expected number of mismatches is \(c=\sqrt2-1\). Thus \(v_m\ge(2m-1)c\). The eight-component uncapped construction on a single growing segment gives the displayed upper bound on \(\rho\), because any one component is already an admissible transport before capping. [Scalar matched-bit optimum](sparse-repair-xor-expander.md#the-independent-label-problem)

There is also a quantitative consequence for the full original physical ring. Apply the reveal argument under the same tilt to individual pairs of decoded input bits across the whole cut. Now \(H(T)\le2(\log2)d_0/\eta\). The \(k\) desired centers form a uniform target word and the \(k-2\) internal parities form a second uniform target word, since each half's difference map is onto. Each family's conditional marginal entropy deficits sum to at most \(d_0+H(T)\). Put \(M'=2k-2\). Replacing the input pair and desired bit as before changes the mismatch cost by at most two for either replacement. Summing the scalar bound gives
\[
 r\ \ge\ M'c-M'\sqrt{2\eta}
       -2\sqrt{M'd_0(1+2(\log2)/\eta)}.
\]
At \(\eta=2^{-15}\) and \(d_0\le k/2^{32}\), each error is at most \(k/64\). Since \(c>2/5\), the right side exceeds \(3k/4\) for \(k\ge64\). The physical source marginal dominates \(\mu/[4(1+u)^{69(4k-1)}]\) at the original strengths with \(u\le2^{-95}\). Projection of arbitrary completions and the clean affinity bound therefore give, for \(r\le3k/4\) and \(k\ge64\),
\[
                C_{\rm physical}\ \ge\ \frac{\exp(k/2^{33})}{16R}.
\]
The constructive upper bounds above concern clean sampling. [Physical domination on the star chain](source-edits-on-a-chain-of-xor-stars.md#output-only-edits-and-the-choice-of-side-for-bridge-outputs)

The checker verified 133,152 disjoint-read bounds, 289 rational single-star transports, 5,952 conditional printed draws and 5,952 entries in the two-side product laws. It evaluated every desired center word in five gauge fixtures. With 1,024 stars the rational construction has mean \(7933/8\) and cap 992. The exact numerical value of \(\rho\) and the optimal sublinear window remain open. [Exact checker](../experiments/center_side_star_repairs.py)

    python3 -B experiments/center_side_star_repairs.py
