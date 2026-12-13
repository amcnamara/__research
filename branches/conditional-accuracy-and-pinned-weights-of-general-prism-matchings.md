# Conditional accuracy and pinned weights of general prism matchings

Independent test of [the general perfect matching reader](signed-two-use-prism-ports-as-general-perfect-matchings.md), 5447bbec and 15804486, family 947. Grant the parent's external unweighted counting premise (Liu–Meng, Theorem 1.1, arXiv:2610.26803v1) and its 860ec28b implementation for the growing sampler. The tests below use exact small vertex deletions and explicitly controlled multiplicative perturbations. They do not exercise the large mixing schedule.

## What is counted under a pin?

On a binary wire with offset \(s\), pinning the named value \(y\) requires the first edge exactly when \(y\oplus s=1\). In a simple graph forbid an edge by deletion, or require it by removing its two endpoints after checking all required edges are disjoint and permitted. This gives a bijection between extensions and residual perfect matchings. It applies also to a first endpoint of the wrong polarity and when two wires join the same pair of services. The implementation keeps distinct first edges even then. It counts a repeated multiplicity factor once for every active detour. Uniform choices from the original filling lists cancel those factors exactly. Independent free roots contribute a sum over their two products, and a nullary list contributes its length. These scalars must multiply the shore count before selecting a shore.

The [checker](../experiments/check_conditional_weights_of_signed_prism_matching_ports.py) uses the following ten-bit system, with \(t=0,1\):
\[
 E(a,b,c),\quad E(a\oplus t,b,d),\quad E(1-c,e,f),\quad d+g\le1,\qquad
 e\oplus g\oplus h\oplus i\oplus j=1 .
\]
Here \(E\) means exactly one. Value one at \(g\) has \(k\) separate factors two and value zero has factor three. Value zero at \(h\) has factor two, and value one at \(f\) has factor three. Direct enumeration weights every Boolean word and gives masses on every viable prefix and each first impossible prefix. For \(k=0,1,4\) the total counts are \(120,132,300\) and \(114,138,474\) respectively. The unweighted graphs have 68, 74 and 92 vertices. Replacing one copy by 101 adds exactly 600 vertices. For 468 viable and 210 empty prefixes, deleting forced endpoints and forbidden edges independently matches each prefix mass.

As a control replace the final loose-end parity by a clique, padded for the required parity. If \(j\) clique vertices remain after the outgoing choices, the extra weight is \((j-1)!!\), with value one at zero. There are five loose slots counting the binary vacancy. For \(k=1\) this changes the totals from 132 and 138 to 534 and 224, with the same support. The projected TV distances are \(1687/5874\) and \(4085/15456\). Both exceed one quarter. The parent chain of triangles has unique extensions, which is what this comparison needs.

## A square-root accuracy budget

Let \(S\) be the sum of surviving graph orders and \(K=2+\lfloor S/2\rfloor\). In the [alternative count budget](../experiments/conditional_accuracy_for_general_prism_matching_counts.py) give each new feasible minor relative tolerance
\[
 \eta=\frac{\epsilon}{4\lceil\sqrt K\rceil}
\]
and failure probability \(\epsilon/(64(S+1)^2)\), for \(0<\epsilon<1\). Exact support and clipping are unchanged. Repair a failed estimate to the truth the first time it occurs, preserving memoization. At most \(2+S^2/2\) fresh calls occur on a trajectory, so the coupled probability of any change is at most \(\epsilon/32\). This uses fresh conditional accuracy for the next new query. Conditioning the entire tape on successful estimates is unnecessary.

At any decision with true normalized probabilities \(p_i\), relative errors at most \(\eta\) first change the unit vector \(u=(\sqrt{p_i})\) to \(v_i=u_i\sqrt{1+\delta_i}\), with \(\|v-u\|_2\le\eta\). Normalization costs at most another \(\eta\) by the reverse triangle inequality. Hence conditional affinity (sum of square roots of products of corresponding probabilities) is at least \(1-2\eta^2\). This applies also to the total after clipping, since the true ground count belongs to the clipping interval. Compress rejections in the thermal race to a single decision between the cached ground mass and the same true positive-gap partition mass. The distribution of a successful positive-gap proposal within that arm is unchanged.

Compare joint histories which include the repaired oracle responses. In the reference process generate the same auxiliary answers at each identical prefix but decide from exact weights. These auxiliary steps cost no affinity. Pad short histories with deterministic steps. Summing over the next choice multiplies the lower bound on affinity by at least \(1-2\eta^2\), even under adaptive choice of the next minor. At most \(K\) choices incur this loss, counting the accepted arm, the shore and at most \(S/2\) selected pairs. Total squared Euclidean distance of the square-root vectors is at most \(4K\eta^2\). Cauchy–Schwarz on their sum and difference gives TV at most \(2\sqrt K\eta\le\epsilon/2\). Including failures leaves slack. Unranking the filling lists, uniform affine lifting and deterministic observation do not increase TV.

## Why the square root can be necessary

On an even prism of side \(4r\), use the usual three anchor edges and keep the last edge spare. Pair the remaining \(2m\) old edges, \(m=6r-2\). On each pair join corresponding active service digits 5 and 6. Pin each active digit 3 to zero with 15 internal physical pairs on its bundle. The anchors leave one shore. Each service has two remaining choices. The two row vertices are now connected by two wires, one direct and the other of length three, forming one four-cycle. Linear elimination here only pairs the two indicators of each kind and fixes the third. There are \(m\) disjoint cycles, a constant factor \(3^4\), and a uniform lift factor. All direct-edge choices are recoverable from the signed exterior, since the two row fillings are distinct.

Consider the parent's particular vertex-deletion sampler with **adversarial, labelled, relatively accurate** answers. Its first free choice on a cycle is at a row vertex. Choosing the direct edge leaves a forced pair of two detour vertices. Choosing the other edge leaves one row vertex and one detour vertex. These two labelled minors therefore reveal the choice. The minimum-degree rule consumes this pair before starting another cycle. While at least one further cycle remains, return the exact minor count times \(1+\eta\) in the first case and \(1-\eta\) in the second. Return exact values otherwise. These answers are cache consistent and within the count clips, since a minor with \(j\ge1\) further cycles has count \(2^j\) and order \(4j+2\). The last cycle is unbiased. A relabelling-invariant exact counter is outside this adversary.

The first \(l=m-1\) direct choices are now independent Bernoulli bits with parameter \((1+\eta)/2\). Their majority gains \(\Omega(\min(1,\sqrt{l}\eta))\) over one half. Indeed for \(l=2k+1\), differentiating the binomial tail telescopes to \(l\binom{2k}k[p(1-p)]^k\). For \(0\le 2p-1\le1/\sqrt l\) this is at least \(\sqrt l/4\), using \((1-1/l)^k\ge1/2\) and \(\binom{2k}k\ge 4^k/(2\sqrt k)\) for \(k\ge1\). The latter follows by induction because \(((2k+1)/(2k+2))^2\ge k/(k+1)\). Integrate up to the smaller of the given bias and that endpoint. The total ground count is exact in this example. The thermal race retains at least half the mass at ground level and the two arms have disjoint spin supports. Thus this order of accuracy is necessary for a black-box guarantee on the **whole exterior law** with this procedure. No failure is inferred for any particular approximate counter, or for an algorithm that solves the cycles directly.

## Numbered evidence

Run the checker with Python 3. Its two optional arguments are 0 for bare and 1 for decorated. Both use the original side-four prism and frame from the parent. These are the files with SHA-256 prefixes 2306b560 and fa9b3309. In the four-cycle experiment, 420 measured pairs give \(2^{4006}\) lifts per ground spin. At \(\epsilon=1/8\), \(\eta=1/128\), exercising every one of the 16 selection paths gives TV and majority excess \((3\eta-\eta^3)/4=49151/8388608\).

For the original opposite-shore inputs, recover logical checks directly from the disjoint physical masks. Enumerate all old words and all local 12-bit edge energies. The local minimum is \(-5+ab\) at endpoints \(a,b\). Thus an old word \(x\) starts at excess \(n/2-|x|+m_{11}\), where \(m_{11}\) counts its doubly occupied edges. Group even and odd indexed interiors separately by residual excess and their full signed syndrome, then convolve complementary cells. This is independent of the matching conversion. For every probe value that leaves the original floor nonempty, recompile it and compare *each* shore to the deletion count including its factor nine. The two names are 288550 and 295613 on bare, 360663 and 381024 on decorated.

| Physical system | XOR 0 and 1 at the original floor | XOR 0 and 1 at excess one | Lift exponent |
|---|---:|---:|---:|
| Unchanged | 36 and 117 | 2,799 and 7,596 | 3,553 |
| One sign switched | 72 and 0 | 4,788 and 198 | 3,553 |
| Ten-bundle parity | 594 and 396 | 36,684 and 24,831 | 3,520 |

The XOR itself is determined by a spin, so imposing it via the last pair preserves the lift exponent for surviving spins. In the second row, requiring XOR one eliminates both original ground shores. The thermal event remains possible with **198** minimizing logical words one energy unit higher. This is an added physical measurement. It is outside the original nonempty-floor hypothesis. An impossible branch in unranking an existing ground matching really does have weight zero.

Both single-layer files (563,160 and 741,000 clauses) were scored literally. At 335 copies there are 178,676 pivots. The following complete assignments retain every original sign and all pins. The first column of costs uses a compatible witness at excess one followed by a draw on the ten-bundle case with 28 admissibly perturbed count queries. The second uses two seeded draws with the square-root budget on four cycles.

| Print | Rare cell and ten-bundle costs | Four-cycle costs | Registered clauses per word |
|---|---|---|---:|
| Bare | 505,730 and 501,375 | 518,460 and 491,995 | 101,845,320 |
| Decorated | 498,142 and 492,112 | 497,807 and 525,277 | 134,007,000 |

The strict threshold is 502,526.25. These particular costs illustrate why sampling a valid measured exterior does not certify strict passage.
