# Cancelling opposing prices in the measured SAT prism

[The general evaluator reduction](compressing-positive-log-supermodular-weights-by-hamming-distance.md) removes the same bit-length dependence after summing out sites. It applies even when the retained logarithm has genuine terms of arity above two, and does not require a pairwise graph for the remaining weight.

**Result, family 947.** Grant the external November 2026 Liu–Yin preprint [Theorem 1.2(i)](https://arxiv.org/pdf/2611.06657v1#page=4) and [Theorem A.1](https://arxiv.org/pdf/2611.06657v1#page=39). Take the [acquired implication class](bipartite-counts-from-two-occupied-shores-of-a-measured-sat-prism.md) of measured homogeneous numbered prisms. The signed input consists of the original clauses, observed frame, signed disjoint pairs and the two unobserved names. Each old shore must reduce to a priced implication order or be certified empty. At least one survives. Let \(d\) be the sum of the surviving condensed order sizes plus one if both survive. With printed length \(M\) and requested rational TV accuracy \(0<\epsilon<1\), the [sampler](../experiments/cancelling_large_exponents_in_measured_prism_orders.py) has bit cost
\[
  \exp\big(O(d^{1/3}\log^{4/3}(d+2))\big)
  \operatorname{poly}(M,\log(1/\epsilon),\text{accuracy encoding length}).
\]
It returns the original measured exterior including the thermal correction, hence also the pair. There is a polynomial regime through \(d=O(\log^3 M/(\log\log M)^4)\), even for prices with polynomially many bits in \(M\). No order dimension or bounded degree promise is needed. This is a restricted sampler conditional on the stated preprint. The universal sampler and any conclusion from P = BQP remain open.

Liu–Yin take an exact evaluator of a strictly positive log-supermodular weight on \(d\ge2\) bits with evaluation cost \(T\) and bit bound \(B\) on each numerator and denominator. Their sampling exponent is \(O(\min\{d,d^{1/3}\log^{2/3}d\log^{2/3}(d+B)\})\), with polynomial factors in \(d,B,T\), accuracy encoding size and log inverse accuracy. Their relative counter in part (ii) incurs polynomial dependence on inverse relative accuracy. We use only part (i) and its bit implementation. [IE-REWEIGHT](implication-entropy-spin-rings.md) already used the sampling theorem with bounded rejection weights on a different positive spin law. Here the original ideals have hard zeros. The two shore masses, the large exponents and the positive gaps all need treatment.

## One proposal for the two old shores

[Acquisition](weighted-ideals-from-contradictory-occupation-signs-in-the-measured-prism.md) gives, for shore \(i\), a scalar \(C_i\), integer scores \(e_{iv}\), and an order in which selected sites form an ideal. Each selected set \(X\) costs \(C_i2^{\sum_{v\in X}e_{iv}}\) in **number of logical ground fillings**. This includes the local list sizes after the hidden signs are restored.

With one shore use that weight as is. With two, concatenate orders 0 and 1 around a marker \(t\). Impose \(x_{1v}\le t\le x_{0u}\) for all available sites on their respective sides. At zero the second order is empty and at one the first is full. This holds also for orders on no sites, with an empty set of inequalities on that side. Give the marker weight
\[
 \frac{C_1}{C_0}\,2^{-\sum_u e_{0u}} = 2^b \alpha,\qquad
 1\le\alpha<2,\qquad b\in\mathbb Z.
\]
Compute the floor binary logarithm by integer bit lengths and comparison. Retain \(C_0\) outside, use \(b\) as an additional score, and save \(\alpha^t\) for acceptance. Every legal mask \(x\) now represents exactly one active ideal with its correct multiplicity \(C_0 2^{e\cdot x}\alpha^t\). For one shore take \(t=0,\alpha=1\).

## Preserve the optimum before limiting the bit length

We grant [maximum closure by minimum cut](https://publications.polymtl.ca/6083/1/EP-R-75-60_Picard.pdf). Put selected sites on the source side. For a positive score add a source arc of that capacity, and for a negative score add a sink arc of its magnitude. Put \(L=d+3\), let \(P\) sum the positive scores, and give every implication \(x_u\le x_v\) an arc \(u\to v\) of capacity \(P+L\). A legal cut costs \(P-e\cdot x\). The empty choice bounds the minimum by \(P\), so every minimum cut is legal. Compute an integral maximum flow of value \(f\). The optimum score is \(m=P-f\).

The sum \(r(x)\) of residual capacities leaving any cut equals its cost minus \(f\), by flow balance including the reverse arcs. Clip **each residual capacity** to \(L\), obtaining another directed cut function \(h\). Then
\[
 \min\{L,r(x)\}\le h(x)\le r(x).
\]
In particular \(h=0\) at a legal optimum, and \(h\ge L\) on every illegal cut or whenever \(h\ne r\). The new weight \(V(x)=2^{-h(x)}\) is positive and log-supermodular since each directed cut indicator is submodular. Its rational bit bound is at most \(1+(d+2)^2L\). Evaluation can use only the clipped list. Large scores enter polynomial preprocessing and the acceptance test.

The distinction matters already for a chain with lower score \(-H\) and upper score \(H+2\). At \(H\ge8\), limiting the raw magnitudes to five would turn odds four into a tie. After flow, the residual costs of the empty, lower-only and full ideals are \(2,H+2,0\). The clipped costs are \(2,7,0\), and the illegal mask costs five. At \(H=10^6\) the conservative evaluator bound is just 23 bits.

Set \(U(x)=\mathbf1_{\rm legal}\,2^{-r(x)}\). Then \(1\le\sum U\le\sum V\le\sum U+1/8\), since all \(2^d\) changed terms are at most \(2^{-L}\). Draw from the normalized \(V\). Reject illegal words, and for legal ones accept with probability
\[
 \frac{\alpha^t}{2} 2^{h(x)-r(x)}.
\]
Under an exact proposal success is at least \(4/9\). The common scale converting accepted weights to multiplicities is \(2 C_0 2^m\). Undo the signs of the active ideal, and select independently and uniformly from the actual lists. Every individual logical ground has equal chance. This rejection restores even the exponentially small split events. For \(d\le1\) enumerate the masks.

## The reference event for the positive gaps

Write \(G\ge1\) for the unknown number of logical grounds, \(D\) for the known affine fiber size, and \(q=(524643/134217728)^{2N+31}\) for the physical penalty at \(N\) logical spins. Thus \(Dq<1\). Fix one legal **individual** ground \(g_*\) by the empty ideal of any surviving order and the first entry of each list. Given the accepted ground above, choose arms in the ratio \(1:Dq\).

* On the first, return that ground.
* On the second, continue only if that very ground equals \(g_*\). Draw a uniform logical word from the entire affine fiber. Accept it when its gap \(a\) is positive with additional probability \(q^{a-1}\). All other outcomes restart the whole trial.

Conditionally on reaching the arm choice, each ground has output probability \(1/[G(1+Dq)]\) per trial. A specified positive-gap word has probability
\[
 \frac{Dq}{1+Dq}\frac1G\frac1D q^{a-1}
   =\frac{q^a}{G(1+Dq)}.
\]
Testing one known filling, including its private choices, implemented the inverse count. Omitting the event would overweight the positive gaps by \(G\). Each compatible logical word has the same [affine multiplicity](../experiments/named_parities_on_observed_planar_sat_fibers.py). Lift a returned word uniformly and read the two requested addresses. A complete native word for scoring uses the original deterministic private and pivot completion.

The ideal trial succeeds with probability at least \(2/9\). Use a fresh proposal at TV error \(\epsilon/32\) each trial. Couple through the ideal stopping time. Disagreement before that time costs at most \((9/2)\epsilon/32\) by summing the ideal survival probabilities. Let \(k\) be the bit length of \(\lfloor1/\epsilon\rfloor\). After \(8(k+2)\) trials return the anchor on exhaustion, costing at most \((7/9)^{8(k+2)}<\epsilon/4\). All remaining integer draws have polynomial bit lengths. Exact rational choices in the implementation use ordinary rejection with expected constant attempts. For worst-case bit time, take a polynomial upper bound \(J\) on the number of such choices through the cap. Generate a uniform integer below each positive denominator with its ceiling binary logarithm in fair bits, returning zero directly at denominator one. Stop after \(\lceil\log_2(4J/\epsilon)\rceil\) attempts per draw, using the fallback on any failure. Each attempt succeeds with probability at least one half. This adds at most \(\epsilon/4\). The external sampling cost therefore keeps its logarithmic dependence on precision.

## A growing family with cancelling prices

Here is one reason to remove \(B\) from the exponent. [The compiler](../experiments/printing_opposing_prices_in_both_measured_sat_shores.py) uses the [two-shore comparisons](bipartite-counts-from-two-occupied-shores-of-a-measured-sat-prism.md) on the same even prisms. Sources, paths and comparison services are as there, with \(x=1-A\). Use \(B=x_v,A=1-x_u\) for each relation \(u<v\). On a fresh active edge fixing \(A=1-x\) gives two choices at one and one choice at zero. A second \(A\) socket continues this test along a path. A negative exponent uses separate edges with \(B=x\), each doubling at zero. All such edges have \(B'=C'\) on the opposite half. Both inactive contacts agree automatically at the default \(x=0\). Add a special edge with \(B=C\) on graph and no lock on calibration, giving the latter a factor three. Extend the source paths as needed to leave \(j\) free calibration bits. With \(u\) untouched edges the two masses are
\[
 3^u\,2^{\sum_v(-e_v)_+}\sum_{I\ \rm ideal}2^{\sum_{v\in I}e_v},
 \qquad 3^u\,3\cdot 2^j.
\]
In particular the marker can need its nondyadic adjustment. When several independent calibration source bits have only their zero \(C\) condition, their two choices each enter the scalar. The remaining joined path contributes at most one order site.

Take any bipartite graph \(X\) with \(r-3\) vertices per side, \(r\ge4\). Add three universal vertices on each side to obtain \(Y\) with \(r\) per side. Write \(Z(X)\) for the number of independent sets. The three-layer order \(P\) has layers \(U,V,W\) of size \(r\), with \(U_i<V_j\) iff \(i\ne j\) and \(V_i<W_j\) along \(Y\). Then
\[
 |\mathcal I(P)|=Z(X)+14\cdot2^{r-3}+2^r+r-1 .
\]
In \(Y\), using any new vertex forces the opposite side empty, giving the second term. Ideals of \(V,W\) alone count \(Z(Y)\) by complementing one side. Adding \(U\) gives \(2^r-1\) additional choices at empty \(V\), and one extra choice at each singleton \(V\), since no \(W\) is then possible. At least two selected sites of \(V\) force all of \(U\).

Replace every site \(i\) of \(P\) by a chain \(a_i<b_i\) with scores \((-H,H)\). Install \(b_i<a_j\) for every original cover, optionally also the other three implied comparisons between the pairs. An empty or full pair contributes \(2^H\) with the scalar restored. A split contributes one. After dividing both shores by \(3^u2^{3rH}\), the mass on graph lies between \(|\mathcal I(P)|\) and \(|\mathcal I(P)|+3^{3r}2^{-H}\), since unsplit configurations are precisely the old ideals. Choosing \(j=3rH+r\) gives opposite mass \(3\cdot 2^r\). One can also vary the final exponent to compare different populations. Simple merging of the two sites approximates this example at moderate error when the split tail is negligible. It still leaves the arbitrary bipartite count and loses the positive split mass at high precision.

The acquired sizes are \(6r\) and at most one. These comparisons require \(O(r^2+rH)\) old edges. Set \(H=2^{\lceil r^{1/3}\log_2^{4/3}(2r)\rceil}\), so the actual numbered size has \(\log M=\Theta(r^{1/3}\log^{4/3}r)\). The clipped bound is polynomial in \(M\). The direct exact legal weights include ratios \(2^H\) between two ideals differing by a split. Even common rescaling needs \(\Omega(H)\) bits for at least one value. Simply putting large penalties on forbidden inputs and applying the external theorem directly therefore gives an exponent bound growing faster than \(\log M\). This compares upper bounds. The physical blowup here is superpolynomial in \(r\), so there is no polynomial-time #BIS consequence.

### Why the earlier small-structure tests can fail

* The induced \(U,V\) standard example requires at least \(r\) defining orders. No single linear extension can reverse two diagonal pairs, since both off-diagonal comparisons are present. This applies already to one member of each split pair.
* Even if only covers are printed, retain the upper site of each \(U\) pair, both sites of each \(V\) pair and the lower site of each \(W\) pair. Minimum degree is at least three in this induced graph. Both directions occur at every middle pair. Removing degree-at-most-two sites cannot touch this core, and one sign for the occupied value cannot describe the opposing forbidden corners. This blocks the [opposed private-center method](absorbing-incidence-weights-on-measured-prism-pairs.md) here. The two-use test also fails.
* Put \(k=\lfloor r/2\rfloor\). The first \(k\) upper sites of the \(U\) pairs and last \(k\) lower sites of the \(V\) pairs share all \(k^2\) comparisons. The [three-fill elimination graph](../experiments/two_unmeasured_sat_names_in_a_parsimonious_prism.py) has a \(K_{k,k}\) minor by contracting source paths and the intervening services. Thus every direct elimination order has width at least \(k\). Indeed elimination bags give a tree decomposition, contractions preserve its width bound and every graph with width below \(k\) has a vertex of degree below \(k\) by removing redundant bags and using a leaf.
* For a [whole-edge syndrome order](../experiments/shore_syndrome_intersections_on_numbered_sat_prisms.py), take the first prefix completing any of these \(2k\) sites, where completion includes its source path and all its services for the displayed biclique. Every site on the other side has been touched through a shared service and is incomplete. Its connected set has at least one crossing signed comparison carrying that site's bit. The crossing logical equations are distinct for these different bits. All subsets of this other side occur, by filling the earlier layers, choosing whole pairs freely in that layer and emptying later ones. The partial syndromes distinguish all \(2^k\) choices even though every one extends. This bound also survives a change of row basis preserving those constraints, since the two partial assignments have different values on a row in their span. Here \(k\) grows faster than \(\log M\).

## Verification and scope

[Lean](../lean/PrismResidualCuts.lean) checks the clipping inequalities, the illegal or changed cut bound under the stated flow-balance premise, and submodularity for arbitrary finite directed arc lists. The four declarations compile under Lean 4.19 with trust zero and only standard axioms. The maximum-flow algorithm and the external sampling theorem remain mathematical inputs.

[The checker](../experiments/check_cancelling_large_exponents_in_measured_prism_orders.py) covers 2480 cut masks, 2480 Boolean squares, 5460 thermal outcome weights and 530 balanced graph insertions. An independent sum over the three middle-pair states at each position agrees with the full recovered ideal price. At \(r=4,H=35\), 3465 and 2748 logical joins with and without implied contacts both give widths 24 against 15 on the two published schedules. At \(r=5,H=17\) the 1889 cover-only joins yield widths 30 against 14. The acquired sampler also recovered all six previous diamond and chain populations including \(41553,387420489\) for the strongly unequal case.

For a full numbered test, use the two-site scores \((-10,8)\) with \(j=7,9\) and no spare edge. The three legal ideals have multiplicities \(1024,1,256\), total 1281. The calibration counts are 384 and 1536. Both presentations put calibration first, producing residual marker factor \(4/3\). Reversing them restores the same two absolute counts. The two unmeasured names, recovered by the old endpoint construction, have ground XOR probabilities \(427/555,427/939\) respectively. The four joint probabilities were checked individually by affine conditioning and original three-fill elimination. The two-site order reader also solves these small controls. Both use 380 spins, 791 repetitions and 1844 or 1784 observed pairs. Thus \(s=61,59\) respectively, with \(D=2^{380-s}\) and \(2^{29(380-s)-14}\) lifts. Each thermal correction is below \(2^{-5216}\).

| Layout | Unobserved names | Full clauses | Loss at 7 | Loss at 9 |
| --- | --- | ---: | ---: | ---: |
| Bare | 752901, 777645 | 600306900 | 2933785 | 2959888 |
| Decorated | 993309, 997777 | 789877500 | 2977360 | 3046968 |

The numbered parser receives the unit-repeat file at registered weight. The two full bare words pass and both decorated words fail the original strict cutoff \(2962040.625\). Finite sampling tests replace the external call by exact enumeration of its positive evaluator and use the same rejection and lift. The preprint's general algorithm has not been implemented here. No passage probability is assumed in the law comparison.
