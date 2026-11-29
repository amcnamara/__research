# A spectral gap beyond single-cell contraction on the frustrated grid

On the known-order, 24-copy rectangular grid with its two matching observations, repeat every connector \(b\) times. At the original strengths \(a=200000,\ J=k_s=190\), put \(g=(2/21325)\,3/(1024^{191}-1)\), \(H=\lceil64/g\rceil\). For every integer \(b\ge1\) with \(bg\le2/5\), the usual random four-corner-cell heat bath on \(f\ge1\) unpinned cells has spectral gap at least \(1/(64f)\). This holds for every printed cell signing and every choice of whole-cell pins. In particular the full native law has an exact expected-polynomial-time draw throughout this range. On interior grids the one-step total-variation influence sum for a cell already exceeds one near \(bg=0.324\). A second update rule will prove the gap for the original four-corner update. [Physical cell law and exact sampler](full-known-order-sampling-on-frustrated-physical-grid-cells.md)

## The physical conditional on part of a cell

Write \(x_i=(y_i,p_i,f_i,q_i)\) in clockwise order from the upper left. The following \(f_i\) is the lower right corner, while \(f\) denotes the number of free cells. Undo the printed sign at \(y_i\). The log mass of each complete orientation word is a constant plus the signed satisfied-edge score and a residual \(E(x)\). Give each strong \(y_i p_i,p_i f_i\) agreement weight \(4U\). The \(y_i q_i\) agreement and \(f_i q_i\) disagreement each have weight \(U\). Every connector has weight \(\beta\), where \(U=Hg\gamma_1^2\) and \(\beta=bg\gamma_1^2\). If \(d=(1-\lambda)/(1+\lambda)\), \(\lambda=(2559/2560)^a<2^{-96}\), then
\[
 \gamma_1=48d^{47}\big/\sum_{j=0}^{47}d^{2j}.
\]
The arithmetic-geometric mean inequality gives \(\gamma_1\le1\), and \(\gamma_1\ge d^{47}>1/2\). Thus \(U\ge16\), \(\beta\le2/5\), and \(v=\tanh(\beta/2)\le1/5\).

Here are the residual estimates used below. Let \(s\) be the supremum of the single-cell span of \(E\), and let \(m=\max_i\sum_{j\ne i}M_{ij}\), with \(M_{ij}=\sup|\Delta_i\Delta_j E|\) using arbitrary pairs of whole-cell values and exteriors. In the rooted cluster estimate for the known grid, use \(L=56H+24\): each cell uses 24 base sites, \(40H\) sites from internal edges and at most \(16b\) from connectors. The rooted remainder beyond singleton spacers and selectors is majorized by
\[
 T=(1024/7)\zeta L(120\xi+1008a\theta).
\]
Here \(\theta=g/(2/21325)\), \(\xi=2^{-96(2J/5-5)}\), and \(\zeta=1204\xi+[8072a+\max(2016a,(32J+1010)a+2)]\theta\). The single-cell and summed mixed estimates give
\[
 s\le2T+240L\xi+4(3/5)^{121\cdot24},\qquad
 m\le8T+480L\xi+8(3/5)^{121\cdot24}.
\]
In particular \(40s+2m<2^{-1800}\) by rational substitution. For the canonical-majority contribution here one first uses \(N\ge121\cdot24k\) on \(k\) cells, absorbing the sum of \(k-1\) mixed differences into this exponential bound. The cluster contribution uses each term's actual read set. These estimates price both physical phases at each complete orientation. A change of only part of one cell is a permitted whole-cell difference. For two disjoint parts of the same cell a mixed difference is at most \(2s\). [Physical remainder and zone inventory](full-known-order-sampling-on-frustrated-physical-grid-cells.md#summing-the-influence-on-an-entire-cell)

Split the free coordinates of each cell into \(A=(y,p,f_i)\) and \(B=q\). Call the two aligned values of \(A\) good. Conditioned on either good value, exactly one of the two weak internal bonds is satisfied for either \(B\). A bad value loses at least \(4U\) of strong bonds and can gain at most \(U\) of weak bonds against either good value. There are at most six incident connectors on \(A\). Consequently its actual conditional bad probability on any exterior is at most
\[
 p_{\rm bad}=6e^{-3U+6\beta+s}<2^{-60}.
\]
This estimate concerns a free \(A\) even if a neighboring pinned cell has a bad value.

Take a metric with distance one between the good \(A\) values and four between any other distinct \(A\) values. Distinct \(B\) values have distance \(w=5/12\). Add these block distances over the grid. Between two conditional laws on a finite block whose log likelihood ratio has span \(D\), total variation is at most \(\tanh(D/4)\le D/4\). Indeed if the unnormalized likelihood ratios are in \([1,e^D]\), convexity bounds their mean absolute deviation at fixed mean by the mixture on the endpoints. Maximizing the normalized deviation over the mean gives the stated value. In particular changing one outside endpoint of a single connector has conditional influence at most \(v\), since its log likelihood change has span at most \(2\beta\).

For a local \(A\) output, replace each of the two physical conditionals by its conditional on good values with \(E\) omitted. In the block metric this changes each distribution by at most \(4p_{\rm bad}+s\), by conditioning and then the likelihood bound. In this two-state comparison the own \(B\) field cancels. For a \(B\) output use the actual two-state law, with residual variation at most \(s\) per distribution when it is removed. The own \(A\) has no effect when it changes between good values, and costs at most \(w\) for an arbitrary change involving a bad value.

## Contraction and comparison

The rectangular geometry gives every \(A\) at most four foreign \(A\) neighbors and two foreign \(B\) neighbors. Each foreign pair has just one connector. Every \(B\) has at most two foreign \(A\) neighbors. For example a horizontal cell boundary has connectors \(p_{\rm left}y_{\rm right}\) and \(f_{\rm left}q_{\rm right}\), and a vertical boundary has \(q_{\rm top}y_{\rm bottom}\) and \(f_{\rm top}p_{\rm bottom}\). The signs of the connectors do not affect the bounds.

Start two copies differing on one block. Sum the expected new discrepancy, maximally coupling the ideal binary conditionals and using the estimates above, over all output blocks other than that differing block. Its own refresh couples perfectly. The following bounds are in units of the initial distance. Put \(\eta=200(p_{\rm bad}+s+m)<1/1000\).

| Changed input | Sum divided by the initial distance |
| --- | ---: |
| Good \(A\) to good \(A\) | \((4+2w)v+\eta\) |
| Any \(A\) change involving a bad value | \(((4+2w)v+w)/4+\eta\) |
| \(B\) | \(2v/w+\eta\) |

For the error accounting, at most seven incident or own-cell output blocks require the good-state comparison. Their error is at most \(8p_{\rm bad}+2s\) each. At all remaining cells the leading interaction with the input part is zero. Couple the physical conditionals there directly: the cost for output \(A_j\) is at most \(4M_{ij}/4\) and for \(B_j\) at most \(wM_{ij}/4\). Their sum is at most \(2m\) by symmetry. Dividing by the smallest input distance \(w\) gives the displayed common allowance. In particular the rare defects are charged at finitely many local outputs per input. At \(v\le1/5\) the first leading bound is \(29/30\), the second is at most \(83/240\), and the third is \(24/25\). All three sums are below \(31/32\).

Choose one of the \(2f\) free parts uniformly for each update. For a single disagreement the expected next distance is at most \(1-1/(64f)\) times its initial value. The additive metric is the shortest-path metric through single-block changes, so concatenating couplings gives the same contraction for every pair of words. For any function its Lipschitz seminorm under one transition contracts by that factor. Every nonconstant eigenfunction has positive finite seminorm, hence the split chain has spectral gap at least \(1/(64f)\).

Let \(P\) be the original heat bath choosing one of the \(f\) whole free cells. For every function, its expected conditional variance on a whole cell is at least its expected conditional variance on either part, by conditioning on the remaining part. Averaging the resulting inequalities gives \(\langle u,(I-P)u\rangle_\pi\ge\langle u,(I-P_{\rm split})u\rangle_\pi\). The variational formula transfers the gap to \(P\). Both chains are averages of conditional expectation projections, so their eigenvalues are nonnegative.

The whole-cell log span is at most \(10U+8\beta+s<655\), using \(Hg<64+g\). Each full-cell conditional atom exceeds \(2^{-4096}\), and successive conditioning gives \(\pi_{\min}\ge2^{-4096f}\). The spectral bound now gives
\[
 \left|P^t(x,y)/\pi(y)-1\right|
 \le (\pi(x)\pi(y))^{-1/2}e^{-t/(64f)} .
\]
Thus the existing whole-cell sampler can use \(64f(4096f+B+\lceil\log_2 f\rceil+4)\) updates for its \(B\)-bit precision target, with arbitrary full-cell pins. Its usual rare correction uses the integer masses of the same chain, and fixed-word completion fills the actual selectors, parents, work sites and ring colors. The result concerns this observed fixed-strength grid family. The bound does not determine a mixing transition beyond the certified interval. [Pointwise correction and full completion](full-known-order-sampling-on-frustrated-physical-grid-cells.md#a-physical-heat-bath-and-an-exact-finite-correction)

The exact finite check reads the signed connector incidences from the physical grid printer and compares the conditional tables for both central gauges. With rational weights \(e^U=2^{92}\) and \(e^\beta=7/5\), all 3,072 whole-cell boundary comparisons give an influence sum of \(1.037280505886\) to the displayed precision. Across two connector weights, 2,368 split-block comparisons verify the local bounds, including the effect of a bad three-spin block on its own fourth corner. The original-strength bound uses the exact rational zone estimates above. The implementation retains the direct influence certificate where available and uses the spectral certificate when that test fails. [Split-block checks](../experiments/check_split_grid_heat_bath_metric.py) · [Native sampler](../experiments/known_order_frustrated_grid_sampler.py) · [Repeated-connector calibration](../experiments/repeated_connectors_on_the_physical_grid.py)
