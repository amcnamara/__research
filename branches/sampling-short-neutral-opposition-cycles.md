# Sampling short cycles in two opposed matchings

The two-matching SAT readout can use very long alternating cycles. Its physical bit reliability and the cost of joint sampling admit a quantitative short-cycle control at every original fixed strength and private order. If the distinguished cycle contains \(B\) physical parities, its log odds at any setting of the other cycles have absolute value at most
\[
             \frac{B\delta}{1-4\zeta}+4\,2^{-N}.
\]
Here \(\delta\) bounds the rate of the work zone of one physical parity site, \(\zeta<1/64\) bounds its existing fixed-word host, and \(N\) counts physical selectors. Thus a bit on a bounded cycle has a size-independent error floor. A first-bit log odds of order \(K\) at fixed strengths requires the reported cycle itself to have length of order \(K\). If every cycle has at most \(B\) sites and \(\zeta+2B\delta\le1/8\), the joint law admits an exact expected-polynomial full draw and deterministic relative count. The same method can enumerate \(q\) longer cycles at polynomial cost in \(2^q\). [Two-matching decision reduction](sat-from-row-order-on-neutral-matching-cycles.md)

## Site rates at the printed strengths

Let \(a,J,k_s\) be the original work repetition, equality multiplicity and spacer length. Write
\[
 \lambda=(2559/2560)^a,\quad \xi=\lambda^{\max(1,\lfloor2J/5\rfloor-5)},\quad
 \theta=3/(1024^{k_s+1}-1),\qquad
 \delta=120\xi+1008a\theta .
\]
For any specified complete syndrome the normalized physical mark on a set with \(s\) changed selectors and \(t\) opened spacers has activity at most \(\xi^s\theta^t\) under the canonical half-size component cap. The pointwise guard loss on changing selectors is at least \((2J/5-5)s\) by expansion and the work occurrence bound, with the original \(\lambda^s\) bound always available. Summing over the same fixed-syndrome work words preserves this inequality at fixed touched parents. The proof gives a thinning coin at the stronger rate by dividing the isolated ratio by \(\xi^s\), then doing the original local work and spacer trials. At one-selector finite controls the cap already excludes that selector from all nonempty marks. [Original path gas and port counts](observing-the-parity-of-the-physical-xor-outputs.md#summing-the-marked-physical-table) · [Reading the stronger selector rate](../experiments/coarse_xor_parent_bridges.py)

One physical parity site uses at most 120 selector sites and \(1008a\) spacer sites in its work zone. One may take
\[
     \zeta=1204\xi+[8072a+\max(2016a,(32J+1010)a+2)]\theta .
\]
The original strength and inventory estimates give \(\zeta<1/64\) and \(2\delta<1/320\) even using the larger selector rate \(\lambda\). In particular every collection of cycles of length at most 34 is covered. The earlier affine-coordinate bound already implies this constant-length example. Using the actual strengths and the sharper selector envelope permits much longer cycles. For fixed \(a\) and \(J=k_s\) increasing through admissible multiples of five, \(\zeta\to0\) and \(\delta/(1008a\theta)\to1\). [Opposed-pair rates](drawing-fractional-powers-of-physical-matching-orientations.md#influence-across-two-orientation-bits) · [Existing affine-coordinate sampler](physical-sampling-with-neutral-square-face-coordinates.md#joining-the-physical-sites-that-read-the-same-face)

## A conditional error floor

Give one orientation to an alternating cycle and fix all other orientations. Reversing that cycle preserves the total number of odd sites. Each reference mass in each homogeneous chart is unchanged. Delete the union \(D\) of the work zones of the changed parities in the same order from the two normalized fixed-word gases. The remaining activities agree, because the unchanged sites have parent-independent parity likelihoods. At a deletion of a physical site \(v\),
\[
   0\le\log Z(H)-\log Z(H-v)
       \le\sum_{A\ni v}w(A)\le r_v/(1-4\zeta).
\]
The first upper bound follows by summing the possible occupied component at \(v\) times a vacancy probability, then using \(\log(1+x)\le x\). The last bound enumerates the rooted connected site sets by ordered trees. Each of the two sums of insertion increments lies between zero and \(\sum_{v\in D}r_v/(1-4\zeta)\). Their difference in either direction is bounded by this single quantity. The total rate deleted is at most \(B\delta\). Each canonical majority restriction changes the log-weight comparison by at most the stated \(4\,2^{-N}\). Each phase therefore obeys the same odds bound, and their sums preserve it. [Local deletion and canonical estimates](planar-joins-on-the-physical-xor-path.md#uniform-error-after-the-other-parities-are-fixed)

Averaging over any unpinned exterior preserves the conditional probability interval. An error at most \(\varepsilon<1/2\) on the named bit requires
\[
     B\delta\ \ge\ (1-4\zeta)\{\log[(1-\varepsilon)/\varepsilon]-4\,2^{-N}\}.
\]
This permits arbitrary parent pins. The named cycle itself must be free to reverse.

## Full physical correction on short cycles

Traverse the union of the two perfect matchings to recover each even cycle, allowing a shared pair to form a length-two component. An origin alternates from zero at the least index of each cycle. One fair bit per cycle independently chooses whether to reverse it in the reference. Positive OR in the second matching has this same joint support, since the first requires opposition. At either homogeneous phase the reference mass per word is constant. Additional pins fixing part of a cycle set its bit, and inconsistent pins give zero.

Start with the host of the fixed-syndrome gas and join the work zones of each local cycle into a clique. One physical vertex touches at most two parity work zones and hence at most two cycle cliques. Each clique has rate at most \(B\delta\), so the enlarged closed-neighborhood rate is at most \(\zeta+2B\delta\). Conditional on a complete orientation, the original physical marks factor on nonadjacent enlarged components. Such components also read disjoint sets of free cycle bits. Averaging their coefficients over those independent bits preserves factorization. Evaluation of one size-\(s\) enlarged component can enumerate at most \(2s\) cycle bits, then use the fixed-word coefficient. The thinning version samples those fair bits and uses the improved pointwise physical coin. The same uniform component bounds and cap hold after averaging.

At rate at most \(1/8\) the exact capped-gas sampler and deterministic partition enclosures apply. After choosing a canonical phase and mark support, draw the touched orientation bits with their successful thinning trials and fill the unread cycles independently. The fixed-syndrome full draw then supplies all microscopic variables. A long cycle whose orientation is enumerated as a chart label needs no clique. This gives \(2^q\) longer-cycle choices even when they occur at arbitrary places in the private order. The rate test may use the actual neighborhoods of the supplied layout. [General chart sampler and count](physical-sampling-with-neutral-square-face-coordinates.md#complete-sampling-and-relative-scores) · [Two-matching entry point and pin decoder](../experiments/sampling_bounded_opposition_cycles.py)

The checker enumerates 11,260 matching pairs and 178,238 literal port orientations. It tests the stronger selector ratio on original printed marks, and compares the full physical mass and draws at distinct cycle pins to literal matrices on a four-site path with free interior parents. At the three tested strength choices the sufficient maximum cycle lengths have 1,877, 1,927 and 2,171 binary digits. These figures follow from the rates and are independent of the number of cycles. [Executable checks](../experiments/check_bounded_opposition_cycles.py)

    python3 -Bu experiments/check_bounded_opposition_cycles.py
