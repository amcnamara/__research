# Alternating bent phases on the bipartite Walsh expander

The gap-NO signing of the 2,048-clause Walsh edge admits an exact full native draw in expected polynomial bit time and a deterministic relative partition approximation on every simple connected six-regular bipartite base with second eigenvalue at most \(9/2\). Both the bare and decorated five-row encodings use the original \(t=2^{-256}\). The algorithms can start from the shuffled, independently sign-flipped microscopic clauses. The source has \(s=6144n\) clauses on a base of \(n\) vertices and its minimum loss is \(3s/32\). On this same family, omitting even one of the 448 phases costs an exponential full importance moment for the proposal class below. [Source family and opposite promise](which-source-cuts-fit-the-nine-bit-junction-budget.md) · [Rank-one native sampler](sampling-the-rank-one-walsh-junctions.md)

## The two edge bits and the gap four

Use spin \(+1\) for bit zero. Within each of the 16 core pairs on a vertex, the signed half-sum of the two raw spins is \(u_i\in\{-1,0,1\}\). In the original printing this is the half-difference. Each zero has two raw realizations. Put \(H_{ij}=(-1)^{i\cdot j}\) on the four-dimensional binary cube. On an edge with endpoint vectors \(u,v\), signed port spins \(z,z'\) and \(b=u^\mathsf T H v\), the number of false clauses is
\[
 V_e=256+(z+z')b/2 .
\]
The two port signs incorporate their printed gauges. In the original gauges the two raw port bits \(p,q\) give \(V_e=256+(q-p)b\). These identities follow by expanding the eight-corner false indicator and summing the 2,048 clauses. The linear and pair coefficients cancel. The four truth-count multiplicities are \(V_e,1536-3V_e,3V_e,512-V_e\).

Let \(H_j\) be the microscopic weight for \(j\) true literals, with the common pad and anchor factors taken outside. Write \(D=H_1^3H_3\) and \(x=H_0H_2^3/D\). In both encodings \(0<x<2^{-248}\) by the literal tables. Before the two ports are summed each source assignment has weight proportional to \(x^{\sum V_e}\). After their sum the edge weight and its relative value are
\[
 K(m)=x^{256-m}(1+x^m)^2,\qquad
 \rho(m)=K(m)/K(64),\qquad m=|b|.
\]
Given the raw cores the two ports are independent. Each takes its less favored sign with probability \(x^m/(1+x^m)\), including the fair limit at \(m=0\). The existing conditional path sampler then produces all private helpers, path spins, pads, decorations and the common anchor. [Literal thermal tables](../experiments/parity_scores_at_five_row_junctions.py) · [Microscopic conditional distribution](../experiments/winding_at_signed_five_row_junctions.py)

Because \(H^2=16I\), \(|b|\le4\|u\|_2\|v\|_2\le64\). Equality requires both endpoints saturated, \(|(Hu)_j|=4\) everywhere, and \(v=\pm Hu/4\). Such \(u\) is a bent sign vector. For two saturated endpoints \(b\) is divisible by four. All entries of \(Hu\) are even and their sum is \(16u_0\), so changing signs at any subset of positions preserves divisibility. If one endpoint has a single zero, its Walsh coefficients are sixteen odd integers of total absolute value at most \(4\sqrt{240}<62\). Their absolute sum is even. An endpoint with at least two zeros gives the bound \(4\sqrt{224}<60\). Thus every other edge satisfies \(|b|\le60\) and \(\rho(|b|)\le4x^4<2^{-990}\). Puncturing any coordinate of a saturated bent vector against its dual attains 60.

## The 448 equal phase weights

Represent \(u_i=(-1)^{f(i)}\) and identify \(u\) with \(-u\). For bent \(u\), the sign sum on any affine hyperplane is \(((Hu)_0\pm(Hu)_y)/2\in\{-4,0,4\}\), so the number of ones of \(f\) there is even. The algebraic-normal-form coefficient on any three coordinates is the parity on its coordinate three-flat. The degree-four coefficient is the parity on the whole cube, also even by partition into two hyperplanes. Thus \(f\) has degree at most two. Squaring and Fourier-inverting the Walsh transform shows that constant squared magnitudes are equivalent to all nonzero-shift autocorrelations vanishing. For a quadratic \(f\), the derivative in direction \(h\) is affine with linear part the polar form evaluated at \(h\). Its sign sum vanishes precisely when that linear part is nonzero. Hence the alternating polar matrix must be nonsingular. This uses the usual Walsh definition of bent functions. [Rothaus, *On “bent” functions*](https://doi.org/10.1016/0097-3165%2876%2990024-8)

The six polar coefficients form three disjoint pairs in the four-by-four Pfaffian. Its parity is one for \(3\cdot3^2+1=28\) choices. The four free linear coefficients give 16 possibilities and the free constant gives the two orientations. There are \(h=448\) projective labels. The dual map \(u\mapsto Hu/4\) is an involution on them. A phase uses one label throughout the left shore and its dual throughout the right. A good edge forces this particular mate, so these phases exhaust the projective ground configurations on a connected bipartite base.

All 448 phases have equal weights even with defects. A linear coordinate change \(A\) on the left and \(A^{-\mathsf T}\) on the right preserve the Walsh pairing. Multiplication by a character on the left corresponds to translating the right indices. These signed permutations preserve every raw multiplicity, including both realizations of zero. Nonsingular alternating forms are equivalent by choosing a symplectic basis. Character multiplication then adjusts any linear coefficient, and the constant disappears projectively. This proves transitivity on the phases and gives weight-preserving bijections of all their defect configurations.

## Recovering the coordinates

The source port and core degrees are 1,024 and 384. Each port sees a complete \(32\)-by-\(32\) bipartition. Group the two ports of the same pair of core blocks, verify that their sign-product matrices agree up to one scalar sign, and check all linear and quadratic cancellations on their clauses. In each port matrix, rows proportional up to sign pair the two copies of a coordinate. Do the same for columns and require consistent signed pairings at all incident edges. This gives a named 16-by-16 sign matrix on each oriented edge.

Dephase a root slice by row and column signs. Its sixteen rows, viewed as sign masks under XOR, must form a four-generator group. Label its rows by a basis. A signed column at the other endpoint must now be a unique Walsh character up to sign. Propagate that basis on a spanning tree. On every edge, including every chord, verify the induced opposite frame agrees with the named frame up to a common sign and move that sign to the two ports. The resulting tables are literally the same \(H\) on the whole graph. For independently gauged and permuted copies of the promised input, choosing another root basis only applies the paired coordinate changes above to the two shores. The exact spectral test checks the quadratic form for the second eigenvalue. The native input entry point first recovers the source and a signed name map, verifying the reconstructed microscopic clauses against the input. [Signed path reconstruction](../experiments/recovering_signed_five_row_paths.py) · [Frame and spectral checks](../experiments/sampling_the_bipartite_hadamard_source.py)

## Connected defects and the missing sector

For a named raw core word \(y\), write \(W(y)=\prod_e\rho(|b_e|)\). Divide the sum over raw words by \(2^n\), the number of independent ground orientations for one phase. In phase \(\phi\) a defect is a vertex whose raw word differs from both orientations. Give a connected component \(C\) of at most \(n/2\) vertices activity
\[
 w_\phi(C)=2^{-|C|}\sum_{\text{wrong raw words on }C}
       \prod_{e:\,e\cap C\ne\varnothing}\rho(|b_e|).
\]
Use either ground orientation outside \(C\). Independent sign changes of full raw blocks preserve every absolute pairing. Larger components receive zero weight. The enlarged chart consists of mutually nonadjacent components with these activities, with common partition \(\Xi\ge1\). A fixed defect support has exactly the product weight of its components. In particular, a filled chart assigns each eligible raw word probability \(W(y)/(2^n\Xi)\). On a singleton the activity is exactly \(\tfrac12\sum_{j=1}^{31}\binom{32}{j}\rho(4|16-j|)^6\), by counting raw disagreements with an oriented ground word.

Every edge leaving \(C\) is bad because the exterior has a unique optimal projective mate. Applying the spectral inequality to its centered indicator gives
\[
 |\partial C|\ge(6-9/2)|C|(1-|C|/n)\ge3|C|/4.
\]
Both \(w_\phi(C)\) and each single uniform-assignment estimator \(2^{31|C|}\prod\rho\) restricted to entirely wrong words are at most \(2^{31|C|}2^{-990|\partial C|}<2^{-711|C|}\). Take \(r=2^{-700}\). Total unnormalized chart weight with at least \(n/2\) defects is at most \(2^n r^{n/2}=2^{-349n}\) by summing over supports. A strict-majority word belongs to its unique phase after this test.

For a word having no strict phase majority, group the vertices with a bent label by their corresponding left-shore label, applying duality on the right. Each group has size at most \(n/2\), giving at least three boundary edges per four group vertices. Every unlabeled vertex has six bad incident edges. Summing counts charges any bad edge at most twice, so the word has at least \(3n/8\) bad edges. Pointwise,
\[
                       2^{31n}W(y) < 2^{-340n}.
\]
Consequently the total no-majority weight in the normalized sum is also less than \(2^{-340n}\).

## An exact full-law draw

Give each phase one ticket and give the no-majority sector one ticket. Choose uniformly from these \(h+1\) tickets in independent attempts.

* On a phase ticket draw its enlarged gas. Reject if the occupied components cover at least half the vertices. Otherwise fill it with the conditional raw words and independent fair orientations outside.
* On the extra ticket draw \(32n\) fair bits for the named raw word. Require no strict majority. Accept with probability \(2^{31n}W(y)\) and require a fresh draw from a reference enlarged gas to be empty.

The empty-gas probability is \(1/\Xi\). Thus each individual raw word has unconditional accepted probability \(W(y)/((h+1)2^n\Xi)\) in one attempt, including all rare words. Acceptance occurs with probability at least \(h(1-2^{-349n})/(h+1)\). Restoring the ports and microscopic coordinates gives the exact target, hence full importance moment one.

For an executable gas draw, use the earlier birth/deletion coupling with activity envelope \(r^{|C|}\). A birth candidate proposes one fair 32-bit word per site and uses the single-assignment estimator above in its thinning coin. Its mean is exactly \(w_\phi(C)\). Store the sampled birth or deletion instruction for reuse on every coupled trajectory. The bounding chain therefore has the same law as for exact deterministic activities. With host degree six its contraction parameter is \(7r(1+36r)/(1-36r)^3<1/2\). The expected history length is \(O(n\log(n+1))\). Every instruction has polynomial expected bit cost, with rational products over at most \(6n\) fixed-coefficient edges. [Coupling and cost proof](perfect-passive-sampling-on-the-signed-expander.md)

For each occupied \(C\), repeat that marked proposal and thinning coin until it accepts. This gives the exact conditional assignment in \(C\). The mean number of attempts conditional on this occupancy is \(r^{|C|}/w_\phi(C)\). Its unconditional occupancy probability is at most \(w_\phi(C)\) by erasing the component. Thus the expected filling cost before the majority test can be bounded by summing \(r^{|C|}\) times a polynomial over all connected sets. At most \(n36^{k-1}\) have size \(k\), by a rooted spanning-tree walk. Applying the majority test before filling only reduces unconditional work per attempt. This yields expected polynomial bit time without expensive enumeration on a rare sampling branch.

## Relative physical counts

The exact native prefactor is \(2^{s+1+n}D^{s/4}K(64)^{3n}\). Its multiplier lies between \(h\Xi-h2^{-349n}\) and \(h\Xi+2^{-340n}\) and is at least \(h\). For requested \(0<\epsilon\le1\), if the two additive error bounds sum to more than \(\epsilon/8\), enumerate the \(2^{32n}\) raw words exactly. In this case \(n=O(\log(1/\epsilon)+1)\), making enumeration polynomial in the requested inverse accuracy. Otherwise enclose \(\Xi\) by the bounded-degree insertion recursion to per-vertex absolute radius \(2^{-26-14L}\le\epsilon/(16n)\), and apply the additive bounds above. The ratio of the resulting bounds is at most \(1+\epsilon\). Computing a size-\(k\) activity by \(2^{32k}\) terms preserves the recursion's \(\exp(O(L))\) cost because the depth budget decreases by \(k\). The coefficient denominators divide fixed edge denominators to power \(O(n)\). [Insertion recursion with bit bounds](exact-chart-choice-from-small-insertion-ratios.md)

For a direct high-precision bracket, every nonempty capped \(C\) has \(|\partial C|\ge6\). For sizes \(k\le6\) use \(k(7-k)\) by simplicity, and for \(k\ge7\) use the rounded spectral bound. Interpolating this bound with \(3k/4\) gives \(w(C)\le2^{-5197-61k}\). The connected-set count gives \(\sum_C w(C)\le n2^{-5257}\), so \(\Xi\le\exp(n2^{-5257})\). With the residual sector priced above, both fully shuffled \(K_{6,6}\) inputs have deterministic relative intervals narrower than \(1+2^{-2048}\).

## A proposal missing one phase

Fix a projective phase \(\phi_*\) absent from the proposal's catalog. Allow any number of candidates whose raw cores have a strict majority in a listed phase, and at most \(R\) additional candidates with uniformly random raw cores. Selection can examine all candidates and the whole input. Allow at most \(n/4\) arbitrary edits of printed variables after selection and arbitrary conditional completion preserving the resulting core values. Let \(D_*\) require strictly more than \(3n/4\) sites in \(\phi_*\).

The target probability of \(D_*\) is at least \((1-2^{-174n})/(h+1)\), since in its chart the total weight at defect size at least \(n/4\) is at most \(2^n r^{n/4}\) and the full multiplier is at most \(h\Xi+1\). Every edited candidate reaching \(D_*\) must already have had a strict majority in \(\phi_*\), since one printed edit changes at most one core block. A uniform core block has the specified label with probability \(2^{-31}\). Hence \(Q(D_*)\le R2^n(2^{-31})^{n/2}\). The event form of Cauchy–Schwarz gives
\[
 C(\pi,Q)\ \ge\ \frac{(1-2^{-174n})^2}{449^2R}\,2^{29n/2}.
\]
With no uniform fallback the event is absent and the moment is infinite. The lower bound also applies to the native completion because the event uses named core coordinates. Exact sampling here uses every phase and the extra thermal sector. The general conditional complexity objective stays open.

## Reproducing the checks

Run the two suites from the repository root.

    python3 -Bu experiments/check_sampling_the_bipartite_hadamard_source.py
    python3 -Bu experiments/check_sampling_the_rank_one_walsh_source.py

The first suite checks all 65,536 saturated sign spectra up to their global sign, 524,288 one-hole spectra up to sign, all 7,168 single-coordinate gap attainments, the entire symmetry orbit, and 638,976 literal clause evaluations. A six-word four-site cycle checks all 1,296 raw masses, including 1,008 in the residual sector, and four insertion-count brackets. A switched \(K_{7,7}\) with a matching removed checks 2,064,384 renamed clause scores, all 18,816 phase-edge transports, a forced positive residual exit and a nonempty component filling. The native controls reconstruct 737,737 and 958,921 named spins from 1,400,832 and 1,843,200 shuffled clauses. Both complete words give exactly 6,912 failed native clauses on \(K_{6,6}\). [Implementation](../experiments/sampling_the_bipartite_hadamard_source.py) · [Independent literal and mass checks](../experiments/check_sampling_the_bipartite_hadamard_source.py)
