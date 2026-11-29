# Isolated conflicting records on the cold triangle laps

On the positive-helper three-lap family at \(t=2^{-256}\), fix at least half of the \(n\) geometric names to one even record \(\alpha\). Prescribe any other even records at a set \(A\) of names at mutual distance at least 201 in the degree-six open host. All private bits, including the three start bits, are free. On every supplied layout satisfying the internal-wall promises, the full printed conditional has an exact expected-polynomial-bit-time sampler, hence full relative second moment \(C=1\). Its absolute partition and any complete compatible atom probability have a randomized fully polynomial relative approximation scheme. The sufficient separation and the runtime constants below are large. They are independent of \(n\), the number of exceptions and the locations of the pins, including the joins. The exceptional records may differ from one another. [Native factors and wall promises](four-phase-sampling-on-dense-frustrated-triangle-laps.md) · [Earlier aligned-evidence theorem](aligned-record-evidence-on-dense-frustrated-laps.md)

If \(k=|A|\), retrying the sampler that initially imposes only the \(\alpha\)-pins takes at least \(2^{31k-774}\) expected trials. A positive density of separated exceptions is realizable on every growing promised sequence. Greedily packing vertices at distance 201 gives at least \(n/[1+6(5^{200}-1)/4]\) possible names. Use a sufficiently small fixed fraction of these and pin half of all names to \(\alpha\) among the remainder. This leaves a linear number of free geometries.

## One chart contains the entire evidence

Use the canonical open labels \((Z_v,r_v)\), with \(Z_v\) one of the four even records and \(r_v\) the three private error flags. Set the error at each lap's first slot to zero. Relative to \((\alpha,000)\) everywhere, a label word has weight \(t^{w/2+j} q^h\), where \(q=(1+t)/2\), \(w\) counts internal geometric switches, \(j\) counts paid private errors, and \(h\) counts retained positive-helper corners. The support of the word splits into connected components of nonbaseline labels. Their weights, evaluated separately in the baseline exterior, multiply. Write \(w(P)\) for the weight of one specified labeled component \(P\).

The changed geometry \(D\) of *each* admissible component has size at most \(n/2\), because at least \(n/2\) names are fixed to \(\alpha\). This remains true when the component itself has size \(s>n/2\). The first wall promise gives \(|D|\le8w\). Each further occupied name supplies a flag either at a switch or at a paid error, so \(s\le9w+j\). Every nonempty component costs at least one energy unit. A changed geometry makes two lanes nonconstant, since each changed record has at least two changed coordinates and the \(\alpha\)-pins keep both lanes from being completely changed. With unchanged geometry a canonical nonzero flag pays a whole unit. Consequently
\[
                w(P)\le\min(2^{-256},2^{-14s}).
\]
Every admissible word belongs to this decomposition, including words with no strict decorated majority. There is no omitted residual mass.

For an exceptional name alone, its prescribed record with all three flags zero costs at most four half-walls, and at most six helper factors can change. Its open weight is at least \(2^{-518}\). The sum over even the flags of that one name depends on the phase and its position. On the 16-name order with shuffle seed 73, name zero has slots \((12,28,42)\) in zero-based indexing. The exact singleton sums for \(0\to1,\ 1\to0,\ 1\to2\), respectively, are
\[
 t^2(1+q^2)^2(1+tq^2),\qquad
 4t^2(1+tq^2),\qquad
 2t^2(1+q^2)(1+t).
\]
At the first printed name, the \(1\to2\) sum is \(t^{3/2}(1+q^2)(1+tq^2)\), with the unavailable canonical start flag omitted. For a full printed comparison, leave the tested name and its next two numbered names free, modulo 16, and pin all others to the baseline. The floor of the binary log probability of the tested record is \(-510\) in five of the six interior/first-name tests above. It is \(-255\) for \(1\to2\) at the first name. These probabilities sum all private states and both other geometries.

An incoming internal switch releases its private flag. At the isolated-singleton geometry choose one such flag per exception. Their energy is unchanged by any subset of toggles and one toggle changes at most two helper factors. The selected nonstart slots at distinct distant roots do not share a helper. Holding the rest of the flags fixed, any particular setting of these selected flags has conditional probability at most \((4/5)^k\). The short components in the sampler sum the local alternatives.

For the retry bound work first under only the aligned pins. In its full open component gas, the joint inclusion probability of any specified compatible list is at most the product of its activities, by removing that list. Let \(X\) count occupied marked names and set \(b=2^{32}\). Expanding \(b^X\) as a product over occupied components gives
\[
 \mathbb E b^X\le
 \exp\!\left(\sum_{P:P\cap A\ne\varnothing}(b^{|P\cap A|}-1)w(P)\right).
\]
Here intersections refer to supports. A depth-first return walk of length \(2(s-1)\) on a spanning tree encodes each rooted support using six possible neighbors per step. There are at most \(36^{s-1}31^s\) labeled components through a name. When \(P\) contains \(l\ge2\) marked names, a return tour, cyclically divided at their first visits, gives \(201l\le2(s-1)\). Thus \(b^l w(P)\le 2^{-13s}\) on such long components. When \(l=1\), keep the one-unit bound as well. The rooted sum, charging a component to any marked site it contains, is at most \(bM_0\) per site, where
\[
 M_0=\sum_{s\ge1}s\,36^{s-1}31^s\min(2^{-256},2^{-13s})<2^{-57}.
\]
To evaluate this rational bound, sum sizes through 19 with the fixed power \(2^{-256}\). For the rest put \(u=1116/8192\) and add \(u^{20}(20-19u)/[36(1-u)^2]\). Therefore \(\Pr(X=k)\le e^{bM_0k} b^{-k}\le2^{-31k}\). The required records imply this occupancy. Restoring the starts and joins costs at most a factor \(2^{774}\) in this upper bound.

## Sum the short components before inserting the others

Set \(L=100\). A required name is called a root. A component containing a root and at most \(L\) names is short. It contains exactly one root, and two short components at different roots cannot meet or touch. Keep explicitly every other component, including every component without a root. For a compatible list \(\mathcal C\) of these explicit components, let \(B(\mathcal C)\) be their combined closed neighborhood. Exclude any candidate that touches a root outside its support. At each uncovered root \(a\), let \(U_a(B)\) sum the weights of its short labeled components disjoint from \(B\), with the supplied record and start constraints. Its singleton gives \(U_a(B)\ge2^{-518}\). The marginal weight is exactly
\[
 H(\mathcal C)=
 \prod_{P\in\mathcal C}w(P)
 \prod_{a\in A\setminus\bigcup\mathcal C} U_a(B(\mathcal C)).
\]
Given \(\mathcal C\), the remaining short components have independent normalized versions of these finite tables. Each table is computable in \(\operatorname{poly}(n)\) times a constant depending on \(L\). Retaining every table can be expensive in practice.

For an allowed insertion \(Q\) of size \(s\), the ratio \(\lambda(Q\mid\mathcal C)=H(\mathcal C+Q)/H(\mathcal C)\) is \(w(Q)\) times an inverse \(U_a\) for each root in \(Q\), and a factor \(U_a(B\cup N[Q])/U_a(B)\in[0,1]\) for the other uncovered roots. Set the ratio to zero for an incompatible insertion. If \(Q\) contains one root then \(s>L\). Two or more roots obey the tour bound above. The rational inequalities \((256/7)^{101}>2^{518}\) and \((256/7)^{201}>2^{1036}\) therefore absorb the inverse singleton costs in \((2^{14}/448)^s\). A root-free insertion keeps its one-unit bound. Uniformly,
\[
 \lambda(Q\mid\mathcal C)\le g_s=
 \begin{cases}\min(2^{-256},2^{-13s}) &s\le100,\\448^{-s}&s>100.\end{cases}
\]

To count long rooted supports, force a given site open in independent site percolation at probability \(1/5\). A particular connected support has probability \(5^{1-s}(4/5)^{|\partial Q|}\) of being its open component. Its exterior vertex boundary has size at most \(6s-2(s-1)=4s+2\). Each support thus has probability at least \((16/5)(256/3125)^s\). Their disjoint probabilities sum to at most one. With \(x=3125\cdot31/(256\cdot448)\), the total of \(|Q|g_{|Q|}\) through any site is at most
\[
 M=M_0+\tfrac5{16}\,x^{101}(101-100x)/(1-x)^2.
\]
This uses the short rooted-walk bound up to size 100 and the percolation count thereafter. Exact rational arithmetic gives \((8+14L)M<1/64\).

## Contraction of the explicit component chain

Delete each present component with probability \(1/(2n)\) per step and insert each candidate \(Q\) with probability \(\lambda(Q\mid\mathcal C)/(2n)\). Use the remaining probability to stay. Detailed balance follows from the ratio defining \(\lambda\). The explicit lists are hereditary and are joined by deletions through the empty list.

For an implementation, use a fair birth/death choice and a uniformly selected name. Death acts only on components whose least name was selected. For a birth expose the percolation component of the selected root, tossing once per discovered vertex, then choose one of 31 label slots per occupied name. Require the root to be least and every slot to be allowed. For a specified labeled component the conditional proposal mass is
\[
 c(Q)=5^{1-s}(4/5)^{|\partial Q|}31^{-s}
 \ \ge\ (16/5)[256/(3125\cdot31)]^s\ \ge\ g_s .
\]
Thin by \(\lambda/c(Q)\). A percolation proposal inspects at most \(n\) vertices.

Couple the percolation proposals, label slots and acceptance uniforms for two lists differing by one component \(P\) of size \(p\). Measure distance by the sum of sizes in the symmetric difference. Deletion of \(P\) saves \(p/(2n)\) in mean distance. To bound new disagreements it suffices to bound \(\sum_Q |Q|\,|\lambda(Q\mid\mathcal C+P)-\lambda(Q\mid\mathcal C)|\). Candidates meeting \(N[P]\) cost at most \(7pM\). Of the remaining candidates, only roots within distance \(L\) of \(P\) can have a changed local law or coverage. At most \(p\) roots satisfy this condition, since no vertex can be within \(L\) of two roots.

For one affected root \(a\), candidates containing \(a\) cost at most \(M\). For a candidate missing all affected roots, the remaining altered factors are probabilities that a random allowed short component at \(a\) avoids \(N[Q]\). A covered root contributes the empty component to this comparison. The absolute difference of two such factors is bounded by the sum of the two collision probabilities. All other uncovered-root factors are at most one and the common inverse factors are already paid by \(g_{|Q|}\). For either short-component law, condition on its actual support \(S\). Summing \(|Q|g_{|Q|}\) over \(Q\) hitting \(N[S]\) costs at most \(7LM\), independently of the number of possible supports. Telescoping the changed factors gives a total load at most \(p(8+14L)M<p/2\). This estimate uses the size of the realized short component even if blocking changes its distribution substantially.

The expected distance contracts by \(1-1/(4n)\). For arbitrary two lists, deleting to their intersection and re-inserting gives a path of the stated distance. Apply the same random map along that path and use the triangle inequality. Iteration from the empty list, coupled to a stationary start, gives total variation error at most \(2n\exp(-T/(4n))\) after \(T\) steps. All arguments also hold when only insertions whose least name belongs to a supplied suffix are allowed. [Bubley and Dyer, path coupling](https://doi.org/10.1109/SFCS.1997.646111)

## Exact draw and full native normalization

Use \(\delta=2^{-32n}\) and \(T=4n(808n+\lceil\log_2(2n)\rceil+2)\), or the integer clock in the implementation. Each stationary state contains at least one canonical word, obtained using uncovered singletons. Every canonical word weighs at least \(2^{-771n}\), since each of at most \(3n\) retained factors is at least \(t/2\). There are at most \(32^n\) words, all of weight at most one. Thus \(\pi_{\min}\ge2^{-776n}\), even for a suffix-restricted chain. Its finite-time law \(Q_T\) satisfies \(\|Q_T-\pi\|_{\rm TV}\le\delta\pi_{\min}\). With probability \(1-\delta\) run the \(T\) steps. On the other branch sample masses \(\pi(x)-(1-\delta)Q_T(x)\) exactly, normalized by \(\delta\). They are nonnegative and sum to \(\delta\).

The rare branch can enumerate every explicit list and every candidate in \(32^{2n}\operatorname{poly}(n)\) bit time. A list injects into a canonical word by installing each uncovered root's zero-flag singleton. Candidates inject into words by filling the exterior with the \(\alpha\) baseline. Forward rational matrix-vector multiplication for \(T\) steps gives \(Q_T\). For the bit bound, a short table sum is dyadic with denominator dividing \(2^{O(L)}\) and numerator at most \(2^{O(L)}\). Only the factors touching its connected support enter each summand, and the rooted enumeration is bounded by \(\sum_{s\le L}36^{s-1}31^s\). The common denominator of all one-step probabilities therefore divides \(2n\,2^{O(n)}D_L^{O(n)}\) for a fixed integer \(D_L\) divisible by every possible positive short-table numerator. The \(T\)-step rationals have polynomial bit length. The rare branch has polynomial expected cost after multiplication by \(\delta\). The implemented enumerator and the independent finite residual test both use the exact positive residual, including the stay probabilities.

Restore the short components, draw the three fair starts, and accept the full pair with its six printed-to-open factors. The acceptance is at least \(t^3q^6\ge2^{-774}\) on every configuration, including an exceptional pin at a join. Completing orientations, pads and helpers by their original conditional distribution gives every individual Boolean site. The certified cost is asymptotic and includes these fixed-temperature constants. Small free-geometry instances use the exact printed private transfer directly.

For the count, let \(Z_v\) sum \(H\) over lists allowing least names \(v,\ldots,n-1\). Then \(Z_n=H(\varnothing)\) is explicit. Under \(Z_v\), the probability \(p_v\) of no component with least name \(v\) satisfies \(p_v=Z_{v+1}/Z_v\ge1-M\), by removing that component and bounding its insertion odds. Thus the full native partition is
\[
 8 W_* H(\varnothing)\,
 \frac{\mathbb E_{\rm open}[\text{start-averaged seam factor}]}{\prod_{v=0}^{n-1}p_v}.
\]
The seam mean is at least \(2^{-774}\). Estimate the \(n+1\) means by independent runs. At desired ratio \(1+\epsilon\), set \(u=\epsilon/[8(n+1)]\) and mix each run to variation at most \(u\,2^{-776}\). The relative bias of any mean is at most \(u/4\). Multiplicative binomial concentration gives relative sampling error \(u\) per mean with failure probability at most \(\gamma/(n+1)\) using polynomially many draws in \(n,1/\epsilon,\log(1/\gamma)\). The seam can stop after a prescribed number of accepted joins. The upper and lower deviations of this stopping time are binomial tails at the two corresponding deterministic times. The code uses eight times the ordinary success threshold and caps the number of trials at twice that threshold divided by \(2^{-774}\). The product and quotient of all enclosures then have multiplicative error at most \(1+\epsilon\). Uniform-integer rejection in these finite chains has geometric tails and can also be timed out within an additional allocated failure probability. Dividing the known native atom weight by the estimated partition scores a compatible complete word. The separate deterministic interpolation theorem also gives deterministic relative counts on exactly these separation-201 hypotheses, including the printed joins. The general conditional complexity objective remains open. [Deterministic counting construction](deterministic-counts-with-separated-conflicting-triangle-records.md)

The checker compares isolated flag monomials at every name and ordered distinct phase pair, the full open and printed masses at four names, root coverage and positive short-table interactions on two-root induced charts, reversible insertions on suffixes, the exact residual, and complete printed assignments. [Sampler and relative count](../experiments/isolated_record_exceptions_on_dense_laps.py) · [Independent finite checks](../experiments/check_isolated_record_exceptions_on_dense_laps.py)
