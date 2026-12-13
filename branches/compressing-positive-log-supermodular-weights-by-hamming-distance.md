# Compressing positive log-supermodular weights by Hamming distance

**Working result, family 947.** There is a deterministic polynomial evaluator reduction that removes the original value bit length from the *exponent* of the Liu–Yin sampling and counting bounds. It applies to every strictly positive rational log-supermodular weight, including weights that have no local factorization supplied. It also applies with hard zeros if the nonempty support is given by implications and pins. The reduction itself and the rejection calculation below are elementary given integer submodular minimization. The following runtime statement grants the external November 2026 preprint [Liu and Yin, Theorem 1.2(i, ii)](https://arxiv.org/pdf/2611.06657v1#page=4) and [Theorem A.1 on bit implementations](https://arxiv.org/pdf/2611.06657v1#page=39).

Let \(W\) be the input on \(d\) bits, with exact rational evaluation cost \(T\) and bound \(B\ge1\) on the bit lengths of positive numerators and denominators. Write \(Z_W=\sum_X W(X)\). Log-supermodularity means \(W(X)W(Y)\le W(X\cap Y)W(X\cup Y)\). The bit cost for TV error \(\epsilon\) in drawing from \(W/Z_W\) is
\[
 \exp\!\big(O(d^{1/3}\log^{4/3}(d+2))\big)
 \operatorname{poly}(d,B,T,\log(1/\epsilon),\text{parameter encoding lengths}).
\]
For estimating \(Z_W\) within relative error \(\epsilon\) with failure at most \(\delta\), replace the precision arguments by \(1/\epsilon,\log(1/\delta)\) and the encoding lengths. Both accuracies are rational in \((0,1)\). All bounds include a polynomial cost for large input numbers. The original exponent bound uses \(\min\{d,d^{1/3}\log^{2/3}d\log^{2/3}(d+B)\}\). The point here is the regime with very large \(B\) relative to \(d\).

The [earlier residual cut construction](cancelling-opposing-prices-in-the-measured-sat-prism.md) already achieves this sampling dependence on the full set of sites of a measured implication order. The new application first sums out many of the measured choices. Its complexity parameter is the number retained. In a growing example the exact smaller-dimensional evaluator has very large values and genuine interactions beyond pairs. Even allowing real pair costs and hidden Boolean sites, some of these marginals need many more sites than our evaluator. This representation comparison concerns a specified full marginal. Sampling a single pair could require fewer resources.

## Integer approximation that preserves submodularity

Use [the evaluator and draw](../experiments/compressing_log_supermodular_weights_with_hamming_distance.py). Set \(b=\max(4,d^2)\), \(q=1+1/b\). At every positive \(W(X)\) let \(a(X)\) be the least integer satisfying \(q^{-a(X)}\le W(X)\). Thus
\[
 q^{-a(X)}\le W(X)< q^{1-a(X)},\qquad |a(X)|\le bB.
\]
The last inequality follows from \(q^b\ge2\). Integer-power comparisons by doubling and bisection take polynomial bit cost, also when the observed weight is an exact power. In particular the comparisons require no logarithm evaluated on a floating-point grid.

Rounding alone fails. With two bits and \(W(X)=2\cdot3^{|X|}\), the four rounded negative log values are \((-3,-8,-8,-12)\). Their two middle values sum to \(-16\), below the required \(-15\). Use the cardinality correction of [Chierichetti, Dasgupta and Kumar, Theorem 3 and its filter](https://arxiv.org/pdf/2010.02912#page=5), here in the integer normalization
\[
 f(X)=a(X)+|X|(d-|X|).
\]
On the support the exact negative logs are submodular, so the deficit of the rounded inequality is less than two. For incomparable \(X,Y\) the added term contributes \(2|X\setminus Y|\,|Y\setminus X|\ge2\) to the sum on the left minus that on intersection and union. Comparable pairs tie. Consequently \(f\) is integer submodular there. Crucially the multiplicative distortion is bounded independently of \(d\):
\[
 1\le W(X)\,q^{f(X)}
   < q^{1+\lfloor d^2/4\rfloor}
   \le e^{1/2}<2.
\]

### What the input must reveal about zeros

For positive weights take the identity closure. With zeros the positive sets form a sublattice. Let \(J\) be their union. Write \(c(X)\) for the least supported set containing \(X\cap J\). Implications and pins give this by deleting impossible indices, inserting the required ones and following implications. Then \(c\) preserves unions, and \(c(X\cap Y)\subseteq c(X)\cap c(Y)\).

This description works whenever an oracle can test extension of pins on at most two coordinates and a supported point exists. Discover required and impossible sites by singleton tests, and use \(i\to j\) if \(i=1,j=0\) cannot extend. For each possible site \(i\) the intersection of all supported sets containing it is supported and equals its implication closure. The union of these sets for \(i\in X\cap J\), with the required sites adjoined, is \(c(X)\). Hence the resulting tests characterize support exactly. The measured application obtains this information directly. An unrestricted nonnegative evaluation oracle alone would allow a hidden single positive atom. Even finding that atom with constant success can take exponentially many queries by averaging over its location.

Set \(L=b\lceil\log_2(16\max(1,d))\rceil\) and \(K=2bB+d^2+L+1\). Extend to all subsets by
\[
 F(X)= f(c(X))+K\,|X\triangle c(X)|.
\]
Indeed \(g(A)=f(A)+K|A|\) is increasing on supported sets since \(K\) exceeds the range of \(f\). It remains submodular. By the two closure properties \(g\circ c\) is submodular. Add the modular function \(K(|X\setminus J|-|X\cap J|)\) to obtain precisely \(F\). For any fixed \(Y\), no unsupported \(X\) can minimize \(F(X)+L|X\triangle Y|\). Replacing it by \(c(X)\) saves the whole fine and increases the distance cost by at most \(L|X\triangle c(X)|\).

## Reducing the length of the positive evaluator

Use [Iwata, Fleischer and Fujishige, Theorems 3.4–3.5](https://arxiv.org/pdf/math/0004089#page=11) for exact polynomial integer submodular minimization, subtracting the value at the empty set if necessary. Compute \(m=\min F\). Define
\[
 g_*(X)=\min_Y\{F(Y)-m+L|X\triangle Y|\},
 \quad V(X)=q^{-g_*(X)}.
\]
This is a second polynomial minimization per evaluation. Each objective has polynomial bit lengths, and the evaluation time, including the calls to the input weight, is polynomial in \(d,B,T\). The Hamming term is jointly submodular in the two arguments since each coordinate is a two-bit cut. Thus \(g_*\) is submodular by partial minimization, as in [Bach, Proposition B.3](https://arxiv.org/pdf/1111.6453#page=156). Explicitly, take any two attaining witnesses and use their intersection and union as candidates for the other two minima.

The evaluator is strictly positive and log-supermodular. We have \(0\le g_*(X)\le dL\), using a minimizer of \(F\). Each value is returned as an exact rational with bit bound
\[
 B'=1+d L\,\lceil\log_2(b+1)\rceil
     =O((d+1)^3\log^2(d+2)).
\]
The external algorithm uses this bound in its exponent. Its input evaluator time still includes the original \(B,T\). Enumerate directly for \(d<2\).

### Controlling the normalization

Write \(U(Y)=q^{m-f(Y)}\) on support, extended by zero. The fine guarantees
\[
 U(X)\le V(X)=\max_Y U(Y)q^{-L|X\triangle Y|}
 \le \sum_Y U(Y)q^{-L|X\triangle Y|}.
\]
Summing first over the whole Hamming cube centered at each \(Y\) gives
\[
 Z_U\le Z_V\le (1+q^{-L})^d Z_U\le (16/15)Z_U.
\]
For \(d>0\), \(dq^{-L}\le1/16\). Use \((1+t)^d(1-dt)\le1\) for \(t\ge0\). The zero-dimensional case is immediate. This bound needs only logarithmic distance penalty in units of \(b\).

## Sampling and counting under the preprint assumption

Given an exact proposal from \(V/Z_V\), accept \(X\) with probability
\[
   A(X)=\frac{q^m W(X)}{2V(X)}.
\]
This is zero off support and at most one everywhere. The acceptance probability \(p=q^m Z_W/(2 Z_V)\) is at least \(15/32\). Conditional on acceptance the output law is exactly \(W/Z_W\). The exponent \(m\) has magnitude polynomial in \(d,B\), so all acceptance tests can use polynomial-length integer weights.

For the draw, invoke the external sampler on the positive evaluator independently at TV error \(\epsilon/16\) at each trial. Couple to the ideal procedure up to its first success. The probability of a discrepancy is at most \((32/15)\epsilon/16\) by summing the ideal survival probabilities. Stop after \(4(k+2)\) trials where \(k\) is the bit length of \(\lfloor1/\epsilon\rfloor\), returning \(c(\varnothing)\) on exhaustion. The ideal tail is at most \((17/32)^{4(k+2)}<\epsilon/4\). Exact rational draws with fair bits use expected polynomial work. A hard cap follows as [in the previous sampler](cancelling-opposing-prices-in-the-measured-sat-prism.md) by budgeting an additional \(\epsilon/4\) for the failure of bounded rejection on all integer draws combined. Thus the sampling dependence stays polynomial in log inverse accuracy.

For the count, request \(Z_V\) to relative error \(\epsilon/4\) with failure \(\delta/2\). Independently estimate \(p\) by fresh Bernoulli trials with the positive sampler at TV error \(\epsilon/32\). For \(n\ge 256\ln(4/\delta)/\epsilon^2\) the observed fraction is within \(\epsilon/16\) of its mean with failure at most \(\delta/2\) by Hoeffding's inequality. Including sampling bias gives absolute error at most \(3\epsilon/32\), hence relative error at most \(\epsilon/4\). Use the identity \(Z_W=2pZ_V/q^m\). The two relative errors compose within \(\epsilon\). Hard caps on rational draws can instead use a third of the failure budget, splitting the remaining budget equally between the two estimates and replacing 4 by 6 inside the logarithm. The counting procedure pays inverse relative precision. None of these counting calls enter the sampling procedure.

## Applying the reduction to measured SAT prisms

[The measured reader](../experiments/sampling_the_measured_prism_after_summing_independent_sites.py) starts from the original numbered clauses, frame pins, disjoint signed pair measurements and two other hidden names. Use the [received implication-order acquisition](weighted-ideals-from-contradictory-occupation-signs-in-the-measured-prism.md), including the local list sizes, signed reversals, forced assignments and collapsed directed cycles. As before every old shore must be certified empty or have this representation, with at least one surviving. Each surviving order has weight \(C\prod_{v\in I}\lambda_v\) for an ideal \(I\), counting actual logical ground fillings.

Take the transitive reduction of this order. Retain a vertex cover \(K\) of the undirected cover graph. The reader takes the smallest of the nonminimal sites, the nonmaximal sites and endpoints of a greedy maximal matching. These are all covers and the chosen one is at most twice the minimum size. Omitted sites interact only with retained sites by immediate comparisons. They may be comparable along longer paths.

The support on \(K\) is the restriction of the **transitive closure** to \(K\). Necessity follows from the full order. Any such retained down-set extends by taking its downward closure. For each omitted \(v\) let \(D_v,U_v\) be its lower and upper neighbors in the transitive reduction. Given a retained word \(X\), the contribution of this bit is
\[
 F_v(X)=\mathbf1_{U_v\cap X=\varnothing}
             +\lambda_v\mathbf1_{D_v\subseteq X}.
\]
These are its weights at zero and one, respectively. Their product over the omitted sites, times \(C\) and the selected retained activities, gives the exact marginalized weight on supported \(X\). It can be evaluated in polynomial time. The weight is an integer at most \(3^m\) on a shore with \(m\) old edges, because it counts local three-way choices. Intermediate products also have polynomial bit lengths.

Each of the two indicators in \(F_v\) is log-supermodular. In the cross terms the decreasing indicator on either set and the increasing indicator on the other imply the decreasing one on the intersection and the increasing one on the union. When both cross terms hold, both indicators hold on both sets, and both cross terms still hold after intersection and union. This proves log-supermodularity of the sum. Multiplication by the unary factors and the support indicator preserves the inequality.

With two nonempty shores, use disjoint retained coordinates and one marker bit. At zero let the first order vary and fix the second retained word empty. At one let the second vary and fix the first retained word full. These are simple implications. Define the value to be the **active** marginal including its true scalar. No choices, even among omitted sites, are charged for the inactive order. Masks on different branches are comparable, so this full weight is log-supermodular. The reduced dimension is the sum of the retained cover sizes plus one if both shores survive.

After an accepted mask, sample each omitted site independently using its two displayed weights. Undo the component identifications and signs, then draw uniformly from each actual spelling list. The ideal proposal returns a uniform logical ground. Feed the same trial into the [single specified ground test for positive gaps](cancelling-opposing-prices-in-the-measured-sat-prism.md). In particular for \(D\) feasible words and penalty \(w\) with \(Dw<1\), the arm of relative weight \(Dw\) requires that the trial hit one specified ground. It proposes a uniform feasible word and accepts a positive gap \(a\) with probability \(w^{a-1}\). All grounds and positive gaps then have relative weights 1 and \(w^a\). The combined ideal acceptance is at least \(15/64>2/9\), so the same previous error allocation applies. Uniform affine lifting restores the actual named exterior, including the pair. This yields the stated sampling bound with polynomial factors also in the original input length. For an input of length \(M\), a total retained dimension \(O(\log^3 M/(\log\log M)^4)\) suffices for polynomial time under the preprint. The total number of omitted sites can be much larger.

## A growing comparison with many different hidden choices

Let \(k\) grow through multiples of three. Use \(k\) lower sites. For each consecutive triple add the three upper sites requiring, respectively, each of its pairs. This is the standard example of dimension three on that triple. Also add one upper site for each \(h\)-subset of the lower sites. Write
\[
 h=\lceil(k\log_2 k)^{1/3}\rceil,\qquad
 m=\binom{k}{h},\quad
 H=\lfloor\log_2(m/(8k))\rfloor,\quad
 \lambda=2^{-H}.
\]
Use sufficiently large \(k\), so \(3\le h<k\) and \(H\ge1\). Independently choose the activity of each added upper site as \(\lambda_S=2^{-H_S}\) with \(H_S=H\) or \(H+1\). All other sites have activity one. There are no repeated upper neighborhoods. The solver necessarily keeps the lower sites even in the reversed description. This side has size \(k\), the other side is larger, and any maximal matching saturates every lower site since each has more than \(k\) neighbors. The opposite calibration contributes no retained site.

For \(X\) a lower mask let \(c_X\) count the base pairs it contains. The graph weight after omitting the upper sites and removing the common factor is strictly positive:
\[
 W(X)=2^{c_X}\prod_{S\subseteq X,\ |S|=h}(1+\lambda_S),\qquad
 A=\prod_{|S|=h}(1+\lambda_S).
\]
In particular \(W(\varnothing)=1\) and \(W([k])=2^k A\). Use [the signed compiler](../experiments/printing_opposing_prices_in_both_measured_sat_shores.py) with all these relations, exponents \(-H_S\) and calibration
\(j=\sum H_S+k+\lfloor\log_2 A\rfloor\).
Both actual ground populations divide by the same untouched factor times \(2^{\sum H_S}\). The result is \(\sum_X W(X)\) and \(3\cdot 2^{k+\lfloor\log_2 A\rfloor}\), respectively. The calibration order has at most one nontrivial path component, the rest being isolated or fixed, hence has no cover edges. The designated old endpoint uses fourteen internal pair observations and leaves two genuine unobserved names.

### Why the retained dimension matters

The full order has at least \(m\) sites and the dimension-two test fails on an induced standard example. In each base triple, reversing two distinct incomparable diagonal pairs would force both off-diagonal comparisons into a cycle. The total printed length \(M\) satisfies
\[
 \log M=\Theta(\log m)=\Theta(k^{1/3}\log^{4/3}k).
\]
Indeed every upper site needs its own edges, while the full logical construction uses \(O(k+m(h+H+1))\) edges and the original registered repetitions have polynomial size. Apply \((k/h)^h\le\binom{k}{h}\le k^h\). Direct enumeration even of the retained masks is superpolynomial in \(M\). The [earlier cut approach](cancelling-opposing-prices-in-the-measured-sat-prism.md) applies on the full site set but its runtime bound is also superpolynomial there.

The direct retained evaluator has very large value lengths. The ratio \(W([k])/W(\varnothing)\) in lowest terms has denominator \(2^{\sum H_S-k}\) since every numerator \(2^{H_S}+1\) is odd. Thus even an arbitrary common rescaling leaves at least one of the two values with bit length \(\Omega(mH)\). Substitution into the original Liu–Yin bound on \(k\) variables does not certify polynomial time either. The present bound at \(d=k+1\) is polynomial in \(M\), including for TV tolerance \(2^{-40k}\).

Ignoring the optional upper choices changes the measured law. Here \(8k\le m\lambda<16k\). Since \(\log(1+t)\ge t/2\) for \(0\le t\le1\), \(A\ge e^{2k}\). The calibrated graph probability is at least \(1/4\) from the full mask alone. Keeping the same calibration and replacing each extra factor by its largest individual term, which is one, leaves graph weight at most \(2^{2k}\). The resulting graph probability is at most \(2^{k+1}/(3A)\). This is exponentially small.

Even an exact proposal proportional to \(2^{c_X}\) corrected only by rejection with the product bound \(A\) can have exponentially small acceptance. For a mask missing \(s\) sites the product divided by \(A\) is at most
\[
 \exp\{-2k(1-(1-s/k)^h)\},
\]
since at least this fraction \(1-(1-s/k)^h\) of all added neighborhoods meet the missing set. For \(s<k/h\) the bound is at most \(e^{-hs}\). Summing those bounds over nonempty missing sets costs at most \((1+e^{-h})^k-1=o(1)\). For the remaining sets the cost is at most \(2^k e^{-2k(1-e^{-1})}=o(1)\). Thus \(\sum W=(1+o(1))2^k A\). The original core alone has sum \(18^{k/3}\), by summing \(1+3+6+8\) in each triple. Acceptance is \((1+o(1))2^k/18^{k/3}\). Conversely the full-mask concentration gives a simple constant-error control on this particular family. A one-missing-site mask alone has weight relative to full at least \(2^{-2}e^{-16h}\), because it loses two base pairs and \(hm/k\) added factors, each costing at most \(\lambda\) in its log. Omitting such words does not meet \(2^{-40k}\) accuracy. These examples compare specific methods.

### Lower bound on the size of a pairwise representation

A stronger distinction concerns representing the full **marker and retained-masks law**. Allow a different undirected binary model with arbitrary nonnegative real unary and pair tables for each input, with any auxiliary Boolean sites, and marginalize the auxiliaries. Fix the visible coordinates, allowing relabeling and complement. We show that representing every one of the above laws even to TV \(2^{-40k}\) needs
\[
 t=\Omega\big(\sqrt{m/\log m}\big)
\]
total binary sites in the worst case. This concerns direct visible marginals. It places no restriction on algorithms that use rejection, arbitrary decoding or only the old endpoint probe.

Let \(p_X\) be the **joint** probability of the graph marker and \(X\). For every \(h\)-set \(S\) compare \(p_S\) to
\[
 \theta_S p_{\varnothing},\qquad
 \theta_S=2^{c_S}(1+3\lambda/4).
\]
Precisely one of the added neighborhoods is contained in \(S\), so the comparison reads its price choice. The threshold is independent of all these choices. On the ground law the absolute difference is \(2^{c_S}\lambda/4\) divided by the combined normalized population. The latter is at most \(2^{28k}\), using \(A\le e^{16k}\), at most \(2^{2k}A\) on graph and at most \(3\cdot2^k A\) on calibration. Since \(\lambda\ge2^{-k}\) and \(\theta_S\le 2^{k+1}\), all strict signs survive TV \(2\cdot2^{-40k}\) for sufficiently large \(k\). One such error covers passage from grounds to the registered positive-temperature law, by the original thermal bound \(2^N w\) at \(N\) spins. On the physical exterior take the graph flag from the unobserved pair and read the lower sites from the source slots when the flag is one. Extend the readout in any fixed way off the ground supports. On the calibration shore the retained coordinates take their specified fixed values.

For \(t\) total sites pad with independent hidden sites as necessary and use a complete graph, absorbing parallel factors by multiplication. The raw unary and pair entries give \(p=2t^2\) real parameters. Before normalization each displayed visible mass is a sum over hidden words of monomials of degree at most \(t+\binom t2\le t^2\). Clear the common normalizer. The \(m\) displayed differences are fixed polynomials in these parameters. If \(m\ge p\), [Warren's strict sign theorem, Theorem 3, 1968](https://raw.githubusercontent.com/ryotat/mlss15/master/mlss15.pdf#page=52) permits at most \((4e\,t^2m/p)^p\le(6m)^{2t^2}\) sign patterns. The \(2^m\) price choices give all patterns, proving the claim. If \(m<p\) the bound already holds. This also applies when the graph branch alone is normalized conditionally by itself. The same ratio comparisons then have at least as much slack.

## Replays at the printed addresses

The [signed checker](../experiments/check_hamming_compression_of_measured_prism_orders.py) uses exhaustive minimization and exhaustive sampling of the small positive proxy. The general complexity claims use the cited algorithms externally. The extra functions in [the measured implementation](../experiments/sampling_the_measured_prism_after_summing_independent_sites.py) require a minimum-value routine and a sampler on a positive evaluator. The witness needs no supplied order or hidden clause assignments.

* On 138 further tables, including one with 10001-bit weight bound, 30312 ordered pairs verified the input inequalities, support extension and smoothed inequalities. Every minimum and accepted price also agreed with enumeration restricted to the original support. The four-bit large-value example used a proxy bit bound 1921. At small dimension the relative-count test perturbed the exact proxy estimate to either permitted endpoint and independently sampled the success fraction.
* The earlier single orders with 2808 and 17712 ground words both went from four sites to three. The two surviving populations of 41553 and 387420489 went from five combined sites to four. All counts include the actual constants.
* At \(k=6,h=3\) and \(k=9,h=4\), the explicitly signed logical joins numbered 466 and 3901. The two full order dimensions including the marker were 34 and 146. The retained dimensions were 7 and 10. Exact retained-mask masses agreed as multisets with the independent subset calculation, and the comparisons read all 20 and 126 choices respectively. For the first small test use \(H=0\) when the asymptotic expression is negative. A separate check read all 1024 patterns on the ten triples of five sites. Five larger size tests checked the numerical sign bound. These are logical and arithmetic controls.
* [Lean 4.19](../lean/HammingOrderCompression.lean) at trust zero verifies the curvature identity, repair of the stated integer rounding deficit, extension from the closed-set inequalities, submodularity of the Hamming objective and its attained envelope, and the cleared-denominator leakage bound. The declarations use at most propositional extensionality and quotient soundness. Numerical bit complexity, integer minimization, Warren's theorem, the physical reduction and the external positive sampler remain separate mathematical inputs.

For both **numbered** layouts take three lower sites and upper neighborhoods \(012,01,02,12\), with upper activity \(1/2\) on \(01\) and one elsewhere. Use the same observed frame and the old endpoint probe at \(j=3,5\). The pair neighborhoods contain the three-by-three standard order. The previous dimension-two algorithm declines it. Ordinary three-fill elimination succeeds at this size. Both orders with the marker have nine sites before and four after retention. Up to permutation of the three retained sites, the eight weights in the recovered frame were
\[
 (24,4,4,2,3,2,2,2).
\]
The ratio of the product at odd masks to that at even masks is \(1/2\), whereas a positive pairwise product on those three bits would have ratio one by cancellation. The measured ground populations are 43 against 24 or 96. The corresponding XOR probabilities are \(43/67\) and \(43/139\). Conditioning the two unmeasured names in all four ways recovers joint entries \(((1-p)/2,p/2,p/2,(1-p)/2)\) for each \(p\). Both orders of the marker calculation agree. There are 1244 and 1184 measured pairs with 41 and 39 logical joins. At 228 spins and 487 repetitions the additional thermal error in either ground fraction is below \(2^{-3220}\).

| Layout | Two unmeasured names | Repeated clauses | Loss at 3 | Loss at 5 |
| --- | --- | ---: | ---: | ---: |
| Bare | 443611, 453564 | 221906700 | 1034875 | 1142502 |
| Decorated | 585329, 591195 | 291982500 | 1097708 | 1122545 |

The checks parse the unit-repeat numbered file with the registered weight and score the complete repeated pivot and private names at \(P=389310\). The target precision supplied to the draw was \(2^{-80}\). One of the four complete draws passes the strict \(1094934.375\) verifier. The theorem controls the conditional law. It does not turn that law into a general SAT witness or prove either implication from P = BQP.
