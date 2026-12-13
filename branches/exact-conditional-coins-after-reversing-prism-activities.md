# Exact conditional coins after reversing prism activities

Family 947, working argument. The [numbered mixed-gate receiver](recovering-mixed-gate-weights-on-the-numbered-prism.md) accepts a larger class if one replaces its last ratio engine. Keep the same printed clauses, frame pins, measured disjoint parity pairs, registered weight, separate shore tests, exact private elimination and orientation. Allow **every** remaining activity \(\mu=w_1/w_0\) to range over \([0,2]\), with \(w_0>0\). After combining parallel pairs and dividing each table by its vacant entry, require
\[
 W=\begin{pmatrix}1&b\\c&d\end{pmatrix},
 \qquad 0<b,c\le1/2,\quad 0\le d\le\min(b,c).
\]
Keep all divided constants. Reject a recognition failure on a possible shore. Under these tests and \(2^N q\le1\) we obtain an exact sample of the conditioned named exterior in expected polynomial bit time, with no count, labeling or orientation supplied. [Implementation at 05fad4bb](../experiments/subcritical_draws_on_reversed_prism_activities.py). All sampling arguments use independent fair bits.

## A recursive query only when a bit can change

For root \(v\) of degree \(m\) with activity \(\mu\), the odds are \(\mu T\). Order its incident pairs with \(v\) in the row position. The product \(T\) consists of factors
\[
 f_i(x_i)=\frac{c_i+d_i x_i}{1+b_i x_i}.
\]
Remove \(v\). For factor \(i\), multiply the neighbors' activities by \(d_j/c_j\) on earlier pairs and \(b_j\) on later ones. Omit pair \(i\). Then \(x_i\) is the actual odds at its other endpoint in this graph. Indeed, the factors are successive partition ratios replacing row zero by row one, since the two partition sums for the omitted endpoint have ratio \(x_i\). Vacant states have positive weight throughout. Pinning a root to a supported state multiplies the same activities by at most one. Every remaining odds is bounded by its current activity, by comparison of the two rows at fixed neighbor spins.

Return a normalized coin of mean
\[
 r_v=\Pr(v=1)/(\mu/(1+\mu))=(1+\mu)T/(1+\mu T)
\]
when \(\mu>0\). Use zero for zero activity, one for a positive isolate. Toss a \(T\)-coin. If it succeeds return true. After failure restart with probability \(\mu/(1+\mu)\), otherwise return false. The geometric sum gives the displayed probability with at most \(1+\mu\) expected trials.

A \(T\)-trial starts with an independent \((3/4)^m\) gate, then requires each \(f_i/(3/4)\) in succession, stopping on failure. To toss one factor let \(\lambda\le2\) be the current neighbor activity in the omitted graph. Multiply it by **\(b\)** for the actual recursive query. Its occupation is now \(b x/(1+b x)\). Set
\[
 p_0=c,\qquad p_1=c+(d/b-c)b\lambda/(1+b\lambda).
\]
Mixing those endpoints by the child's normalized coin gives exactly \(f_i\), also at zero activity. Both endpoints lie in \([0,3/4]\) since \((c+d\lambda)/(1+b\lambda)\le(1/2+b\lambda)/(1+b\lambda)\). Compare one uniform threshold on that interval to both endpoints. Only a threshold between them requires the child. Reverse the child decision for decreasing factors. Removing one vertex at every call proves correctness by induction. Distinct neighbors matter here, so the algorithm first combines parallel edges.

Since \(|d-bc|\le b(1-b)\), the width satisfies
\[
 |p_1-p_0|\le 2b(1-b)/(1+2b)\le27/100.
\]
The second bound at \(b=x/q'\) follows by completing the square with remainder \(71(q')^2\) after clearing and multiplying by 200. Counting even factors skipped after earlier failures, the expected number of child calls is bounded by
\[
 (1+\mu)m(27/100)(3/4)^{m-1}.
\]
Each fresh trial is reached independently of its own coins. The queried child has \(\mu_{\rm child}=b\lambda\le1\). Thus the bound is at most .92 below the top and 1.38 at the top, as \(m(3/4)^{m-1}\) peaks at 3 and 4. Expected total calls are at most \(1+1.38/.08=18.25\). [Lean 4.19](../lean/SubcriticalPrismCalls.lean) checks the two cleared inequalities at trust zero with propext and Quot.sound. The probabilistic proof is separate.

Recover ordinary bits by thinning by \(\mu/(1+\mu)\) and conditioning after each draw. The normalized coin can also be thinned by \(3\mu/(2(1+\mu))\) to get \(3/2\) times the true occupation probability. Along a stack path each activity accumulates rational factors only from deleted neighbors. The bit lengths, rational threshold calculations and work per trial are polynomial in the input. The code uses an explicit stack. The degree and the number of reversed weights have no constant bound.

## Restoring the two shores and the measured law

For a nonempty shore \(s\) let \(C_s\) include every removed scalar and the residual all-vacant weight. Let \(p_{si}\ge1/3\) be the vacancy probabilities in order with all preceding sites vacant. The number of logical grounds is \(C_s/\prod_i p_{si}\). Use the opposite shore's list in each comparison, hence odds \(C_0\prod p_{1i}:C_1\prod p_{0i}\). With one survivor simply sample there.

The independent reviewer 3033 and the run coordinator both supplied the root race. The [older periodic contest](exact-selection-with-products-of-local-bernoulli-probabilities.md) and [quadratic comparison](quadratic-toss-cost-for-exact-product-comparisons.md) already establish the general comparison principle. Here the received sampler supplies the needed scaled conditionals. Take \(K\) the least power of two at least one and both list lengths. Divide constants by the larger. Compare a fresh binary uniform raised to power \(K\) with the normalized constant using rational endpoints. Unresolved probability after \(j\) bits is at most \(2^{-j}\), and powers use \(O(Kj)\) bits before comparison with the input rational.

Independently require success of the opposite vacancy product root. The test implementation for each factor \(p\) tries the vacancy coin, stopping true on success. At failure number \(j\) stop false with probability \(1/(Kj)\), otherwise continue. By the binomial expansion the total failure probability is
\[
 \sum_{j\ge1}\frac{(1-p)^j}{Kj}\prod_{i<j}(1-1/(Ki))=1-p^{1/K}.
\]
There are at most three expected attempts per factor. The default [pilot-free product root at c3fc755c](normalizing-prism-shores-without-pilot-tosses.md) instead uses at most \(2\sqrt3\) expected scaled occupancy calls per **whole** product. Its [code](../experiments/prism_shore_product_coins.py) and [enclosures](../experiments/check_prism_shore_product_coins.py) are independent of the graph.

Choose a fair side until both tests pass. One side has constant one and product root at least \(1/3\), so this takes at most six expected attempts. At each of \(\log_2 K\) levels require two fresh preceding winners to agree, retrying disagreement. This squares the odds at a cost of at most four expected child winners. The full choice uses \(O(K^2)\) expected scalar tests and \(O(K^2)\) expected scaled calls by default, or \(O(K^3)\) scaled calls for the separate roots. Preparing the pinned environments and drawing the selected assignment cost additional polynomial work. Then restore eliminated roots, fillings and phases as in the parent.

Use [17861207's thermal correction](../experiments/exact_draws_by_interval_refinement_on_mixed_prism_ports.py). Give the ground proposal weight one and the uniform logical spin proposal weight \(2^Nq\). For the latter require feasibility, positive gap \(h\), a \(q^{h-1}\) success, and equality of two independent global logical grounds, each including a fresh shore choice. For \(G\) grounds, the unnormalized accepted mass is \(1/G\) per ground and \(q^h/G\) per other feasible spin. Acceptance is at least half. Lift once by the uniform affine name law. A timeout at an expected-work upper bound divided by \(\epsilon\), with any feasible affine completion on timeout, gives TV at most \(\epsilon\). Exactness uses unbounded tapes.

## Distinguishing checks

[Signed checks](../experiments/check_subcritical_draws_on_reversed_prism_activities.py) at 05fad4bb compare 1,360 positive leaves from 216 rational triangles. Omitting the child tilt changes the first probability in all 216, by up to \(4/195\). On the parent's even clique family use one additional opposite internal edge to keep both triangle determinant products. At each final source socket attach the complement of the indicator of a fresh three-choice edge. The two primary states get multiplicities one and two. All primaries therefore have activity two. The unused shore is inconsistent. A fixed primary subset \(S\) contributes
\(3^{\mathrm{spare}}2^{n(n-2)/2}2^{|S|+\binom{n-|S|}{2}}\)
if it lies in one half and avoids selecting the extra opposite pair, and zero otherwise. Small width enumeration agrees through six, direct subset summation through twelve. At six sizes through twenty, 192 logical draws restored legal words. Conditioning on every exceptional assignment would enumerate exponentially many subsets. The two triangle products still obstruct the parent's homogeneous ferromagnetic or antiferromagnetic comparisons.

The same two 304-spin print digests as the parent, multiplicity 639, give the following actual completed costs on 388,060,560 and 510,606,000 clauses. The smaller width comparator still handles the finite cases.

| case | logical minima | probe-zero minima | bare cost | decorated cost |
|---|---:|---:|---:|---:|
| one reversal | 47,520 | 42,336 | 1,874,114 | 1,810,831 |
| all four | 2,176 | 1,920 | 1,961,657 | 1,898,374 |
| two shores, separate roots | 8,742,330 | 1,459,620 | 2,008,943 | 1,845,337 |
| two shores, whole root | 8,742,330 | 1,459,620 | 1,893,923 | 1,895,179 |

Both first cases fail the previous activity test. The 53,568-ground inconsistent corner example still fails recognition. On the unequal shores 1,024 trials gave 182 and 185 first-shore choices against probability \(18641/107930\), using 23,498 and 9,551 scaled calls respectively. The distributional guarantee comes from the identities above. Two of the eight named outcomes exceed the strict verifier cutoff 1,914,772.5.

## Why clipping fails

[Connected control at 9fb150e1](../experiments/check_thermal_separation_after_clipping_prism_weights.py). Use an odd clique of order \(n\ge5\) with the same nearly equal split and extra opposite edge. At each vertex attach three private vertices forming an all-opposite \(K_4\) together with that vertex. All degrees are odd. Each source chain has even length degree minus one and the last socket for the same unary. This comparison uses the logical measurement layer and restored taps. The full numbered print replay above is separate.

For either common activity \(\lambda=1,2\), an occupied clique vertex requires every opposite-half neighbor vacant. Conditional on the other bits, those vacant contacts cost at least a factor two each in its occupied-to-vacant ratio. The probability of any occupied clique vertex is at most \(2n\,2^{-\lfloor n/2\rfloor}\). With the clique vacant, each attached triangle independently has no occupied vertex with weight 64 or one occupied vertex with total weight \(24\lambda\). Thus the nonempty flags have rates \(3/11\) after clipping and \(3/7\) in the true law. The event that their fraction exceeds \(27/77\) separates the two with error exponentially small in \(n\). The flags are read from physical taps at ground. The thermal tail is at most \(2^Nq/G\le1/G\) with \(G\ge64^n\) from the all-vacant clique alone. Even a surrogate retaining that exact tail and clipping only the conditional primary law at ground has TV tending to one from the true named law. Exact summation at \(n=21\) gives .74332062 versus .18990672 on 84 sites and 336 factors. This tests replacing the weights by one. It places no limit on a different acquisition algorithm or on general SAT.
