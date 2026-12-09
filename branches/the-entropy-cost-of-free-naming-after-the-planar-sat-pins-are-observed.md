# The entropy cost of free naming after the planar SAT pins are observed

On the registered cubic planar SAT source, a single typical set of observed pins supports two conclusions **simultaneously for every subsequent free-spin policy**. Uniform independent naming within those spins gives native passage probability exponentially small in the number \(N\) of free bundles. A polynomial sampler with the same pins and exactly the same free spins passes with probability \(1-e^{-\Omega(N)}\). Its conditional relative entropy from uniform naming is less than \(N/350+O(1)\) bits at the registered repetition, or \(N/87+O(1)\) for every integer repetition \(R\ge1\). Conversely any naming law achieving constant conditional passage on that typical set spends \(\Omega(N)\) bits of relative entropy. This prices a change in the distribution of names at fixed spins on a known signed input. The calculation uses the observed signed literals to choose a satisfying physical polarity. [Observed-pin theorem and source](native-passage-on-observed-planar-sat-frames.md) · [Separate hidden-gauge observation model](how-many-signed-clause-answers-buy-a-passing-planar-sat-word.md)

## The same pins for all spin policies

Each vertex has one free bundle and three private pinned bundles. Each bundle has thirty names. There are \(P=(7R/2+3)N\) pivots. After optimal pivot and private assignments, each pivot costs the smaller of its two counts of jointly false pairs in banks of fifteen. The strict cutoff is \(TP\), where \(T=45/16\). Prescribe arbitrary pin parities. Draw the three named pinned bundles at each vertex independently and uniformly in their parity classes, independently across vertices. A spin policy may use the entire resulting pin word \(h\).

Let \(\mu\) be the expected minimum of two independent \(\mathrm{Bin}(15,1/4)\) variables and let \(c=\binom{28}{14}/4^{30}\). At a fixed mixed pivot, condition on its pinned false-literal pattern with \(i,j\) false names in the respective banks. If \(i+j<30\), at least one free coordinate can restore the free parity without affecting either count. The two free parity prices coincide. When all pinned literals are false, the correction to the independent free-bit mean at parity sign \(s\) is \(s\binom{28}{14}/2^{30}\), where \(s=(-1)^{\#\text{false free literals}}\). In general, for banks of sizes \(a,b\), the signed moment of their minimum at independent fair bits is
\[
 2^{-a-b}\sum_{t=1}^{\min(a,b)}
 \binom{a-1}{t-1}\binom{b-1}{t-1}
 =2^{-a-b}\binom{a+b-2}{a-1}.
\]
This follows by writing the minimum as a sum of intersections of upper tails and taking the alternating binomial sum in each tail.

Averaging the pointwise **minimum** of the two whole-bundle free parity prices on a fixed pin parity gives \(\mu-c\) at either pin parity. With even pin false parity the exceptional mask has probability \(2^{-29}\), and with odd parity it has probability zero. The corresponding upper envelopes average to \(\mu+3c\) and \(\mu-c\). A free/free pivot has mean at least \(\mu-c\) for either free parity pair. A pinned/pinned pivot retains its actual cost at \(h\) and its unconditional mean is in the same interval. The integer checker separately sums completions of all unused free coordinates, including both fixed pin parities. [Integer computation](../experiments/check_the_entropy_cost_of_free_names_on_observed_sat_pins.py)

Sum these lower envelopes over the received pivots to obtain \(K(h)\). Any specified free spin vector has conditional mean at least \(K(h)\). The unconditional mean of \(K(h)\) is at least \((\mu-c)P\), with \(\mu-c>T+2/512\). Resampling one vertex's triple of pinned bundles changes at most \(2R+3\) affected pivot costs of range fifteen. Thus the sum changes by at most \(30R+45\le12P/N\). Bounded differences on the \(N\) independent triples puts \(K(h)\) above \((T+1/512)P\) except on a set of probability \(e^{-\Omega(N)}\). Conditional on each such \(h\) and any **fixed** spin vector, the free naming uses \(N\) independent bundles and replacing one affects at most \(5R\) pivots of range fifteen. A second bounded-difference bound makes even loss \(\le(T+1/1024)P\) exponentially unlikely. Integrating over any spin policy preserves the bound on exactly this same set of \(h\). Repetition of a site in all \(R\) copies contributes to its bounded change. At \(R=2N+31\) the exponent is of order \(\sqrt P\). [Bounded-difference inequality](https://doi.org/10.1017/CBO9781107359949.008)

## Fixing or biasing one named site

Recover the free/free adjacency and literal polarities from the printed signed banks. Choose a deterministic independent set of \(k\) free bundles. Greedy deletion of a vertex and its at most three neighbors permits any \(k\le\lceil N/4\rceil\). In each selected bundle choose one site whose every occurrence has the same literal polarity. At least 29 of the 30 sites have this property on the specified source. Fix it to satisfy those occurrences, then sample the other 29 names uniformly subject to the requested original free parity. An equivalent coupling takes a uniform 30-site parity word and, if the selected site is wrong, flips it and a predeclared different site in its bundle. Each allowed target has exactly two preimages. Each selected bundle therefore costs exactly one bit of relative entropy.

Exactly \(5Rk\) pivots have one selected free endpoint. There is no overlap because the selected vertices are independent. At a touched pivot the chosen literal removes its pair from one bank, leaving fourteen and fifteen relevant pairs. Set \(\nu=\mathbf E\min(\mathrm{Bin}(14,1/4),\mathrm{Bin}'(15,1/4))\). On a free/free pivot the unselected endpoint has 29 independent fair relevant coordinates even if its full parity is prescribed. If it is a pin endpoint, the same statement holds when averaging over the pin names at either fixed pin parity. For each realized opposite endpoint first take the maximum over the selected free endpoint's parity. Only its all-false 29-bit pattern can see the parity of the selected endpoint. It occurs with probability \(2^{-29}\). The tail identity now gives the exact upper-envelope mean
\[
 A=\nu+\binom{27}{13}/4^{29}=\nu+2c.
\]
The equal-weight opposite patterns here are the actual 29 surviving named bits. They remain fair when the omitted thirtieth bit is set by that endpoint's parity. The upper envelope also controls a free/free price if both spins depend on all the pins. The unchanged pivots have averaged upper envelope at most \(B=\mu+3c\).

More generally, with probability \(\lambda\) apply the fixing operation independently in each selected bundle, and otherwise leave its uniform naming alone. The preferred literal then has probability \(q=(1+\lambda)/2\) of being true. Conditional on that bit, the remaining coordinates have their original uniform parity-completion distribution. Thus the exact cost is \(k[1-h_2(q)]\) bits at **each** pin word and spin vector, where \(h_2\) is binary entropy. The intervention leaves the whole signed ordinary error profile unchanged. The resulting pointwise upper envelope \(J(h)\) for all subsequent spin policies has expectation at most
\[
 BP-5Rk\lambda(B-A).
\]
One can compute \(J(h)\) by summing local maxima from the actual banks, using the corresponding mixture of upper envelopes at each touched pivot. Its pin-triple bounded change is again at most \(30R+45\). If the displayed mean is at most \((T-\eta)P\) for a fixed \(\eta>0\), with probability \(1-e^{-\Omega(N)}\) we have both the preceding lower bound on \(K(h)\) and \(J(h)<(T-\eta/2)P\). On those pins the modified independent bundle samples have bounded change \(75R\) at any fixed spins, giving conditional failure \(e^{-\Omega(N)}\). Thus the same event controls both laws and all spin policies chosen after observing the pins. A concrete sufficient condition on specified pins is that the computed two envelopes straddle the cutoff by fixed positive fractions of \(P\). At \(R\le3\), some specially chosen pins already exceed budget with their frozen pivots alone.

| Selected vertices | Probability of applying the fix | Repetitions with a strict mean margin |
| --- | --- | --- |
| \(\lceil N/19\rceil\) | 1 | all \(R\ge1\) |
| \(\lceil N/34\rceil\) | 1 | \(R\ge23\) |
| \(\lceil N/35\rceil\) | 1 | \(R\ge103\) |
| \(\lceil N/4\rceil\) | \(1/4\) | all \(R\ge1\) |
| \(\lceil N/4\rceil\) | \(1/8\) | \(R\ge9\) |

For the first row the per-pivot margin exceeds \(10^{-6}\) even at \(R=1\). These sufficient repetition thresholds follow by integer arithmetic, with the smallest indicated repetition for each effective density in this envelope test. Lean 4.19 checks positivity at the endpoints and propagation to every larger integer repetition. The checker compares the entropy constants by raising rational numbers to integer powers. [Formal integer budgets](../lean/ObservedPlanarNamingBudget.lean)

## Consequences for the original passage probability

At a good fixed frame and fixed free spins let \(p\) be the honest uniform naming probability of passage, and let a different named law pass with probability \(s\). Applying the log-sum inequality on the passing and failing events separately gives
\[
 D_2(Q\Vert U)\ge s\log_2(1/p)-h_2(s).
\]
Consequently any constant-success law spends linear relative entropy. The same inequality applies to the joint spin/name law at the same given spin distribution, including a policy chosen from these pins. The soft fixes above spend less than \(N/87+O(1)\) bits at all repetitions and less than \(N/350+O(1)\) at registered repetition. Their success is \(1-e^{-\Omega(N)}\) uniformly in the spins. In particular the original uniform naming has passage probability **at least** \(2^{-N/350-O(1)}\) on the same typical registered pins, improving the lower bound from a single passing word per fiber. Together with its exponential upper bound this gives the bundle-scale exponent in both directions.

If a circuit sees the 29 free names before it chooses their parity, it can force the thirtieth name to have the desired polarity by choosing the appropriate parity. With independent fair names its reported parity is itself fair. Conditioning on this chosen parity reveals the selection. A policy that sees only the pins and uses fresh fair naming within each chosen parity has the earlier upper bound. More generally, if there are at most \(2^b\) candidate free lifts, each marginally uniform at its declared spins for the given pins, choosing after seeing all their names costs a factor at most \(2^b\) by a union bound. This quantifies the difference between observing the pins and observing the free naming tape. Family 947 concerns the registered planar signed SAT source.
