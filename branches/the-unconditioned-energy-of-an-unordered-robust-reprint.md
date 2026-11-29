# The unconditioned energy of an unordered robust reprint

The probability that a uniformly chosen **printed ordinary clause** fails in a Gibbs draw at \(t=2^{-256}\) decides the complete SAT gap at additive precision \(2^{-26}\). The input can be either side-thirteen robust reprint with arbitrary permutations of clauses, literals, and names and arbitrary consistent complements of variables. The estimator receives just the signed CNF. It needs no key identifying the raw sites, the shared anchor, the old gates, or even the choice of printer. At this precision a SAT oracle suffices by minimizing loss on that same anonymous CNF. Approximating the observable in uniform quantum polynomial time is therefore equivalent to SAT belonging to BQP.

At the same precision an estimator in fixed-point logic with counting on all legal prints exists if and only if $P=NP$. The forward implication uses the original reduction. The reverse implication uses the uniform ordered old-formula transduction and the physical minimum bound below. [Uniform reconstruction](an-ordered-old-formula-from-the-anonymous-physical-reference.md)

## Relating the Gibbs mean to the minimum of the received clauses

Let \(m>0\) be the number of old proper ternary clauses, \(v\) their minimum loss, \(G\) the gate count, \(O=4G\), and \(s\) the number of signed parity rows. Each row is reprinted in four ordinary clauses. Each of those has one private block of \(a=19\) or \(25\) microscopic clauses, so the received CNF has \(N=4as\) clauses. Let \(F\) count failed *received* clauses, \(H\) count wrong underlying parity rows, and \(e=\mathbb E F/N\). The test samples a printed clause uniformly and independently of the Gibbs draw. It can read the clause directly at its three printed variables. Reindexing clauses and complementing variables bijects complete words and preserves every corresponding clause value, the Gibbs weights and \(e\).

Fix the raw bits and the anchor. In one private block the minimum loss is the indicator that its ordinary source clause fails. The 1,024 or 8,192 fillings include an attaining one, with either anchor. Consequently \(F=H+Y\) where \(Y\) is the sum of nonnegative integer excesses over these private minima. The private blocks are conditionally independent. For each excess \(Y_i\), every positive term has relative weight at most \(t\) against one attaining term and \(Y_i\le a\). In particular
\[
  0\le e-\frac{\mathbb E H}{N}\le 8192t,\qquad
  \min F=\min H=O+2v .
\]
These bounds use the unconditioned thermal law and the actual private multiplicities. [Pointwise minimum and tables](the-full-five-row-partition-and-its-quartic-parity-bound.md) · [Attaining source encoder](numbered-decoder-loss-on-the-side-thirteen-lift.md)

The positive wire comparison bounds \(\mathbb E H-(O+2v)\) by \(2(m+4v/3)/497+s\,2^{-123}\). Its expansion hypothesis is the published Poincaré inequality for the specific MGG wire graphs. It uses \(s\ge4240G\), \(G\ge2m+3v\), so \((m+4v/3)/s\le1/8480\). It follows uniformly, even when the construction data are hidden, that
\[
 0\le e-\frac{\min F}{N}
 \le \frac{2}{76\cdot497\cdot8480}+\frac{2^{-123}}{76}+8192t
 <2^{-27}.
\]
An additive \(2^{-27}\) approximation to the optimum fraction already gives a \(2^{-26}\) estimate of \(e\). Exact minimization by amplified SAT threshold queries uses \(O(\log(N+1))\) decisions. Input reconstruction and an approximation to the partition function are unnecessary. [Positive wire comparison, inequality (3)](positive-wire-contraction-for-the-unpinned-robust-row-mean.md)

For the other direction, the reduction from a perfect-versus-\(3m/32\) old formula knows \(m,O,N\) when *making* its single query. Its public decision threshold is \((O+3m/32)/N\). Every NO word has \(F\ge O+3m/16\). On YES, the positive comparison gives \(e\le (O+2m/497)/N+2^{-123}/(4a)+8192t\). The smaller guaranteed margin is at least
\[
 \frac{3/32-2/497}{100\cdot39920} -2^{-123}/76-8192t
 >2^{-26},
\]
using \(s\le39920m\). The threshold need not be inferred by the oracle. Both directions work after any permitted scrambling. A uniform bounded-error quantum estimator would put SAT in BQP and hence give \(P=NP\) **under the external premise \(P=\mathrm{BQP}\)**. The estimator is open. [Gap reduction and literal counts](a-single-native-reprint-of-robust-matching-loss.md)

## A complete word can be verified using its received clauses

On NO the event \(F<O+3m/16\) is empty. On YES the joint probability of missing this strict threshold is at most \(2^{-m}+2^{-2m}\). To see this, separate \(H-O\ge 11m/64\) from \(Y\ge m/64\). The published raw quartet moment has \(\log_2\mathbb E\,2^{242(H-O)}\le(40+139720/2^{20})m\). Subtracting \(242\cdot11m/64\) leaves less than \(-m\). For the second event take \(u=2^{160}\). Conditional on raw bits and anchor,
\[
 \mathbb E[u^{Y_i}]\le1+8192ut
\]
since the denominator includes an attaining term and \((ut)^j\le ut\) for \(j\ge1\). There are \(4s\le159680m\) blocks. The conditional log moment is at most \(2\cdot159680m\cdot8192ut\). Subtract \(160m/64\) to get less than \(-2m\), uniformly over the conditioning. A union bound gives the claim, including when the threshold is not integral. A full-word proposal with polynomial reverse second moment on YES still reaches this verifiable event with inverse-polynomial probability. The verifier scores the emitted signed CNF against the proposed word. The broad ordinary passing word previously supplied on both promises does not meet this sharper bound on NO. [Raw exponential moment](the-precision-of-a-random-row-on-the-robust-parity-reprint.md)

## A relaxation that misses the physical mean

Consider the earlier bounded-occurrence old gap family with integral optimum at least \(116m/1025\) and real Boolean pseudoexpectations through degree \(D=\Omega(m)\) giving zero old clause loss. The previously published collision lower bound used side seventeen. The following transfer for the energy uses only the local attaining section, which also exists at side thirteen. Every raw bit of that section is a function of at most three old variables. Hub bits copy a wire, gate bits use one old clause, and shared attachments agree. The private attaining section of a five-row block uses functions of degree at most two on raw bits at a fixed anchor. Their composition substitutes polynomials of degree at most six for every received bit. It preserves Booleanity on the old cube. On every old word the composed printed loss is exactly \(O+2V(x)\). Applying the old pseudoexpectation to multilinear reductions therefore supplies a degree-\(d\) printed pseudoexpectation of loss \(O\) whenever \(6d\le D\) and \(d\ge 4\). For positivity, a polynomial of degree at most \(\lfloor d/2\rfloor\) pulls back to one of degree at most \(6\lfloor d/2\rfloor\). The old functional is nonnegative on its square. Boolean equalities follow by reduction. Permutations and sign switches preserve the degree bound. [Encoder locality](linear-degree-moments-with-no-robust-matching-collisions.md) · [Private quadratic section](local-degree-transfer-for-five-row-source-loss.md)

Thus outputting the relaxed minimum divided by \(N\) underestimates \(e\) by at least \(232/(1025\cdot100\cdot39920)>2^{-25}\), even at linear degree for a sufficiently small positive degree coefficient. This eliminates that direct numerical surrogate on both anonymous printers. It gives no lower bound against arbitrary algorithms using the input or the relaxation.

## A signed color statistic on the received clauses

Both printers admit growing legal layouts with identical stable signed color multiplicities and energy separation above $2\cdot2^{-26}$. The proof accounts for the one physical anchor and the compiler's shared reference graph. Lexicographic reference routing gives a separate finite control and a growing radius-three agreement. The original equivalence for an unrestricted anonymous estimator is intact. [Complete colored inputs and exact populations](stable-signed-colors-on-the-anonymous-robust-reprint.md)

The unsigned clause scopes with multiplicity now determine the entire old signed proper formula up to old names and order on every legal routing. A SAT oracle can compute the common calibrated estimate from that information, so the same SAT/BQP equivalence holds when the estimator receives unsigned scopes. On the explicit stable-color obstruction there is an unconditional polynomial-time estimator at the stated precision. [Unsigned inverse and positive certificate](reading-the-old-signed-formula-from-unsigned-robust-clauses.md) · [Pair readout](ordered-pair-colors-read-the-anonymous-cover-energy.md)

## Reproduction

~~~sh
python3.13 -B experiments/check_unordered_robust_reprint_energy.py
python3.13 -B experiments/check_positive_wire_contraction_for_the_robust_row_mean.py
~~~

The new check enumerates the literal private energies and separately scores individual printed clauses after permutation and sign switches. It checks the physical accuracy and escape bounds by integer arithmetic. It scores 147,456 private words, 1,408 marked-clause comparisons and 64 four-block parity laws. The matched 16-clause sources have old minimum losses zero and two. Their 20,416,640-clause and 26,864,000-clause prints use certified intervals for the thermal means. The worst-case guaranteed decision margin exceeds 0.0000000224764. [Executable check](../experiments/check_unordered_robust_reprint_energy.py)
