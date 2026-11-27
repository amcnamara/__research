# Orthogonal projection bounds for sequential NAE measurements

Let the Hermitian involutions \(A_1,\ldots,A_n\) be measured projectively in the stated order from normalized trace \(\tau\). Use the real Hilbert space of Hermitian operators, with \(\langle B,C\rangle=\tau(BC)\). Suppose the signed observables commute in each tested NAE triple and their trace-state context laws have average loss \(\nu\) on the \(N\) tests. Count repeated occurrences of native pairs. The ignored-outcome map \(P_k(B)=(B+A_kBA_k)/2\) is an orthogonal projection, since conjugation by \(A_k\) is a self-adjoint isometric involution. Its residual obeys \(\|(I-P_k)B\|_{2,\tau}=\|[A_k,B]\|_{2,\tau}/2\). The exact sequential pair correlation for \(i<j\) is \(\langle A_i,P_{i+1}\cdots P_{j-1}A_j\rangle\). [Measurement law and the linear commutator bound](local-gram-rank-rounding.md#a-quantum-measurement-order-that-produces-one-genuine-word)

## Splitting the interval between the endpoints

For any vector \(x\), any \(y\) and any orthogonal projection \(P\), the two terms in \(Py-x=P(y-x)-(I-P)x\) are orthogonal. Hence
\[
  \|Py-x\|^2\le \|y-x\|^2+\|(I-P)x\|^2 .
\]
Start at \(y=x\) and iterate. The squared total displacement is at most the sum of the squared residuals of the **original** \(x\) at the individual projections. This holds in either order of composition.

For one native endpoint pair define
\[
 b_{ij}=\min_{i\le c<j}
 \left[
 \sqrt{\sum_{i<k\le c}\|[A_k,A_i]\|_{2,\tau}^2}
 +
 \sqrt{\sum_{c<k<j}\|[A_k,A_j]\|_{2,\tau}^2}
 \right].
\]
Move the maps through \(P_c\) to the left side of the pair inner product using self-adjointness. The new left and right vectors each have norm at most one. Subtract the original inner product, changing one vector at a time, and use the displacement bound on each side. The absolute change in correlation is at most \(b_{ij}/2\). This includes a charge entirely to either endpoint. Choosing \(c=i\) alone replaces the previous sum of commutator norms by its root sum of squares. An interior split also permits a zero bound when all the earlier maps fix the left endpoint and all the later maps fix the right endpoint.

Put \(D_{\rm split}=\sum_e\sum_{\{i,j\}\subset e} b_{ij}\), charging the three pair occurrences of each test. Literal signs preserve all norms. The indicator of a monochromatic triple is one quarter of one plus the three signed pair products, so the expected loss fraction of the actual sequential word is at most \(\nu+D_{\rm split}/(8N)\). Thus on a gap-NO instance with threshold fraction \(g\), every valid representation and order satisfies \(\nu+D_{\rm split}/(8N)\ge g\). If a uniform construction gives at most \(g-\delta\) on every YES for known inverse-polynomial \(\delta>0\), an ideal sample has probability at least \(\delta/g\) of scoring strictly below the threshold. This follows directly from Markov's inequality. Uniformly implementable sampling with total variation error at most \(\delta/(2g)\) retains half that probability. Explicit polynomial-dimensional rational instruments also permit deterministic conditional-expectation extraction under this mean-loss guarantee. These implications still require the construction on a complete gap reduction image. [Native extraction and implementation hypotheses](local-gram-rank-rounding.md#a-quantum-measurement-order-that-produces-one-genuine-word)

## Constructing an order from squared commutators

Write \(c_{jk}=\|[A_j,A_k]\|_{2,\tau}\), and let \(d_j\) count the native triples incident to site \(j\), with multiplicity. Assume distinct sites within each triple and pairwise commutation there. For an order \(\pi\), define \(T(\pi)\) by summing \(c_{kj}^2\) for every native pair occurrence and every intervening site \(k\), with \(j\) its later endpoint. For a uniform permutation, each specified relative order of three distinct sites has probability \(1/6\). Either endpoint may be later. Summing over the three pairs per triple, and using zero commutator for endpoints of the same test, gives
\[
       \mathbb E_\pi T(\pi)=\tfrac13\sum_j d_j\sum_k c_{jk}^2 .
\]
Given rational squared norms, fix the next site minimizing the conditional expectation of \(T\) under uniform completion. For each weighted triple of indices, only its remaining relative orders enter this calculation. This gives a polynomial-time permutation with \(T(\pi)\le\mathbb E T\). If only estimates with entrywise error \(\eta\) are available, perform the same procedure on the estimated costs. Each order's objective changes by at most \(3nN\eta\), so the output exceeds the true uniform expectation by at most \(6nN\eta\).

Cauchy–Schwarz over the \(3N\) one-sided root sums then gives, for the order from exact costs,
\[
 L_{\rm seq}\le \nu+\frac18\sqrt{\frac1N\sum_j d_j\sum_k c_{jk}^2}.
\]
The same upper bound holds for mean loss when the order itself is uniform, by Jensen's inequality. Thus a constructor whose observables meet this order-independent bound with inverse-polynomial slack can use a random order directly. For perfect context scores on NO the weighted sum of squared commutators must be at least \(64Ng^2\). A successful specialized order can still exist when the sum is large; the uniform-order test is sufficient.

## An order with many weak intervening measurements

Use \(2m\) disjoint signed NAE triples, each on distinct private labels, with qubit observables. On each of \(m\) triples use \((Z,-Z,I)\). On spacer triple \(k\) use \((A_k,I,-I)\), where \(A_k=\cos\theta\,Z+(-1)^k\sin\theta\,X\) and \(0<\theta<\pi/4\). All contextual losses vanish. Order the \(m\) first \(Z\) labels, then the \(m\) complete spacer triples, and finally each remaining pair \((-Z,I)\) in its own triple. The scalar labels have deterministic outcomes. Every \(Z,-Z\) pair in a tested triple crosses the \(m\) alternating spacer axes and otherwise only commuting observables. For each spacer its commutator with either endpoint has normalized norm \(2\sin\theta\).

The original one-sided sum gives the normalized upper bound \(m\sin\theta/8\). Charging the squared residuals to the later endpoint gives \(\sqrt m\sin\theta/8\). The actual loss is
\[
       (1-\cos^2\theta\,\cos(2\theta)^{m-1})/8 .
\]
On the real span of \(X,Z\) each dephasing map projects onto its Bloch axis, so the surviving pair correlation magnitude is the product of consecutive axis inner products. The two endpoint angles are \(\theta\) and every interior angle is \(2\theta\). The scalar pairs have zero net signed contribution in each nontrivial test, and the spacers always pass.

Take \(m=L^4\) and \(\tan(\theta/2)=L^{-3}\) for integers \(L\ge2\). These observables have rational entries. The one-sided sum divided by \(8N\) grows linearly in \(L\), while the new bound tends to zero as \(1/L\). Thus at any fixed positive rejection fraction, the new condition certifies the order for all sufficiently large \(L\). The example concerns the strength of the order certificate on a satisfiable control of occurrence one. [Exact qubit checks](../experiments/sequential_projection_disturbance.py)
