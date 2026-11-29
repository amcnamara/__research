# Quadratic sign questions and an exact reader on the same noisy frustrated plane

A long dependence through the marked row suffices to defeat a small number of adaptive binary quadratic sign questions under a uniform private gauge and independent label noise. Other dependencies may have length two. This covers the growing frustrated cube grids, on which the complete noisy signed prefix still yields the clean marked parity with error below \(3\cdot10^{-5}\) on average. Both million-clause native printers return satisfying words with the sampled noisy thermal profile. The higher-degree bound on genuine SAT prefixes uses the separately proved minimum distance of *all* their dependencies. [Noisy SAT decision and full-distance bound](noising-the-actual-cold-sat-prefix-against-polynomial-sign-queries.md) · [Construction without observation noise](a-distant-cold-parity-on-frustrated-planar-sat-star-prefixes.md)

## Polar rank on a biased product

Let training labels be \(Y=h+Ag+e\), with uniform site gauge \(g\), independent Bernoulli-\(q\) errors, and clean hidden sign \(Z=h_i+B_i g\). Put \(\rho=1-2q\). Fix all the unsigned masks and the base labels. Let \(\ell\) be the minimum training size of a set \(T\) with \(A^\top T=B_i^\top\). If none exists, the hidden bit is independent of all observations. Otherwise for any bounded function \(f\), Walsh expansion gives
\[
 \mathbb E[(-1)^Z f(Y)]
  =\sum_{T:A^\top T=B_i^\top} \widehat f(T)
             (-1)^{h_i+h\cdot T}\rho^{|T|}.                         \tag{1}
\]
A single noiseless global parity can report the marked gauge exactly after calibration with the fixed base signs. Each such linear relation is attenuated by at least the factor \(\rho^\ell\) after noise.

Let \(f(y)=(-1)^{Q(y)}\) for a binary quadratic form, including affine terms. Its polar alternating matrix has rank \(r\). The squared Walsh coefficient at \(T\) is the average over shifts \(v\) of \((-1)^{T\cdot v}\mathbb E_y(-1)^{Q(y+v)+Q(y)}\). The inner average vanishes off the radical; on the radical it is a character. Thus the spectrum has \(2^r\) entries of magnitude \(2^{-r/2}\) on an affine subspace and its one-norm is \(2^{r/2}\). Equation (1) bounds its correlation by \(2^{r/2}\rho^\ell\).

For a second bound hold the gauge fixed. Realize each error bit by keeping it zero unless its index belongs to a random set \(J\) of inclusion probability \(\theta=2q\), then choose independent fair bits on \(J\). Conditional on \(J\), the quadratic bias is at most \(2^{-\operatorname{rank}(M[J,J])/2}\) for the original polar matrix \(M\). The shift changes affine terms only. We claim
\[
          \mathbb E_J\,2^{-\operatorname{rank}(M[J,J])/2}
                \le (1-\theta^2/2)^{\lceil r/4\rceil}.              \tag{2}
\]
When the remaining alternating matrix is nonzero, choose any nonzero off-diagonal entry. If both coordinates are retained, their nonsingular principal pair splits off. The residual is the full Schur complement restricted to the as-yet-unexposed selected coordinates, since taking this principal restriction commutes with eliminating the retained pair. The rank contribution is two and the full residual rank is \(r-2\). In every other case drop these two coordinates. Restricting further can only reduce the observed rank, and deleting both full rows and columns costs at most four in the remaining rank. In both cases the residual matrix depends only on revealed information. There are at least \(\lceil r/4\rceil\) successive opportunities to expose two new coordinates. At each, the factor in the expectation is at most \(1/2\) with probability \(\theta^2\) and at most one otherwise. Iterating conditional expectations proves (2). A proof based on finding a large rectangular cross block would fail for the even-order matrix with ones everywhere off the diagonal: its full rank is its order while every disjoint rectangular block has rank at most one.

Thus every quadratic question has signed correlation at most
\[
       \min\{2^{r/2}\rho^\ell,\ (1-2q^2)^{\lceil r/4\rceil}\}
             \le \exp(-q^3\ell).
\]
For \(r<2q\ell\) use \(\log(1-2q)\le-2q\) in the first term; for larger \(r\) use the second. The inequalities are uniform in signs, polar rank and number of unrelated short dependencies. The transcript and coherent path arguments of the parent note now bound \(b\) adaptive classical answers by \(2^b e^{-q^3\ell}\), or \(t\) coherent calls to a fixed \(S\)-address dictionary by \(S^t e^{-q^3\ell}\). This proves an observation cost even on a source for which the full answer is efficiently computable. The constant \(q^3\) is small at the physical flip rate; the lower bounds concern growing instances.

## Noise on the actual signed grid prefix

Use the cubic truncated cube-grid control, omit its two long edge types from training, and ask for the corner-to-corner bit. Each clean ordinary edge supplies nine gauge-consistent records. Each selected back-face edge supplies one reversed record. These \(L^2\) reversed edge types are a matching in the spherical dual. Choose a withheld physical copy of the marked type whose clean target agrees with the displayed gauge, possible by the mixed full multiplicity. The predictor receives the unsigned scope only. The controlled choice of a test address here is separate from the genuine random SAT stream. Sample a fresh uniform site gauge and flip each training sign independently with \(q=1/1025\). The cubic prefix still has occurrence at most 27. Every mark relation needs at least \(2L\) earlier edge types.

Under the observed signs, the exact cold law has \(w=1/1024=q/(1-q)\). For a fixed dual simple cycle \(K\), toggling that cycle gives, conditional on the noisy labels, \(\Pr[K\subset y]\le\min(1,R_K)\), with \(y\) the spin-difference edges in the original clean reference gauge. The ratio \(R_K\) is the product of the noisy single-record odd-to-even factors along \(K\). Since \(\min(1,R)\le\sqrt R\), averaging over the independent observation flips gives
\[
 \mathbb E\Pr[K\subset y\mid e]\le
       a^{9(|K|-f)}b^f,\qquad
 a=(1-q)\sqrt w+q/\sqrt w,\quad
 b=(1-q)/\sqrt w+q\sqrt w ,
\]
where \(f\le |K|/2\) is its number of genuinely reversed edges. Consequently this is at most \(\eta^{|K|}\) for \(\eta=\sqrt{a^9 b}\). At the matched parameter \(a=64/1025\), \(b=(32768+1/32)/1025\), and \(14\eta<301/10^6\).

The earlier two-front-path proof bounds the number of potentially separating cycles of length \(j\) by \(80(j+2)14^j\). Here \(j\ge2\). Indeed the prior has no primal bridge. The internal rings are intact. Every horizontal skeleton edge lies in a complete end-face square or an intermediate perimeter cycle. A surviving vertical edge can take an alternative route using a second vertical link between the same consecutive horizontal levels, which are connected. At least two such links remain even at the top layer. These routes lift through the intact port rings. The dual has no self-loop. Summing the averaged cycle bounds gives
\[
 \mathbb E\Pr[\text{sampled marked bit is wrong}\mid e]
       \le 80\sum_{j\ge2}(j+2)(14\eta)^j
       <3\cdot10^{-5}.
\]
The expectation includes both the independent observation errors and the thermal draw; a hidden gauge transports the marked bit exactly. The deterministic more-likely answer therefore has error at most \(6\cdot10^{-5}\) over the noisy histories. The growing positive result uses two-dimensional geometry and many actual labels. It does not require recovering which labels were flipped.

Recover the planar factors from identical received columns and compute the distant spin moment by positive interpolation. With the full printer, sample all bundle spins, undo the gauge at each bundle, solve the conserved opposite pairs and fill the named pivots and private variables. The lifted words pass for every sampled profile on this constructed family. In the two hidden 96-bundle runs, the 1,246 records had two and three fresh flips respectively. The withheld clean gauged bits were one and zero. Each exact cold error rounded to \(2.61012178719941\cdot10^{-54}\), and native losses were zero on 984,960 and 1,296,000 clauses. The finite tests also audited all 1,098 alternating matrices of orders two through five, 104 exact signed gauge moments, and an example where the noiseless three-label parity becomes \(27/64\) correlated under noise. [Exact noisy checks](../experiments/check_quadratic_sign_questions_on_noisy_cold_prefixes.py) · [Unsigned plane reader](../experiments/planar_cold_responses_on_hidden_sixty_site_stars.py)

Lean 4.19.0 checks **pairElimination**, the four-term quadratic sum at a retained alternating pivot, without axioms. **pivotBudget** checks the retained-pair attenuation on an arbitrary adaptive pivot tree using **propext**. The Schur complement rank argument, thermal contour estimate and growing access bounds are paper proofs. [Pinned declarations](../lean/NoisyGaugedParityQueries.lean)
