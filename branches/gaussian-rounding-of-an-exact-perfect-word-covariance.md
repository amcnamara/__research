# Gaussian rounding of the exact covariance of perfect words

There are connected satisfiable proper ternary sources on which Gaussian decoding of **the second moments of an actual distribution on their perfect words** fails the strict \(3m/32\) verifier with probability \(1-\exp(-\Omega(m))\). The sharp unpaired-clause fraction for balanced sitewise Gaussian responses is \(d_*=0.6148161360\ldots\), the same constant as the mixed constructive upper bound. The obstruction permits arbitrary-dimensional Gaussian projections, different nonlinear functions at every site, fresh private randomness and input-dependent selection of those functions. A quantitative extension identifies the exact amount of conditional marginal bias the local readout needs on this family. At unpaired fraction \(2/3\) the critical absolute spin bias is between \(0.01710006\) and \(0.01710007\). [Mixed constructive theorem and notation](uncanceled-cubic-mass-at-the-original-signed-clause-verifier.md) · [Bias calculation and decoding control](../experiments/gaussian_decoding_of_perfect_clause_covariances.py)

## A connected source with attainable local moments

Each block has three parts of \(q\) fresh old sites. Use all \(q^3\) triples meeting the three parts. On a block of the first kind print both opposite monochromatic false corners on each triple. On one of the second kind print only its positive OR. Connect successive blocks by one positive old OR on one site of the left block, one of the right, and its own fresh padding site. Every signed clause is distinct. For fixed \(q\) the occurrence bound is \(2q^2+2\).

A perfect-word distribution first assigns a common bit to each part. In a first-kind block choose uniformly from the six nonmonochromatic words. In a second-kind block choose uniformly from the four odd-parity words. Make block choices independent. The bridge padding bit is one XOR the other two bits, so every bridge passes. Introduce the common, independent fair reference bit and take homogeneous spins on the old names relative to it. Each homogeneous spin has mean zero. Within a part the vectors coincide. Between distinct parts in a first-kind block their correlations are \(-1/3\), and in a second-kind block they vanish. All cross-block and reference correlations vanish. Each bridge padding vector is orthogonal to every other named direction. Indeed its original spin is minus a product of two independent fair primary spins from neighboring blocks. In any product with a primary or another padding spin, an unpaired block has a fair factor. The checker exhausts microscopic sign gauges on the resulting perfect words. [Printer and exact distribution](../experiments/cubic_imbalance_extremal_sources.py) · [Perfect-word covariance replay](../experiments/check_cubic_imbalance_at_the_ordinary_verifier.py)

For the plain Gaussian hyperplane, the probability of one internal failure is \(p_3=1-3\arccos(-1/3)/(2\pi)\) per first-kind triple and \(1/8\) per second-kind triple. All three parts of the second kind and the reference give independent Gaussian projections. Conditional on the reference sign, the primary block outcomes are independent and their probabilities are unchanged. In a collection with \(B\) blocks of the first kind and \(U\) of the second, internal loss is \(q^3\) times a sum of independent Bernoulli indicators. The old denominator is \(q^3(2B+U)+B+U-1\). The bridges add \(B+U-1\) unmatched corners. Set \(d=U/(2B+U)\). Increasing the fixed \(q\) makes the difference between \(d\) and the full printed fraction arbitrarily small. Both one-sided limits below can be attained at a prescribed limiting \(d\) by subsequently letting \(q\) increase.

For every fixed upper density bound \(\lambda>d_*\), choose a rational \(d\in(d_*,\lambda)\), then a fixed \(q\) large enough that the expected internal loss exceeds the full cutoff by a positive fraction of \(m\) while the complete density lies below \(\lambda\). Grow the number of blocks in fixed proportions. Hoeffding bounds a passing draw by \(\exp(-\Omega(m))\). For example \(B:U=3:10\), \(q=16\), and \(10^8\) repetitions give an upper bound \(e^{-2568}\) even before charging any bridge failures. An independently generated physical completion or selecting both complements cannot change this internal bound on the generated old words. The family itself conveniently exposes deterministic perfect choices in every block.

## Optimal sitewise responses with a bias allowance

Draw any finite number of independent standard Gaussian hyperplanes. A site can use its entire vector of projections, its own function chosen from the input, the reference projections and result, and independent private coins. Common randomness or previous draws may select the functions before the new projections are drawn. Conditional on these shared quantities, assume each primary response has spin mean of absolute value at most \(b\in[0,1]\). The primary Gaussian projections in different blocks remain independent conditional on this external randomness and the reference. This definition allows balanced functions with no oddness requirement and arbitrary instance-specific thresholds. A response using Gaussian observations of other primary sites is a separate model.

Let \(\Phi,\phi\) be the standard normal distribution and density, and \(\Phi_\rho\) its bivariate distribution function at correlation \(\rho=-1/3\). At each primary triangle in a first-kind block write \(p_i=\Pr[+]\) and \(a_i=\Phi^{-1}(p_i)\). Borell's two-set Gaussian noise-stability theorem implies
\[
 \Pr[S_i=S_j=+]\ \ge\ \Phi_\rho(a_i,a_j).
\]
After negating the second Gaussian vector its correlation is positive. Taking a complement in the upper two-set bound gives the lower bound, with equality for aligned lower halfspaces in the original negatively correlated coordinates. Independent private coins cause no change. Realize them using two extra Gaussian coordinate pairs of the same correlation, letting the first site's test read only the first added coordinate and the second site's test only the other added coordinate. The required marginal volumes are unchanged. [Mossel and Neeman, Theorem 1.1 and their proof of Borell's inequality](https://doi.org/10.4171/jems/507)

The probability of monochromatic signs on the three sites is at least
\[
 H(a_1,a_2,a_3)=1-\sum_i p_i+\sum_{i<j}\Phi_\rho(a_i,a_j).
\]
This follows by expanding the two equal-sign indicators. All three bounds are attained simultaneously by thresholding the same projection index in each part. Put \(t=\Phi^{-1}((1+b)/2)\). For \(0<b<1\), minimize \(H\) on the cube \([-t,t]^3\). Differentiating with respect to \(p_i\), its derivative has the sign of
\[
 a_j+a_k-2\rho a_i=(a_1+a_2+a_3)-a_i/3 .
\]
Indeed the derivative is the sum of \(\Phi((a_j-\rho a_i)/\sqrt{1-\rho^2})\) and the analogous \(k\) term, minus one. Two interior coordinates of a minimizing triple would have to coincide. Perturb them oppositely in threshold units, keeping their sum constant. The derivative at the decreasing coordinate becomes positive and at the increasing one negative, strictly lowering the objective. Thus at least two coordinates are at cube endpoints. If two are at \(-t\), the third-coordinate derivative is negative throughout the range, so its optimum would be \(+t\). At \((-t,-t,t)\) raising either lower endpoint improves the value. The complementary case is identical. With endpoints of opposite signs the remaining coordinate has derivative of the sign of its own threshold. Its unique minimum is zero. The six permutations of \((-t,0,t)\) are precisely the optima.

Define \(p_3(b)=H(-t,0,t)\) and extend by continuity to \(p_3(0)=p_3\) and \(p_3(1)=0\). In the second kind, all three site projections and their private randomness are independent conditional on the reference and shared randomness. Each matches the reference with probability at least \((1-b)/2\). The exact least failure is \((1-b)^3/8\), attained by biasing all three outputs away from the given reference. Consequently the exact limiting minimum normalized **internal** loss on these block proportions is
\[
              F_b(d)=\frac{1-d}{2}p_3(b)+\frac{d(1-b)^3}{8}.
\]
This is a statement about possible outputs from the specified perfect covariance. At \(F_b(d)>3/32\), sufficiently large fixed \(q\) forces exponential failure for **every** such choice of functions. Each primary block loss is in \([0,q^3]\), and the independent-block bounded-difference argument uses the lower expected cost of each of its literal triples. It also applies when different clones use different kernels or independent coins. At \(F_b(d)<3/32\) the three optimal thresholds in each first-kind block and the reference-aware biases in each second-kind block give passage with probability \(1-\exp(-\Omega(m))\), since even charging every bridge as a failure consumes an arbitrarily small fraction. A fixed strict margin permits finite normal discretization as in the constructive theorem. At \(b=0\) this gives the sharp balanced-response boundary. Polynomial menus with conditionally fresh draws preserve the failing-side bound. Any sufficiently small fixed positive fraction of informed old-bit edits still fails, because each edit touches at most \(2q^2+2\) old rows.

Differentiating the optimum gives
\[
      p_3'(b)=\Phi(t/\sqrt8)-\Phi(t/\sqrt2),\qquad
      p_3(b)=p_3-b^2/(8\sqrt2)+O(b^4).
\]
The derivative follows by moving the two extreme thresholds and dividing by \(2\phi(t)=db/dt\). The first-order gain near \(b=0\) comes entirely from the unpaired blocks. The critical bias at \(d=d_*+\eta\) is
\[
   \frac{8(1/8-p_3/2)}{3d_*}\,\eta+O(\eta^2).
\]
For \(b\le1/8\), \(t\le4b/3\) since the normal density is greater than \(3/8\) up to \(1/5\). The ratio of \(-p_3'(b)\) to \(b\) is the Gaussian integral on \([t/\sqrt8,t/\sqrt2]\) divided by twice that on \([0,t]\). It lies between \(e^{-t^2/4}/(4\sqrt2)\) and \(e^{t^2/2}/(4\sqrt2)\). Integration with rational bounds on the exponentials and \(1/(8\sqrt2)\) gives the following rigorous root brackets.

| Proportion \(d\) | Critical absolute spin bias |
| --- | --- |
| \(5/8\) | \(0.00353680\) to \(0.00353681\) |
| \(2/3\) | \(0.01710006\) to \(0.01710007\) |
| \(3/4\) | \(0.04055310\) to \(0.04055326\) |
| \(1\) | \(0.09143970\) to \(0.09143971\), exactly \(1-(3/4)^{1/3}\) |

The [bias checker](../experiments/check_biased_gaussian_decoding_of_perfect_clause_covariances.py) compared 9,317 threshold triples with all six optimal permutations, two independent Gaussian integral formulas, seven derivatives and 126 rational small-bias enclosures. It checked 1,536 gauged perfect words and generated 900 named Gaussian outputs on a 2,003-clause control. The sampled frequencies are finite diagnostics. The exponential estimates and critical bias follow from the analytic bounds.

## A common biased function and the full-law moment

An arbitrary **common** response function, including one with a large constant bias, has a balanced-response obstruction on a switched version of the same sources. Within each kind, assign equally many primary blocks to all eight sign gauges of the three parts, switching every incident source literal and its moment vector accordingly. Condition on shared randomness and the reference, and write \(f(x)\in[-1,1]\) for the conditional output expectation at a site. For a part with mask \(s\), the signed response has conditional expectation \(s f(sx)\). Equal weights on the independent masks yield the odd response \((f(x)-f(-x))/2\). Pair products in each first-kind triangle average to its odd-response pair products, so Borell still gives at least \(p_3\) failures per triple on average. Each second-kind test has three independent primary projections, and the mask average gives exactly \(1/8\) for either reference sign. Concentration over blocks requires independence conditional on the chosen common function. A tuple of three functions common to the respective parts also obeys this argument. A site-specific unrestricted biased rule can instead write the easy perfect words of this family.

On the original cold five-row reprints the strict old pass has target mass at least \(1-2^{-18m}\). A full proposal retaining one of polynomially many of these local Gaussian old words, including the stated editing allowance on the failing side, has exponentially small mass there regardless of subsequent auxiliary completion. Eventwise Cauchy–Schwarz gives \(C(\pi\Vert Q)\ge\exp(\Omega(m))\). On either registered side-thirteen reprint, the same moment consequence holds if the full proposal retains the selected word **under the numbered decoder**. On YES its target mean old loss is at most \(m/497+2^{-124}s\), by the calibrated upper row mean and the all-word decoder inequality. Since \(s\le39920m\), Markov gives target pass probability greater than \(0.97\). The lower bound concerns this literal output law, including the covariance supplied to its readout. Other feasible Grams, direct source algorithms, and the displayed independent perfect-word sampler remain available. [Five-row target concentration](signed-triangle-cuts-at-the-five-row-source-verifier.md) · [Side-thirteen row interval](positive-wire-contraction-for-the-unpinned-robust-row-mean.md) · [All-word decoder](numbered-decoder-loss-on-the-side-thirteen-lift.md)

~~~sh
python3 -B experiments/check_biased_gaussian_decoding_of_perfect_clause_covariances.py
~~~
