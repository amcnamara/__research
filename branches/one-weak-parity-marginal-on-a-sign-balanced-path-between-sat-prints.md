# One weak parity marginal on a sign-balanced path between SAT prints

From the actual complete signed SAT test one can prepare a sequence of at most \(P-1\) exchanges, each swapping two opposite exterior signs at the same exterior name. Every intermediate formula preserves the unsigned geometry, its incidence girth, each site's two sign counts, the original pivot signs and the microscopic printer type. One specified parity bit sampled on one random intermediate print gives a bounded statistic with mean below \(0.000062\) on good YES and above \(0.11\) on good NO. An input-only algorithm approximating the indicated one-bit marginal to \(0.01\) would put SAT in RP. The missing operation is acquisition of that marginal at the stated weak fixed tilt. [Signed-sum construction and normalization](summing-all-signed-star-representatives-at-dense-syndromes.md)

## The all-odd parity distribution

Decode the named ordinary rows of the physical print. Let \(C\) be the signed exterior matrix and \(B=C\bmod2\). Number the \(P\) pivot stars in any input-derived order and use the \(N\) exterior sites as columns. On all-odd site colors \(t={\bf1}+2x\bmod4\), the bit indicating a missed target-two equation at pivot \(i\) is
\[
   X_i=(Bx+h)_i,\qquad h_i=1+(C{\bf1})_i/2\bmod2 .
\]
Each row contains sixty exterior slots. Changing any one exterior literal sign in it changes the quaternary sum by two for every all-odd coloring. Changing the visible input in this manner toggles only that row's target bit for the whole ensemble. Relabeling names or reversing all occurrences of any name transports the uniform high-site bits bijectively, preserving the law on physical mismatch bits. [Signed representation and honest all-odd profile](rounding-four-residue-signed-star-profiles-on-the-complete-folded-sat-test.md)

Put \(V=\operatorname{im}B\). Give \(y\in V\) weight \(\exp[-\lambda |y+h|]\), with \(\lambda=-2\log(65535/65536)\), and write \(Z_V(h)\) for the sum of those weights. Equivalently give all exterior words \(x\) these weights, since the fibers of \(B\) have equal size. This is a classical Gibbs law for the parity of the sixty signed entries at each star. A requested observation is the mismatch \(X_i\) at one specified pivot of a supplied print. The ordinary native clause loss is used for witness verification in the reduction.

Write \(F(h)=-P^{-1}\log[Z_V(h)/Z_V(0)]\). The Fourier or signed-collision identity in the companion proof gives \(F(h)\ge0\). Translation by the closest word in \(V\) gives \(F(h)\le\lambda\,\mathrm{dist}(h,V)/P\). The rank is at most \(P/59522\), so on good NO
\[
 \frac{F(h)}{\lambda}\ \ge\ 0.4965-\frac{\log2}{59522\lambda}>0.11 .
\]
On good YES the original honest all-odd word gives \(F(h)/\lambda<30\cdot2^{-50}\). These statements use the good event of the existing complete reduction, of probability at least \(3/4\). [Promise margins](rounding-four-residue-signed-star-profiles-on-the-complete-folded-sat-test.md) · [Actual degree and sign quotas](exact-exterior-sign-balance-on-the-complete-regular-gap-reduction.md)

## Building an exact reference without changing any quota

At each exterior pair its positive slots arbitrarily with its negative slots. Each pair becomes an edge between the two corresponding pivots. The resulting multigraph has degree sixty at every pivot and hence no bridges. If two of its components touch the same exterior, choose one matched edge there from each component. Cross the negative endpoints of these two matches. Removing one edge in each component leaves both connected, and the crossed edges join them. The matched-edge components are still Eulerian. Repeating the operation until all edges at each exterior belong to one component reproduces the pivot components of the original incidence graph. These joins can be found in polynomial time using a disjoint-set structure. The successful genuine print is connected.

There are equally many plus and minus slots at each exterior, so \(\sum_i(C{\bf1})_i=0\). Also \(P=59522N\) is even. Hence \(|h|\) is even. Choose a spanning tree of the matched-edge graph and work from leaves to the root. Whenever a vertex has a pending target bit, select its parent edge and toggle the bits at both ends. The root ends with zero by parity. Selected edges have disjoint physical slots because they came from the matching. Swapping signs at the two slots of every selected edge yields a signed reference with target zero. Use the reverse sequence from this reference to the received formula. Any sign-quota and geometry checks enforced before the swaps still hold for the chosen counts and scopes. Intermediate strips of signed clauses can lie outside the original folded sampling law. If a general control has an odd component target, leaving one root bit there constructs a reference with just that residual. [Physical prefix construction](../experiments/sign_balanced_prefixes_for_odd_star_gibbs_marginals.py)

Pad the sequence with null operations to \(P\) steps. Choose a uniform step. Return zero on a null step. Otherwise prepare the microscopic print immediately before that exchange, choose one of its two endpoints \(i\) uniformly, sample its Gibbs mismatch bit \(X_i\), and return \(2(1-2X_i)\). The oracle sees the actual signed print and the physical old-pivot name. Reprinting in a known gauge supplies that name directly. Alternatively transport it through a fresh recorded relabeling. No Gaussian state, representative mask or planted word is an oracle input.

For one exchange with endpoints \(a,b\), the cost change on a fixed word is \(\Delta=(1-2X_a)+(1-2X_b)\in[-2,2]\). The ratio of the next partition sum to the current one is the current mean of \(\exp(-\lambda\Delta)\). Jensen's inequality and the bounded-variable exponential estimate give
\[
    \lambda\mathbb E\Delta-2\lambda^2
       \ \le\ -\log\mathbb E e^{-\lambda\Delta}\
       \le\ \lambda\mathbb E\Delta .
\]
For the lower bound one may differentiate the log moment generating function twice. Its second derivative is a tilted variance at most four for any distribution on \([-2,2]\), and integration over an interval of length \(\lambda\) costs at most \(2\lambda^2\). Summing along the path telescopes. The mean \(J\) of the single endpoint statistic therefore satisfies
\[
     F(h)/\lambda\ \le J\le F(h)/\lambda+2\lambda.
\]
The explicit bounds \(2/65536\le\lambda\le2/65535\) give the stated decision gap. A uniform error of \(0.01\) in the returned Bernoulli parameter changes \(J\) by at most \(0.04\). Average absolute error at most \(0.01\) over the padded step and endpoint also suffices, assigning zero error to null steps. Compare an empirical mean to \(0.055\) and use independent bounded trials to achieve error below \(1/16\) at a fixed good print. Independent reductions and majority amplify the constant decision advantage. Running amplified decisions on bit restrictions and checking the resulting SAT word gives one-sided error on the original language. Every step apart from the stated one-bit sampler is uniform polynomial time, including on rejected or failed reduction draws with the usual fallback handling. A uniform quantum marginal sampler of the same accuracy would give SAT in BQP. Constructing it is an additional premise.

## What short expansions can see

For the true repaired lift put \(b=\lfloor\lfloor(100D)^{-64}L\rfloor/30\rfloor\). Every nonempty binary row dependency has size greater than \(23b/12\) by private-site expansion. This statement concerns \(B^\top\) itself and holds throughout the physical path since the scopes stay fixed. Put \(v=\tanh(\lambda/2)\). Factoring the star weights and expanding the product gives a denominator and one-row numerator
\[
  D_h(v)=\sum_{d\in\ker B^\top}(-1)^{d\cdot h}v^{|d|},\qquad
  L_{h,i}(v)=\sum_{d\in\ker B^\top}(-1)^{d\cdot h}v^{|d\triangle\{i\}|}.
\]
Their quotient is the mean spin \(1-2\Pr[X_i=1]\). In \(L_{h,i}-vD_h\) only dependencies containing \(i\) survive. Each contributes \((-1)^{d\cdot h}(1-v^2)v^{|d|-1}\). Since the constant denominator term is one, the Taylor series of the true marginal equals \(v\) through every degree strictly below the shortest such dependency minus one. If there is no such dependency the equality holds exactly. This applies to all intermediate signs, including on good NO. Thus a Taylor approximation at zero truncated before that degree returns \(v\) for every active row and a padded statistic at most \(2v<0.000031\). It misses the good-NO mean by more than \(0.1099\). The conclusion concerns those Taylor polynomials. Other resummations and nonlocal marginal algorithms remain candidates. [Worst-case dual distance on the received lift](short-pair-products-and-long-triangle-audits-on-signed-sat-stars.md)

## Physical tests and applicability

On three repeated-pair cells sharing exterior sites, the matching re-pairing joined previously separate Eulerian components and the exact partition ratios telescoped on the printed path. Four triples gave three joins and six exchanges. Circuits of lengths three, five and seven gave two joins, nine exchanges and the one unavoidable component bit at odd total size. Two hundred forty polynomial comparisons on odd dependencies gave the first correction in the predicted degree.

For an independent rank-one example take \(P\) divisible by four, with the same sixty exterior names at every pivot. Pair them in thirty disjoint pairs with opposite literal signs. To make an all-odd target bit zero, reverse the first exterior sign in that star. Complement the exterior signs together on alternate pivots with the same chosen pattern so every exterior has \(P/2\) slots of each sign. The binary image is \(\{0,{\bf1}\}\). The target-zero signing has \(F=0\). For a signing with half of the target bits set,
\[
  F(h)/\lambda
    =\tfrac12-\big[\log2-\log(1+e^{-\lambda P})\big]/(\lambda P).
\]
At the genuine exterior degree \(P=D\) this equals approximately \(0.4936402\). The finite \(P=64\) tests conceal both formulas independently on each printer. Actual prefix queries reconstructed the named marginal from the two possible binary words. The two targets had distances zero and 32. An input-only choice making the modal relation on each exterior pair opposite, followed by optimizing the pivots, gave native loss zero on all four prints of 36,480 or 48,000 clauses. Thus the far parity control alone is insufficient to infer native hardness outside the reduction. [Exact path ratios, registered scale and named native queries](../experiments/check_quota_preserving_thermal_prefixes_on_physical_stars.py)

Lean 4.19.0 checks **oddPortToggle** for every odd integer color and **exchangeRatio** for both bits at both ends of a quota exchange, arbitrary positive or zero integer weight numerators and common factors. Each declaration has only **propext** and **Quot.sound**, as does the companion **signedTransform**, under a fresh **--trust=0 -DwarningAsError=true** build. The transfer to SAT, probability bounds and Eulerian switching argument are mathematical derivations. [Formal parity and weight identities](../lean/DenseStarThermalParity.lean)
