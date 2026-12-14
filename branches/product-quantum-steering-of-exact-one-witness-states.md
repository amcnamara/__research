# Product quantum steering of exact-one witness states

November 29, 2026. Prepare independent private systems at the named sites, with an arbitrary purification at each site. A single joint measurement on all purifying registers may herald a chosen pure state on the data. For a superposition of valid signed exact-one words, allowing nondiagonal one-site data densities never improves the best exact heralding probability over diagonal data densities. This holds for every choice of amplitudes and phases. More generally it holds for **all** amplitudes on a specified support exactly when no pair of supported words differs at only one site. A test for a particular phased target also covers supports with such neighbors. The measurement effect may itself require a global computation. [Prior geometric herald bounds](heralding-joint-sat-witnesses-across-planar-rings.md)

## The quantum optimization and a one-site test

Let $`|\psi\rangle=\sum_{x\in W}a_x|x\rangle`$ be normalized and $`P_x=|a_x|^2>0`$. If the data density before heralding is $`R=\bigotimes_i R_i`$, the largest accepted pure mass is $1/M(R)$, where
```math
                      M(R)=\langle\psi|R^{-1}|\psi\rangle.
```
Use the inverse on the support and return zero probability if the target is outside it. Indeed the substate must satisfy $`p|\psi\rangle\langle\psi|\le R`$. For sufficiency, purify each $`R_i`$ by applying its square root on the data side of an unnormalized maximally entangled vector. A purifier effect $E$ gives data substate $`R^{1/2}E^{\mathsf T}R^{1/2}`$. Choosing the transpose of $`pR^{-1/2}|\psi\rangle\langle\psi|R^{-1/2}`$ realizes the optimum. This is the finite ensemble steering mechanism of Hughston, Jozsa and Wootters. [1993 publication](https://research-information.bris.ac.uk/en/publications/a-complete-classification-of-quantum-ensembles-having-a-given-den/)

For faithful factors $`D_i`$ on the used local spaces let $`D=\bigotimes_iD_i`$, $`v=D^{-1/2}\psi/\sqrt{M(D)}`$, and $`v_i`$ its reduced density at site $i$. Then $D$ is a global minimizer over **all** product densities if and only if $`v_i=D_i`$ for every $i$. For necessity perturb one factor to $`D_i^{1/2}(I+tH)D_i^{1/2}`$ with $H$ Hermitian and $`\mathop{\mathrm{Tr}}\nolimits(D_iH)=0`$. The derivative of $M/M(D)$ is $`-\mathop{\mathrm{Tr}}\nolimits(v_iH)`$. Stationarity implies equality of the two trace-one densities. For sufficiency put $`A_i=D_i^{1/2}R_i^{-1}D_i^{1/2}`$. Scalar Jensen on the spectral measures gives
```math
 \log\frac{M(R)}{M(D)}
 \ \ge\ \sum_i\mathop{\mathrm{Tr}}\nolimits(v_i\log A_i)
 \ =\sum_i\mathop{\mathrm{Tr}}\nolimits(D_i\log A_i)
 \ \ge\ -\sum_i\log\mathop{\mathrm{Tr}}\nolimits(D_i A_i^{-1})=0.
```
The last trace is $`\mathop{\mathrm{Tr}}\nolimits R_i=1`$. Singular competitors follow by positive regularization. Local symbols never used by the target can be projected out and each remaining factor normalized; this only helps feasibility in the original substate inequality.

Now minimize over diagonal factors $`D_i=\mathop{\mathrm{diag}}\nolimits(q_i)`$. Each used symbol has positive mass at a minimum, since sending such a coordinate to zero makes an actual positive term diverge. The squared coefficients of $v$ are
```math
             \nu_x=\frac{P_x}{M(D)\prod_iq_i(x_i)} .
```
Stationarity in the diagonal directions gives $`\nu_i=q_i`$. Therefore $D$ is already optimal against all quantum factors precisely when the off-diagonal entries of every $`v_i`$ vanish. If $W$ has no one-site neighbors, the partial trace producing each such entry is an empty sum. If there is a one-site pair, choose strictly positive real amplitudes throughout $W$. Their contributions to the corresponding entry have the same sign after every positive diagonal rescaling. The perturbation above then gives strict improvement by an off-diagonal direction. This proves the universal support criterion. For a valid signed exact-one family, flipping just one occurring variable changes the true-literal count at each of its clauses by one. Two valid words cannot be one-site neighbors.

Phases matter outside that criterion. The full two-bit states with amplitudes $(1,1,1,1)/2$ and $(1,1,1,-1)/2$ have the same support and magnitudes. The former allows a pure product initialization. The latter has both marginals $I/2$ and its optimal steering probability is $1/4$. For the uniform coherent state on $00,01,10$, the diagonal optimum uses one-site mass $`(3-\sqrt5)/2`$ at one and gives probability below $0.28$. This follows by maximizing $3z(1-z)^2/(2-z)$, with common $z$ optimal by convexity and exchange symmetry. The nondiagonal factor with diagonal $(2/3,1/3)$ and off-diagonal $1/8$ at both sites gives exactly $`14161/46464>0.30`$.

## Entropy formulas and checkable estimates

With natural logarithms the inverse coherent price for an exact-one target satisfies
```math
 \log(1/p_{\rm coh})=\max_{\nu\text{ on }W}
       \left[\sum_i H(\nu_i)-D_{\rm KL}(\nu\Vert P)\right].
```
Indeed the diagonal objective is $`\log\sum_xP_x/\prod_iq_i(x_i)`$. The log-sum inequality bounds it below by the displayed objective for every $`\nu`$. At the diagonal minimum the normalized $`\nu_x`$ above has $`\nu_i=q_i`$, giving equality. At any proposed $q$, use its normalized $`\nu`$ to get a lower and upper bound; their difference is exactly $`\sum_iD_{\rm KL}(\nu_i\Vert q_i)`$. An explicitly listed support therefore admits numerical estimates with an independent primal-dual check. The checker also uses rational bounds where integer exponents are reported.

For the exact *measured* law, the optimal probability from a product prior with an arbitrary final randomized test obeys
```math
 \log(1/p_{\rm cl})=\max_{\nu\text{ on }W}
       \left[\sum_i H(\nu_i)+\sum_x\nu_x\log P_x\right].
```
For fixed $q$ the inverse log price is $`\max_x(\log P_x-\sum_i\log q_i(x_i))`$. At its interior minimum the subgradient of this convex maximum is a mixture of active-word gradients. The trace-one constraint at each site gives $`q_i=\nu_i`$ for that mixture. Weighted averaging at these active words gives the formula, and every other $`\nu`$ gives its lower bound by cross-entropy. Boundary cases reduce to the used symbols. Thus $`p_{\rm cl}/|W|\le p_{\rm coh}\le p_{\rm cl}`$. For a single common alphabet repeated at $`k\ge2`$ sites the coherent price is $`(\sum_x P_x^{1/(k+1)})^{-(k+1)}`$, while the measured price is $`(\sum_x P_x^{1/k})^{-k}`$. On the preceding $r$-cell source exactly $h=4+12L$ named variable sites per private bit change between its two phases. For the uniform target its respective coherent and measured exact probabilities from independent sites are $`2^{-rh}`$ and $`2^{-r(h-1)}`$. The empty geometric depth here allows on-site purifications and an unrestricted joint purifier effect.

On a positive cubic instance every witness on $n$ variables has exactly $n/3$ ones. For uniform $P$ on $S$ words write $`b_0=(1/3)^{n/3}(2/3)^{2n/3}`$. The fixed common product bias $1/3$ gives coherent mass $`b_0`$ and measured mass $`Sb_0`$. The measured mass is optimal exactly when *some* law supported on the solutions gives every coordinate marginal $1/3$. Strict concavity of binary entropy gives this from $`\sum_iH(\nu_i)\le nH(1/3)`$. The coherent mass is optimal exactly when the **uniform solution law** gives those marginals, since equality also requires $`D_{\rm KL}(\nu\Vert P)=0`$. Both tests refer to actual joint solutions.

## The price of using the target's own marginals

Use the connected positive $r$-cell joined prism, with its exceptional word in which every cell chooses phase $C$, and its $2^r$ words choosing phases $A,B$ independently. The published two-edge replacement and degree-sum proof identify these as all $S=2^r+1$ solutions. Each cell has two coordinates for each phase. With $L$ clause rings each original bit has $k=1+3L$ equal named copies, counting itself. [Joined-prism proof](recovering-cubic-sat-words-from-independent-clause-tables.md) · [Exact ring encoder](cubic-sat-witnesses-in-long-planar-tubes.md)

The measured optimum is $`S(16/729)^{kr}`$. The mixture assigning the exceptional word probability $1/3$ and spreading the rest uniformly over the other words balances every site. For the pure state the entropy maximizer is invariant under cell permutations and independent $A,B$ exchanges by concavity. Write $u$ for its exceptional probability. Then the inverse log price equals the maximum of
```math
 kr\,[2H(u)+4H((1-u)/2)]+H(u)+(1-u)r\log2-\log S .
```
Here $H$ is binary entropy. The unique maximizing $u$ solves
```math
       \left(\frac{(1-u)^2}{u(1+u)}\right)^{2kr}\frac{1-u}{u}=2^r .
```
The optimal product biases are $u$ on the two $C$ bits of each cell and $(1-u)/2$ on the other four. At fixed $k$, $u$ tends to the positive root of $`(1-u)^2=2^{1/(2k)}u(1+u)`$. The actual uniform target marginal at the exceptional sites is instead $1/S$. Using that marginal as the product bias makes even the exceptional word's raw probability at most $`S^{-2kr}`$, so both heralded probabilities are at most $`S^{1-2kr}`$. An explicitly known constant bias already achieves the much larger $`(16/729)^{kr}`$ for the coherent target.

For $`k=1,\ r=64`$, exact integer bisection and rational enclosure give a floor of 333 for $`-\log_2 p_{\rm coh}`$ at the optimum and 8,383 at the target-marginal product. To reproduce the enclosure put $a=(1-u)/2$. Each regular word has product mass $`Q_0=[(1-u)^2(a(1-a))^2]^{kr}`$, decreasing in $u$, and the rare word has $`Q_1=[u^2(1-a)^4]^{kr}`$, increasing in $u$. Evaluating $`S/(2^r/Q_0+1/Q_1)`$ at the interval midpoint gives a lower bound on the optimum. Taking the two respective larger endpoint masses gives the upper bound. The same exact floors at $r=17$ are 89 and 628.

The signed archive checker classifies 354 Boolean supports, including 326 strict off-diagonal improvements on positive neighboring supports. It constructs the actual complex steering effect in 13,752 matrix entries and tests 168 rotated optimal one-site densities. On the literal prism family it also compares explicit support optimization to the rational one-parameter brackets and scores eight complete native words. A generic efficient implementation of the requisite joint herald, or a product with inverse-polynomial success on arbitrary SAT inputs, remains open. [Optimization and integer enclosures](../experiments/product_steering_for_exact_one_witnesses.py) · [Steering and physical tests](../experiments/check_product_steering_for_exact_one_witnesses.py)
