# Reading a word from relative orientations of classical sampler labels

A [shared-parity sampler](one-parity-bit-for-coherent-witness-search.md) exposes a control input $`s\in\mathbb F_2^N`$. At chosen $s$ we can run the printed circuit with independent private coins and obtain a nuisance label $Y$ and bit $R$. On a perfect chart the label law is $D$ independent of $s$, and $`R=d(Y)+w\cdot s`$ for a fixed native word $w$. The label orientation $`h(y)=(-1)^{d(y)}`$ can be hard to compute. A bounded algorithm evaluating *relative* orientations already gives a classical decoder. It can act on exponentially diffuse labels and uses only forward evaluations.

## Comparing independent draws at shifted controls

Supply a real-valued comparison $`K(y,z)\in[-1,1]`$ computable in polynomial time, or a bounded unbiased randomized evaluator. Define
```math
 b=\mathbb E_{Y,Z\sim D\ \mathrm{independent}} h(Y)h(Z)K(Y,Z).
```
At a displacement $v$, choose a uniform $s$, sample $(Y,R)$ at $s$ and $(Z,R')$ independently at $s+v$, and record $`(-1)^{R+R'}K(Y,Z)`$. On a perfect chart its mean is $`F(v)=b(-1)^{w\cdot v}`$. For an actual sampler whose joint law of uniform $s$ and its outputs is within total variation $`\tau`$ of that chart, each $F(v)$ changes by at most $`4\tau`$. Indeed the two conditional couplings at translated uniform controls have mean total failure probability at most $`2\tau`$. The statistic has range two.

If $`|b|-4\tau\ge\delta>0`$, estimate each of $`F(0),F(e_1),\ldots,F(e_N)`$ to error below $`\delta/2`$. The signs of $`F(0)F(e_i)`$ recover all bits. Independent bounded observations cost $`O(\delta^{-2}\log((N+1)/p))`$ per displacement for joint failure probability at most $p$. The calibration at zero fixes even an unknown overall sign. Randomly generated charts or comparisons can simply be retried and every word checked on the original clauses. The equality comparison $`K(y,z)=\mathbf 1_{y=z}`$ has $`b=\sum D(y)^2`$, recovering the collision criterion. Other comparisons can give constant $b$ when this sum is exponentially small. For balanced orientation labels and a positive semidefinite kernel this contrast is one quarter of the squared distance between the conditional kernel means, the maximum mean discrepancy statistic. The decoder also allows indefinite comparisons. [Gretton et al.](https://jmlr.csail.mit.edu/papers/v13/gretton12a.html)

## Fourier test on the actual forward program

Every actual sampler and bounded $K$ define a function $F$ by the displacement experiment, including programs that admit no close perfect chart. Write $`\chi_w(s)=(-1)^{w\cdot s}`$, $`\widehat F(w)=\mathbb E_v F(v)\chi_w(v)`$, and $`\mu_w(y)=\mathbb E_{s,u}[\chi_w(s)(-1)^{R(s,u)}\mathbf 1_{Y(s,u)=y}]`$. Independent uniform $s$ and $t=s+v$ give
```math
 \widehat F(w)=\sum_{y,z}\mu_w(y)\mu_w(z)K(y,z).
```
In particular the largest possible absolute coefficient over unrestricted bounded comparisons equals $`(\sum_y |\mu_w(y)|)^2`$ by choosing the product of the two signs. Finding an efficient comparison remains an algorithmic requirement.

There is a classical polynomial listing algorithm for every $w$ with $`|\widehat F(w)|\ge\theta`$ for inverse-polynomial $`\theta`$. For a prefix $p$ of length $j$, its total squared coefficient mass is
```math
  \sum_q\widehat F(p,q)^2
  =\mathbb E_{a,a',c}\chi_p(a+a')F(a,c)F(a',c),
```
where the prefixes $a,a'$ and suffix $c$ are independent and uniform. This follows by Parseval on the suffix. Independently simulate the two displacement observations to get a bounded unbiased product, even if their arguments coincide. Starting at the empty prefix, estimate each candidate child to error $`\theta^2/4`$ and keep values at least $`3\theta^2/4`$. Every heavy word survives, and Parseval limits each level to $`2/\theta^2`$ retained prefixes on the event of accurate estimates. Cap the list at that size and allocate bounded-difference error probabilities over all the resulting trials. Check full candidates against the native loss. The prefix method is the classical heavy-Fourier algorithm. The comparison statistic makes its queries available directly from the physical sampler descriptions. [Kushilevitz and Mansour](https://epubs.siam.org/doi/10.1137/0222080)

Even if good words are individually light, an every-YES inverse-polynomial sum of $`\widehat F(w)^2`$ over words below the native NO loss threshold $`\gamma`$ by fixed slack $`\varepsilon>0`$ implies SAT in RP for a uniform classical constructor of the sampler and comparison. This also permits public constructor coins with the guarantee on the averaged mass. To see this, put $`q(w)=\widehat F(w)^2`$. Its total mass is at most one, and each moment
```math
   \sum_w q(w)\chi_w(v)=\mathbb E_d F(d)F(d+v)
```
has a bounded unbiased estimator from four independent sampler runs conditional on the test controls. Average over the constructor coins outside this experiment, drawing them once per trial. For $t$ independent native tests let $B(w)$ indicate that all pass. It depends on at most $kt$ bits for fixed native arity $k$. Its expectation under $q$ is a sum of at most $`2^{kt}`$ computable signed Fourier coefficients of magnitude at most one times such moments. Draw one uniform local frequency and multiply its contribution by the number of local frequencies. At logarithmic $t$ this estimator is polynomially bounded.

Put $`a=1-\gamma`$, with $`0\lt a<1`$, and subtract $`a^t\sum_wq(w)`$ using the zero moment. The mean on NO is nonpositive. If good words have averaged mass at least $`\eta`$ on YES, the mean there is at least $`\eta(a+\varepsilon)^t-a^t`$. With the known inverse-polynomial lower bound on $`\eta`$, choose $`t=O(\log n)`$ so that this is at least $a^t$, still inverse polynomial. Bounded-error classical estimates decide the complete gap. Repeated decisions on restrictions of the **original SAT formula**, followed by explicit witness verification, give RP. This extension supplies a decision even if the original yes instance has no individually heavy word. The test weighting and amplification follow the [native entropy comparison](native-witness-search-with-one-coherent-sample.md), replacing its entropy comparison by direct scalar averages.

## Limits of local orientation tests

In the perfect product pin chart each position supplies one far-probe label identifying a fair private bit $`r_i`$ or $`r_i+s_i`$. Conditional on the control, the corresponding decoded bits are independent and fair. For an independent full label $Y$ the orientation is therefore the product $`h(Y)=\prod_i h_i(Y_i)`$ of independent balanced signs. Any comparison omitting an entire position from either one of its arguments has $b=0$, by averaging the missing sign. The same holds for a sum of such comparisons, including all degree-below-$`N`$ functions of the paired blocks in their product-space decomposition. For $`K=\prod_i K_i(Y_i,Z_i)`$ the contrast factors as $`\prod_i b_i`$. Hence a constant loss of contrast on linearly many factors makes the full statistic exponentially weak. Pin-by-pin tests can be analyzed separately when the constructor exposes the individual probe programs.

For a positive control let $u$ be an even number $m$ of uniform private bits and let $L$ be a direct sum of order-three binary linear maps in two dimensions. Both $L$ and $I+L$ are invertible. At $s$ output $`Y=L^{s_1}u`$ and $`R=d(Y)+w\cdot s`$ for any efficiently computable Boolean $d$. Then $`K(y,z)=(-1)^{d(y)+d(z)}`$ gives $b=1$, and the equality comparison has $`b=2^{-m}`$. Across the first control bit any fixed private translation aligns the nuisance labels with probability exactly $`2^{-m}`$. Any two-sided common translation model of discrepancy $`\zeta`$ would align a shift across that bit with probability at least $`1-2\zeta`$, so it cannot have small $`\zeta`$. This demonstrates an independent usable regime. The example embeds the supplied word and gives no constructor for hard SAT. In the pin construction, identifying usable relative orientations across every needed position is exactly the outstanding computational task. [Translation decoder](quantum-readout-with-unerased-sampler-coins.md) · [Exact controls](../experiments/relative_orientations_of_sampler_labels.py)
