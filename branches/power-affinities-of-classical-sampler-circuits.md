# Power affinities of classical sampler circuits are entropy comparisons

Let $P,Q$ be the output laws of two polynomial-size classical circuits with fair coins. For a fixed rational $`0\lt s<1`$ define
```math
                 A_s(P,Q)=\sum_y P(y)^s Q(y)^{1-s}.
```
Comparing $`A_s`$ against two specified, inverse-polynomially separated thresholds is in statistical zero knowledge (SZK), for either orientation of the promise. The construction is uniform for polynomial-time computable orders in any fixed compact subinterval of $(0,1)$. The theorem concerns additive accuracy in the affinity. A promised additive difference of logarithmic Rényi divergences can correspond to an exponentially small difference in affinity.

## A weighted conditional entropy identity

Put $`F(a,b)=a\ln(1+b/a)+b\ln(1+a/b)`$ with zero values on the axes. Use a binary experiment with prior probability $e^z/(1+e^z)$ of drawing from $P$, otherwise draw from $Q$. If $`H_z`$ is the conditional entropy in bits of the source bit given the observation, set
```math
 K_s(z)=e^{-sz}\sum_y F(e^zP(y),Q(y))
       =(e^{(1-s)z}+e^{-sz})\ln(2)\,H_z .
```
Then
```math
     A_s=\frac{s(1-s)\sin(\pi s)}{\pi}\int_{\mathbb R}K_s(z)\,dz .
```
For each $`p,q>0`$ substitute $t=e^zp/q$. Homogeneity reduces the integral to $`p^s q^{1-s}I_s`$. Two integrations by parts, with vanishing endpoint terms since $`0\lt s<1`$, give
```math
 I_s=\int_0^\infty F(t,1)t^{-s-1}dt
 =\frac1s\int_0^\infty t^{-s}\ln(1+1/t)dt
 =\frac1{s(1-s)}\int_0^\infty\frac{t^{-s}}{1+t}dt
 =\frac{\pi}{s(1-s)\sin(\pi s)} .
```
The last integral is Euler's beta integral. If either probability vanishes the original contribution vanishes. For $s=1/2$ this recovers the $`1/(4\pi)`$ Hellinger-affinity normalization. Varying the prior is a familiar tool in the theory of binary statistical experiments. The computational content is the uniform cost for two **circuit-sampled** laws, which can have exponentially large support. [Reid and Williamson on binary experiments](https://jmlr.org/papers/v12/reid11a.html) · [Original entropy formula](affinity-from-conditional-entropy.md)

Let $`\sigma\le\min(s,1-s)`$ be a fixed positive lower bound. Conditioning the source bit on its output reduces entropy, giving
```math
 0\le K_s(z)\le e^{-sz} F(e^z,1)\le(|z|+2)e^{-\sigma |z|}.
```
The omitted integral on $`|z|>L`$ is at most $`2e^{-\sigma L}((L+2)/\sigma+1/\sigma^2)`$. Take $`L=O_\sigma(\log(1/\epsilon))`$ by increasing integer $L$ until that explicit bound is at most $`\epsilon`$. For every positive summand, $`0\le a\,\partial_a F(a,b)\le F(a,b)`$, so its logarithmic derivative lies between $-s$ and $1-s$. A midpoint grid of mesh at most $`\epsilon/4`$ changes the integral on that interval by a multiplicative factor between $`e^{-\epsilon/4}`$ and $`e^{\epsilon/4}`$. After normalization the full integral is at most one by Hölder's inequality. The resulting positive combination of conditional entropies thus has additive error $`O(\epsilon)`$ and total coefficient mass at most $O(L e^L)$, polynomial for fixed $`\sigma`$.

Choose a known power of two $D$ above this coefficient mass. Give each grid point a public tag with probability proportional to its coefficient divided by $D$, and send the spare probability to a dummy tag. At any active tag let the first circuit print the tag, source bit and sample, and the second print the tag and sample. Use fixed padding. The entropy difference is the grid approximation divided by $D$. Dyadic priors and tag weights at polynomial precision suffice, by the finite-alphabet entropy continuity bound; the output bit lengths and $D$ are polynomial. To center at the midpoint of the input thresholds, take polynomially many independent copies and add a rounded integer number of fair bits to the appropriate side. Taking enough copies leaves a gap of at least one bit with either sign after rounding. This is a deterministic polynomial reduction to Entropy Difference. Interchanging the two circuits reverses the orientation. [Goldreich and Vadhan on Entropy Difference](https://eccc.weizmann.ac.il/report/1998/063/download/)

In particular $`1-A_{1/2}`$ is the squared Hellinger distance in the convention of Berman, Degwekar, Rothblum and Vasudevan. Their 2019 paper explicitly left arbitrary inverse-polynomial threshold separation open for this distance. The identity supplies SZK membership throughout that range. An [independent reduction using triangular discrimination](hellinger-difference-through-triangular-discrimination.md) gives a second verification for this order. This conclusion is about classical sampling circuits. It supplies a complexity classification of a proposed native observable. The missing SAT operation is a uniform constructor of the two distributions whose comparison depends on a hidden native word. [Berman et al., §2.3.3](https://eccc.weizmann.ac.il/report/2019/038/revision/1/download/) · [Finite numerical and normalization controls](../experiments/power_affinities_of_classical_sampler_circuits.py)
