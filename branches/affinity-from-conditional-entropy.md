# Recovering coherent overlaps from conditional entropies of classical samples

Let $P,Q$ be classical distributions on bit strings, accessible by independent polynomial-size sampling circuits. Their affinity is $`A(P,Q)=\sum_y\sqrt{P(y)Q(y)}`$. It equals the inner product of their normalized positive-amplitude quantum states. Below is a uniform additive approximation to this number by a positive sum of classical conditional entropies. Its coefficients have polynomial total mass at inverse-polynomial accuracy. The construction also gives signed overlaps when the samplers attach a definite phase to each output. It uses neither point probabilities nor uniformity on a support.

## An identity valid down to zero probabilities

Use natural logarithms in $`F(a,b)=a\ln(1+b/a)+b\ln(1+a/b)`$, setting it to zero when either argument vanishes. For real $z$ put $r=e^z$. Choose $B=0$ with probability $r/(1+r)$ and draw $Y$ from $P$ on $B=0$ and from $Q$ otherwise. In bits, the conditional entropy of this experiment satisfies
```math
 K(z):=e^{-z/2}\sum_y F(e^z P(y),Q(y))
       =(e^{z/2}+e^{-z/2})\ln 2\ H(B\mid Y).
```
Then
```math
                      A(P,Q)=\frac1{4\pi}\int_{-\infty}^{\infty} K(z)\,dz.
```
For a summand with $`p q>0`$ substitute $t=e^z p/q$. Homogeneity gives $`\sqrt{pq}\int_0^\infty F(t,1)t^{-3/2}dt`$. Integration by parts leaves $`2\int_0^\infty t^{-1/2}\ln(1+1/t)dt=4\pi`$, using $t=w^2$ and one further integration by parts. Both boundary terms vanish. A zero summand contributes zero throughout. The two input probabilities may differ by an arbitrarily large factor.

This identity concerns a binary experiment with varied prior. Integral representations for risks and divergences in binary experiments have a substantial literature. The use here is a uniform polynomial-weight approximation that composes with signed quantum observables and a native verifier. Qsampling and SZK were already connected by the reduction of Statistical Difference to preparing positive-amplitude states. [Reid and Williamson on binary experiments](https://jmlr.csail.mit.edu/papers/volume12/reid11a/reid11a.pdf) · [Aharonov and Ta-Shma on quantum state generation](https://www.cs.tau.ac.il/~amnon/Papers/AT.stoc03.pdf)

## Uniform finite approximation and a pair of circuits

Let $`\epsilon=2^{-b}`$ with $`b\ge2`$. Truncate to $`[-Z,Z]`$ with $Z=8(b+4)$. Conditioning reduces entropy, so $`K(z)\le e^{-z/2}F(e^z,1)\le (|z|+2)e^{-|z|/2}`$. The omitted integral divided by $`4\pi`$ is at most $`(Z+4)e^{-Z/2}/\pi<\epsilon`$. On the retained interval $`|K'(z)|\le K(z)/2`$: in each term $`a\,\partial_a F=a\ln(1+b'/a)`$ lies between zero and $F(a,b')$. Thus a midpoint grid of mesh at most $`\epsilon`$ changes the truncated integral by a factor between $`e^{-\epsilon/4}`$ and $`e^{\epsilon/4}`$, also valid by continuity when $K$ is identically zero. Its additive error after division by $`4\pi`$ is at most $`\epsilon`$. This yields a sum $`\sum_j c_j H(B_j\mid Y_j)`$ within $`2\epsilon`$ of affinity, with nonnegative
```math
 c_j=\frac{\text{mesh}\,\ln 2}{4\pi}
                  (e^{z_j/2}+e^{-z_j/2}).
```
There are $`O(Z/\epsilon)`$ terms and their total weight is $`O(Z e^{Z/2})`$, polynomial in $`1/\epsilon`$.

Choose an explicit integer power of two $D$ exceeding the weight bound, for example $`2^{\lceil Z\rceil+\lceil\log_2(Z+1)\rceil+3}`$. Select branch $j$ with probability $`c_j/D`$, otherwise use a dummy. Print two circuits disclosing the same branch tag. On branch $j$ the first outputs $`(B_j,Y_j)`$, the second only $`Y_j`$, with unambiguous fixed padding. Their entropy difference multiplied by $D$ approximates $A(P,Q)$. Priors and branch probabilities can be rounded to dyadic precision in polynomial time. A total variation change $a$ on outputs of at most $b'$ bits changes entropy by at most $`a b'+h_2(a)`$. Choose precision so that the total effect, after multiplication by $D$, is below $`\epsilon`$. This proves additive error $`3\epsilon`$ in the circuit implementation. Entropy Difference with a one-bit promise gap belongs to SZK. An inverse-polynomial gap in an affinity comparison with a known threshold reduces to that promise by independent repetition and a computable offset in entropy. [Goldreich and Vadhan on Entropy Difference](https://eccc.weizmann.ac.il/report/1998/063/download/)

## Phases, filters and changes of coordinates

For each output $y$ let a sampler also provide a definite unit complex phase $`e^{i\alpha(y)}`$ to the requested precision. The phase can be computed from a sample and its generating coins if it is the same for every preimage of that output. Suppose another such sampler has law $Q$ and phase $`e^{i\beta(y)}`$. For any two signed real functions $f,g$ in $`[-1,1]`$ attached to the respective samples, the weighted affinity $`\sum_y\sqrt{P(y)Q(y)}f(y)g(y)`$ is a signed sum of four ordinary affinities. Use $`f=f_+-f_-`$ and $`g=g_+-g_-`$. For a chosen pair of parts retain a sample of $P$ with probability $`f_\pm(y)^2`$ and one of $Q$ with probability $`g_\pm(y)^2`$. Each retained value gets a common data tag. Send failures to two distinct dummy symbols, one per circuit. The square root of the two retained probabilities gives the required product exactly, with no dummy overlap. Using cosine and sine gives the real part of the complex inner product in eight affinities. Changing one fixed phase by a quarter turn gives the imaginary part. Approximating each acceptance probability to $a$ changes the affinity by at most $`2\sqrt{2a}`$ by Cauchy–Schwarz on square roots, so polynomial precision suffices.

The same result holds after a monomial unitary $`|y\rangle\mapsto e^{i\theta(y)}|\pi(y)\rangle`$ with an efficiently sampled image and attached phase: just apply the unitary's permutation and phase update to the sampler output. Different cardinalities of fibers of the original sampling circuits are allowed. If the two laws are uniform on equal or disjoint orbits with real signs, the simpler exact erasure-channel computation applies. The general formula also covers overlapping supports with nonuniform probabilities. [Orbit specialization](entropy-of-orbit-fourier-readout.md) · [Finite integral and filter checks](../experiments/affinity_from_conditional_entropy.py)
