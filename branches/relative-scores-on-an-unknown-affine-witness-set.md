# Exact uniform witnesses from relative scores on an unknown affine set

Let the valid words form a nonempty affine set $H$ of $n$ named bits. Write $`M=|H|`$, $N=2^n$, and $U$ for the uniform law on $H$. The guide returns independent samples from a law $`\mu`$ supported on $H$. A classical point query returns $`w(x)=c\mu(x)`$ for a single common, unknown positive scale. A supplied upper bound is
```math
D\ \ge\ C(U\|\mu)=M^{-2}\sum_{x\in H}1/\mu(x).
```
Thus every word of $H$ has positive guide mass. Independent guide access plus a polynomial expected number of relative-score queries suffices for **exact uniformity in $O(D(n+1))$ expected guide calls**. For $`D\ge2`$ and polynomially bounded $D$, the worst-case order is necessary even if the algorithm may synthesize arbitrary output words. Neither the support size nor the scale is an input.

## An exact positive correction

For any character of the difference space that is nonconstant on $H$, write $p,1-p$ for the guide masses of its two halves. Cauchy on each half gives $`D\ge1/[4p(1-p)]`$. Its absolute bias is at most $`\sqrt{1-1/D}\le e^{-1/(2D)}`$. Take $e=8n+8$, $`\eta=2^{-e}`$ and an odd integer $`t\ge 2D(n+e+1)`$ within two of this bound. The XOR of $t$ independent samples stays on the same translated support. Its law $`\nu`$ obeys, by Fourier inversion after translation,
```math
\max_{x\in H}|M\nu(x)-1|\le (M-1)e^{-t/(2D)}<\eta .
```
Hence $`R=(U-(1-\eta)\nu)/\eta`$ is a probability law. Return the odd XOR with probability $`1-\eta`$, and draw from $R$ otherwise.

On the rare branch read all $N$ rational weights, clear their common denominator and denote their integer sum by $W$. A forward integer Walsh transform, entrywise $`t`$th powers and the inverse transform return $`v_x=W^t\nu(x)`$. Sample in proportion to the nonnegative integers
```math
2^e W^t\mathbf1_H(x)-(2^e-1)M v_x.
```
Their sum is $M W^t$. The sign of the input weights directly identifies $H$ on this branch. If the score rationals have at most $b$ bits, the common denominator has $O(Nb)$ bits and the powers have $O(tN(b+n))$ bits. Schoolbook integer operations give $`O(N^3\mathop{\mathrm{poly}}\nolimits(n,b,t))`$ bit work on this branch, including clearing denominators. Its expected contribution is polynomial. The oracle costs for delivering each draw or score are additional. [Sampler](../experiments/scale_free_affine_guides.py)

## Hidden directions force linearly many calls per unit of the moment bound

Give the algorithm a public subspace $`H_0`$ with a quotient of $q$ ambient bits. One instance has guide $`U_0`$ on $`H_0`$. Each other instance extends $`H_0`$ by a hidden uniform $m$-dimensional subspace of the quotient, chosen uniformly among such subspaces. Its guide puts mass $1-1/D$ uniformly on $`H_0`$ and $1/D$ uniformly on the remaining legal words. Its reverse moment is
```math
(2^{-m})^2/(1-1/D)+(1-2^{-m})^2D\le D
```
for $`D\ge2`$. The relative score is one on $`H_0`$ for every instance. It is $`1/[(D-1)(2^m-1)]`$ on the additional points and zero elsewhere. The two instances use the same publicly supplied bound.

Condition on a complete adaptive transcript on the smaller instance, including all algorithm coins. Denote its draw count by $T$ and point-query count by $Q$. On the larger instance the chance to follow its guide reports inside $`H_0`$ has factor $(1-1/D)^T$ relative to the smaller law. A fixed queried quotient outside $`H_0`$ belongs to the hidden subspace with probability $`\rho=(2^m-1)/(2^q-1)`$. Union bounding the queries on the fixed transcript and averaging shows that common transcripts have probability at least $`\mathbb E_0[(1-1/D)^T]-\rho\mathbb E_0 Q`$. Every such completed transcript returns a point in $`H_0`$ almost surely under exact sampling. The larger target puts mass $`2^{-m}`$ there. Jensen therefore gives
```math
(1-1/D)^{\mathbb E_0 T}\le 2^{-m}+\rho\mathbb E_0Q.
```
Taking $`m=\lfloor q/2\rfloor`$ and $`\mathbb E_0 Q=\mathop{\mathrm{poly}}\nolimits(q)`$ yields $`\mathbb E_0T=\Omega(Dq)`$ even on the smaller instance. One public bit is enough, with $q=n-1$. If there are no score queries one may take $m=q$. The point-query bound uses classical transcripts. A finite coherent-query counterexample to its exact linear query coefficient is included in the checker. This is an oracle lower bound; access to equations defining the affine space can instead allow direct linear algebra. [Transcript and output tests](../experiments/check_hidden_affine_guide_queries.py)

## Physical use and finite checks

The uniform witness generator can supply the independent maximum-orientation proposals used in the balanced-template completion. This gives an exact physical sample under that compiler's hypotheses when its original witness set is affine and the specified guide is available. Supplying a calibrated count and normalized scores permits the separate $O(D)$ construction. The lower bound here allows the scale and count to vary together. [Balanced completion](completing-uniform-witnesses-on-the-balanced-physical-template.md) · [Calibrated construction](uniformizing-a-scored-affine-witness-guide.md)

The small-support checker compares 194 convolution laws to 18,412 literal tuples, including translated affine sets and singletons. It checks 6,840 residual atom identities, forces both public branches, and completes six samples through all Boolean and color coordinates of a 48-row miniature. The lower checker independently compares 8,376 transcript masses and 4,128 exact output probabilities. [Convolution and completion checker](../experiments/check_scale_free_affine_guides.py)
