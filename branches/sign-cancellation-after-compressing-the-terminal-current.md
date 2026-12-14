# Exponential signed-current cancellation after summing every private clause gadget

On the original, unpadded [single-pair SAT construction](one-distant-spin-pair-for-sat.md) at physical violation weight zero, both boundary-sector sign averages are exponentially small even **after** imposing all private cycle signs coherently. This concerns a different measurement from postselecting the exact edge-sign gauge. It bounds direct normalized overlaps in the two current sectors even if a method could prepare both trial states exactly and could choose a different importance weight for every individual current.

## A free-energy cost on the original data variables

Use the [compressed three-prong graph](removing-private-frustration-from-the-terminal-circuit.md). Let $T$ count original clause occurrences across its real prefix leaves, $R$ the number of real leaves, $n$ the number of original sites and $B$ the number of ordinary connector and padding edges. For boundary $H=0$ or $`D=\{u,v\}`$, let $`A_H`$ be the signed sum of current amplitudes and $`U_H`$ the sum of their absolute values. The numbers $`A_0`$ and $`U_0`$ are positive. The physical response equals $`A_D/A_0`$.

Sum the fresh center of each three-prong star. On its three incident data spins the signed factor is $`W_j=1+\sum_{i\lt k}q^j_{ik}s_i s_k`$. Its unsigned counterpart is $`1+\sum_{i\lt k}|q^j_{ik}|s_i s_k`$, with maximum $`M_j=1+\sum|q^j_{ik}|`$ at the all-plus word. The signed $`W_j`$ is strictly positive because it was obtained by summing the physical gadget. Its three coefficients have negative product, independent of the signs on the input literals, since their ideal signs are those of the NAE table. Every spin assignment therefore gives at least one negative pair contribution. For $a=1/2$ and the fixed approximation in the compressed compiler, each $`|q^j_{ik}|\ge3/29`$ and $`M_j\le14/9`$. The uniform pointwise estimate is
```math
  0\lt W_j\le M_j-2\min_{i\lt k}|q^j_{ik}|\le(176/203)M_j.
```

The normalized even signed partition is the fair-spin expectation of the product of these factors and all ordinary factors. Its upper bound is $`(176/203)^T(1+\theta)^B\prod_j M_j`$. For the unsigned partition, require that the original data spins in every real prefix are all plus. This costs at most $nR$ fair bits, no matter how the leaves are linked. Each unsigned star then contributes $`M_j`$, and every ordinary edge contributes at least $`1-\theta`$. Other assignments have nonnegative weights because the unsigned stars are marginals of positive ferromagnetic edge factors. Consequently, at $`\theta=1/3`$,
```math
      0<\frac{A_0}{U_0}\le 2^{nR+B}(176/203)^T. \qquad (1)
```
The compiler's explicit count gives $`nR/T<1/10`$ for all sufficiently large instances and $B/T=O(1/m)$ where $m$ counts input triples. Since $`2^{1/10}(176/203)<1`$, (1) gives $`A_0/U_0=\exp[-\Omega(T)]`$ as an upper bound. It holds on YES and NO. This is a pointwise comparison of positive spin tables followed by summation. It requires no typical-case assumption on signs or SAT solutions.

Also $`|A_D|\le A_0`$ by the signed spin expectation with the terminal product inserted. In the unsigned current model, toggling any path between the terminals maps every even current to an odd one with relative weight at least the product of its edge activities. A public path of $`O(\log m)`$ ordinary edges through a centering leaf survives the clause compression, giving $`U_D/U_0\ge1/\mathop{\mathrm{poly}}\nolimits(m)`$. Thus $`|A_D|/U_D=O(\mathop{\mathrm{poly}}\nolimits(m))\exp[-\Omega(T)]`$. Both statements concern the normalized first moments of genuine current signs. Their ratio still contains the constant-gap physical answer. [Public path and boundary weights](when-the-current-flag-loses-the-terminal.md)

## What reweighting can change

For real signed coefficients $`c_F`$ on one boundary, suppose an overlap represents each term individually by amplitudes satisfying $`\langle a_F,b_F\rangle=c_F`$, allowing extra coordinates for each $F$. After normalizing the two states, the absolute signal cannot exceed
```math
   \frac{|\sum_F c_F|}
        {\sqrt{\sum_F\|a_F\|^2}\sqrt{\sum_F\|b_F\|^2}}
     \le\frac{|\sum_F c_F|}{\sum_F |c_F|}.
```
Triangle and Cauchy–Schwarz give the denominator estimate, and the positive square-root split with the sign on the second state attains equality. A common scaling of all coefficients cancels. The usual importance sampler has the corresponding second-moment bound $`\sum_F |c_F|^2/p_F\ge(\sum_F |c_F|)^2`$ for any positive proposal on the support. The lower bound concerns the raw unbiased one-sample second moment; algorithms exploiting further identities can use different estimators.

For any proposed exact grouping of currents, use the same test with $`c_P=\sum_{F\in P}c_F`$ on each group $P$. An appreciable normalized signal requires $`\sum_P|c_P|\le\mathop{\mathrm{poly}}\nolimits(m)|A_H|`$. Therefore even after all private gadgets have been summed, a successful further grouping must reduce the residual sum of absolute coefficients by an **exponential factor**. Achieving that much cancellation with polynomially preparable group states and known relative normalizations on the two boundaries would supply a new ratio estimator. Integrating everything into the original positive spin law achieves cancellation algebraically and leaves precisely the difficult normalization or sampling problem. The inequality directs the next test toward groups that combine terms before normalization.

There is a quantitative necessary condition for groups supported on a prescribed part of the graph. Suppose each group fixes the local current choices on a common set of $T-k$ clause occurrences, permitting arbitrary joint summations over the other $k$ occurrences and all connectors. On the even boundary multiply each group sum by the signs of those $T-k$ fixed choices. Taking the absolute value of the resulting total lower-bounds the sum of the absolute group weights: it evaluates the spin partition with the $T-k$ factors now unsigned. Every remaining signed star is pointwise at least $(1-5/9)/(1+5/9)=2/7$ times its unsigned factor. A signed connector is pointwise at least $`(1-\theta)/(1+\theta)=1/2`$ times its unsigned version. The transformed spin partition is therefore positive and
```math
      \sum_{P}|c_P|\ge(2/7)^k 2^{-B} U_0.
```
The argument also works if only the *product* of the removed phases is constant on each group. Combining with (1), for $`k\le T/20`$ the normalized even signal is exponentially small, since $`(176/203)2^{1/10}(7/2)^{1/20}<1`$ and $B=o(T)$. Thus a successful summation must reach beyond five percent of the clause occurrences, even if every connector is processed. The bound allows more general groups spanning a linear number of occurrences and arbitrary other inference algorithms. [Exact table, grouped-current and overlap controls](../experiments/sign_cancellation_after_compressing_the_terminal_current.py)
