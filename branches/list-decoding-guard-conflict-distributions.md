# Using the contents of pinned guard-conflict certificates

The [remaining SAT instances](q-horn-certificates-across-guard-buckets.md) come with actual distributions on signed raw contradictions at almost all probe values. A deterministic list decoder can use the identities and signs of those contradictions even when every bucket gives exactly the same scalar dual score. It works on one printed formula and returns an actual representative raw word if the observed table has the following correlation with one genuine witness. No choice of a common direction or sign across field addresses is required.

## A statistic computed from the returned certificates

Use the field register from the [excluded-bucket construction](list-decoding-excluded-guard-buckets.md). At every $`(z,\lambda,b)`$ assign an explicitly computable real feature vector $`v_{z,\lambda,b}`$ to the solver record. For example, give each free signed guard literal a coordinate containing its marginal weight in the certificate; one can also retain a coordinate per distinct returned conflict containing its dual probability. The guard names are common across runs of this fixed layout. Conditional pins need not be stored as coordinates. Use a specified marker for a refutation. Several omissions can be handled by averaging per-bucket vectors or by retaining slots for their separately indexed features. All feature tables here have polynomial dimension and rational entries of polynomial bit length. These choices are public and can be tried together or separately.

Subtract the mean of the $Q$ vectors at each $`(z,\lambda)`$, writing the result as $`r_{z,\lambda,b}`$. For every candidate symbol $`u\in\mathbb F_q`$ compute
```math
 G_z(u)=\frac1{q-1}\sum_{\lambda\ne0}r_{z,\lambda,\pi(\lambda u)},\qquad
 T_{z,u}=\|G_z(u)\|_2 .
```
This is a direct calculation on records already returned, including for a bucket in which all solver branches stopped at the $6/5$ dual. Define $`B=\sum_{z,u}T_{z,u}^2`$. When $`B>0`$, use $`T_{z,u}/\sqrt B`$ as the weights of the same polynomial-time multiplicity interpolation. If any genuine word polynomial $P$ satisfies
```math
                 (\sum_z T_{z,P(z)})^2/B>d-1+\epsilon \qquad (1)
```
for a chosen inverse-polynomial $`\epsilon`$, the resulting list contains it. Verification selects a genuine original word. All norms can be approximated with the required rational lower accuracy in polynomial bit time; rescale first by the largest squared norm when necessary. Conversely, if the list contains no passing word, every genuine word on that instance fails (1) for this table. This last conclusion applies even though the decision on the input can remain open. A polynomial menu of public feature maps, including prescribed changes of basis depending on the printed certificates, can be tested with the same guarantee for each.

There is a parameter-only sufficient version. Let $`V=\mathbb E_{z,\lambda,b}\|r_{z,\lambda,b}\|^2`$, with each coordinate chosen uniformly. The multiplier orbit calculation over the $Q-1$ nonzero projected characters, with vector Cauchy–Schwarz at each input frequency, gives
```math
 \sum_u\|G_z(u)\|^2
 \le \frac{q(Q-1)}{q-1}\,\mathbb E_{\lambda,b}\|r_{z,\lambda,b}\|^2 .
```
In detail, each Fourier coefficient is the average over $q-1$ multipliers of their contributions at that input frequency. Each nonzero projected character contributes at that frequency for exactly one multiplier. Thus there are at most $Q-1$ terms; their summed squared norms across all frequencies are the sum over multipliers of their bucketwise mean-square centered input, by Parseval. Multiplying by $q$ accounts for the unnormalized sum over $u$. The same proof works coordinatewise. Therefore the left side of (1) is at least
```math
          \frac{q-1}{Q-1}\,
          \frac{(\mathbb E_z\|G_z(P(z))\|)^2}{V}
```
when $`V>0`$. The norm is taken *before* averaging addresses. Opposite preferences at different addresses do not cancel. A scalar dual value constant across the buckets has $V=0$ even when the signed distributions differ.

## A calibration and a stopping test

Consider a binary bucket and two distinct verifiable dual records with different vectors $`v_0,v_1`$ but equal $6/5$ scores. Disjoint copies of one satisfiable obstruction suffice to provide two such records, including when the probe pins are on other guards. For a known control polynomial $P$, report the first record exactly on the correct bucket and the second on the other; interchange the roles at half the addresses. The signed mean at the true symbol cancels between those addresses, but its norm there is $`\|v_0-v_1\|/2`$. At every wrong symbol that norm is smaller by the factor $1/(q-1)$, since the nonzero multiples of a nonzero symbol difference visit the whole nonzero field. Hence (1) has ratio $q-1$ for the true word, sufficient for all $`2\le d\lt q`$. Alternatively, a fixed record for every bucket gives $B=0$. Both choices use valid certificates. The favorable record selection in this calibration is made using the known word; it proves no correlation for an unrestricted solver.

There is a further diagnostic for representations that encode query identifiers too literally. Suppose at each address the centered feature subspaces for distinct multipliers are orthogonal and the centered norm is constant over buckets for each multiplier. Then $`T_{z,u}`$ is independent of $u$ by orthogonality. Cauchy–Schwarz over $z$ bounds (1)'s ratio by one for every word. This includes one-hot records private to their own queries with equally distinct bucket values. Shared signed guard coordinates give a test that can detect actual cross-query agreement. A guarantee of sufficient agreement on all residual YES inputs, or another decoder using those inputs, remains open. [Finite matrix and list controls](../experiments/list_decoding_guard_conflict_distributions.py)

## Check whether a contradiction removes any original word

There is a deterministic logical test on the actual representatives before assigning numerical features. In the specified compiler every physical left guard takes a known affine function $`L_i(w)`$ on the canonical extension of an original raw word: these guards are old coordinates, read copies, XOR circuit wires, or fixed bits. The high-girth lift repeats these functions on its left clones and appends forced guards. The right words of the private triangles need not be affine. They do not occur in the following test. Use the compiler that checks the original raw blocks directly on the representatives.

A conditional contradiction with pinned tag value $b$ and failing guard pattern $p$ excludes the original affine flat defined by the tag equations and $`L_i(w)=p_i`$ for every guard in its support. Every original raw witness avoids this flat by the extension theorem. Elimination tests whether it is empty, computes its codimension, and removes all contradictions whose pattern already contradicts the affine wiring alone. This computation distinguishes a genuine numerical dual certificate from the further question of what it excludes on the original variables.

Several nonempty flats can together refute an entire bucket. Work in free coordinates of a candidate bucket. The indicator of a codimension-$`r`$ flat has $2^r$ Walsh coefficients of magnitude $`2^{-r}`$, with signs given by its equation right sides. Use the returned flats of rank up to a chosen logarithmic cap, restricting them to this candidate bucket even if originally obtained at another probe. Solve the following linear program: take a convex combination of these indicators and maximize its constant coefficient minus the sum of the absolute nonconstant coefficients. All Fourier supports, coefficients and absolute-value constraints have polynomial encoding length. A positive optimum makes the combination positive at **every** point, so the union covers the bucket and it can be soundly reported to the exclusion decoder. One may also test exact coverage by exhaustive enumeration when the combined restricted row span is logarithmic. These are sufficient certificates. A nonpositive margin alone says nothing about whether the bucket is feasible.

In a finite control four signed-triangle contradictions at a pinned guard pull back to the four disjoint two-bit corners. Their equal-weight combination has no nonconstant Walsh coefficient, certifying the whole bin. A separate genuine signed-triangle contradiction in the same input has empty pullback because it expresses a known XOR identity. This illustrates why identities of the guard wires should be checked before using conflict counts as evidence about the original SAT word.
