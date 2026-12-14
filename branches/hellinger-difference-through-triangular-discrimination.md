# Classical Hellinger Difference at every inverse-polynomial gap

Given circuits sampling classical laws $P,Q$, the squared Hellinger distance in the normalization of Berman, Degwekar, Rothblum and Vasudevan is $H^2=1-A$, where $`A=\sum_y\sqrt{P(y)Q(y)}`$. For efficiently given thresholds $`0\le\beta<\alpha\le1`$ separated by a known inverse polynomial in the input length, distinguishing $`H^2\ge\alpha`$ from $`H^2\le\beta`$ is in statistical zero knowledge. In particular the problem with fixed $`0<\beta<\alpha<1`$ is SZK-complete. Membership includes boundary thresholds. The hardness statement here concerns fixed interior thresholds.

The [conditional entropy integral](affinity-from-conditional-entropy.md) already implies membership, by comparing affinity to $`1-(\alpha+\beta)/2`$. The result answers the concrete Hellinger membership question in Section 2.3.3 of the 2019 paper. That paper attributes the question to Fehr and Vaudenay in a personal communication and proves the all-gap membership theorem for triangular discrimination. We give an independent reduction using just their triangular discrimination theorem and an elementary rational quadrature. This scope is the classical circuit-distribution problem. The source comparison establishes what was left open in the cited paper and supplies no claim of publication priority. [Berman, Degwekar, Rothblum and Vasudevan, §2.3.3 and Theorem 1.5](https://eccc.weizmann.ac.il/report/2019/038/revision/1/download/)

## A bounded integral with rational sampler parameters

For $`t>0`$ define
```math
 G_{P,Q}(t)=\sum_y\frac{p_y q_y}{t^2p_y+q_y}
```
with a zero term whenever $`p_yq_y=0`$. It is decreasing and bounded by one. For each $`p,q>0`$, integrating $pq/(t^2p+q)$ over $`(0,\infty)`$ gives $`(\pi/2)\sqrt{pq}`$ by the substitution $`x=t\sqrt{p/q}`$. In the part $`t>1`$ use $t=1/x$ to interchange $p$ and $q$. Thus
```math
 A=\frac2\pi\int_0^1 [G_{P,Q}(t)+G_{Q,P}(t)]\,dt .
```
Let $h=1/J$ and $`t_j=(j+1/2)h`$ for $`0\le j\lt J`$. The integrand is decreasing with range contained in $`[0,2]`$. Its upper and lower Riemann sums differ by at most $2h$, including distributions with zero probabilities. Hence the midpoint sum $`S=h\sum_j(G_{P,Q}(t_j)+G_{Q,P}(t_j))`$ satisfies $`|S-\pi A/2|\le2h`$. The number of grid points is independent of the smallest positive atom of either sampler.

Use normalized triangular discrimination $`T(U,V)=\tfrac12\sum_y (U_y-V_y)^2/(U_y+V_y)`$. Its complement on probability distributions is $`1-T=2\sum_y U_yV_y/(U_y+V_y)`$. At $`t=t_j`$, the first circuit keeps a sample of $P$ with probability $t^2/(1+t^2)$ and the second keeps a sample of $Q$ with probability $1/(1+t^2)$. Give retained data a common tag and send rejections to distinct dummy symbols. Then exactly
```math
  1-T_j(P,Q)=\frac{2t^2}{1+t^2}\,G_{P,Q}(t).
```
Use the same gadget with the two input laws interchanged. Put $`w_j=h(1+t_j^2)/(2t_j^2)`$ and choose a power of two $`D\ge2\sum_jw_j`$ within a factor of two of the sum. Since $`2\sum_j w_j=1+h^{-1}\sum_{j=0}^{J-1}(j+1/2)^{-2}=O(J)`$, this normalization is polynomial. Select each tagged orientation and index with probability $`w_j/D`$ and use a branch with disjoint output supports for the remaining probability. Both samplers disclose the same kind of branch tag. Triangular discrimination adds over the disjoint tags with their common branch weights. Their resulting value $`T_*`$ consequently satisfies
```math
                    D(1-T_*)=S.
```
All grid and padding parameters are rational. Their bit sizes, including sums of the weights, are polynomial in $J$ and the input length. Dyadic circuit implementations can make the output laws arbitrarily inverse-polynomial close in total variation by rounding the finitely many priors and branch probabilities. The map $2xy/(x+y)$ on the nonnegative quadrant is 2-Lipschitz in each argument, including its zero boundary. Thus changing each output law by total variation $e$ changes $`T_*`$ by at most $8e$.

## A single comparison with an inverse-polynomial gap

Write $`g=\alpha-\beta`$. Take $`J=\lceil64/g\rceil`$. Before rounding, the center of the triangular discrimination promise is
```math
                m=1-\frac{\pi}{2D}\left(1-\frac{\alpha+\beta}{2}\right).
```
On a far Hellinger input $`T_*`$ exceeds $m$ by at least $`(\pi g/4-2h)/D`$, and on a close input it falls below the center by that much. The quantity $m$ is in $`[0,1]`$, since the weight sum includes the $j=0$ branch and $D$ is sufficiently large. Reserve $g/(32D)$ each for the numerical center and implemented discrimination errors. If a centered target is desired, tag a fair choice between the constructed comparison and an independent pair with discrimination $1-m$ (generate a disjoint-or-identical tagged point with those probabilities). The final discrimination is $`1/2+(T_*-m)/2`$ up to the reserved precision. The two sides still exceed or fall below $1/2$ by at least $g/(4D)$, an inverse polynomial. The membership part of Theorem 1.5 applies. For a formulation with thresholds as functions of output length alone, pad every output to at least the input length, and use the known inverse-polynomial lower bound on $g/(4D)$ as a function of this padded length. Fixed inputs of very small size can be handled separately. [Triangular Discrimination Problem](https://eccc.weizmann.ac.il/report/2019/038/revision/1/download/)

For hardness at fixed interior thresholds, take the polarized Statistical Difference circuits for an arbitrary SZK promise problem. In the close case with total variation at most $a$, affinity is at least $1-a$, giving $`H^2\le a`$. In the far case with total variation at least $1-a$, Cauchy–Schwarz gives $`A\le\sqrt{1-(1-a)^2}\le\sqrt{2a}`$. Choose $a$ with $`a\le\beta`$ and $`\sqrt{2a}\le1-\alpha`$. This direct reduction uses no circuit padding to extremal Hellinger values. The membership theorem gives a new way to express an inverse-polynomial overlap gap as an SZK problem. An algorithm that constructs such a separating pair for SAT on the complete image remains a separate obligation. [Statistical Difference completeness and polarization](https://www.cs.ucla.edu/~sahai/work/web/2003%20Publications/J.ACM2003.pdf) · [Exact padding and quadrature controls](../experiments/hellinger_difference_through_triangular_discrimination.py)

The all-gap membership result also yields circuit polarization. Reduce the Hellinger promise to the standard SZK-complete Statistical Difference promise, then polarize its variation distance with error $`a=2^{-2k-1}`$. The same two inequalities now give squared Hellinger distance at most $`2^{-k}`$ in the close case and at least $`1-2^{-k}`$ in the far case, for any integer $`k\ge1`$ with time polynomial in $k$ and the original input size. This conclusion is about polynomial circuit transformations. It makes no restriction that the transformation use only direct products of the original circuits.
