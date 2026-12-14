# Adjacent center and bridge predictions raise the XOR edit threshold

For the balanced chain of $k$ three-leaf XOR stars with internal bridge outputs on the centers' side, let $`\rho`$ be the leading edit density for polynomial clean importance cost. Write $`c=\sqrt2-1`$. A pair of adjacent centers gives
```math
  2c+\frac1{512}\ \le\ \rho\space
      \le\ 1-\frac{3(3-2\sqrt2)}{16}.
```
The certified lower endpoint is approximately $0.8303802$ edits per star. At the original fixed physical strengths, if $`k\ge2^{14}`$ and $`r\le(2c+1/1024)k`$, then every $R$-component mixture of independent-across-cut draws followed by at most $r$ edits satisfies
```math
                C_{\rm physical}\ge \frac{\exp(k/2^{82})}{16R}.
```
The completion on other physical variables is arbitrary. The existing finite-segment transport formula and its upper constructions apply to the same $`\rho`$. [Center-side placement and transport](center-side-bridges-on-the-xor-star-chain.md)

## A near-optimal scalar prediction is close to OR

Let $A,B$ be independent bits and $Z$ a jointly coupled fair bit. Put $`g=\Pr(A\ne Z)+\Pr(B\ne Z)=c+e`$. The scalar optimum gives $`e\ge0`$. Simultaneously complement all three bits if needed so $`a=\Pr(A=B=0)\ge b=\Pr(A=B=1)`$. Put $`u=\Pr(A=0)`$, $`v=\Pr(B=0)`$, $`s=\sqrt{uv}`$, $`s_0=1/\sqrt2`$ and $`p=1-s_0`$. For $`e\le1/256`$, both one-probabilities are within
```math
          \eta(e)=\sqrt e+\tfrac52e
```
of $p$, and $`\Pr[Z\ne(A\lor B)]\le 7e/2`$. [Scalar optimum](sparse-repair-xor-expander.md#the-independent-label-problem)

Indeed $`g\ge1-a-b`$, so $`a<1/4`$ would give $`g>1/2`$. Thus $`s\ge1/2`$. Define $`h=(1-s)^2-b=(\sqrt u-\sqrt v)^2`$. Accounting for fair targets that must disagree with the more frequent equal input yields
```math
 g\ \ge\ 1-a-b+2(a-1/2)_+ = h+
 \begin{cases}2s(1-s),&s\le s_0,\\ 2s-1,&s\ge s_0.\end{cases}
```
The piecewise term equals $c$ at $`s_0`$. On its left its excess is $`2(s_0-s)(s+s_0-1)\ge(2/5)(s_0-s)`$, and on its right the excess is $`2(s-s_0)`$. Hence $`h\le e`$ and $`|s-s_0|\le5e/2`$. The identity $`u-s=\sqrt u(\sqrt u-\sqrt v)`$, and its counterpart for $v$, give the two marginal bounds.

If $`\alpha=\Pr(00,Z=1)`$ and $`\gamma=\Pr(11,Z=0)`$, then $`g=1-a-b+2(\alpha+\gamma)`$ and the OR error is $`1/2-a+2\alpha\le g-1/2+b`$. Since $`c-1/2+(1-s_0)^2=0`$ and $`0\le2-s-s_0\le1`$, this is at most $`e+|s-s_0|\le7e/2`$.

## A pair of centers and their parity

On one segment use the finite transport's modal reduction. Conditional on the leaf-side input, each of the three recovered predictions at a site can be replaced by the same more likely value of the desired bit. This reduces or preserves mean cost, keeps the desired word uniform, and keeps the two tentative sides independent. Denote the resulting leaf-side bits by $`B_i`$, the tentative centers by $`A_i`$, and the tentative bridge from $i$ to $j=i+1$ by $`A_{ij}`$.

Consider the three scalar costs for the triples
```math
 (A_i,B_i,Z_i),\quad (A_j,B_j,Z_j),\quad
 (A_{ij}, B_i\oplus B_j,Z_i\oplus Z_j).
```
Their targets are individually fair. Each triple has independent predictors because they come from opposite sides. Write $`e_1,e_2,e_3`$ for the excesses of their costs above $c$. We claim $`D=e_1+e_2+e_3>1/256`$.

Suppose $`D\le1/256`$. Orient each center triple as in the scalar lemma. Complement the bridge guess by the XOR of the two center masks, so its target and leaf predictor are still the parities of the oriented bits and its cost is unchanged. The three scalar estimates satisfy
```math
 \sum_{\ell=1}^3\eta(e_\ell)\le\sqrt{3D}+\tfrac52D
       \le61/512<1-3p,\qquad p-\eta(e_\ell)>1/5.
```
For the last bounds use $`\sqrt3<7/4`$, $`1085^2<9\cdot2^{17}`$, $`p>2/7`$ and $`\eta(e_\ell)\le37/512`$.

The leaf parity has probability at most $`2p+\eta(e_1)+\eta(e_2)`$ of being one. If its scalar estimate required a further complement, that probability would be at least $`1-p-\eta(e_3)`$, which contradicts the sum bound. Thus it already has the OR orientation, and its probability of being one exceeds $1/5$. One of the two events $`(B_i,B_j)=(1,0),(0,1)`$ has probability greater than $1/10$. Independently, the center-side prediction at the endpoint with zero leaf bit is one with probability greater than $1/5$. On this intersection both center ORs predict one and the bridge OR predicts one. The true parity of two ones is zero, so at least one OR errs. The intersection has probability greater than $1/50$. The sum of all three OR error probabilities is at most $`7D/2\le7/512<1/50`$. This proves the claim.

For $m$ consecutive stars, charge one private leaf comparison per site to its center test, and one at each endpoint to each incident bridge test. If the leaf parity disagrees with the target parity, at least one of these last two leaf comparisons disagrees. These charges use disjoint printed bits. After the modal reduction, all $m$ center and $m-1$ bridge costs are at least $c$ apiece. On a matching of $`\lfloor m/2\rfloor`$ adjacent pairs the three-test groups are disjoint and each has an additional cost of at least $1/256$. Therefore
```math
       v_m\ge(2m-1)c+\frac{\lfloor m/2\rfloor}{256}.
```
Passing to the limit $`v_m/m\to\rho`$ proves the stated clean lower endpoint.

## Full physical cost and a finite-size clean converse

For one edited component let $h$ be its affinity with the clean law and $`d_0=-2\log h`$. The block reveal inequality on this chain gives, for block length $m$ and information threshold $`\eta>0`$,
```math
 \frac rk\ \ge\ \rho-\frac1{2m}-\frac1k-5\sqrt{\eta/2}
        -5\sqrt{\frac{m d_0}{2k}\left(1+\frac{5m\log2}{\eta}\right)} .
```
Take $`m=2^{11}`$, $`\eta=2^{-30}`$, and suppose $`d_0/k\le2^{-81}`$. For $`k\ge2^{14}`$ the first two losses are at most $`4/2^{14}`$ and $`1/2^{14}`$. The other two are less than $`2/2^{14}`$ and $`8/2^{14}`$, using $`1+5m\log2/\eta<2^{44}`$. Their sum is less than $1/1024$. This contradicts $`r/k\le 2c+1/1024`$. [Block reveal proof](center-side-bridges-on-the-xor-star-chain.md#why-arbitrary-within-side-dependence-obeys-the-same-rate)

Mixing $R$ components costs at most $`\sqrt R`$ in affinity, so the clean second moment is at least $`\exp(k/2^{81})/R`$. The physical target dominates the clean marginal by $`1/[4(1+u)^{69(4k-1)}]`$ at $`u\le2^{-95}`$. Squaring this factor and using $`552u<2^{-82}`$ gives the full physical bound in the theorem. [Physical comparison](center-side-bridges-on-the-xor-star-chain.md#two-disjoint-families-of-printed-predictions)

For the clean law the same block inequality measures distance below the unknown exact threshold. Write $`\Delta=\rho k-r`$. If $`\Delta\ge8`$, take $`m=\lceil2k/\Delta\rceil`$ and $`\eta=(\Delta/k)^2/200`$. Then $`k/(2m)+1\le3\Delta/8`$, $`5k\sqrt{\eta/2}=\Delta/4`$, $`m\le3k/\Delta`$, and $`1+5m\log2/\eta\le3001(k/\Delta)^3`$. The final loss in the unnormalized inequality must cover at least $`3\Delta/8`$. Squaring gives $`d_0\ge10^{-6}\Delta^6/k^5`$. Polynomial menu size and polynomial clean second moment therefore require $`(\rho k-r)_+=O(k^{5/6}(\log k)^{1/6})`$. The optimal sublinear window remains open. [Exact checks](../experiments/adjacent_xor_transport_gap.py)
