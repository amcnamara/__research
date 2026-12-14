# How much information two raw spin blocks must share

Fix any original compiler strengths. On a legal layout of the two joined equality expanders with $n=2s^2$ and $`8\mid s`$, partition the raw bits into two lists $X,Y$ of $`m=\Theta(n)`$ bits each and the remaining bits $Z$. Write $`\pi`$ for the full physical target, using subscripts for its marginals. For some $`c>0`$, all sufficiently large $s$, and $`1\le B\le e^{cn}`$,
```math
  \inf_{Q:\ C(\pi,Q)\le B} I_Q(X;Y\mid Z)=\Theta(n/B).
```
Here $Q$ ranges over all full physical proposals, $`C(\pi,Q)=\sum_\omega\pi(\omega)^2/Q(\omega)`$, and information is measured in nats. In particular even the exact unconditional physical source has linear conditional mutual information between two sets of nonneighboring raw sites. The infimum concerns probability laws. The upper construction uses exact target marginals.

## Separating two entire blocks

Use the pairs from the buffered layout, assigning one vertex of each pair to each list. Let $P$ denote the raw target conditioned on active selector majority, whose unconditional probability $p$ is at least $31/32$. The exterior $Z$ determines which pairs are eligible. The physical proof supplies constants $`b,\gamma>0`$ independent of $n$. Every pair has eligibility probability at least $b$, and $P$ has fewer than $bm/2$ eligible pairs with probability at most $`e^{-bm/8}`$. At every eligible exterior and every prefix of other observed pairs, the next eligible pair has covariance at least $`\gamma/2`$ under $P$. Its affinity with any product on two bits is at most $`d=\sqrt{1-(\gamma/6)^2}<1`$. [Layout and uniform prefix estimates](pairwise-sources-on-joined-expanders.md)

Consider any separated law $`R=R_Z R_{X\mid Z}R_{Y\mid Z}`$. Each block can have arbitrary internal dependence. At a fixed exterior expose eligible pairs first, in an order determined by that exterior. Given any positive-probability prefix under $R$, the next pair is a product since the prefix pins a list of coordinates in each of its two separate factors. Summing the square roots of the two laws' conditional path weights backwards gives a factor at most $d$ for every eligible pair. Unreachable proposal prefixes have zero weight. Cauchy–Schwarz on the exceptional exteriors gives
```math
  \mathcal A(P,R):=\sum\sqrt{P R}\le e^{-bm/16}+d^{bm/2}=e^{-L},
  \qquad L=\Theta(n).
```
The certificate is uniform in $R$. In particular it applies when both whole-block conditionals have been selected after examining the physical layout.

## The proposal information at a given moment

Given $Q$, write $`S=Q_{XYZ}`$ and take $`R=S_Z S_{X\mid Z}S_{Y\mid Z}`$. Then $`D(S\Vert R)=I_Q(X;Y\mid Z)`$. For the event $`E=\{P\ge R\}`$, the sum $P(E^c)+R(E)$ equals $`\sum\min(P,R)\le e^{-L}`$. Consequently $`\pi(E)\ge p(1-e^{-L})>1/\sqrt2`$ when $`L\ge16`$. Cauchy–Schwarz on the full configurations above $E$ gives $`u=S(E)\ge1/(2B)`$, whereas $`v=R(E)\le e^{-L}`$. Projecting relative entropy onto this event gives
```math
 I_Q(X;Y\mid Z)\ \ge\ D_{\rm bin}(u\Vert v)
 \ \ge\ u\,[\log(u/v)-1]\ \ge\ L/(4B),
 \qquad 1\le B\le e^{L/4}.
```
The middle inequality uses $`(1-u)\log(1-u)\ge-u`$. The last uses $`\log(u/v)\ge3L/4-\log2`$.

For the matching upper bound let $`S_0=\pi_Z\pi_{X\mid Z}\pi_{Y\mid Z}`$ and $`S_\theta=(1-\theta)S_0+\theta\pi_{XYZ}`$ with $`\theta=1/B`$. This interpolation preserves exactly the $XZ$ and $YZ$ marginals. Complete its raw draw with the physical conditional on all remaining variables. The full law dominates $`\theta\pi`$, giving $`C\le B`$. Relative entropy is convex in its first argument, so
```math
 I_{S_\theta}(X;Y\mid Z)=D(S_\theta\Vert S_0)
 \le \theta D(\pi_{XYZ}\Vert S_0)
 \le m\log(2)/B.
```
Thus decreasing the target branch's probability realizes the full order $n/B$ even with the two block marginals held fixed.

## What a hidden separator must encode

A proposal may generate a shared discrete variable $H$, with $X,Y$ independent under that proposal conditional on $Z,H$. Then $`H_Q(H\mid Z)\ge I_Q(X;Y\mid Z)`$. The entropy cost under proposal draws also has order $n/B$ at its minimum in the stated range. For the interpolation above, record only a branch symbol on draws from $`S_0`$ and record the symbol and the $m$-bit value of $X$ on target draws. This separates the blocks and has entropy at most $`h(\theta)+\theta m\log2=O(n/B)`$, since $`h(\theta)\le\theta[1+\log(1/\theta)]`$ and $`\log B=O(n)`$. Here $h$ is binary entropy in nats.

The same variable carries more information when measured on target draws. For the active law, the entropy chain rule gives
```math
 I_P(X;Y\mid Z)\ \ge\space
 \sum_{i=1}^m I_P(X_i;Y_i\mid Z,X_{\lt i},Y_{\lt i}).
```
Indeed, in the two marginal entropy chains one can condition each term on both histories, and in the joint entropy chain both histories are already present. For a binary pair the four entries of its law differ from the product of its own marginals by $`\pm\mathop{\mathrm{Cov}}\nolimits(X_i,Y_i)`$. Total variation on each eligible prefix is at least $`\gamma`$, so Pinsker's inequality gives at least $`2\gamma^2`$ nats there. Averaging gives $`I_P(X;Y\mid Z)\ge 2bm\gamma^2`$. Revealing the single majority bit in the full target costs at most $h(p)$, hence
```math
                 I_\pi(X;Y\mid Z)\ge 2p b m\gamma^2-h(p).
```

Lift the exact raw target to $`\widetilde\pi=\pi_{XYZ}Q_{H\mid XYZ}`$, using the proposal's own posterior for $H$. When $`C\le B`$, finite support and data processing give
```math
 D(\widetilde\pi\Vert Q_{XYZH})=D(\pi_{XYZ}\Vert S)
       \le\log C(\pi,Q)\le\log B.
```
The bound on divergence follows by Jensen under the target. Expanding the left side first over $Z,H$, the conditional divergence to $`Q_{X\mid ZH}Q_{Y\mid ZH}`$ includes the nonnegative term $`I_{\widetilde\pi}(X;Y\mid Z,H)`$ and two marginal divergences. Applying the chain rule to $`I_{\widetilde\pi}(X;Y,H\mid Z)`$ and its counterpart with $X,Y$ exchanged gives
```math
 \min\{I_{\widetilde\pi}(X;H\mid Z),\,I_{\widetilde\pi}(Y;H\mid Z)\}
 \ \ge\ I_\pi(X;Y\mid Z)-\log B .
```
For polynomial moment, the posterior hidden variable thus carries $`\Omega(n)`$ nats about each block conditional on the exterior. In particular, a separator of $k$ binary variables must have $`k\log2\ge I_\pi(X;Y\mid Z)-\log B`$, even if the fields and the hidden law use the complete layout. This requirement applies to a separator between these particular two sets after the raw exterior is fixed. [Finite checks](../experiments/information_between_joined_source_blocks.py)

## Local measurements of a shared quantum state

Suppose that after drawing $Z=z$, the two blocks use a shared pure state $`\sum_i\sigma_i(z)u_i\otimes v_i`$ in Schmidt form. All shared randomness after $z$ is included in this state. The two parties generate their respective blocks by local measurements with effects $`M_x,N_y`$, allowing private randomness and arbitrary computation on each side. Put $`r(z)=(\sum_i\sigma_i(z))^2`$, which is at most the Schmidt rank. Taking the norm after applying $`\sqrt{M_x}\otimes\sqrt{N_y}`$ gives the pointwise bound
```math
  \sqrt{Q(x,y\mid z)}\le
  \sum_i\sigma_i(z)
   \sqrt{\langle u_i,M_xu_i\rangle\,\langle v_i,N_yv_i\rangle}.
```
For each $i$ the two factors on the right define a separated pair of whole-block laws. On a good exterior their affinity with $`P_{XY\mid z}`$ is at most $`d^{bm/2}`$. Summing over exteriors and using Cauchy–Schwarz gives
```math
 \mathcal A(P,S)\le e^{-bm/16}
          + d^{bm/2}\sqrt{\mathbb E_{Q_Z}r(Z)} .
```
On the other hand $`C(P,S)\le B/p^2`$ by dominance and projection. Hölder's inequality $`1\le C(P,S)^{1/3}\mathcal A(P,S)^{2/3}`$ gives $`\mathcal A(P,S)\ge p/\sqrt B`$. Thus
```math
 \mathbb E_{Q_Z}r(Z)\ge
 d^{-bm}\big(p/\sqrt B-e^{-bm/16}\big)_+^2.
```
Likewise, total variation $`\|S-\pi_{XYZ}\|_{\rm TV}\le\eta\lt p`$ gives $`\mathcal A(P,S)\ge1-\|P-S\|_{\rm TV}\ge p-\eta`$. Either polynomial moment or any fixed error $`\eta<31/32`$ requires exponential average Schmidt rank. A unitary circuit with a uniform budget of $g$ two-qubit gates across this partition, starting from a product state conditional on $z$, has Schmidt rank at most $4^g$. Each such gate is a sum of at most four tensor products of local operators. Thus $`g=\Omega(n)`$ in that circuit model.

There is a lower bound on how much Schmidt probability must extend past exponential rank. Sort the coefficients in decreasing order, and write $`t_k=\mathbb E_{Q_Z}\sum_{i>k}\sigma_i(Z)^2`$. Split the state after its first $k$ terms. The triangle inequality for each measured outcome bounds its amplitude norm by the sum of the corresponding two norms. The first part contributes at most $`e^{-bm/16}+\sqrt{k}\,d^{bm/2}`$ to the affinity by the same product argument. The second contributes at most $`\sqrt{t_k}`$ by Cauchy–Schwarz, since its total subprobability over all exteriors and outcomes is $`t_k`$. For $`k=\lfloor e^L\rfloor`$, the first bound is at most $`e^{-L/2}`$, giving
```math
   t_k\ge\big(p/\sqrt B-e^{-L/2}\big)_+^2\ge p^2/(4B)
   \qquad (L\ge16,\ B\le e^{L/4}).
```
Fixed total variation error $`\eta<31/32`$ similarly forces a positive constant tail mass by using $`p-\eta`$ in place of $`p/\sqrt B`$. Every probability beyond $k$ is at most $1/(k+1)$, so the average entanglement entropy is at least $`t_k\log(k+1)`$.

For the upper construction, encode the separating label from the interpolation in $`\sum_h\sqrt{Q(h\mid z)}\,|h\rangle|h\rangle`$, measure in that basis and sample locally given $h,z$. One Schmidt probability is $`1-\theta`$ when the separated branch is used with positive probability, so $`t_k\le\theta`$ for $`k\ge1`$. Average entanglement entropy equals $`H_Q(H\mid Z)`$. Thus both the minimum tail at $`k=\lfloor e^L\rfloor`$ and the minimum average entanglement entropy have matching orders, respectively $`\Theta(1/B)`$ and $`\Theta(n/B)`$. These controls describe states and conditional laws with access to exact target marginals.
