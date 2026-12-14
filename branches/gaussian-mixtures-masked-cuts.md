# How many Gaussian sign laws do the masked cut tables need?

On a masked table with $m$ clauses, any exact mixture of centered Gaussian sign laws requires at least $m+1$ components, even when each covariance has unrestricted rank. The first path step of each clause already forces this cost. Small interior smoothing preserves a linear exact lower bound. At a sufficiently small fixed positive entry error the required number grows at least logarithmically, which matches the order of the general sampling upper bound when the number of labels is linear in $m$. These are representation bounds. Fitting the components to the full table remains a computational problem.

## Four tuples per clause

Use the first parity-path step in each clause of the [clause-loss section](clause-loss-cut-section.md). Write $O$ for the common mark and $`X_i\in\{0,1\}^4`$ for the indicators that its four tuple labels differ from $O$, in clause $i$. The four tuples are indexed by the entering pad and the first loss share. These bits are fair and independent even conditional on the entire declared loss vector. Distinct clauses use independent pads and share lists. Thus the printed one- and two-label moments coincide with those of independent, uniform one-hot vectors at these steps, on every input and at every prescribed loss vector. Any realizing law has these moments since
```math
   \mathbb E X_a=d(O,a),\qquad
   \mathbb E X_a X_b=(d(O,a)+d(O,b)-d(a,b))/2.
```
Let $`P=I_4-\mathbf{1}\mathbf{1}^T/4`$, $`Y_i=PX_i`$, and concatenate the $`Y_i`$ into $Y$. The mean of $Y$ is zero and its covariance is block diagonal with blocks $P/4$.

In a centered Gaussian sign component every label is the sign of a unit vector's scalar product with a common standard Gaussian. Singular covariances are allowed. Suppose the four relative flags in a clause are exactly one-hot almost surely. Condition on the Gaussian lying in the positive hemisphere of the $O$ vector $v$. Global sign symmetry preserves all relative flags. Project along the positive rays onto $`v\cdot x=1`$. The projected law gives positive mass to each nonempty relatively open set. Each active flag is an open affine halfspace in this plane, possibly the entire plane. Distinct active flags have disjoint interiors. Two disjoint nonempty proper open halfspaces must have oppositely directed parallel normals, which precludes a third such halfspace disjoint from both. If the plane is a point or one flag fills it, only one flag occurs. Hence the component's four flag probabilities are supported on at most two entries.

In an exact mixture, every positive-weight component obeys the one-hot rule, since the printed moments give $`\mathbb E(\sum_a X_{ia}-1)^2=0`$. Its vector of conditional probabilities at this clause has squared Euclidean distance at least $1/4$ from the uniform four-vector. For component $t$ of weight $`w_t`$, put $`u_t=\mathbb E_t Y`$. The between-component covariance $`B=\sum_t w_t u_t u_t^T`$ has trace at least $m/4$. Conditional covariance gives $`B\preceq\mathop{\mathrm{Cov}}\nolimits(Y)`$, hence every eigenvalue is at most $1/4$. Since $`\sum_t w_tu_t=0`$, a mixture of $s$ components gives $`\mathop{\mathrm{rank}}\nolimits B\le s-1`$, proving $`s\ge m+1`$.

This order is attainable on the marks and these $4m$ flags with no formula information. Choose a uniform $r$-bit seed for $`r=\lceil\log_2(m+1)\rceil`$, and choose distinct nonzero binary linear forms, one per clause. Their outputs $`A_i`$ are pairwise independent fair bits. For each seed, use one Gaussian component with mutually orthogonal mark and clause directions $`e_0,e_1,\dots,e_m`$. Set the two mark vectors to $`e_0,-e_0`$. For clause $i$, give the two flags with first bit $`A_i`$ the directions $`e_i,-e_i`$ and give its two inactive flags direction $`e_0`$. Relative to the mark each clause selects a fair second bit, independent across clauses. This realizes all the required flag pairs in $`2^r\le 2m`$ components, attaining the lower bound whenever $m=2^r-1$. Adding one independent-sign component realizes the corresponding smoothed flag subsystem.

## Interior and fixed entry error

Consider the [smoothed table](interior-of-masked-cut-laws.md) $`D_\lambda=(1-\lambda)D+\lambda U`$ with $`0\le\lambda\le 10^{-6}`$, and allow maximum entry error $`0\le\eta\le10^{-6}`$. The original gap reduction permits arbitrarily small fixed positive smoothing. In $U$ the oriented flags are independent fair bits, so $`\mathbb E Y=0`$ and the same block matrix with blocks $P/4$ is exactly $`\mathbb E YY^T`$ throughout this interpolation.

For one clause put $`S=\sum_a X_a`$. Its count defect is
```math
  \mathbb E(S-1)^2=1+2\sum_a d(O,a)-\sum_{a\lt b}d(a,b)\le 2\lambda+14\eta.
```
For a Gaussian component with $`\mathbb E_t(S-1)^2\le10^{-4}`$, suppose $`\|\mathbb E_t Y_i\|_2\le1/200`$. Each flag mean differs from $1/4$ by at most $`1/200+\sqrt{10^{-4}}/4`$. Two different flags overlap with probability at most $`10^{-4}`$, since both being active implies $`S\ge2`$. The component would approximate the unsmoothed mark and four flags to within $0.0152$ in all distances. In the unit-vector representation the Gram entries equal $`\cos(\pi d_{ab})`$. At the unsmoothed target the test vector $`(1,-1/\sqrt{2},-1/\sqrt{2},-1/\sqrt{2},-1/\sqrt{2})`$ gives quadratic form $-1$. Entry errors below $`1/[\pi(1+2\sqrt{2})^2]\gt 0.021`$ leave this value negative. This contradiction proves that a component with so little count defect has contrast mean of norm greater than $1/200$. The angular formula is the standard random-hyperplane identity. [Goemans and Williamson, Lemma 3.2](https://math.mit.edu/~goemans/PAPERS/maxcut-jacm.pdf)

The total count defect is at most $`16\cdot10^{-6}`$ per clause, so at least half the component weight has defect at most $`10^{-4}`$ there. Consequently, for every clause
```math
      \sum_t w_t\|\mathbb E_tY_i\|_2^2\ge\rho^2,\qquad \rho^2=1/80000.
```
When $`\eta=0`$, the covariance argument above gives $`s\ge1+4m\rho^2=1+m/20000`$, including at positive smoothing.

For fixed positive error put $`v_i=(\sqrt{w_t}\,\mathbb E_t Y_i)_{t=1}^s\in\mathbb R^{4s}`$. Each norm lies between $`\rho`$ and one, since $`\|Px\|_2\le1`$ for every binary four-vector $x$. For any set $H$ of $h$ clauses, conditional Jensen gives
```math
  \left\|h^{-1}\sum_{i\in H}v_i\right\|_2^2
  \le \mathbb E\left\|h^{-1}\sum_{i\in H}Y_i\right\|_2^2
  \le 3/(4h)+3\eta.
```
Indeed the target has second moment $3/(4h)$. For a pair of clauses $i,j$, write $`d_{ij}`$ for their $`4\times4`$ flag-distance block, including zeros on its diagonal when $i=j$. The inner-product expectation $`\mathbb E\langle Y_i,Y_j\rangle=-\langle P,d_{ij}\rangle/2`$, since $P$ has zero row and column sums. Its error is at most $`3\eta`$ because the sum of the absolute entries of $P$ is six.

Cover the unit ball in dimension $4s$ by at most $`(1+16/\rho)^{4s}`$ balls of radius $`\rho/8`$, using a maximal separated set and comparing volumes. Points in one such ball lie within $`\rho/4`$ of any one of them, so their average has norm at least $`3\rho/4`$. But $`3/(4h)+3\eta<(3\rho/4)^2`$ for $`h\ge 10^6`$. Thus $`m<10^6(1+16/\rho)^{4s}`$, which proves $`s=\Omega(\log m)`$ at fixed sufficiently small error. For feasible full tables, drawing $`O(\eta^{-2}\log N)`$ cuts from a realizing law suffices by concentration over all label pairs. Each cut is itself a rank-one Gaussian sign component up to global sign. On fixed-box-size instances without unused raw variables, $N=O(m)$, so the component count is order-optimal at fixed error. [Sparse masked encodings](short-masked-cut-encodings.md)

This rules out bounded-size Gaussian mixtures as uniform accurate samplers on these interior YES families. The explicit binary-linear construction shows why the lower bound alone cannot distinguish SAT instances. A method that fits a growing mixture to the complete table must still couple the flags to the raw shares, torus flows, and reported loss parities. On the gap family, sufficiently accurate global samples decode to low-loss raw words. The results give no implication from the external hypothesis $`\mathrm P=\mathrm{BQP}`$ by themselves.

[Finite controls for the path marginals, attainable subsystem size, contrast identity and numerical constants](../experiments/gaussian_mixtures_masked_cuts.py)
