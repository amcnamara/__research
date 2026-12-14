# Short spacers and the joint histogram of walls and ones

Use the connected zero-sign equality cycle on $n$ source bits with the original fixed-strength positive ring compiler. Fix any legal allocation of the source, implication slots and pin selectors. For **every compiler-permitted fixed spacer length $`K`$**, and all sufficiently large $n$, there exists a legal ordering of the private physical edges such that every source proposal uniform conditional on its numbers of walls and ones has full physical relative second moment at least $`\exp(cn)`$. The histogram may depend on the entire ordering, and all other variables can have their exact target conditional. This includes every mixture of homogeneous nearest-neighbor laws with a uniform field. The constant $`c>0`$ depends on the compiler parameters. The short-spacer conclusion concerns an adversarial ordering. The earlier all-orderings theorem applies at sufficiently long fixed spacers. [Physical compiler](interior-selector-marginal.md) · [Isolated covariance and long-spacer theorem](balanced-cuts-of-the-physical-cycle-source.md)

A later randomized construction samples one adverse order with failure $`e^{-\Omega(n)}`$ at every fixed permitted spacer length. It uses scalar Boolean chart counts and conditional placement of the labeled edges. [Constructive order theorem](generating-adverse-orders-on-the-physical-cycle.md)

## Why the bulk spacer bound leaves a gap

Write $A=341$, $W=3A+1$, $`\rho=(W^K+2)/(W^K-1)`$, $`\lambda=((15A+3)/(15A+5))^a`$, and $`t=2\lambda/(1+\lambda^2)`$. Here $a$ is the body repetition. The compiler requires $`\rho^{D_0}\le1.01`$, $`\rho^{2D_1}\le2`$ and $`\rho^2-1\le1/(64W)`$, with $`D_0,D_1=O_J(a)`$ for fixed selector multiplicity $J$. The previous bulk transfer further requires $`(M/n)\ln\rho\le c_0`$ for an isolated source affinity exponent $`c_0`$ and $M$ private edges up to the probe.

For fixed legal $J$, arbitrarily large fixed $a$ are allowed. Take $`K=\lceil\log_W(Ca)\rceil`$ with a sufficiently large fixed $C$. This meets the compiler conditions while $`(M/n)\ln\rho`$ stays bounded below by a positive constant, since $`M\ge an`$ and $`Ca\le W^K\le WCa`$. Even the best uniform isolated exponent $`c_0`$ tends to zero in this comparison. Indeed the isolated all-zero source atom has mass at least
```math
         [4(1+\lambda^{Jh-B})^N(1+t)^n]^{-1}.
```
The selector component comparison bounds the total isolated partition by $`(1+\lambda^{Jh-B})^N(Z_0+Z_1)`$ for homogeneous-selector partitions $`Z_0,Z_1`$. On the satisfiable cycle $`Z_0\le Z_1`$ for sufficiently small $`\lambda`$. Within $`Z_1`$ the ratio to the all-zero source weight is $(1+t)^n+(1-t)^n$. The point mass on zero is itself a cut product, so its affinity upper bounds any possible uniform decay exponent through $`c_0\le [\ln(1+t)+(N/n)\ln(1+\lambda^{Jh-B})]/2+o_n(1)`$. Here $N=O(n)$ and $`Jh-B\ge1`$. [Homogeneous phase comparison](interior-selector-marginal.md#is-phase-a-constant-entropy-advantage-and-a-named-selector)

## The two positive transfer matrices

Average the **unnormalized** physical law over uniform permutations of the $M$ individual private body edges, leaving the probe at the end and the exceptional demand on its outgoing bridge. Every ordering is legal. Set $`D=\mathop{\mathrm{diag}}\nolimits(1,2,2)`$, let $`\mathbf1`$ be the three-vector of ones and $`e_0`$ the first basis vector. With $`T_1=A\mathbf1\mathbf1^\top+I`$, $`T_0=(A\mathbf1+e_0)\mathbf1^\top`$ and $`B_K=T_1^K`$, the false and true letters are $`P_c=D T_cB_K`$. If $j$ of the body edges are false, let $`G_j`$ be the mean trace of their circular product in a uniform order, omitting the probe. For a body assignment violating $V$ printed clauses before repetition, $j=aV$.

Restoring the probe and exceptional bridge changes every such trace by factors between two fixed positive constants. In fact every row of any nonempty body product $H$ has largest/smallest entry ratio at most $`\rho`$ because it ends in $`B_K`$. Appending the positive probe matrix $`J_*`$, including its shifted bridge, gives
```math
      (\min J_*)\mathop{\mathrm{tr}}\nolimits H\le\mathop{\mathrm{tr}}\nolimits(HJ_*)
       \le 3\rho(\max J_*)\mathop{\mathrm{tr}}\nolimits H .
```
Take the extrema over both possible probe controls. The actual layout average therefore has Boolean weights comparable to $`G_{aV}`$ with constants independent of $n$.

Both letters are simultaneously similar to positive semidefinite symmetric matrices $`L_0,L_1`$. To see this, first conjugate by $`D^{-1/2}`$. The true letter becomes $`b vv^\top+D`$, with $`v=D^{1/2}\mathbf1`$ and $`b=(W^{K+1}-1)/3>0`$. The false letter becomes $`W^K f v^\top`$, with $`f=A v+e_0`$. In the orthonormal plane symmetric in colors 1 and 2, $v=(1,2)$ and $`D=\mathop{\mathrm{diag}}\nolimits(1,2)`$. The true Perron vector $(x,y)$ has $`y/x=2(\Lambda-1)/(\Lambda-2)>2`$ by its two eigenvalue equations. Along both $(x,y)$ and $(y,-x)$ the projections of $v$ and $f$ are positive. In this eigenbasis rescale coordinate $i$ by $`\sqrt{v_i/f_i}`$. This keeps the true letter diagonal and turns the false letter into a positive multiple of $`ww^\top`$ with $`w_i=\sqrt{v_if_i}`$. On the antisymmetric line the true letter is positive and the false letter is zero.

## Polynomial comparison with isolated activities

For $`z\ge0`$ take a unit top eigenvector $`b_z`$ of $`L_1+zL_0`$. Define $`F_z=b_z^\top L_0 b_z`$, $`T_z=b_z^\top L_1 b_z`$ and $`\Lambda_z=T_z+zF_z`$. At $`z=\infty`$ take the top eigenvector of $`L_0`$. Written in the original basis these two scalar activities are the bilinear forms of $`P_0,P_1`$ with the positive left and right Perron vectors of $`P_1+zP_0`$, normalized to inner product one. The coordinate ratios of the left vector are at most $`\rho`$ since the matrix ends in $`B_K`$. The same bound holds on $`B_K`$ times the right vector. Comparing both forms to their sums with constant vectors gives
```math
   \rho^{-2}\frac{15A+3}{15A+5}\le \frac{F_z}{T_z}
       \le \rho^2\frac{15A+3}{15A+5}<1.
```
The strict inequality follows from $`\rho^2-1\le1/(64W)`$. For fixed $a$ the effective Boolean activity $`(F_z/T_z)^a`$ thus stays in a compact subinterval of $(0,1)$.

For each $`0\lt j\lt M`$, choose a tilt $`z_j`$ with $`z_jF_{z_j}/\Lambda_{z_j}=j/M`$. Such a tilt exists by continuity of the simple Perron eigenvector and the preceding positive bounds. At $j=0,M$ use $`z_j=0,\infty`$. The coefficient of $z^j$ in $`\mathop{\mathrm{tr}}\nolimits\big((P_1+zP_0)^M\big)`$ is $`\binom MjG_j`$, and all coefficients are nonnegative. The trace at $`z_j`$ is at most $`3\Lambda_{z_j}^M`$. A binomial variable with probability $j/M$ places at least $1/(M+1)$ mass on its mode $j$. Consequently
```math
             G_j\le3(M+1)F_{z_j}^jT_{z_j}^{M-j}.
```
The endpoint bounds follow directly from the powers of a single letter.

For the opposite comparison, **any** unit vector $b$ gives $`F=b^\top L_0b`$ and $`T=b^\top L_1b`$ satisfying
```math
                F^j T^{M-j}\le A_M G_j,\qquad
 A_M=\mathbb E_{\sigma\in S_M}\rho^{2(c(\sigma)-1)}
       \le e^{\rho^2-1}M^{\rho^2-1},
```
where $`c(\sigma)`$ is the number of permutation cycles. To prove this, let $`\Pi=M!^{-1}\sum_\sigma U_\sigma`$ be the orthogonal projector onto the symmetric tensor subspace. Since $`b^{\otimes M}`$ lies there and the tensor product of the $`L_{c_i}`$ is positive semidefinite,
```math
 F^jT^{M-j}\le\mathop{\mathrm{tr}}\nolimits\!\left(\Pi\bigotimes_i L_{c_i}\right).
```
The trace for $`U_\sigma`$ is the product of the traces of ordered matrix products around its cycles, as follows by summing the contracted indices. Each trace is invariant under the common similarity, so use the original positive $`P_c`$ here. For any two nonempty raw products $H,H'$ their within-row ratios give $`\mathop{\mathrm{tr}}\nolimits H\mathop{\mathrm{tr}}\nolimits H'\le \rho^2\mathop{\mathrm{tr}}\nolimits(HH')`$ by comparing $`H_{ii}H'_{jj}`$ with $`H_{ij}H'_{ji}`$. Joining the cycles of $`\sigma`$ accordingly costs at most $`\rho^{2(c(\sigma)-1)}`$. Average additionally over a uniform initial ordering of the fixed letters. For fixed $`\sigma`$ the joined list is then in uniform order and its expected trace is $`G_j`$. Finally $`\mathbb E x^{c(\sigma)}=\prod_{i=1}^M(1+(x-1)/i)`$ by inserting the next element into a permutation or making it a singleton. This proves the polynomial bound. Symmetric tensor projectors also occur in permutation postselection. [Christandl, König and Renner](https://arxiv.org/abs/0809.3019)

## Selecting one legal layout

Define the isolated law $`P_j`$ on the Boolean variables using unnormalized weight $`T_{z_j}^M(F_{z_j}/T_{z_j})^{aV}`$. Write $`\bar P`$ for the normalized permutation-averaged physical Boolean law. The upper comparison bounds its unnormalized weights by a polynomial times the sum of the $M+1$ isolated weights. The opposite comparison bounds each isolated partition by a polynomial times the averaged physical partition, uniformly in $j$. Hence, also on summing down to source words, $`\bar P_X\le\mathop{\mathrm{poly}}\nolimits(n)\sum_j P_{j,X}`$ pointwise.

Let $`q_*`$ choose a feasible pair of wall and ones counts uniformly and then a uniform word with those counts. The isolated balanced-cut theorem gives $`H(P_{j,X},q_*)\le e^{-c_1n}`$ uniformly in $j$. In that theorem one conditions on two separator spins and the partial counts on one arc, giving polynomially many conditional products. The uniform positive covariance constant for the isolated laws uses only the fixed expansion, the balance fraction, finite-energy bounds and a pair coupling bounded away from one. All hold uniformly for the compact interval of activities above, with wall odds $`2\lambda'/(1+(\lambda')^2)`$ at effective strength $`\lambda'`$. [Isolated covariance proof and joint-count decomposition](balanced-cuts-of-the-physical-cycle-source.md#transfer-mixtures-and-the-calibrated-field)

Square-root subadditivity now gives $`H(\bar P_X,q_*)\le e^{-c_2 n}`$. The averaged law is a mixture of the normalized individual physical laws with weights proportional to their partitions. By concavity of affinity in its first argument, some individual layout has $`H(\pi_X,q_*)\le e^{-c_2n}`$. Every histogram proposal $q$ satisfies $`q\le(n+1)^2q_*`$ on that same layout. Marginalization and $`C\ge H^{-2}`$ give the claimed exponential cost, including with arbitrary physical conditional completion.

The same layout comparison applies to full counts of growing cyclic patterns. Logarithmic length is necessary up to an additive offset at the lower bound and sufficient up to a fixed multiplier at the upper bound. [Growing histogram theorem](growing-pattern-histograms-on-the-physical-cycle.md)

Run the literal transfer controls from the repository root.

    python3 -B experiments/permuted_cycle_body_edges.py

The checker uses the 341/342 tables at $K=1,2,4$. It verifies 1,524 exact traces with the exceptional probe bridge, 525 rational symmetric-tensor comparisons, and the Perron interpolation and activity bounds at all 105 tested count coefficients using 80-digit arithmetic. The asymptotic theorem uses the compiler's allowed fixed spacers. [Reproducer](../experiments/permuted_cycle_body_edges.py)
