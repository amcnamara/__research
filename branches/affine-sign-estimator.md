# An effective deterministic sign-density estimator for every binary affine system

Iteration 27. Input a system of binary affine equations on $n$ physical Boolean variables and a rational $`\epsilon>0`$. The standard uniform binary $`n\times2n`$ determinant-sign density of its solution set has a deterministic additive-$`\epsilon`$ estimate in $`f(1/\epsilon)\mathop{\mathrm{poly}}\nolimits(\text{input length})`$ bit operations for an explicitly computable parameter function. Both dimension and codimension can grow arbitrarily. The construction first recognizes a large rank regime where $1/2$ is already accurate. In the other regime it caps equal row and column types of a systematic generator, controlling the numerical error per cap, and counts the remaining finite-dimensional distribution exactly. The parameter bound is enormous. This is an estimate of the original scalar under uniform queries, not an algorithm for individual prescribed signs. The finite sign statement is unconditional. [Minor monotonicity and high-rank threshold](affine-sign-minors.md) · [Original query distribution](cyclotomic-sign-density.md)

Write $`p_i=\prod_{\ell=1}^i(1-2^{-\ell})`$, $`p_0=1`$, and $`p_*=\lim p_i\ge9/32`$. The convenient quantity to keep through changing lengths is $`d=D/p_n`$. Zero-arity forms are binary scalars, evaluated with the empty determinant equal to one.

## AE-AVERAGE. Random row projection suppresses nonconstant binary Fourier modes

Let $f$ be any real function of an $`m\times s`$ binary matrix, invariant under invertible left row operations, and let $N=m+j$. For $H$ uniform of size $`N\times s`$ put $`G(H)=\mathbb E_B f(BH)`$ with $B$ independently uniform among full-row-rank $`m\times N`$ matrices. Its mean equals that of $f$ on a uniform $`m\times s`$ input. Its variance is at most $`2^{-j}\mathop{\mathrm{Var}}\nolimits(f)`$.

For the proof use the orthonormal binary Walsh characters indexed by $`m\times s`$ matrices $C$. All frequencies with a given row space $W$ have the same coefficient, by invariance. When $`a=\dim W`$, exactly $`\mathrm{Inj}(m,a)`$ such matrices exist, where $`\mathrm{Inj}(m,a)=\prod_{i=0}^{a-1}(2^m-2^i)`$. A frequency is sent to $B^T C$. It has the same row space, and is uniformly distributed among the $`\mathrm{Inj}(N,a)`$ matrices of that row space by the transitivity of $`\mathrm{GL}_N(2)`$. Thus each nonconstant Fourier orbit contributes to the new variance its original squared mass times $`\mathrm{Inj}(m,a)/\mathrm{Inj}(N,a)\le 2^{-ja}\le2^{-j}`$. The constant is unchanged. This proof uses actual function values on binary matrices, in ordinary real Fourier analysis.

## AE-PARALLEL. Cap an arbitrarily interlocked group of equal physical bits

Suppose $`j\ge1`$ physical bits equal a common value $v$. On the other $m$ sites let $`T_0,T_1`$ be the accepting tensors at the two values, allowing zero tensors. Condition on all the other columns, collected in $H$. At $v=b$, the group contributes $j$ fresh uniform columns. If full rank, quotient by their span. Conditional success is exactly
```math
 q_b(H)=(p_N/p_m)\mathbb E_B f_b(BH),\qquad N=m+j,
```
where $`f_b`$ is the $m$-row sign of $`T_b`$. A random choice of row basis of the quotient produces the uniform full-row-rank map $B$; it does not change the sign. Different $v$ use independent columns. Hence $`D_j=\mathbb E[q_0+q_1-2q_0q_1]`$. Put $`d_b=D(T_b)/p_m`$. The means of $`q_b`$ are $`p_Nd_b`$. By AE-AVERAGE and Cauchy–Schwarz their absolute covariance is at most $`2^{-j}/4`$, using $`p_N/p_m\le1`$. It follows that
```math
 \left|D_j/p_N-\big(d_0+d_1-2p_*d_0d_1\big)\right|
 \le \left(\frac1{2p_*^2}+\frac1{2p_*}\right)2^{-j}.
```
Indeed $`|p_N-p_*|\le2^{-N}`$ and $`d_b\le1/(2p_*)`$, also for a scalar since $`p_*<1/2`$. Consequently replacing any $`j\ge J\ge1`$ by $J$ copies changes normalized density by less than $`20\,2^{-J}`$. The estimate is independent of the numbers and correlations of the remaining bits.

## AE-SERIES. Cap independent bits that enter the remainder only by their parity

Let $`j\ge1`$ physical bits enter the relation on the other $m$ sites only through their sum modulo two. Write $`T_0,T_1`$ for its two accepting tensors on those sites, and $`T_\Delta=T_0+T_1`$ over the binary field. In the uniform column chart $`a_i=e_{i0}+e_{i1}`$ and $`b_i=e_{i1}`$, the group contributes the product of all $`a_i`$ weighted by $`T_0`$, plus the sum of products with one $`a_i`$ replaced by $`b_i`$, weighted by $`T_\Delta`$. Indeed the Boolean indicator for a fixed remainder is its value at parity zero plus the parity times the difference of the two values. All $`a_i,b_i`$ columns are independent. Let $A$ be the $`N\times j`$ matrix of $`a_i`$'s.

If $`\mathop{\mathrm{rank}}\nolimits A\le j-2`$, every determinant vanishes. If the rank is $j-1$, the baseline vanishes and the other terms are linear in distinct $`b_i`$. Some $j-1$ columns of $A$ span its whole image. Precisely the choices omitting such a column have a potentially nonzero coefficient on $`b_i`$. Their coefficient is nonzero exactly if the projected $`T_\Delta`$ in the common $(m+1)$-dimensional quotient is nonzero, by the volume pairing. Thus the conditional sign has probability
```math
 V=\tfrac12\Pr[T_\Delta\text{ has nonzero pushforward on }m+1\text{ uniform rows}],
```
independent of $j$. The wording “omitting” means deleting index $i$ so that all the remaining columns are independent.

At full rank take the $`a_i`$ as the first $j$ ambient basis vectors. Let $R$ be the common $m$ rows of the remainder columns in the quotient, and $`z_i`$ their independent rows in the individual $`a_i`$ directions. All are uniform. The baseline sign is $`f_0(R)`$. The coefficient of $`b_i`$ is nonzero just when $`T_\Delta`$ survives on the $m+1$ rows $`(R,z_i)`$. This occurs if $`T_\Delta(R)=1`$, or if one of the linear forms obtained by replacing a single row of $R$ by $`z_i`$ is nonzero at $`z_i`$. If the first condition holds, some coefficient is certain. If it fails and some replacement form is nonzero, each $`z_i`$ exposes a coefficient with probability at least $1/2$ independently. If both tests fail identically no replacement contributes. Upon exposing any coefficient the sum is unbiased, since the $`b_i`$ are independent. Consequently the full-rank conditional probability $`U_j`$ is within $`2^{-j-1}`$ of a $j$-independent value $U$: average over $R$, taking $1/2$ if the deterministic first test or any nonzero replacement form exists, and $`f_0(R)`$ otherwise. For $m=0$ there are no replacement rows and the first test is the scalar $`T_\Delta`$.

The full-rank probability is $`p_N/p_m`$. The ratio of corank-one probability to full-rank probability is
```math
 (2^j-1)\mathrm{Inj}(N,j-1)/\mathrm{Inj}(N,j)
  = c_m(1-2^{-j}),\qquad c_m=\frac{2^{-m}}{1-2^{-m-1}}\le2 .
```
Therefore $`D_j/p_N=[U_j+c_m(1-2^{-j})V]/p_m`$ exactly. Replacing $`j\ge J\ge1`$ by $J$ changes this value by at most $`2p_*^{-1}2^{-J}<8\,2^{-J}`$. This includes the case $`T_0=T_1`$ and does not assume any representability of the two residual tensors.

## AE-ALGORITHM. Eliminate, cap and count

Gaussian elimination detects inconsistency, in which case return zero. A solution translates a consistent system to a linear code by local bit flips preserving the uniform measure. Put a generator in systematic form $`[I_k\mid A]`$, where $A$ has $n-k$ columns; dimensions zero and full are allowed. If $n=0$ return the empty-word answer directly.

Use the explicit matching-minor threshold of AM-RANK. Choose $`j,t\ge2`$ computably in $`1/\epsilon`$ so that
```math
 [1-2^{-j}][1-(1-2(9/32))^t]/2\ \ge\ 1/2-\epsilon .
```
Set $b=jt$, $q=2b+3$ and $`L=2\binom{2q-2}{q-1}`$. If $`\mathop{\mathrm{rank}}\nolimits A\ge2^L`$, AM-RANK gives $b$ disjoint parallel pairs as a minor. AM-BELL and AM-REPEAT imply the displayed lower bound on $D$ using $`p_n/p_j\ge1-2^{-j}`$. Return $1/2$. The test can use the binary length of the rank without writing a threshold with $L+1$ digits.

Otherwise with $`r=\mathop{\mathrm{rank}}\nolimits A`$ there are at most $2^r$ distinct row types and at most $2^r$ distinct column types. Find the actual distinct types by comparing the input rows and columns. A group of identical nonsystematic columns is exactly a group of equal bits. A group of identical rows corresponds to independent systematic input bits whose contributions everywhere outside the group depend only on their parity. Shrinking that row group deletes its excess systematic sites and the corresponding duplicate rows of $A$. Shrinking a column group deletes its excess nonsystematic bits and columns. Retain at least one representative whenever a group is present. Starting equalities of rows and columns remain equalities after the other removals. Zero rows, zero columns and empty shores obey the same rules. No preliminary factorization of the affine system is required.

Let $h$ be the actual sum of the numbers of row and column types. Take $`J\ge1`$ with $`32h\,2^{-J}\le\epsilon`$. Cap every group to $J$, using at most $h$ steps. The preceding estimates change normalized density by at most $`\epsilon`$ in total. With $n'$ remaining sites, compute their exact density $D'$ by enumerating Boolean words and uniform binary query matrices (or row spaces with multiplicities). Return $`p_nD'/p_{n'}`$. Restoring arity by this rational scaling yields absolute error at most $`\epsilon`$. If requested, clip the result to the known valid density range. Each $`p_i`$ has polynomial bit length in the original input. The capped size satisfies $`n'\le hJ`$ and $`h\le2^{r+1}`$, where $`r<2^L`$ and $L$ depends only on $`1/\epsilon`$. Thus the finite exact computation and all threshold constants are bounded by a computable function of the tolerance; the rest is polynomial input processing. This construction supplies a single uniform algorithm taking the tolerance as input, without nonconstructive tables of minor obstructions.

The checker implements the uniform estimator and compares 56 series formulas to exact Grassmann counts, 12 averaging variances to their bound, 120 affine minors to density monotonicity, and 1,020 Bell-star port assignments to the two allowed words. It also exercises empty and inconsistent systems and a 40-site repetition group that actually crosses the cap. [Checker](../experiments/affine_sign_estimator.py)
