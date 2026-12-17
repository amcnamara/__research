# What remains after averaging within the occurrences of a measured name?

December 17, 2026. BIAS, family 947, r1882. Use the [determinant score](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md) for one measured parity on the unique old word. Two ways to lower its normalization cost are to mix all occurrences of each name and to average out unwanted terms on selected names.

**Result.** The exponential price persists after arbitrary complex linear mixing within each name, even if we exactly average away every unwanted term on a given logarithmic list of names. If that second moment becomes polynomial under these operations, an ordinary search on the same list already reaches the witness. This is a restriction on one kind of score. It does not rule out an inverse-polynomial signed advantage from a different statistic of the readings.

## Mixing before the observation

Use the same proper ternary formula $H$, solution $X$, $N$ occurrences, incidence rows $`R_i(b)`$ for bit $b$, and signs $`s_i`$ whose products at each name encode the uniform challenge $P$. For each name $j$ and bit $b$ use an arbitrary square complex matrix $`T_{jb}`$ on its occurrences with determinant of modulus one. Write $`T_b`$ for their direct sum, in occurrence order. Before drawing $P$ fix these matrices and a set $J$ of names. Now form
```math
     D=\det(T_0 R(0)+\mathrm{diag}(s)T_1 R(1)).
```
In the sign expansion, an occurrence vector $a$ chooses individual rows from these two lists. Call it coherent on a name if it always chooses the same bit there. At a fully coherent choice the mixing within a name multiplies the old determinant by a unit scalar. Thus the conditional mean given $P$ is the target character multiplied by one fixed complex number of modulus one.

We can average the result over sign changes preserving all the products on $J$, leaving the other signs fixed. This simply discards every coefficient whose vector is incoherent on some name in $J$. Allow even a general coefficient multiplier depending on the selection bits on $J$. Require modulus one at the restriction of $X$ and denote the resulting function by $`D'`$. The averaged score is one example. No efficient implementation of an arbitrary multiplier is assumed.

For the bound only, pin $J$ to its values at $X$ and close by repeatedly satisfying unit clauses. All forced values agree with $X$. Keep every original clause for the count, including those with a pinned passing literal. Let $`n_r`$ count clauses with $r$ remaining sites, and put $`L=n_1+2n_2+3n_3`$. For $`L\gt0`$ we have
```math
                         \mathbb E |D'|^2\ge 2^{n_3+1}.             \qquad (1)
```
The mean here includes the uniform row. In particular this gives the original $`2^{m+1}`$ bound on the unfiltered incidence construction, with no restriction that the mixing be by permutations or scalars only.

If $`|J|=O(\log N)`$ and the mean square is polynomial then $`n_3=O(\log N)`$. Branch on $J$, propagate units and keep only branches meeting that last bound. One of them contains $X$. For every still untouched triple choose a literal to require true. The rest is 2-SAT. This is a polynomial search with the stated bounds, including direct verification when propagation leaves no variables. The algorithm needs $J$ but never uses its true values as input.

## Volume after the pins

By orthogonality on the independent signs, retain in the squared norm just the terms agreeing with $X$ on all the pinned or forced names. Their multipliers have modulus one. Undo the mixing on those names, which again changes each magnitude by a factor one. Contract their selected rows in each local determinant. They are independent because the genuine local choices give a basis. We obtain two candidate rows per unassigned occurrence. Their ambient space has dimension $L$. In a clause with $r$ such occurrences, a minor of $r$ candidates has absolute value equal to that of its extension by the contracted rows. To choose coordinates, use a full local basis including those rows, of determinant $`\pm1`$, and drop their coordinates. Mixing the remaining rows commutes with this projection.

Before mixing, stack all these candidate rows in a matrix $V$, omitting zero-dimensional blocks. For positive variables $`z_i`$ on unassigned sites write $`Z=\mathrm{diag}(z)`$. Let $T$ be the remaining direct sum, now over both bit choices. As in the [single determinant bound](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md#why-linear-normalization-loses), the retained squared norm is the coefficient of the product of the $L$ variables in
```math
     p(z)=\det(V^* A V),\qquad
     A=T^* \begin{pmatrix} Z & 0\\ 0 & Z \end{pmatrix}T,\qquad
     (\det A)^{1/2}=\prod_i z_i .
```
Both bit lists use the same order of sites. The coefficient identity follows by Cauchy–Binet, since a choice of one row per site has just that squared minor as weight. The polynomial is homogeneous of degree $L$, has degree at most two in each variable, has nonnegative coefficients and is nonzero when each variable has positive real part. Indeed $`TV`$ has full column rank.

To bound the capacity, give the individual rows before mixing positive weights $`d_e`$, used on squared minors. Write $`D_0=\mathrm{diag}(d)`$, $`W=D_0^{1/2}V`$ and $`G=W^*W`$. A basis of rows drawn with probabilities proportional to its squared absolute minor has probability $`(WG^{-1}W^*)_{ee}`$ of containing row $e$. This follows by multiplying its weight by an indeterminate and comparing the linear coefficients via Cauchy–Binet and the rank-one determinant formula.

Use the following weights for $`t\ge1`$.

* At three remaining sites, take all weights one. The complete graph on four vertices gives local determinant 16 and inclusion probabilities $`1/2`$.
* At two, contract the one selected edge of that graph and delete its alternative. The alternative shared an endpoint with it. This leaves a triangle with one double edge. Give both parallel edges weight $t$, the other two weight one. There are four bases using a parallel edge and the one basis of the other two edges. The local determinant is $`4t+1`$. The two kinds of individual inclusion probabilities are $`2t/(4t+1)`$ and $`(2t+1)/(4t+1)`$.
* At one, some pinned literal already passed, since a unit would otherwise have propagated. Both remaining alternatives give full bases. Take weight one on each, giving local determinant 2 and inclusion probabilities $`1/2`$.

Thus every inclusion probability differs from $`1/2`$ by at most $`1/(8t)`$. Within any block on which $T$ mixes rows, the matrix $`WG^{-1}W^*`$ is diagonal. Proper clauses use a name at most once, so the rows in such a block have distinct clause supports and $G$ is block diagonal on clauses.

Diagonalize $`D_0^{-1/2} A D_0^{-1/2}=U^* \Lambda U`$ by a unitary acting within the same blocks. The rows of $`UW`$ now have the same error bound on their inclusion probabilities $`p_e`$, by taking convex combinations of the diagonal entries. Apply weighted arithmetic-geometric mean to the squared-minor expansion, with probabilities normalized by $`\det G`$. This gives
```math
       \det(V^* A V)
       =\det(W^*U^*\Lambda UW)
       \ge \det G\,\prod_e \Lambda_{ee}^{p_e}.
```
For fixed $A$ the eigenvalues lie between $`\lambda_{\min}(A)/t`$ and $`\lambda_{\max}(A)`$. Consequently the product with exponents $`p_e-1/2`$ tends to one as $t$ grows. The half powers give $`(\det A/\det D_0)^{1/2}`$. Taking the limit gives
```math
   \frac{p(z)}{\prod_i z_i}\ge
        \lim_{t\to\infty}\frac{\det G}{\sqrt{\det D_0}}
           =16^{n_3} 4^{n_2} 2^{n_1}.
```
The limiting bound is pointwise for every positive $z$, so it also bounds the infimum. Applying [Gurvits, Theorem 2.4](https://arxiv.org/pdf/0711.3496#page=8) costs at most a factor $`2^{L-1}`$. This proves (1).

## What conditioning on the actual row changes

Conditioning on $P$ can combine coefficients of opposite sign. For the unfiltered score write $`a_\gamma`$ for the sign coefficient at occurrence mask $`\gamma`$ and $`Ew`$ for repeating each bit of $w$ at all its occurrences. For one fixed representative $c$ of each coset modulo the image of $E$, orthogonality on the remaining independent signs gives
```math
      \mathbb E[|D|^2\mid P]
       =\sum_c \left|\sum_w a_{c+Ew}(-1)^{P\cdot w}\right|^2.
```
In fact two signs are orthogonal on this conditional space unless their masks differ by a repeated word. Their product in that case is the corresponding character of $P$.

On the [connected obstruction](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md#when-arbitrary-postprocessing-of-these-numbers-loses) keep the stated deterministic orders and unscaled incidence rows. Let $k$ count the two-occurrence names $`x_i`$ whose challenge bit is zero. On each such name the two occurrence signs agree. The indicated sign on $`y_i`$ matches them with independent probability one half. Consequently
```math
       \Pr[D\ne0\mid P]\le 2^{-k},
       \qquad \mathbb E[|D|^2\mid P]\ge 2^k.
```
The second inequality is Cauchy–Schwarz using the conditional mean of modulus one. For a uniform measured row, $k$ is binomial on the number of blocks with parameter one half. This conditional bound uses the local kernels and makes no assertion for arbitrary mixing.

The [integer check](../experiments/conditioning_the_sign_split_before_taking_a_determinant.py) groups the seven-clause test into 694 singleton and 111 double cosets among the nonzero coefficients. The eight conditional mean squares range from 814 to 1018. On the nine-clause input with zero pins they range from 3860 to 7312 over all sixteen rows. The latter input supplied the first 4,614,860-clause [signed comparison](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md#direct-numerical-and-signed-checks). The computation here enumerates coefficients on the old input. It does not repeat the physical integration. A separate two-clause arithmetic check uses actual shears on both choices at two shared names, keeps a particular satisfying word and verifies (1) for all sixteen pin sets.

A small number of parity tests distributed over **all** occurrences can impose a restriction with no cylinder of the form used in (1). This argument does not price those filters or settle the signed gap on the true pair.
