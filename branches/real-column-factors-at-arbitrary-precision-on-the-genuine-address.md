# Real column factors at arbitrary precision on the genuine address

December 17, 2026. BIAS, family 947, r1876. Working proof.

**Under a joint squared size budget we can remove the rationality and height hypotheses** in [the genuine separation test](charging-a-genuine-separation-without-bounding-the-clause-multipliers.md) at `77fd0ba87` and in the [simultaneous address feasibility test](positive-address-tests-larger-than-the-old-input.md) at `b3000c0ce`. This includes arbitrary real positive semidefinite factors of unbounded norm, with the earlier allowance for arbitrary real signed clause multipliers. The feasibility statement is exact even for systems with no strict interior. We get a modest increase in the size allowance as well.

The earlier deletion estimate charged the logarithm of the determinant and could not by itself do this. For instance a single scalar column function growing geometrically in the column index can force deletion at every step. Instead we use **one scaling shared across all rows making a claim**, before testing the selected slots. The row and column multipliers of the scaling need no quantitative bound.

## Statements

Keep the notation and choices of the cited tests. In the first use one switched component, $`N=3k^4`$ edges, $`B=\lfloor n/(16N)\rfloor`$ slots per edge and the separate prescribed bits $u$. In the second use $`q=k^2`$ components and $`B=\lfloor n/(16Nq)\rfloor`$. In either case $`n=\lfloor 2^k/k^3\rfloor`$, $`d=\lfloor k^2/128\rfloor`$, $`t=\lfloor d/100\rfloor`$. The new large block budget is
```math
                   \sum_i D_i^2 \le B^3/k^4.                       \qquad (1)
```
Count every block, including scalar ones, in (1). This drops the additional collection of small blocks in the earlier results. All entries may be real. As before these are joint column factors. The bound applies to all row choices sharing that collection, including choices made after reading the entire signed input.

1. For correction bound $`h\le3`$ the genuine separation bound in (2) of `77fd0ba87` holds, now without the final exponential error. For any bounded address score in the same fraction sense its matched bound (4) also holds, including for the **absolute value of the signed excess**. One may fix both the law and the certificate separately for each input row subject to the stated ranks.
2. The existence of a mass-one signed law giving exact zero to the prescribed products and positive semidefinite averages to all blocks, (1) of `b3000c0ce`, holds with the same probability, simultaneously over every proposed answer and even after ruling out half the active components. We do not require closedness of a linear image of a positive semidefinite cone.

## A positive table equal to clause charges

Use one placement variable $`\rho=(\sigma,b)`$ at a time, choosing slots and edge signs. For a set of rows $S$ consider a strictly positive table $`F_\rho(Y)`$ with real positive semidefinite factors of the allowed sizes on these rows. Increasing (1) by a constant factor is harmless. Its column domain is the slot array, except possibly a common deletion of fraction $`2^{-\Omega(n)}`$. Suppose
```math
       \left| F_\rho(Y)+\sum_j V_{\rho j}(Y) K_{\rho j}(Y)\right|
                  \le 2^{-\Omega(n)} F_\rho(Y).                    \qquad (2)
```
Each $V$ is a local violation as in the cited tests. The row space of each $`K_j`$ has dimension $`2^{O(k^2)}`$ or less. Allow also the selected polynomial factors of the feasibility test. More explicitly, the products needing zero are $`V_{\rho j} f(X)`$ times common functions, with $`\deg f\le d`$, $`X=Y_\sigma\oplus b`$, and arbitrary row coefficients. The common functions total at most $`2^{O(k^2)}`$. We will show that $S$ has relative size $`O(1/k)`$.

Scale the rectangle to have every row and column mean one by positive row factors and positive column factors. Use [Idel, Theorem 3.1](https://arxiv.org/pdf/1609.06349#page=5) with target row sums equal to the number of columns and column sums equal to the number of rows. The rectangle of ones is the required witness of the same support. We can assume $S$ nonempty. Scale each multiplier in (2) by the same factors. The row space dimension bounds persist. Extend by zero to any missing columns, also on the common functions. Write $p$ for the retained column fraction, so the new means over all columns are $p$ on each row.

Write the scaled table as $`\sum_i\mathrm{tr}(A_{\rho i}Q_i(Y))`$. Compress each block to the range of the mean row factor over $S$. Indeed the kernel of that mean is killed by every row factor, by positivity. The compression preserves all trace products. Whiten the row mean on its range and use the opposite congruence on the columns. Omit empty blocks. Thus
```math
        \mathbb E_{\rho\in S} A_{\rho i}=I,\quad
        \mathbb E_{\rho\in S}\mathrm{tr}(A_{\rho i})=D_i,\qquad
        \sum_i\mathrm{tr}(Q_i(Y))\le1.                             \qquad (3)
```
The sizes here may have decreased. The last inequality is equality on the retained columns. The column trace is bounded only **after** compression, and the bound holds on the sum.

## Exact cancellation with an absolute error bound

Use the [exact projection](positive-address-tests-larger-than-the-old-input.md#normalization-and-the-exact-projection) on the scaled common functions and the entries of the scaled column blocks. There is no leverage deletion. Use the full slot array, with the zero extensions already specified. Call the uncorrected law $`W_0`$. Its density is $`2^N\mu(Y_\sigma\oplus b)`$, with sup norm $`2^{O(k^2\log k)}`$. The [projection count and annihilation](exact-positivity-on-common-matrix-tests-of-the-address.md#one-exact-projection-for-all-the-leaves) give a functional $W$ with the following properties except on a $`2^{-\Omega(k^3)}`$ fraction of all placements.

* All the clause terms integrate to zero. In fact each common function or matrix entry times a function $`G(X)`$ integrates to zero whenever $`\mu(Gf)=0`$ through $`\deg f\le d`$.
* The absolute variation of $`W-W_0`$ is at most $`B^{-d/4}2^{O(k^2\log k)}`$. This uses no lower bound on any singular value. We do not divide by the mass of $W$.
* Its density is bounded pointwise by $`2^{O(k^5)}`$. Use the formula for the point weights in [the matched estimate](charging-a-genuine-separation-without-bounding-the-clause-multipliers.md#matched-subtraction-on-the-same-old-clauses), with the character sum bounded by $`B^{N/2}`$ from the unit coefficient norm.

The small-shore functional kills individual violations times any polynomial through degree $`4d`$, hence also the products needed for the first assertion. The rank calculation uses common data after the scaling has been fixed. Take the exceptional fractions over **all** placements, even though the scaling used only $S$. No independence of the row factors is needed.

Applying $W$ to the scaled (2) forces $`|W(F_\rho)|=o(1)`$ by the third assertion and row mean $p$. In the rest of the proof we show this is impossible on most of a large $S$.

## Large blocks

Let $`\alpha_i=\mathbb E_Y\mathrm{tr}(Q_i)`$ and let $`a_i=\alpha_i+1/r`$ for $r$ large blocks, skipping this section if there are none. We have $`\sum_i a_i\le2`$. In particular $`\log(rD_i)=O(k)`$.

For a real entry $u$ of $`Q_i`$, put $`m_u=\mathbb E|u|`$. We have $`|u|\le1`$ and $`\sum_u m_u^2\le\alpha_i^2`$ by the positive semidefinite entry inequality and Cauchy–Schwarz. The [level estimate](exact-positivity-on-common-matrix-tests-of-the-address.md#how-many-masks-can-carry-a-large-coefficient) with exponent $`k+1`$ bounds its squared level $j$ mass by $`k^j m_u^{2k/(k+1)}`$. Indeed its norm of exponent $`(k+1)/k`$ is at most $`m_u^{k/(k+1)}`$. Sum by concavity over the $`D_i^2`$ entries. With hats for Fourier coefficients this gives
```math
             \sum_{|T|=j}\|\widehat Q_i(T)\|_F^2
           \le k^j D_i^{2/(k+1)} a_i^{2k/(k+1)}
           \le O(1) k^j a_i^2 .
```
The last constant uses $`a_i\ge1/r`$. Apply the [edge sign average](positive-address-tests-larger-than-the-old-input.md#the-large-blocks). Nonempty cuts have at least three edges, so
```math
       \mathbb E_{\rho}\|W_0(Q_i)-\mathbb E_Y Q_i\|_F^2
                   \le O((k/B)^3)a_i^2 .
```
Except on an $`O((k/B)^3\sum_iD_i^2)=O(1/k)`$ fraction, every error is at most $`a_i/(128D_i)`$, simultaneously. The absolute variation bound and (3) let us replace $`W_0`$ by $W$ at cost at most another $`a_i/(128D_i)`$. Thus the total possible loss on the large blocks outside this exception is at most
```math
                      \sum_i\frac{a_i}{64D_i}\mathrm{tr}(A_{\rho i}).
```
Its mean over $S$ is at most $`1/32`$. The error probability and the last mean use different sampling spaces.


Outside the exception the signed value of the scaled row is therefore at least $p$ minus this loss. If $S$ had size larger than four times the exceptional count, at least one row outside the exception would have loss at most $`1/4`$. This contradicts (2), proving the claim.

The sum in (1) matters. The earlier argument for many smaller blocks only needed to prove positivity or a negligible negative part. At a leaf that has mass zero on the selected slots it can lose the entire ordinary mean. Such an argument alone would not supply the positive lower bound used here.

## Exact feasibility without a strict interior

At a specified proposal consider the cone $C$ of functions of the full slot array consisting of arbitrary linear combinations of the required zero tests, plus sums of traces of the common blocks against positive semidefinite matrices. All data are finite. A feasible signed functional is exactly a linear functional taking one to one and nonnegative on $C$, by the two signs of the linear terms and the rank-one matrix tests.

If none exists, then $`-1\in\overline C`$. Indeed otherwise a strict separating functional at $`-1`$ is nonnegative on the cone by scaling and strictly negative at $`-1`$, so it can be normalized. Thus for each bad placement we can choose a member of $C$ within $`2^{-n}`$ of $`-1`$ on **every** column. Move the constant to the other side and take $F$ equal to one plus the sum of positive terms. It is strictly positive and the residual obeys (2). The approximation is chosen *before* the scaling. Large scaling factors do not invalidate it because $`F\ge1`$ before the scaling and the resulting row mean is one.

We use neither strong duality nor closedness of the cone sum. For example the matrices
```math
                    \begin{pmatrix} x & 1\\ 1&0\end{pmatrix}
```
are always infeasible for positivity despite becoming feasible at $`x=1/e`$ when $`e\gt0`$ is added at bottom right. In the argument here weak infeasibility would still produce the approximate members used in (2).

This proves the $`O(1/k)`$ bound for one component's failure. The rest of the [simultaneous proof](positive-address-tests-larger-than-the-old-input.md#the-small-blocks-and-the-loss-of-components) is unchanged. For fixed common data, feasibility on a component's columns depends only on its own placement. A union bound after independent component failures gives one list working with failure $`2^{-\Omega(k^2)}`$ over the printer data and the test coins, including simultaneous coverage of every measured answer.

## Applying the bound to the genuine scores

Use the columns of [the direct identity](charging-a-genuine-separation-without-bounding-the-clause-multipliers.md#the-identity-and-costs). For the physical probability there is a strengthening of the simultaneous late choice. **At each fixed $Y$** the separation averaged over surviving $z$ is at most $`b_* = 1/2+C_h\sqrt{k}/m`$ for every individual cut. In the [local probability argument](charging-a-genuine-separation-without-bounding-the-clause-multipliers.md#local-probabilities-before-choosing-the-late-data), include the actual point tables for these early taps. On each support, as $Y$ varies, each early bit as a function of $z$ changes only by a sign in character notation. Thus only constantly many more tables are needed, independent of the late coefficients. The same interpolation argument applies. This observation does not give one fixed cut chosen knowing $z$ that fails at $z$.

Take the rows claiming $`\beta_\rho\gt b_*`$. In (2) use the positive surplus averaged over $z$, plus $`\beta_\rho-\overline P_\rho`$. The latter is strictly positive and has a representation by at most $`O_h(1+n^{h-1}\mathrm{poly}(k))`$ scalar factors for $`h\ge1`$, and just one for $`h=0`$.

To see the count, a correction with no tapped position differing between the two words cancels. Otherwise reserve one of its positions for such a difference. All positions depending on $Y$ agree on both words, and their signs are fixed functions of $z$ times fixed signs of $Y$. There are at most $`h-1`$ of these in the support. For each subset of these positions and each of the constantly many sign patterns of $Y$ on them, use a common indicator as column factor. For a fixed cut its averaged separation depends only on that pattern. Use as row coefficient the corresponding gap from $`\beta_\rho`$, times its probability in the law, summed over cuts with these same positions. Ignore empty patterns. All coefficients are nonnegative by the pointwise bound. There are at most $`n\,\mathrm{poly}(k)`$ physical positions, so for $`h\le3`$ the extra cost is $`o(B^3/k^4)`$. The same reasoning permits any correction with at most two varying early taps whenever it sees a difference. The equation is exact, and the clause coefficients are the averages used before. Apply (2).

For the matched comparison allow all bounded scores as in [the matched subtraction](charging-a-genuine-separation-without-bounding-the-clause-multipliers.md#matched-subtraction-on-the-same-old-clauses). Suppose the claimed bound $`\beta_\rho`$ exceeds $`2^{-NB/8}`$ on a set of placements. For each such row delete every column with $`|\Delta|\gt2^{-NB/4}`$. The orthogonality estimate there limits the number per row to $`2^{26k+NB/2}`$. Take the union over at most $`(2B)^N`$ rows. The deleted fraction is $`2^{-\Omega(n)}`$ because $`NB=\Theta(n)`$ and $`N\log(2B)=o(n)`$. Take $F$ to be $`\beta_\rho`$ plus the positive surplus, costing one extra scalar. The residual in (2) is at most twice the absolute excess, hence at most $`2^{1-NB/8}F`$ on every retained entry. This gives (4) of `77fd0ba87` under (1).

[BalancingAnApproximateRefutation.lean](../lean/BalancingAnApproximateRefutation.lean) at `ee5b3a533` checks the cone closure step and the scaled residual bound, with Lean 4.19, trust zero and standard axioms. The scaling theorem, analytic bounds and transfer to the printed clauses are mathematical arguments above. There is no bound here on readers using the old clauses outside these tests.
