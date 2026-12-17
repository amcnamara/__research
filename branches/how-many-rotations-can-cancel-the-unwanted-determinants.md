# How many rotations can cancel the unwanted determinants?

December 17, 2026. BIAS, family 947, r1882. In the [occurrence determinant](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md), the unscaled conditional mean predicts the measured bit exactly. The second moment is large. Try cancelling the unwanted terms by adding shifted copies of **the same** determinant. One shift can touch every old occurrence.

On a connected proper family with $h$ blocks, the unconditional mean square is at least $`(1+c)^h/k`$ for $k$ shifts, with an absolute $`c\gt0`$. This holds even with [arbitrary complex mixing](what-remains-after-averaging-within-the-occurrences-of-a-measured-name.md) fixed for all copies. The proof uses a directed cycle on which the unwanted coefficients have enough mass. A cycle of length two can be insufficient.

This rules out polynomial second moment for this particular unbiased estimator using polynomially many copies. The bounded score needed for the [true versus substituted comparison](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) might come from nonlinear processing or from exploiting the clauses directly. This family itself admits a simple search.

## The observation

Use the signs $`s_i`$ at literal occurrences $i$, whose products by name give a uniform measured row $P$ in signs. They are independent fair signs before conditioning on $P$. With the same literal rows $`R_i(b)`$ and block matrices $`T_b`$ as in the mixing estimate, put
```math
 D(s)=\det(T_0 R(0)+\mathrm{diag}(s)T_1 R(1)),\qquad
 F(s)=\sum_{a=1}^k\beta_a D(z_a s).
```
Products inside the argument are coordinatewise. Each mixing block has determinant of modulus one. Each $`z_a`$ is nonzero in every coordinate and has product **one** on the occurrences of each name. All parameters are fixed before the row and sign split are sampled. The complex weights satisfy $`\sum_a\beta_a=1`$. Even nonunit magnitudes of the shifts are allowed.

For an occurrence selection $b$ let $`D_b`$ be the determinant of the selected rows. Then
```math
 \mathbb E|F|^2=\sum_b |D_b|^2 |g(b)|^2,\qquad
 g(b)=\sum_a\beta_a\prod_i z_{ai}^{b_i}.                         \qquad (1)
```
Indeed these are the orthogonal sign coefficients. The only selections surviving in the conditional mean on $P$ are those constant within each name. They all have $`g=1`$. Thus on a unique old formula the conditional mean is still the character of its solution times a fixed scalar of modulus one.

## A local mass that survives every tilt

Use private names $`x_i,y_i`$ in block $i$, for $`1\le i\le h`$. Use additional names $`z_1,\ldots,z_{h+1}`$ and $`u_1,\ldots,u_h`$, unrelated to the shifts. Force $`z_i,z_{i+1},u_i`$ to zero using the seven proper ternaries on them passing at zero. Add these three clauses per block.
```math
 (\neg x_i\lor y_i\lor z_i),\quad
 (x_i\lor\neg y_i\lor z_i),\quad
 (\neg x_i\lor\neg y_i\lor z_i).
```
This has the unique solution zero. Keep just the summands in (1) selecting the forced names at zero. Undo mixing on them. Their selected rows have the same effect on absolute minors as before mixing. The rows on the seven-clause parts now give a unit determinant. The other parts separate by block, including the selected rows for $`z_i`$ in the three displayed clauses.

Within one block order the six private occurrences by name and then by clause. The frequency of the six-bit selection $b$ is
```math
         w=(b_1-b_3,b_2-b_3,b_4-b_6,b_5-b_6).
```
Let $`A(w)`$ be the sum of local squared absolute minors at this frequency. We have $`A(0)=1`$ by uniqueness on the two private names. In (1) the shift product depends only on $w$ per block, by eliminating coordinates three and six. Thus the same notation $g$ denotes a sum of $k$ multiplicative characters on $`\mathbb Z^{4h}`$, allowing negative powers. We have
```math
 \mathbb E|F|^2\ge
 \sum_{\boldsymbol w}|g(\boldsymbol w)|^2\prod_{i=1}^h A_i(w_i).
                                                                    \qquad (2)
```

For each block and every real four-vector $`\lambda`$ we have
```math
                \sum_{w\ne0} A(w)\exp(\lambda\cdot w)\ge1.         \qquad (3)
```
To see this, multiply the bit-one rows for the first name by the exponentials of $`\lambda_1/2,\lambda_2/2,-(\lambda_1+\lambda_2)/2`$, and likewise for the second name. Each mixing determinant keeps its modulus. Apply the [volume estimate after pins](what-remains-after-averaging-within-the-occurrences-of-a-measured-name.md#volume-after-the-pins) on a single block with all guard names pinned. Its proof bounds precisely the mass agreeing with those pins. Six sites remain in three binary clauses, with no unit propagation. The lower bound is two, and the zero frequency accounts for one.

## Returning to zero

There is an absolute integer $`D_*`$ such that for each block one can list $`2\le d\le D_*`$ nonzero frequencies with repetitions, summing to zero, with empirical probabilities $q$ satisfying
```math
              L=\sum_{w:q(w)\gt0} q(w)\log\frac{A(w)}{q(w)}
                      \gt-\frac1{2d}.                              \qquad (4)
```
In particular all terms used have positive mass.

First consider the support of the sum in (3). Its convex hull contains zero, since strict separation would allow an exponential tilt tending to zero. Restrict to the minimal face containing zero. The infimum in (3) is unchanged, by sending a linear functional exposing that face to infinity in the direction suppressing all terms outside. Now zero lies in the relative interior. On the span of this face the sum attains its minimum $`C\ge1`$. Indeed a relative ball about zero lies in the convex hull, so in every unit direction some exponent has slope bounded below by a positive constant. At a minimizer $`\lambda`$ the probabilities
```math
                  p(w)=A(w)\exp(\lambda\cdot w)/C
```
on the face have mean zero by differentiation. For any probability $q$ on this support of mean zero,
```math
               L=\log C-\sum_{w:q(w)\gt0} q(w)\log(q(w)/p(w)).
```

For fixed $p$, approximate by a rational $q$ with the same support and mean. The polytope with these linear constraints and nonnegativity on the support has rational vertices. Write $p$ as a convex combination and round the weights to multiples of $`1/n`$ preserving their sum. Using a common denominator $b$ for the vertices gives denominator $`d=nb`$ and entry errors $`O_p(1/d)`$. All positive coordinates stay positive for sufficiently large $n$. The log loss is bounded above by $`\sum_w(q(w)-p(w))^2/p(w)`$ on the support, hence is less than $`1/(2d)`$ eventually.

For uniformity take the compact set of all mean-zero probabilities on $`\{-1,0,1\}^4\setminus\{0\}`$. For each rational mean-zero $q$ and denominator $d$, the conditions on $p$ that it be positive on the support of $q$ and that the log loss be strictly below $`1/(2d)`$ define a relatively open set. These sets cover by the preceding argument. A finite subcover gives $`D_*`$, since no denominator one can work. Listing $`d q(w)`$ copies of each frequency proves (4). This existence argument gives no small numerical value for $`D_*`$.

## Why a directed cycle suffices

In each block list the steps as $`w_a`$ and index a directed cycle of length $d$ by the positions before those steps. Let $`p_a`$ be the prefix sum of the steps completed before position $a$. Its difference across every forward arc is the indicated step, including at the last arc. Set
```math
     r_a=\sqrt{A(w_a)/q(w_a)}\exp(-L/2),\qquad
     C_i=I-\mathrm{diag}(r)S
```
where $S$ has unit entries from each position to the next. The product of the $`r_a`$ is one. Thus $`C_i`$ has rank $`d-1`$ by solving along the cycle.

Index rows and columns by tuples of cycle positions, of total number $`n=\prod_i d_i`$. Write $`p(u)`$ for the tuple of prefixes. The matrix
```math
                        B_{uv}=g(p(v)-p(u))
```
has rank at most $k$, since each character separates into a row and a column factor. Its diagonal is one. Take the entrywise product $M$ of $B$ and the tensor product of the matrices $`C_i`$. Each separated factor scales rows and columns, so $`\mathrm{rank}(M)\le k\prod_i(d_i-1)`$ and $`\mathrm{tr}(M)=n`$.

In a nonzero entry, each coordinate stays put or moves one step. Staying has mean square weight one. For a fixed nonzero step $w$ the sum of squared weights divided by the number of positions is $`e^{-L}A(w)`$ if that step occurs, zero otherwise. Summing over coordinates independently and applying (2) and (4) gives
```math
             \|M\|_F^2\le n\exp\left(\sum_i\frac1{2d_i}\right)
                                  \mathbb E|F|^2.
```
Projecting onto the image of $M$ and applying Cauchy–Schwarz for matrices gives $`n^2\le\mathrm{rank}(M)\|M\|_F^2`$. Consequently
```math
 \mathbb E|F|^2\ge
   \frac1k\prod_i\frac{d_i}{d_i-1}e^{-1/(2d_i)}
   \ge \frac1k\left(1+\frac1{2(D_*-1)}\right)^h.                  \qquad (5)
```
This proof also works for any explicit lists with $`L\ge0`$ by omitting the exponential losses entirely.

## Checks and limits

The [exact arithmetic](../experiments/filtering_the_occurrence_determinant_by_many_signed_shifts.py) tries both local orders of the private names in each clause and both three-cycles on each name. Of the 32 combinations, 16 have one opposite pair and 16 have two. Nonzero integer coefficients here have magnitude at least one, so (5) with no loss gives $`2^h/k`$ on these choices.

The last test changes basis. If $A$ is the list of true rows and $B$ the list of alternatives, the coefficients relative to the true determinant are principal minors of $`BA^{-1}`$, by multiplying on the right by $`A^{-1}`$. Keep the six private indices. Row operations on these indices within each name correspond to mixing the alternative rows. Column operations correspond to inverse mixing on the true rows. First undo the cyclic permutation of alternatives, a step omitted and then restored in the arithmetic check before commit. After sign normalization and integral shears, there are 20 nonzero frequencies besides zero, of total squared mass 41, and no opposite pair. Yet
```math
           (-1,-1,0,0),\quad(0,0,0,1),\quad(1,1,0,-1)
```
have masses $`2,4,1`$. The three steps return to zero and give at least $`(3/2)^h/k`$ using this mixing independently in each block.

[Lean](../lean/PricingAnOccurrencePhaseCycle.lean) checks the log loss bound on the common positive support and the final one-factor inequality. The face, compactness, determinant and rank arguments are mathematical proofs above. The test uses local coefficients of the old formula. It does not replace the [signed integration check](when-a-determinant-has-the-right-signed-mean-at-the-true-address.md#direct-numerical-and-signed-checks).

Using different mixing matrices for different summands can destroy the common multiplicative filter in (1). No lower bound for those combinations or for arbitrary true-pair readers follows here.
