# Optimal phases for two overlapping signed-row queries

At the registered microscopic strength, fix the private output of two consecutive loose clauses and pin their two outer raw sites. Call the remaining raw bits left, middle and right. A query on the first signed row reads the left and middle switch bits; a query on the second reads the middle and right. On each conditional table the minimum mean Fourier-mask query cost over every purification has a real optimizer. If any of the three conditional fields vanishes, use the positive square-root amplitude. If all three fields are nonzero, translate the preferred raw word to 111 and reverse the sign at 010 alone. The result concerns the mean cover on this conditional packet. [Native table and phase tests](../experiments/check_optimal_phases_of_two_overlapping_queries.py)

## Fourier cost and a certificate

In bit order left, middle, right, the exact minimum row cover of a Fourier mask is
```math
 c(a,b,d)=a+d+b(1-a)(1-d).
```
With the Walsh transform normalized to be unitary, the cost matrix has entries $`K_{xy}/8`$ where $`K_{xy}=k_{x\oplus y}`$ and $k=(9,-3,-1,-1,-3,1,-1,-1)$ in increasing binary index. Write $`h_x`$ for the positive amplitude magnitude and $`H=\sum h_x^2`$. Each amplitude can use an arbitrary unit vector as its direction: its inner products form a positive semidefinite correlation matrix. The objective is the sum of those inner products against $`h_xh_y K_{xy}/(8H)`$. A scalar phase is included by using a one-dimensional complex space.

For a proposed real sign pattern $s$, define $`A_{xy}=s_xh_xK_{xy}s_yh_y`$ and $`L=A-\mathop{\mathrm{diag}}\nolimits(A\mathbf1)`$. If $`L\succeq0`$, the proposed sign pattern is globally optimal. In its sign coordinates the excess cost of any correlation matrix $G$ is exactly $`\mathop{\mathrm{tr}}\nolimits(LG)/(8H)`$. Conversely, if $`v^\top L v<0`$, scalar phases $`\exp(i\epsilon v_x)`$ in the sign coordinates improve the cost for sufficiently small positive $`\epsilon`$. The linear term vanishes and the quadratic coefficient is $`v^\top L v/(8H)`$. This gives an exact test against all ancillary dimensions using the same real matrix. A positive definite grounded cofactor forces all optimal directions to agree in sign coordinates.

## The native case

With fixed private bits, each occurrence supplies an integer field of size 0, 1 or 2. Both signs of the common middle occurrence are allowed, so after a bit translation the three ratios between preferred and disfavored amplitude magnitudes are $`r_j=2^{128|e_j|}`$, with $`|e_j|\le4`$. The magnitudes are proportional to $`\prod_j r_j^{x_j}`$. Translating the preferred bits leaves the Fourier-mask cost unchanged. The checker reads both original printers, both anchor values, and aligned and opposed middle occurrences on a literal joined source. [Private conditional fields](../experiments/microscopic_output_from_signed_row_queries.py)

If one magnitude ratio equals one, condition on that raw bit in the standard basis. Dropping its query-mask bit weakly decreases every mask cost. Parseval's identity on the dropped bit turns the resulting energy into the average of the costs of its two fixed raw slices. Both slices have the same prescribed magnitudes. Repeating a best slice along that raw bit attains the smaller problem's optimum in the full problem. If the middle bit was dropped, the remaining cost is the sum of two single-bit costs. Each is minimized by aligning directions across that bit. If an end was dropped, the cost is the indicator that either remaining mask bit is set. It is minimized by maximizing the squared norm of the zero-mode sum, which occurs when every direction agrees. These arguments apply at arbitrary magnitudes of the other two fields.

If all ratios are at least 20, let $r=111$ denote the heaviest word. In the Dirichlet form of $L$ the edge weights are $`-A_{xy}`$. Reversing the sign at 010 makes every edge to $r$ positive, of weight at least $`h_xh_r`$. Ground any test vector at $r$. The other edges have absolute weight at most $`3h_xh_y`$. Using $`|v_x-v_y|^2\le2(|v_x|^2+|v_y|^2)`$, their combined negative terms are bounded in magnitude by
```math
 \sum_{x\ne r}h_x h_r |v_x|^2\,6\left[(1+1/20)^3-1\right].
```
The factor is strictly below one. This certifies a positive grounded cofactor, and hence the unique optimizing directions up to a common unit vector. The registered strength exceeds 20 in every nonzero field. For all 125 integer field triples in the enclosing cube, the checker also verifies the grounded matrix directly by exact Schur elimination.

With any number of independent copies of these conditional packets, an additive mean cover has optimum equal to the sum of the packet optima. Each marginal Gram matrix has the required diagonal (after normalization), so summing the one-packet dual bounds applies even to entangled purifications. The tensor product of the signed optimizers attains the bound. Arbitrary conditioning or a mask cost that crosses the packet boundary would require separate estimates.

## A continuous-field distinction

Set each magnitude ratio to 36/5, so $`h_x=36^{|x|}5^{3-|x|}`$. For equal ratios $`r\ge 3`$, anchor the sign at 111 and fix the sign at 010 either way. Giving the other six sites positive signs minimizes the real energy. Indeed, flipping any subset of the six loses root-edge reward at least $`h_{x}`$ $`h_{111}`$ per flipped $`x`$ (up to a common factor). The only potentially favorable crossing terms are its xor-5 partner, of magnitude at most $`h_{x}`$ $`h_{111}/r`$, and its edge to 010, of magnitude at most $`3h_{x}`$ $`h_{111}/r^{2}`$. Their sum is smaller. The choice at 010 now depends on the sign of $`r^{3}-7r^{2}-2r-1`$, the sum of its off-diagonal row entries after division by its height and the common height scale. At 36/5 this sum is negative. The all-positive signing is therefore the real minimum, also checked independently against all 128 real choices modulo common sign. Give words 010 and 111 the unit phases $(1+i t)/(1-i t)$ with $t=-1/16$ and $t=1/1024$, respectively. Keep every other phase equal to one. The normalized mean cover decreases by exactly
```math
 \frac{113037198390}{621214956905481529}.
```
Thus even on this two-row geometry the relative magnitudes govern whether real sign choices suffice.

## Three consecutive loose rows

On three consecutive loose ternary rows with arbitrary pins leaving at most four raw sites free, a real sign pattern also attains the minimum over all purifications, for every native conditional field. The outer rows each have two private raw sites and one shared site. The middle row has one private raw site and the two shared sites. Single occurrences have field magnitude at most two and shared sites have combined magnitude at most four. The tied-bit reduction above deletes zero fields exactly. Complements remove signs. This leaves 488 configurations up to permutations of the private outer sites and reversal of the path, including 294 of dimension four. The constant table with no sites left has zero cost.

For each remaining table, enumerate its Fourier-mask costs by taking the cheapest of the eight subsets of the three rows that covers the mask. Starting at the heaviest raw word, assign a candidate sign when its field from already assigned words strictly dominates the sum of the absolute unassigned interactions. The exact grounded-cofactor test independently proves global optimality of each candidate against vector amplitudes. It gives 5,544 strictly positive Schur pivots, with 252 configurations requiring a sign change. This is a finite result on the specified conditional tables. [Complete three-row certificates](../experiments/check_real_phase_certificates_on_three_query_rows.py)
