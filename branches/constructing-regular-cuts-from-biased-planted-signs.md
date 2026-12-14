# Constructing a large regular cut from biased planted signs

A deterministic algorithm given the [bare regular graph](recovering-literal-fibers-from-the-regular-graph.md) constructs a physical word above its SAT cutoff with high probability over the following source experiment. The original clause scopes may be any sufficiently dense bounded-occurrence scaffold, with no expansion requirement. They can also be selected online. The planted word, minority probabilities and altered clauses are hidden from the algorithm. This adds construction on planted data to the [independent-sign NO filter](cycle-queries-and-a-global-test-for-the-mean-cut.md). The complete gap frontend can print other signs.

## Which sign distributions are covered

Fix $`w\in\{\pm1\}^n`$. Before each of $m$ draws, using all earlier draws if desired, select a proper three-site scope and a distribution $`p=(p_1,p_2,p_3)`$. Draw the minority port with these conditional probabilities and choose the signs so the evaluated literals at $w$ have this minority. Either orientation of their common sign is allowed. For the pair of ports $i,j$ in this clause write $`\theta_{ij}=1-2p_k`$, with $k$ the other port. Different clauses may supply different weights to the same pair. These are the conditional means of the *negated* planted pair signs. Their sum in each clause is one.

Suppose the realized predictable weights satisfy the following inequality for real numbers $`z_i`$, with $`\kappa>0`$:
```math
 \sum_{c,\,i\lt j\in c}\theta_{ij}(z_i-z_j)^2
 \ \ge\ \kappa\sum_{c,\,i\lt j\in c}(z_i-z_j)^2.
```
The ordinary pair graph can be disconnected. One sufficient local test is $`\sum_k p_k^2\le 1/2-s`$ on every row for fixed $`s>0`$. Indeed the two nonconstant eigenvalues of the weighted triangle Laplacian are $`1\pm\sqrt{1-3(1-2\sum p_k^2)}`$, by the trace and two-by-two principal minors. The ordinary triangle has both eigenvalues three. Thus $`\kappa=(1-\sqrt{1-6s})/3`$ works. This allows, for instance, $p=(3/5,1/5,1/5)$, with a negative weight on one pair. Uniform minority gives $`\kappa=1/3`$.

After all draws an adversary may replace the scopes and signs of at most $`\alpha m`$ clauses, keeping the same $n$ available sites and the final occurrence bound for the graph compiler. The statement below bounds the probability of failure *and* validity of the displayed Laplacian comparison; if the planting rule always satisfies that comparison it gives the corresponding unconditional probability bound.

## The source Gram program

For unit vectors $`v_i`$, let $`W(v)=\sum_{c,i\lt j}\epsilon_{ci}\epsilon_{cj}\langle v_i,v_j\rangle`$ on the final rows. On sign words $W=4V-m$. The [spectral fiber recovery](recovering-literal-fibers-from-the-regular-graph.md) obtains $W/m$ up to a harmless variable gauge and relabeling from the physical edges. Minimize it over positive semidefinite Grams with diagonal one, obtaining unit vectors within additive $`\xi`$ in normalized objective. This uses the usual polynomial-precision semidefinite program. Its feasible region contains a neighborhood of the identity in the affine space of fixed diagonals; required vector-factor precision is polynomial in input size and $`\log(1/\xi)`$.

Write $`W_0`$ for the rows before replacements and $`W_*(v)=-\sum\theta_{ij}w_iw_j\langle v_i,v_j\rangle`$. For fixed signs $x$ the differences $`W_0(x)-W_*(x)`$ are sums of centered conditional increments with range length four. This remains true when the just chosen scope and probabilities depend on earlier data. Conditional Hoeffding and a union bound imply
```math
   \max_{x\in\{\pm1\}^n}|W_0(x)-W_*(x)|\le \tau m
```
except with probability at most $`2^{n+1}\exp(-\tau^2m/8)`$. For example this is at most $`2\exp(-\tau^2m/16)`$ when $`n\log2\le \tau^2m/16`$.

The same bound with $`4\tau m`$ holds simultaneously for all unit-vector Grams. For the symmetric zero-diagonal discrepancy matrix $J$, the scalar quadratic bound extends to the whole box by independent rounding. Polarizing with $(x+y)/2,(x-y)/2$ bounds all sign bilinear forms by $`2\tau m`$. The real Grothendieck inequality, with constant less than two, bounds the vector bilinear forms. This applies to each realized discrepancy matrix even though its predictable comparison can depend on the history. [Alon and Naor](https://web.math.princeton.edu/~nalon/PDFS/cutnorm3.pdf)

The old word $w$ costs at most $`-m+4\alpha m`$ after replacements. At any unit Gram a single triple contributes $`(\|\sum_i\epsilon_{ci}v_i\|^2-3)/2\in[-3/2,3]`$, so restoring the old scopes and signs increases the Gram objective by at most $`9\alpha m/2`$. With $`u_i=w_i v_i`$, these comparisons yield
```math
 \frac{\kappa}{2}\sum_{c,\,i\lt j}\|u_i-u_j\|^2
 \le W_*(v)+m
 \le m b,\qquad b=17\alpha/2+\xi+4\tau .
```
The sum at left uses the original scopes. The first inequality applies the scalar Laplacian comparison coordinate by coordinate. Only the explicit final objective enters the algorithm.

A common standard Gaussian hyperplane rounds two planted-gauged vectors to different signs with probability $`\angle(u_i,u_j)/\pi\le\|u_i-u_j\|/2`$. An originally passing row that now fails has exactly two pairs whose relative signs differ from $w$. Summing these charges, applying Cauchy–Schwarz to $3m$ pairs and allowing all replaced rows to fail gives a deterministic output guarantee with arbitrarily chosen additive rounding tolerance $`\eta>0`$:
```math
               V_{\rm out}/m\le \alpha+\frac34\sqrt{\frac{2b}{3\kappa}}+\eta .
```
The next section supplies the deterministic rounding. With the right side strictly below $g/2$, extending this word constantly on its inferred literal rails gives a physical cut strictly above $`A-\Delta/2`$, directly checkable on the regular graph. This follows from $`f=A-\Delta V/(gm)`$. All constants can be fixed before taking input size large, first choosing the desired error budget and then the required large fixed occurrence and density bounds. Adversarial replacements can destroy perfect completeness on the planted experiment; the conclusion still concerns a verified cut and source loss. The statement gives no worst-case planting guarantee for arbitrary satisfiable inputs.

## A deterministic finite-precision hyperplane

For completeness the Gaussian rounding can be implemented by fixing its $`r\le n`$ real coordinates successively. Use rational direction vectors close enough to an optimal factor, regarding their unit normalizations as the SDP vectors and absorbing the small score change into $`\xi`$. The rounded signs depend only on the unnormalized rational directions. This avoids needing algebraic coordinates of arbitrary degree. Deterministic hyperplane derandomization by conditional expectations is established; the following direct fixed-arity construction suffices here. [Mahajan and Ramesh](https://doi.org/10.1137/S0097539796309326)

Use a discrete law on polynomially many rational points whose CDF is within $`\gamma`$ of the standard normal uniformly. Such points and rational masses can be computed by truncating to $`[-B,B]`$ with $`B=O(\sqrt{\log(2/\gamma)})`$, gridding at spacing $`O(\gamma)`$ and integrating the normal density to sufficient rational precision. For example the total error of the rectangle sums is bounded by the spacing times the integral of the absolute density derivative, plus the two tails and the rounded-weight errors. Use small enough constants for a final $`\gamma`$ bound.

For fixed other Gaussian coordinates the normalized actual NAE loss, as a function of the current scalar, has total variation at most three. Each of the three affine signs in a clause switches at most once. Taking expectation over remaining coordinates preserves the variation bound. Thus evaluating the next scalar under the discrete law changes the true conditional mean by at most $`3\gamma`$. For a direct justification, each one-dimensional step function here is a constant plus signed half-line indicators of total coefficient mass at most its variation. Open and closed half-lines both obey the CDF discrepancy bound since the reference law is continuous. A spike at a coincident threshold charges both jumps.

To score any fixed candidate coordinate, only pair sign moments under the remaining Gaussian are needed. Realize the two residual linear forms using at most two independent standard normals via their two-by-two Gram matrix, including zero-variance cases. Substituting the discrete law for each of these two normals changes a pair expectation by at most $`8\gamma`$: fixing the other scalar, the product of two signs has variation at most four. Since the sum of absolute pair coefficients of normalized NAE loss is at most $3/4$, the conditional objective error is at most $`6\gamma`$. Exact comparisons on this grid use rational numbers and square roots of bounded algebraic degree from a two-by-two Gram factor. In particular near-singular pairs need no lower bound on residual variance. The coefficients for this operation can be obtained solely from the recovered quadratic polynomial.

Select a grid coordinate of least computed conditional loss. The real conditional loss rises by at most $`3\gamma+12\gamma`$ from the preceding mean. Taking $`\gamma<\eta/(16n)`$ proves the stated additive rounding guarantee in polynomial time in $`n,1/\eta`$ and the input precision. The output raw score and physical cut are evaluated exactly.

The [finite control](../experiments/constructing_regular_cuts_from_biased_planted_signs.py) checks the triangle Laplacian criterion, conditional pair laws for an adaptive planting, a signed deterministic realization with a negative planted pair weight, and conditional hyperplane rounding.
