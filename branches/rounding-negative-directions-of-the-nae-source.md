# A direct word from the negative spectrum of the NAE source

The named-pair construction starts from a signed NAE instance with a perfect word on YES and at least $gm$ failed triples on NO. There is a deterministic polynomial-time word constructor when the normalized clause matrix has at most $`O(\log n)`$ negative eigenvalues beyond a fixed tolerance below the original gap. The number of large **positive** eigenvalues is unrestricted. One can also try sparse combinations in a supplied negative-mode basis, with a quantitative consequence for every word left on failure. The word score is checked on the original input.

Let $B$ have one row of three signed units per proper triple, and let $D$ be the diagonal of occurrence degrees $`d_i>0`$. Form
```math
 K=D^{-1/2}B^{\mathsf T}BD^{-1/2}-I,qquad
 v_i=\sqrt{d_i/(3m)}\,s_i .
```
The diagonal of $K$ is zero. Its eigenvalues lie in $`[-1,2]`$ by Cauchy–Schwarz on each row of $B$. For every word $s$, $`\|v\|=1`$ and $`s^{\mathsf T}B^{\mathsf T}Bs=m+8V(s)`$, since a signed triple has squared sum one when it passes and nine when it fails. It follows that $`V(s)/m=(2+3v^{\mathsf T}Kv)/8`$. The same formula gives the expected loss for independent signs with means in $`[-1,1]`$, using the corresponding $v$ in the box $`|v_i|\le\sqrt{d_i/(3m)}`$. Zero diagonal is important for this identity.

## Convex minimization at candidate coordinates

Decompose $`K=P-U^{\mathsf T}U-E`$, with $P$ its positive part, the rows of $U$ its eigenvectors below $`-\sigma`$ scaled by the square roots of the eigenvalue magnitudes, and $`0\preceq E\preceq\sigma I`$ its residual negative part. Write $k$ for the row count of $U$. For any $`z\in\mathbb R^k`$ minimize the convex quadratic
```math
       G_z(v)=v^{\mathsf T}Pv-2z^{\mathsf T}Uv+\|z\|^2
```
over the box to additive accuracy $`\varepsilon`$. On the whole box
```math
          G_z(v)-v^{\mathsf T}Kv=\|z-Uv\|^2+v^{\mathsf T}Ev\ge0.
```
Pin the independent spins from the returned box point successively to minimize conditional expected raw loss. This gives a word with no greater loss than the fractional mean. If some tried $z$ is within $`\delta`$ of $`Uv_*`$ for an optimum word, the best returned word has
```math
               V_{\rm out}/m\le V_*/m+3(\sigma+\delta^2+\varepsilon)/8 .
```
The same bound holds relative to any comparison word with the stated proximity. In particular, whenever $`3(\sigma+\delta^2+\varepsilon)/8\lt g`$, a perfect word of the required proximity suffices to cross the SAT threshold.

Use a $`\delta`$-net of the unit ball, since $`\|U\|\le1`$. A grid of spacing between $`\delta/(2\sqrt{k})`$ and $`\delta/\sqrt{k}`$ inside radius $`1+\delta`$ suffices. Disjoint grid cubes fit inside radius $`1+2\delta`$; the volume bound $`(2\pi e/k)^{k/2}`$ for the unit ball gives $`(C/\delta)^k`$ grid points at $`0<\delta<1`$. Generate prefixes within the radius recursively. The total node count is at most $(k+1)$ times the number of complete grid points, by zero padding each prefix. For fixed gap and $`k=O(\log n)`$ the algorithm is polynomial. The zero-dimensional case needs just $z=0$. If $k$ is large, one can try any polynomial list of coordinate subspaces. For instance all subsets of at most a fixed $s$ coordinates are affordable. Extra squared error $`\tau`$ suffices when the ignored coordinates of $`Uv_*`$ have squared norm at most $`\tau`$, by orthogonality. On failure, for every perfect word each tested projection misses more energy than the slack permits (with strict slack chosen for the trial).

The bounds are stable with numerical slack. Equivalently work with rational factorizations $`P=A^{\mathsf T}A`$, $U$, and a checkable residual $`-\sigma'I\preceq K-P+U^{\mathsf T}U\preceq\eta I`$. These inequalities give total score error $`\sigma'+\eta+\delta^2+\varepsilon`$ before multiplication by $3/8$. Rational box and spectral approximations to polynomial bit precision suffice with fixed spare slack. One may threshold at any point in a fixed tolerance interval just above $`\sigma`$, avoiding all eigenvalues by inverse-polynomial distance by subdividing the interval into more than $2n$ bins. The number of retained directions does not exceed that below $`-\sigma`$. Polynomial-precision symmetric eigensolving and convex box minimization then suffice. Alternatively $`G_z`$ has bounded gradient on the box since $`\|P\|\le2`$; projected gradient descent supplies the requested additive objective accuracy without an exact optimizer.

## What the criterion can see

For a regular linear triple system of degree $d$, $`\mathop{\mathrm{tr}}\nolimits K^2=2n/d`$, since the six directed off-diagonal entries per row are distinct and have magnitude $1/d$. This bounds $k$ by $`2n/(d\sigma^2)`$, which alone need not be logarithmic. On $2r$ sites split into two equal parts, print all positive triples meeting both parts. This perfect NAE source has normalized eigenvalues $`2,-2/3,-2/[3(r-1)]`$, with the last of multiplicity $2r-2$. Each site has degree $3r(r-1)/2$, each within-part pair has multiplicity $r$, and each cross pair has multiplicity $2(r-1)$. The part-difference sign is recovered by the sole large negative mode for fixed positive $`\sigma<2/3`$ and sufficiently large $r$. Arbitrary site sign switches preserve the spectrum and transform the witness. This is a control with growing degree. On the bounded-degree reduction one can run the same check without any such multiplicity assumption.

A passing word on the source decides the sign of the [compiled thermal pair](one-distant-spin-pair-for-sat.md) without estimating its partition functions. On a promised input meeting the full net bound, failure to return a passing word certifies NO. A solution for the unrestricted source would require handling its remaining negative directions or another verified way to produce the original word. This is a minimum-loss argument; approximate Ising sampling under a two-sided spectral condition is a separate known result. [Koehler, Lee and Risteski](https://proceedings.mlr.press/v178/koehler22a.html) · [Existing tractable-objective fits](signed-source-fit.md) · [Exact checks](../experiments/rounding_negative_directions_of_the_nae_source.py)

## Global rounding with independently solvable blocks

Partition the variables into blocks, let $L$ equal the block diagonal of $K$, and apply the negative-spectrum decomposition to $R=K-L$. Its norm is at most four. The new net radius can be two. Arbitrarily many negative eigenvalues of the internal matrices are now allowed. In each block optimize over distributions of its sign words, keeping its vector mean $`v_b`$ and its expected **true** internal quadratic score $`h_b`$. For independent block draws, the exact mean objective is
```math
                   \sum_b h_b+v^{\mathsf T}Rv .
```
There is no missing variance term because the entire diagonal block of $R$ vanishes. At candidate $z$ minimize the convex objective $`\sum_b h_b+G_z(v)`$ on the product of local moment polytopes, now using $P,U,E$ for $R$. Point masses at the optimum word are feasible. The same comparison gives additive error $`3(\sigma+\delta^2+\varepsilon)m/8`$. Once the distributions are available, pin one block word at a time by conditional expectation. Its external cost is linear in that block's signs after averaging all remaining blocks. This produces an actual global word at the guaranteed score.

There are explicit polynomial implementations for two types of local blocks, which can be mixed.
* For blocks of logarithmic size list every local word and use its probability directly as a convex variable.
* In a block of any size, if one sign gauge makes all off-diagonal internal interactions nonpositive, write the gauged means as $`u_i\in[-1,1]`$ in unscaled sign coordinates. Among all joint distributions with these means, one common uniform threshold realizes $`\mathbb E[s_i s_j]=1-|u_i-u_j|`$ in the gauged coordinates for **every** pair. Indeed $`\Pr[s_i\ne s_j]\ge|u_i-u_j|/2`$ by their two marginals; thresholding achieves equality. All internal coefficients have the sign favoring equality, so this simultaneously minimizes $`h_b`$ at those means. The resulting function is convex piecewise linear. Absolute differences have a linear epigraph and the threshold law has at most $`|b|+1`$ atoms. The gauge condition is checkable by signed graph traversal.

The second implementation also permits a supplied set of $`O(\log n)`$ deleted sites per block after whose removal the sign gauge exists. Enumerate the pinned configurations inside that block. Use a mixture with probabilities $`p_j`$, unnormalized residual mean coordinates $`w_{ij}`$ bounded by $`p_j`$ in absolute value, and sum the contributions from each configuration. Interactions with a pinned sign give linear terms. The internal threshold term for a residual pair is now $`p_j-|w_{ij}-w_{kj}|`$ in gauged sign coordinates. This is the perspective of the normalized threshold law, with value zero at $`p_j=0`$. Thus the minimum local energy for the mixture has a polynomial convex epigraph and polynomially many recoverable atoms. The pin counts are per block, and choosing their values independently across all blocks is handled by the convex optimization. The spectrum and net requirement apply only to the remaining cross-block matrix.

For a connected bounded-occurrence control, take $`r\ge3`$ blocks of two sites $`a_i,b_i`$, cyclically indexed. Print $`\mathop{\mathrm{NAE}}\nolimits(a_i,b_i,a_{i+1})`$ and $`\mathop{\mathrm{NAE}}\nolimits(a_i,b_i,\neg a_{i+1})`$ for each $i$. Every raw clause crosses the partition. Its combined cost on the two tests is exactly $`[a_i=b_i]`$. In the normalized matrix the cross-block interactions cancel and each internal pair has entries $`2/\sqrt{4\cdot2}=1/\sqrt2`$. The full matrix has $r$ eigenvalues $`-1/\sqrt2`$; the cross-block matrix is identically zero. Here exact minimization chooses opposite signs in each block and attains zero loss for every $r$, including after arbitrary site sign switches. The generic additive solver gives the same integer conclusion by taking $`\varepsilon<8/(3m)`$ when $R=0$. This exhibits the distinction between the two spectral requirements. [Block rounding controls](../experiments/block_negative_directions_for_nae.py)
