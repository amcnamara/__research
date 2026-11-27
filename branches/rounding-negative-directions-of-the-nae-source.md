# A direct word from the negative spectrum of the NAE source

The named-pair construction starts from a signed NAE instance with a perfect word on YES and at least $gm$ failed triples on NO. There is a deterministic polynomial-time word constructor when the normalized clause matrix has at most $O(\log n)$ negative eigenvalues beyond a fixed tolerance below the original gap. The number of large **positive** eigenvalues is unrestricted. One can also try sparse combinations in a supplied negative-mode basis, with a quantitative consequence for every word left on failure. The word score is checked on the original input.

Let $B$ have one row of three signed units per proper triple, and let $D$ be the diagonal of occurrence degrees $d_i>0$. Form
$$
 K=D^{-1/2}B^{\mathsf T}BD^{-1/2}-I,qquad
 v_i=\sqrt{d_i/(3m)}\,s_i .
$$
The diagonal of $K$ is zero. Its eigenvalues lie in $[-1,2]$ by Cauchy–Schwarz on each row of $B$. For every word $s$, $\|v\|=1$ and $s^{\mathsf T}B^{\mathsf T}Bs=m+8V(s)$, since a signed triple has squared sum one when it passes and nine when it fails. It follows that $V(s)/m=(2+3v^{\mathsf T}Kv)/8$. The same formula gives the expected loss for independent signs with means in $[-1,1]$, using the corresponding $v$ in the box $|v_i|\le\sqrt{d_i/(3m)}$. Zero diagonal is important for this identity.

## Convex minimization at candidate coordinates

Decompose $K=P-U^{\mathsf T}U-E$, with $P$ its positive part, the rows of $U$ its eigenvectors below $-\sigma$ scaled by the square roots of the eigenvalue magnitudes, and $0\preceq E\preceq\sigma I$ its residual negative part. Write $k$ for the row count of $U$. For any $z\in\mathbb R^k$ minimize the convex quadratic
$$
       G_z(v)=v^{\mathsf T}Pv-2z^{\mathsf T}Uv+\|z\|^2
$$
over the box to additive accuracy $\varepsilon$. On the whole box
$$
          G_z(v)-v^{\mathsf T}Kv=\|z-Uv\|^2+v^{\mathsf T}Ev\ge0.
$$
Pin the independent spins from the returned box point successively to minimize conditional expected raw loss. This gives a word with no greater loss than the fractional mean. If some tried $z$ is within $\delta$ of $Uv_*$ for an optimum word, the best returned word has
$$
               V_{\rm out}/m\le V_*/m+3(\sigma+\delta^2+\varepsilon)/8 .
$$
The same bound holds relative to any comparison word with the stated proximity. In particular, whenever $3(\sigma+\delta^2+\varepsilon)/8<g$, a perfect word of the required proximity suffices to cross the SAT threshold.

Use a $\delta$-net of the unit ball, since $\|U\|\le1$. A grid of spacing between $\delta/(2\sqrt{k})$ and $\delta/\sqrt{k}$ inside radius $1+\delta$ suffices. Disjoint grid cubes fit inside radius $1+2\delta$; the volume bound $(2\pi e/k)^{k/2}$ for the unit ball gives $(C/\delta)^k$ grid points at $0<\delta<1$. Generate prefixes within the radius recursively. The total node count is at most $(k+1)$ times the number of complete grid points, by zero padding each prefix. For fixed gap and $k=O(\log n)$ the algorithm is polynomial. The zero-dimensional case needs just $z=0$. If $k$ is large, one can try any polynomial list of coordinate subspaces. For instance all subsets of at most a fixed $s$ coordinates are affordable. Extra squared error $\tau$ suffices when the ignored coordinates of $Uv_*$ have squared norm at most $\tau$, by orthogonality. On failure, for every perfect word each tested projection misses more energy than the slack permits (with strict slack chosen for the trial).

The bounds are stable with numerical slack. Equivalently work with rational factorizations $P=A^{\mathsf T}A$, $U$, and a checkable residual $-\sigma'I\preceq K-P+U^{\mathsf T}U\preceq\eta I$. These inequalities give total score error $\sigma'+\eta+\delta^2+\varepsilon$ before multiplication by $3/8$. Rational box and spectral approximations to polynomial bit precision suffice with fixed spare slack. One may threshold at any point in a fixed tolerance interval just above $\sigma$, avoiding all eigenvalues by inverse-polynomial distance by subdividing the interval into more than $2n$ bins. The number of retained directions does not exceed that below $-\sigma$. Polynomial-precision symmetric eigensolving and convex box minimization then suffice. Alternatively $G_z$ has bounded gradient on the box since $\|P\|\le2$; projected gradient descent supplies the requested additive objective accuracy without an exact optimizer.

## What the criterion can see

For a regular linear triple system of degree $d$, $\operatorname{tr}K^2=2n/d$, since the six directed off-diagonal entries per row are distinct and have magnitude $1/d$. This bounds $k$ by $2n/(d\sigma^2)$, which alone need not be logarithmic. On $2r$ sites split into two equal parts, print all positive triples meeting both parts. This perfect NAE source has normalized eigenvalues $2,-2/3,-2/[3(r-1)]$, with the last of multiplicity $2r-2$. Each site has degree $3r(r-1)/2$, each within-part pair has multiplicity $r$, and each cross pair has multiplicity $2(r-1)$. The part-difference sign is recovered by the sole large negative mode for fixed positive $\sigma<2/3$ and sufficiently large $r$. Arbitrary site sign switches preserve the spectrum and transform the witness. This is a control with growing degree. On the bounded-degree reduction one can run the same check without any such multiplicity assumption.

A passing word on the source decides the sign of the [compiled thermal pair](one-distant-spin-pair-for-sat.md) without estimating its partition functions. On a promised input meeting the full net bound, failure to return a passing word certifies NO. A solution for the unrestricted source would require handling its remaining negative directions or another verified way to produce the original word. This is a minimum-loss argument; approximate Ising sampling under a two-sided spectral condition is a separate known result. [Koehler, Lee and Risteski](https://proceedings.mlr.press/v178/koehler22a.html) · [Existing tractable-objective fits](signed-source-fit.md) · [Exact checks](../experiments/rounding_negative_directions_of_the_nae_source.py)
