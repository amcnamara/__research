# Curvature of the unequal pivot-star price

Let a star contain $a$ positive and $b$ negative pivot occurrences, with disjoint exterior pairs inside the star. If the pairs are independently critical with a common probability $p$, the expected number of lost clauses after choosing the better pivot is

```math
H(p)=\mathbb E\min(X,Y),\qquad X\sim\mathop{\mathrm{Bin}}\nolimits(a,p),\quad
Y\sim\mathop{\mathrm{Bin}}\nolimits(b,p)
```

for independent $X,Y$. Divide by $a+b$ to obtain the fractional loss. The balanced price is convex. The existing proof uses the characteristic function of the difference of two equally sized binomials. The curvature changes sign for every unequal pair of positive counts. [Balanced-price proof](balanced-pivot-threshold-working-paper.md) · [Independent finite derivative proof](independent-soundness-audit-of-the-balanced-pivot-reduction.md)

## Theorem 1. One inflection for every unequal split

Assume $`1\le a\lt b`$, write $N=a+b$, $d=b-a$, and put $`p_*=N/(N+d^2)`$. There is exactly one zero $s$ of $H''$ in $(0,1)$. The second derivative is positive on $(0,s)$ and negative on $(s,1)$. If $`d^2\ne N`$, then $s$ lies strictly between $1/2$ and $`p_*`$. If $d^2=N$, then $s=1/2$.

**Proof.** Put $q=1-p$, $x=p/q$, $z=x^2$, and $`\lambda=N/2`$. Differentiate the multilinear expectation of the minimum with respect to the separate Bernoulli parameters and then set all of them equal to $p$. Each ordered pair of distinct Bernoulli variables contributes its mixed finite difference. For one variable from each shore, the difference is $+1$ when the two remaining counts are equal, and zero otherwise. For two variables from the first shore the difference is $-1$ when the second shore has exactly one more success than the remaining first-shore variables. The second shore has the corresponding formula.

Write $`c_j=\binom{a-1}{j}\binom{b-1}{j}`$ for $`0\le j\lt a`$. The cross-shore term is $`2abq^{N-2}\sum_j c_jx^{2j}`$. The first-shore negative term has coefficient $`a(a-1)\binom{a-2}{j}\binom b{j+1}=ab c_j(a-1-j)/(j+1)`$ at $`q^{N-2}x^{2j+1}`$ when $`a\ge2`$, and vanishes when $a=1$. Adding both negative terms gives

```math
H''=ab q^{N-2}\sum_j c_jx^{2j}
\left[2-x\frac{N-2-2j}{j+1}\right].
```

Define $`G(z)=\sum_j c_jz^j/(j+1)>0`$, $J(z)=zG'(z)/G(z)$ and $`U=1+J-\lambda p`$. The preceding expression becomes

```math
H''=2abq^{N-2}(1+x)G(z)U.
```

For $m=a-1$, $n=b-1$, the coefficients $`g_j`$ of $G$ satisfy $`(j+1)(j+2)g_{j+1}=(m-j)(n-j)g_j`$. Summing the recurrence gives

```math
z(1-z)G''+[2-(1-m-n)z]G'-mnG=0,
```

and therefore

```math
(1-z)zJ'=mnz-[1+(N-2)z]J-(1-z)J^2.
```

At a zero of $U$, substitute $`J=\lambda p-1`$ and use $`z\,dp/dz=pq/2`$. For $`p\ne1/2`$ the result is

```math
z\frac{dU}{dz}=\frac{p[Nq-d^2p]}{4(1-2p)}. \qquad (1)
```

Indeed, before the derivative of $`\lambda p`$ is subtracted, the numerator over $1-z$ is $`-(\lambda p-1)\lambda p+z(a-\lambda p)(b-\lambda p)`$. At $z=1$, the undivided equation gives $J(1)=mn/(N-1)$. Since $G$ has degree $a-1$, the three boundary values are

```math
U(0)=1,\qquad U(1/2)=\frac{N-d^2}{4(N-1)},\qquad
U(1)=-d/2,
```

where the arguments in this display are $p$ and the endpoints denote limits.

When $`p_*\ne1/2`$, (1) is strictly positive at every zero outside the closed interval with endpoints $`p_*,1/2`$, and strictly negative at every zero inside the open interval. A first zero in the outer interval on the left would have to approach from positive values, incompatible with positive derivative. A last zero in the outer interval on the right would have to leave toward negative values, also incompatible with positive derivative. The nonzero midpoint value excludes a zero at $1/2$.

At $`p_*`$ the right side of (1) vanishes. To check this possible tangency, write the full differential equation near $`p_*`$ as $zU'=W(p)+A(p)U-U^2$, where $W$ is the right side of (1) and $A$ is smooth. If $`U(p_*)=0`$, the first derivative vanishes and the second derivative with respect to $p$ has the sign of $`W'(p_*)`$, since $p$ increases strictly with $z$. For $`p_*<1/2`$ this would give a strict local maximum of value zero beside the positive left interval. For $`p_*>1/2`$ it would give a strict local minimum of value zero beside the negative right interval. Both are impossible. The opposite endpoint signs now give existence, and strictly downward crossing at every interior zero gives uniqueness. If $`p_*=1/2`$, the right side of (1) is $`pN/4>0`$ away from the midpoint. The same outer-interval argument excludes all other zeros, and the midpoint formula gives the zero itself. This proves the theorem.

## Corollary 2. One exact scalar test for a supporting tangent

Fix $`0\lt t\lt L\le1`$ and set $T(p)=H(t)+(p-t)H'(t)$. Then $`H(p)\ge T(p)`$ throughout $`[0,L]`$ if and only if $`H(L)\ge T(L)`$. If $`t\ge s`$, strict concavity to the right gives $`H(L)\lt T(L)`$. If $`t\lt s`$, strict convexity up to $s$ gives the bound on $`[0,\min(s,L)]`$. When $`s\lt L`$, concavity of $H-T$ on $`[s,L]`$ bounds it below by its smaller endpoint value. Equality at $L$ is permitted, as occurs at $a=1,b=4,t=1/4,L=1$.

For fixed $N$ the exact scalar can be evaluated from the degree-$`N`$ Bernstein coefficients

```math
\beta_k=\binom Nk^{-1}\sum_i \min(i,k-i)\binom ai\binom b{k-i}.
```

They are conditional expectations given exactly $k$ successes among the $N$ input bits. At $t=1/4$ the following are the smallest values of $`\min(a,b)`$ that pass. Every larger split through the balanced split passes, and every smaller positive split fails.

| $N$ | $L=1/2$ | $L=1$ |
| ---: | ---: | ---: |
| 29 | 11 | 12 |
| 30 | 11 | 13 |
| 31 | 12 | 13 |

For example $H(1/2)-T(1/2)=884905393090891/576460752303423488$ at $(11,19)$. At $(2,6)$, $T(1)-H(1)=2187/32768$. The latter split therefore fails the scalar test with $L=1$. The price bound on an actual reduction depends on which critical probabilities its paired rows can realize.

The executable checks the analytic curvature against the independent conditional-total polynomial, counts its positive roots by exact Sturm arithmetic, and checks both Bernstein subintervals of every positive entry in the table. [Exact checker](../experiments/check_curvature_of_unequal_pivot_stars.py)
