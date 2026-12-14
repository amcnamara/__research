# Verifier passage at the first polynomial degree

For $n$ disjoint positive OR triples, let $V$ count failures under the fair source law $`\mu`$. Thus $`V\sim\mathrm{Binomial}(n,p)`$ with $p=1/8$. The verifier accepts $`V<\gamma n`$ for $`\gamma=3/32`$. Let $`d_*(n)`$ be the first degree for which a squared polynomial in the labeled failure bits has tilted mean strictly below $`\gamma n`$. At **that degree**, the tilt minimizing the mean passes with probability at least $1/n$ for all sufficiently large $n$. A rational polynomial of the same degree gives an executable sampler with passage $`\Omega(1/n)`$. The degree criterion concerns the minimum mean. A lower degree may already have inverse-polynomial passage. [Finite threshold and the native source family](the-polynomial-degree-needed-to-tilt-independent-clause-loss.md)

## Variance of the minimizing tilt

Write $u=1-2p$, $`\sigma=\sqrt{p(1-p)}`$, and let $`e_j`$ be the normalized symmetric level $j$ in the orthogonal polynomial basis. The preceding degree theorem shows that a normalized minimizer $`f=\sum_{j=0}^d v_j e_j`$ has a positive coefficient vector $v$, the bottom eigenvector of the compressed multiplication operator $`J_d`$. Write $`\lambda`$ for that eigenvalue and $`m=\sum jv_j^2`$. Under $`f^2\mu`$,
```math
 \mathbb E V=\lambda,\qquad
 \mathop{\mathrm{Var}}\nolimits(V)=b_d^2v_d^2
 =\frac{np+u\lambda-m}{2},
 \qquad b_d=\sigma\sqrt{(d+1)(n-d)}.
```
Indeed, multiplication by $V$ raises degree by at most one. The component of $`(V-\lambda)f`$ within the compressed space vanishes, and its only remaining coefficient is $`-b_dv_d`$ at level $d+1$. At $d=n$ the residual is zero.

For the last equality put $`D e_j=j e_j`$ and $`R e_j=\sqrt{(j+1)(n-j)}\,e_{j+1}`$ for $`j\lt d`$, with $`R e_d=0`$. Then $`J_d=npI+uD-\sigma(R+R^\top)`$. The expectation of its commutator with $`R-R^\top`$ in its eigenvector is zero. The commutators of $D$ and $`R+R^\top`$ with $`R-R^\top`$ are respectively $`R+R^\top`$ and
```math
 2\bigl(nI-2D-(d+1)(n-d)e_de_d^\top\bigr).
```
Substitute $`\sigma\langle R+R^\top\rangle=np+um-\lambda`$ from the mean equation. Using $`2\sigma^2-pu=p`$ and $`4\sigma^2+u^2=1`$ yields the stated identity.

## A lower bound for a strict pass

Let $`K=\gamma n`$ and suppose $`\lambda\le K`$. For $X=V-K$ write $`X_+=\max(X,0)`$ and $`X_-=\max(-X,0)`$. Then $`\mathbb E X_+\le\mathbb E X_-`$. Since $`0\le V\le n`$,
```math
 \mathop{\mathrm{Var}}\nolimits(V)
 \le\mathbb E X^2
 \le(n-K)\mathbb E X_+ + K\mathbb E X_-
 \le nK\,\Pr(V\lt K).
```
In particular $`\Pr(V\lt K)\ge (np+u\lambda-d)/(2\gamma n^2)`$, also when $K$ is an integer. At the first strict degree the preceding theorem gives $`d_*/n\to\delta_*=(\sqrt{29}-\sqrt{21})^2/256`$ and $`\lambda/n\to\gamma`$. Hence
```math
 \liminf_{n\to\infty} n\,\Pr(V<3n/32)
 \ge \frac{1/8+(3/4)(3/32)-\delta_*}{2(3/32)}
 >1.02 .
```
This estimate uses fluctuations at the compressed degree boundary and does not require a lower bound on the distance between $`\lambda`$ and $`\gamma n`$.

For a rational sampler use the elementary symmetric polynomials $`E_j`$ in the variables $`1-8I_i`$. Set $`c_{-1}=0,c_0=1`$ and use the eigen-equation $`7(n-j)c_{j+1}=(n+6j-8\lambda)c_j-jc_{j-1}`$ up to $j=d-1$. The resulting polynomial has norm at least one by its constant basis coefficient. Uniformly on $`0\le\lambda\le n`$, induction in this recurrence bounds the coefficients and their first derivatives by $`(32(n+1))^{j+1}`$. Since $`\|E_j\|^2=\binom nj7^j\le8^n`$, rational bisection to $`O(n\log(n+1))`$ bits permits normalized $`L^2(\mu)`$ error at most $1/(4n^2)$. Total variation between the squared laws is at most this error by Cauchy–Schwarz. The rational count weights and the uniform conditional source filling from the preceding theorem implement the draw in expected polynomial bit time with fair random bits. The probability bound applies to the independent-clause source verifier. Full native importance depends on the other loss layers and on how the source is completed.

The checker verifies 2,924 integer commutator columns and compares three rational enclosures of the tilted variance. At $n=88$ the preceding degree has mean exactly at the cutoff. The degree-two minimizing tilt passes with probability between $0.874666$ and $0.874667$. At $n=1024$, where the strict cutoff excludes loss $96$, the first degree is five and passage lies between $0.545689$ and $0.545690$. [Exact commutator and interval checks](../experiments/check_first_degree_verifier_passage.py)
