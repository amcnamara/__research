# Correlating right signs in the native Not-2 clauses

On the [bounded-occurrence high-girth Not-2 reduction](high-girth-near-parity-moments.md), each block has literal spins $`(t_e a_i,G_e,H_e)`$, where $i$ is a left site and $e=jk$ a right edge. Write $`\sigma_e`$ for the product of its two right literal signs. Its raw loss is $1/3$ if exactly two literals are negative and zero otherwise. The NO budget is $`1/8-\alpha`$. The [fair right-word calculation](initial-overlap-for-signed-switch-states.md) uses independent right bits and selects the better pole for each left site. Signed one-round updates give a strictly smaller expected *gated* loss and also admit direct optimization of the actual raw clause loss. All results below use the native block graph before adding scaffold edges. The high-girth reduction can prescribe each fixed girth appearing here.

## Arbitrary edge signs in one local sampling round

Fix arbitrary edge tilts $`\zeta_e=\pm1`$ and let $`s_e=\sigma_e\zeta_e`$. Give each right vertex an independent fair spin $`X_j`$. With independent probability one half, output $`Y_j=X_j`$. Otherwise output the majority of $`s_{jk}X_k`$ over its neighbors, using a private fair tie coin. For nonisolated vertices define $`\beta_d=\mathbb E|\sum_{\ell=1}^d X_\ell|/d`$. On each right edge,
```math
       \mathbb E G_e=\mathbb E H_e=0,\qquad
       q_e:=\mathbb E G_eH_e=\zeta_e C_e,\qquad
       C_e=(\beta_{\deg j}+\beta_{\deg k})/4. \qquad (1)
```
It suffices for (1) that the right graph be simple and triangle-free. In the two endpoint updates the only shared seeds are $`X_j,X_k`$. Average the private coins and other seeds. The conditional mean of $`Y_j`$ given these two spins is $`(X_j+s_e\beta_{\deg j} X_k)/2`$: the majority's singleton coefficient is the same at every neighbor and the sum of its coefficients is the expected absolute sum. The updates are conditionally independent, giving (1) by multiplication. Literal signs recover $`q_e`$. This construction sets the sign of each correlation separately.

If the block-site incidence girth exceeds eight, the closed right neighborhoods supporting different edges of a single left color are disjoint. Indeed the minimum right-graph distance $m$ between endpoints of these edges gives an incidence cycle of length $2m+4$, via their common left site. A shortest connecting path uses neither boundary edge. The shared-endpoint case itself gives a four-cycle. Thus the pairs $`(G_e,H_e)`$ are independent **within each color**, for any tilts. This is the only independence across blocks used below.

For example set every $`\zeta_e=+1`$. Relative to the fair sampler the signed equality failure on each edge is an independent thinning within its color, retained with probability $`1-C_e`$. Given the fair failures, evaluate the thinned score at the pole minimizing the old count, then choose the new minimizing pole. If $`\mu`$ is the old fair mean optimized gated loss and $D$ the largest right degree, the resulting mean is at most $`(1-\beta_D/2)\mu`$. This uses monotonicity of $`\beta_d=\binom{2m}{m}/4^m`$ for $d=2m$ or $2m+1$. The exact mean is the sum of independent-pole Poisson-binomial minimum expectations, divided by the number $M$ of blocks.

## Direct minimization of native loss

For **any** right process with unbiased literal marginals and correlations $`q_e`$, a fixed left word has expected raw loss
```math
            \frac1{24}\mathbb E_e[3-q_e+t_ea_i(-1+3q_e)]. \qquad (2)
```
This is the Fourier expansion of the pointwise predicate with the two right unaries averaged to zero. Take $`\zeta_e=-t_e a_i`$. Choose $`a_i`$ so that $`\sum_{e\in i}t_ea_i(1-C_e)\ge0`$ for each color. Then (2) is at most $`(1-\overline C)/8`$, where $`\overline C=M^{-1}\sum_e C_e`$. In particular $`\overline C>8\alpha`$ already produces a verified raw word. This comparison requires no independence across edges of a color.

One can optimize the actual left responses after seeing the generated right word. Define $`Z_e`$ to be $+1$ for $`(G_e,H_e)=(-1,-1)`$, zero for $(+1,+1)$, and $-1$ for unequal spins. By symmetry the three probabilities are $`(1+q_e)/4,(1+q_e)/4,(1-q_e)/2`$. The exact expected raw loss after best left response is
```math
 \frac{3-\mathbb E_e q_e}{24}
       -\frac1{6M}\sum_i\mathbb E\left|\sum_{e\in i}t_e Z_e\right|. \qquad (3)
```
In fact the coefficient of $`t_ea_i`$ in the unnormalized predicate expansion is $`-1-G_e-H_e+3G_eH_e=4Z_e`$. Optimize this coefficient sum separately at each left site. The remaining unary terms have zero mean. Compute each absolute expectation by convolving the three-point laws on that color. Because (1) gives $`C_e`$ independently of all tilts, the minimization of (3) over all $2^M$ tilt choices takes linear total work for fixed maximum color degree. Enumerate the local tilts at each color and combine their optimizers. No competing right choices must then be reconciled. With a common $`C_e`$, it suffices even for unbounded color degrees to enumerate the *counts* of positive tilts on each of its two poles. The minimum is at most the fair optimized **raw** mean, since averaging independent fair tilts reproduces the independent unbiased pairs within each color.

These are deterministic word guarantees on the bounded-degree source. For (1), fix the original seed bits, copy decisions and tie bits by conditional expectation. After any prefix, disjoint seed neighborhoods still give independent native pairs within a color. Enumerate the remaining local seeds for the four-outcome law of each pair (or condition on $`X_j,X_k`$ and evaluate the remaining majority counts by binomials). The full expected raw objective follows from the predicate expansion retaining any now nonzero unary means and the same one-dimensional convolution. The better Boolean choice does not increase that expectation. Finally take the best left signs and score the printed clauses.

A finite control separates the mean criteria at the actual raw cutoff. Give one left site 1,024 private right pairs, with half its left literal poles of each sign. This proper block tree is satisfiable for all right literal signings. In a fair right word each $`Z_e`$ has variance $11/16$. The signed sum has mean zero by pole balance. Cauchy–Schwarz in (3) therefore bounds the improvement over $1/8$ by $`\sqrt{11}/(24\sqrt{1024})<1/128`$. The fair optimized raw mean misses the cutoff $1/8-1/128$. Both right degrees are one, giving $`C_e=1/2`$ in (1). The directed tilts in (2) give raw mean $1/16$, below the same cutoff. The example tests the two word constructors; it is a native signed tree outside the claimed complete reduction image.

## More radius and the right-degree threshold

For fixed radius $`R\ge2`$ let the incidence girth exceed $4R+4$ and let $`D\ge2`$ bound right degree. Attach private tree branches at each missing right neighbor to complete original neighborhoods to depth $R$ as in a $D$-regular tree. Give the extra edges positive signs. The number of seeds per vertex is bounded for fixed $D,R$. Give all sites independent standard normal seeds. For each real vertex $j$, sum its radius-$`R`$ signed seed shells: each seed at distance $`\ell`$ gets multiplied by the product of the $s$ signs on its unique shortest path and by $`w_\ell/\sqrt{n_\ell}`$. Here $`n_0=1`$, $`n_\ell=D(D-1)^{\ell-1}`$ for $`\ell\ge1`$, and $`\sum_{\ell=0}^R w_\ell^2=1`$. Output the sign of this sum. Right balls needed for an edge have the tree intersections; balls attached to distinct edges of a single color are disjoint by the same distance argument as above. Private branches cannot shorten any native distance.

Each endpoint sum has variance one. On an original edge their covariance times $`s_e`$ is
```math
  \frac{2}{\sqrt D}w_0w_1+
        \frac{2\sqrt{D-1}}{D}\sum_{\ell=1}^{R-1}w_\ell w_{\ell+1}.
```
On either side of that edge there are $`(D-1)^\ell`$ common seeds at distances $`\ell,\ell+1`$ from the two endpoints, and the path signs differ by exactly $`s_e`$. Take $`w_0=0`$ and $`w_\ell=\sqrt{2/(R+1)}\sin(\pi\ell/(R+1))`$ for $`1\le\ell\le R`$. The sine recurrence gives the signed covariance $`(2\sqrt{D-1}/D)\cos(\pi/(R+1))`$. The angle between the two Gaussian linear forms yields the common signed equality correlation
```math
 C(D,R)=\frac2\pi\arcsin\left(\frac{2\sqrt{D-1}}D
                                  \cos\frac{\pi}{R+1}\right). \qquad (4)
```
Equations (2) and (3) now apply with every $`C_e=C(D,R)`$. In particular every NO in such a reduction requires $`C(D,R)\le8\alpha`$. For large fixed radii and small $`\alpha`$, this forces maximum right degree of order $`\alpha^{-2}`$, with leading lower coefficient approaching $`1/(4\pi^2)`$ as $R$ grows. Individual fixed $R$ contributes the factor $`\cos^2(\pi/(R+1))`$. Taking increased girth can change the output degree; the bound applies at the degree of each actual instance. The leftover deficit for this test at fixed parameters can be read directly from (3).

With fixed parameters and a specified positive slack the Gaussian procedure also gives deterministic polynomial word extraction. Clip seeds at $B$ and discretize to a finite rational mesh. Couple to the original seed by nearest grid rounding inside the clip interval. For a local sum with at most $`N_0`$ seed coordinates and coefficient vector of norm one, rounding by mesh $`\Delta`$ changes it by at most $`\sqrt{N_0}\Delta`$ unless a local seed was clipped. The original unit Gaussian has density at most $`1/\sqrt{2\pi}`$; the probability of a changed output tends to zero with $`\Delta`$ and the Gaussian tail. Coefficient and tabulated grid-probability errors can likewise be made smaller than the specified slack by rational interval approximation on these finite neighborhoods. Changes in the optimized raw loss are bounded by the fraction of affected edge occurrences divided by three. The finite rule permits the same conditional-expectation procedure using finite local enumeration. For inverse-polynomial slack with fixed $D,R$, polynomial mesh and tail parameters suffice because the number of seeds per tested neighborhood is fixed.

## Limit of homogeneous tree rules

For a simple $D$-regular right graph with this girth, consider a finite-radius rule equivariant under vertex sign changes that, after switching a local tree to all-positive signs, is an automorphism-invariant rule from independent site seeds with mean zero. It may use independent private coins. It sees only the right signed tree with the chosen tilts. This excludes left colors, input vertex identifiers and additional global information from its local rule. Its edge value $`\mathbb E[s_eY_jY_k]`$ equals one tree constant $c$, independent of all the input signs. On the infinite regular tree the covariance $`K_{uv}`$ of this process is a function only of distance and vanishes beyond twice the radius. As an operator on square-summable functions it is bounded, positive semidefinite and commutes with adjacency $A$: a neighbor step from either endpoint has the same counts by distance. Thus
```math
       |c|=|\langle K^{1/2}\delta_o,(A/D)K^{1/2}\delta_o\rangle|
                        \le 2\sqrt{D-1}/D
```
because $`K_{oo}=1`$. To bound the adjacency norm, orient parents toward any fixed end of the infinite tree. Cauchy–Schwarz on $`\sum_{v} f(v)f(\mathop{\mathrm{parent}}\nolimits(v))`$ gives $`\sqrt{D-1}\|f\|^2`$ for finitely supported $f$; each undirected edge appears twice in the quadratic form. The fixed-edge normalization of the covariance proves the equality on the left. This is the factor-of-independent-labels neighbor correlation bound for the regular tree. [Backhausz, Szegedy and Virág, Theorems 3.1 and 4.1](https://arxiv.org/abs/1305.6784)

For these rules the independent within-color law in (3) therefore has $`q_e=\zeta_e c`$. Even after optimizing tilts, its ideal mean only depends on $D$ and the printed pole counts. The finite seed conditioning used to produce an actual word can use all signs. No uniform success on every YES follows from the ideal mean. The distinction also permits using the full left-color information in other right updates.

The [finite checker](../experiments/local_right_signs_for_not_two.py) compares full seed-generated words with the raw-loss convolution, the optimizer over tilts, and the signed shell covariances.
