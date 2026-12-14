# How many hidden edge signs can a thermal path sampler leave unread?

On a path of $n$ edges print two padded implications per signed equality. Each edge sign $`h_i`$ may be chosen independently. In the homogeneous active source law $`\mu_h`$ the root spin is fair and the errors $`e_i=x_{i-1}\oplus x_i\oplus h_i`$ are independent Bernoulli($p$), where $p=t/(1+t)$ and $`0\lt t<1`$ is the fixed wall odds. The edge differences determine the full spin word once the root is given. The proposed sampler may query up to $r$ individual signs, using shared random coins and all previous replies to choose its queries and output. Set $k=n-r$. [Gate weights and path transitions](swendsen-wang-burn-in-on-an-equality-cycle.md)

Let $`C^*(n,k,p)`$ be the smallest worst-signing value of $`\sum_x\mu_h(x)^2/Q_h(x)`$ among these randomized proposals. **There are positive constants depending only on $p$ such that**, with $`\delta=(k-2pn)_+`$,

```math
 c_p\exp(c_p\delta^2/n)\ \le\ C^*(n,k,p)\space
 \le\ A_p\exp(A_p\delta^2/n).
```

In particular the minimax moment is bounded exactly when $`\delta=O(\sqrt n)`$, and is polynomial exactly when $`\delta=O(\sqrt{n\log n})`$. Leaving $`(2p+\epsilon)n`$ signs unread forces an exponential cost on some signing. A simple sampler attains bounded cost while leaving $`\lceil2pn\rceil`$ unread. Here the cost covers the entire thermal distribution, including words near either extreme of the error count. [Separate query threshold for a physical expander phase event](adaptive-edge-queries-on-a-hidden-gauge.md)

### The exact attainable error-count laws

Symmetrize any proposal by applying a uniformly random permutation and an independent uniformly random bit mask to the edge signs before simulating it, undoing both transformations on the output edge differences. An answer to a masked query costs one original query. Reconstructing the spin word with a fair independent root gives the target root conditional. The worst-signing moment can only decrease. Projection to edge differences is Cauchy–Schwarz, and the moment at fixed target is convex in the proposal probabilities. After symmetrization the error law is identical for every $h$, and conditional on its count $j$ it is uniform on the $`\binom nj`$ possible sets.

For a uniform hidden signing, fix all sampler coins. Pad every run to exactly $r$ distinct queries, ignoring extra replies. Each consistent adaptive transcript leaves the $k$ unqueried signs independently fair. The errors at these positions have count $`B\sim\mathop{\mathrm{Bin}}\nolimits(k,1/2)`$ independent of the transcript and coins. The number $H$ of errors at queried positions is determined by the transcript and coins, so the total count has law $B+H$. Conversely any distribution $`\nu`$ on $`\{0,\ldots,r\}`$ works for $H$. Query a uniform $r$-subset, draw a count from $`\nu`$, deliberately reverse that many uniformly chosen queried signs and fill the rest of the differences on the unqueried edges by independent fair bits. On every fixed signing this realizes exactly the convolution, with uniform error positions conditional on their count. Writing $`P_j=\Pr\{\mathop{\mathrm{Bin}}\nolimits(n,p)=j\}`$,

```math
 C^*=\min_\nu\sum_{j=0}^n\frac{P_j^2}{(\Pr(B=\cdot)*\nu)(j)} .
```

Thus adaptivity gives no improvement over the best random mask and count law. With $`k\ge1`$ perfect sampling under this strict query cap is impossible at $`p<1/2`$. Every attainable count generating function vanishes at $-1$, whereas the target gives $(1-2p)^n$ there.

### Lower and upper bounds on the whole cube

The target event $`j\le np+\sqrt n`$ has probability at least $3/4$ by its variance. As $`H\ge0`$, the proposal probability is at most the corresponding lower tail for $B$. For $`k>0`$ the fair-binomial Chernoff bound and Cauchy–Schwarz give

```math
 C^*\ \ge\ (3/4)^2\exp\!\left(\frac{(k-2pn-2\sqrt n)_+^2}{2k}\right).
```

Together with $`C^*\ge1`$ this proves the stated lower bound.

For the constructive upper bound first use $`k'=\max(k,\lceil2pn\rceil)`$ unread edges, which respects the query cap. Write $k$ for this actual number for the remainder of the construction. With probability $1/2$ set $H=0$, and with probability $1/2$ draw $H$ uniformly from $`\{0,\ldots,n-k\}`$. The law $`q_j`$ of $B+H$ pointwise dominates both components times $1/2$. In particular,

```math
 q_j\ \ge\ \frac{\Pr\{\max(0,j-n+k)\le B\le\min(j,k)\}}{2(n-k+1)} .
```

For fixed rational odds the spin density is $`q_j/(2\binom nj)`$ and is evaluable in polynomial bit time on the printed input. The query budget counts observations used to generate a sample. Scoring a supplied word from an oracle-only signing can require reading all $n$ signs to find its error count.

Put $c=k/n$, $x=j/n$, and let $`D(x\Vert p)`$ denote binary relative entropy with natural logarithms. To compare $`P_j^2`$ to the unshifted binomial mass use

```math
 f_c(x)=2D(x\Vert p)-cD(x/c\Vert1/2),\qquad
 f_c''(x)=\frac{c-(2-c)x}{x(1-x)(c-x)} .
```

At $c=2p,x=p$ the second derivative is $`2/(1-p)>0`$. Choose a compact neighborhood of $p$ within $(0,2p)$ on which $`f_c''`$ stays bounded below by a positive constant for $c$ sufficiently close to $2p$. At $z=c/2$ we have $`f_c(z)=2D(z\Vert p)\ge0`$ and $`f_c'(z)=2\log(z(1-p)/(p(1-z)))=O_p(|c-2p|)`$. Taylor's formula and completing the square give $`f_c(x)\ge b_p(x-z)^2-A_p(c-2p)^2`$ throughout a smaller fixed neighborhood of $p$. There Stirling's bounds for both binomials, with parameters bounded away from their endpoints, give

```math
 \frac{P_j^2}{q_j}\le \frac{A_p}{\sqrt n}
     \exp\!\left(A_p n(c-2p)^2-b_p n(x-z)^2\right).
```

The Gaussian sum over $j$ cancels the $`1/\sqrt n`$ prefactor. This step supplies a bounded moment right at the query threshold.

For completeness the three remaining ranges have exponentially small total contribution when $c$ is sufficiently close to $2p$.

- **Lower tail.** For $`0\lt x\le c/2`$ the numerator of $`f_c''`$ is at least $c^2/2$ and the denominator is at most $c^2/4$, hence $`f_c''\ge2`$. The same Taylor bound gives $`f_c(x)`$ bounded positively away from zero below the central neighborhood. Use $`q_j\ge\Pr(B=j)/2`$. The elementary binomial point estimates lose at most a polynomial factor, including $j=0$.
- **Upper tail through $`j\le n-k/2`$.** Above the central neighborhood the displayed interval for $B$ contains a mode, so $`q_j\ge1/[2(n-k+1)(k+1)]`$. Here $`D(x\Vert p)`$ is bounded positively away from zero.
- **Upper endpoint.** For $`j>n-k/2`$ the interval contains $j-n+k$. Reflect the counts about their endpoints and apply the same lower-tail estimate at $`y=1-x\le c/2`$ with target parameter $1-p$. At $z=c/2$ the reflected $`f_c(z)=2D(z\Vert1-p)`$ is strictly positive, and its derivative there is negative since $`z<1-p`$. Convexity on $`[0,z]`$ makes this a lower bound throughout the reflected tail.

The point estimates just used are $`\exp(-mD(v\Vert q))/(m+1)\le\Pr\{\mathop{\mathrm{Bin}}\nolimits(m,q)=mv\}\le\exp(-mD(v\Vert q))`$ at integer $mv$, obtained by reweighting the binomial with parameter $v$ at its mode. Rounding $k'$ changes the exponent bound by a constant. When $k/n$ is separated above $2p$ by a fixed positive amount, an unqueried uniform word already has moment at most $2^n$, absorbed by increasing $`A_p`$. This finishes the upper bound for all budgets.

The checker enumerates 9,216 complete inputs to an adaptive rule and verifies independence of the unresolved count from the observed error count. Explicit mask, error-position and output enumeration checks 768 proposal atoms against the convolution and the resulting moments at three odds. At $p=1/4$ and 512 edges the construction gives $`C=1.9498246\ldots`$ with 256 signs unread, and about $`2.49\cdot10^{19}`$ with 384 unread. [Exact finite controls](../experiments/signed_path_thermal_query_threshold.py)

    python3 -B experiments/signed_path_thermal_query_threshold.py
