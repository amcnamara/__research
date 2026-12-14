# How many cluster sweeps suffice on an equality cycle?

Let $`n\ge3`$ zero-sign padded equalities form one cycle. Each edge uses the two clauses enforcing agreement. After summing the private gates in the homogeneous active sector, a source spin word with $j$ disagreeing edges has weight proportional to $t^j$, for fixed $`0\lt t<1`$. The physical compiler gives $`t=2\lambda/(1+\lambda^2)`$. Start from either monochromatic spin word and perform $s$ Swendsen–Wang sweeps. In each sweep, independently retain each agreeing bond with probability $1-t$, then assign an independent fair spin to each connected component of retained bonds. Let $`Q_s`$ be the output law and $`\mu`$ the normalized active target. [Clause and gate factors](sampler-counterexamples.md#a-connected-source-with-two-concentrated-phases)

**Theorem.** Set $p=t/(1+t)$, $`\alpha=(1-t)/2`$ and $`p_s=p(1-\alpha^s)`$. For polynomially many sweeps $`s\ge1`$, some $`\rho_t<1`$ depending only on $t$ gives

```math
 C_s=\sum_x\frac{\mu(x)^2}{Q_s(x)}
 =\bigl(1+O_t((s+1)\rho_t^n)\bigr)
   \left(1+\frac{p^2\alpha^{2s}}{p_s(1-p_s)}\right)^n .
```

Thus $`C_s`$ is polynomial in $n$ exactly when $`n\alpha^{2s}=O(\log n)`$. The corresponding lower threshold for the sweep count is $`(\log n-\log\log n)/(2\log(1/\alpha))`$, up to an additive constant. Bounded moment instead requires $`n\alpha^{2s}=O(1)`$. If $`n\alpha^{2s}\to u<\infty`$, then $`C_s\to\exp(tu)`$. Every fixed positive number of sweeps gives exponential moment. The estimates concern the active source with all its wall patterns. A sampler for the full physical ring also needs its selectors and bridge weights.

### A pointwise estimate on the entire even-wall space

Write $`X_e=1`$ when the neighboring spins disagree. The wall law of the thermal cycle is the product Bernoulli($p$) law conditioned on an even total. Each even word has two spin lifts, equiprobable both under the target and after any positive number of sweeps. The spin and wall importance moments are therefore equal.

On a path, the wall process has independent transitions from $0$ to $1$ with probability $t/2$ and from $1$ to $1$ with probability $1/2$. Indeed every wall opens its bond, an agreement opens with probability $t$, and along a path the differences of independent fair component colors are independent fair bits. The one-edge wall probability from zero after $s$ sweeps is $`p_s`$. Du, Zheng and Wang derived the open-chain product kernel and its spectrum and numerically compared periodic chains. We use the product process to evaluate the reverse importance moment of the periodic chain. [Du, Zheng and Wang, section 3](https://arxiv.org/pdf/cond-mat/0603038#page=3)

Let $K$ be the one-edge path kernel, and let $`P_v`$ denote independent Bernoulli($v$) walls on all $n$ edges. Conditional on the nonempty set $D$ of opened bonds, recoloring the cycle makes the new walls uniform over the even subsets of $D$. Each such subset has two component-color assignments, including the case of a single open bond. If $D$ is empty there is just the zero wall word. Therefore between even words $x,y$ the cycle kernel is exactly

```math
 K_\circ(x,y)=2K^{\otimes n}(x,y)
             -\mathbf1_{\{x=y=0\}}(1-t)^n .
```

The correction is relative to $`2K^{\otimes n}(0,0)`$ by a fraction $`\varepsilon_n=\tfrac12((1-t)/(1-t/2))^n`$. To iterate, first sum the product process over histories with even intermediate words. Then multiply each history weight by a factor between $`(1-\varepsilon_n)^s`$ and one to account for its actual zero-to-zero steps.

In the unconstrained product history from zero, the previous sites remain independent conditional on the next word. At time $`i\ge1`$, given the next value $z$ at one site, the probability of a previous wall is $`p_i/(2P_{p_{i+1}}(X_e=z))`$. Since $`t/2\le p_i\le p_{i+1}\le1/2`$, the conditional mean of $`(-1)^{X_e}`$ lies between zero and $1-t/2$ for either $z$. Consequently, for **every** next word, the conditional probability that the previous word is even lies between $1/2$ and $`(1+\eta_n)/2`$ with $`\eta_n=(1-t/2)^n`$. The Markov property permits these bounds to be iterated backwards even when all later parities are prescribed. This pays for each of the $s-1$ intermediate parity restrictions. For every even endpoint $y$ the resulting wall atom satisfies

```math
 (1-\varepsilon_n)^s\,2P_{p_s}(y)\ \le\ Q_s^{\rm wall}(y)
 \ \le\ (1+\eta_n)^{s-1}\,2P_{p_s}(y).
```

### The importance moment and a finite reproducer

Put $`a=(1-p)^2/(1-p_s)`$ and $`b=p^2/p_s`$. Using the even binomial sum, division by the proxy atom $`2P_{p_s}(y)`$ gives the exact proxy moment

```math
 \widehat C_s=\frac{(a+b)^n+(a-b)^n}{(1+(1-2p)^n)^2},\qquad
 \frac{\widehat C_s}{(1+\eta_n)^{s-1}}\le C_s\le
 \frac{\widehat C_s}{(1-\varepsilon_n)^s}.
```

Here $`p_s\in[t/2,p]`$, so $`|a-b|/(a+b)`$ stays bounded strictly below one for fixed $t$, uniformly over $s$. We have $`a+b=1+(p-p_s)^2/[p_s(1-p_s)]`$. These identities prove the estimate and both thresholds. In the finite-limit regime $`p_s\to p`$ and $`p^2/[p(1-p)]=t`$. For even larger sweep budgets, the moment can only decrease, by Cauchy–Schwarz under the common invariant kernel applied to target and proposal.

The output density is also computable exactly at fixed rational $t$. From $j$ current walls first draw $`d=j+\mathop{\mathrm{Bin}}\nolimits(n-j,t)`$ opened bonds. For $`d>0`$ assign the next even count $k$ probability $`\binom dk/2^{d-1}`$, and send $d=0$ to $k=0$. Multiply the even-count transition matrix $s$ times into the initial point mass. Exchangeability gives an individual spin word of wall count $k$ probability $`Q_s(\#\mathrm{walls}=k)/(2\binom nk)`$. Forming the matrix and evaluating the densities takes $O(n^3+sn^2)$ arithmetic operations, with polynomial bit cost for polynomial $s$ and fixed rational $t$.

Independent enumeration of all allowed retained bonds and spin colorings verifies 4,080 one-step wall probabilities on cycles of lengths three through six at three edge odds. Five full sweeps per case verify the pointwise inequalities and both bounds on the reverse moment. At $t=1/3$, a 48-edge cycle has moments 10.40126965, 1.23838587, 1.02276403 and 1.00246198 after one through four sweeps. These are rounded values of rational calculations. [Exact checker](../experiments/equality_cycle_cluster_burn_in.py)

    python3 -B experiments/equality_cycle_cluster_burn_in.py
