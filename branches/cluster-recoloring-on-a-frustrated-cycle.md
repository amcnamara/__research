# Cluster recoloring from one unavoidable wall

Take a connected cycle of $`n\ge3`$ signed equalities with odd total sign parity. Print each equality with its two padded clauses. In the homogeneous active law $`\mu`$, an assignment with $j$ failed equalities has weight proportional to $t^j$, for fixed $`0\lt t<1`$. Start uniformly among the $2n$ assignments with exactly one failed equality. At each Swendsen–Wang sweep retain each satisfied edge independently with probability $1-t$, then draw independent fair orientations for the retained components, respecting their edge signs. Write $`Q_s`$ for the output after $s$ sweeps and $`C_s=\sum_x\mu(x)^2/Q_s(x)`$. [Gate weights](sampler-counterexamples.md#a-connected-source-with-two-concentrated-phases) · [Even-cycle comparison](swendsen-wang-burn-in-on-an-equality-cycle.md)

For $`\alpha=(1-t)/2`$, the criterion for $`C_s`$ to be polynomial is exactly $`n\alpha^{2s}=O(\log n)`$, and for bounded $`C_s`$ it is $`n\alpha^{2s}=O(1)`$. If $`n\alpha^{2s}\to v<\infty`$, then $`C_s\to e^{tv}`$. This includes all odd wall patterns. A fixed positive number of sweeps has exponential importance cost. The odd cycle is a one-defect minimum of the signed equality objective. These statements concern its homogeneous active target.

## Exact kernel and the distinguished wall

The wall bit records violation of the signed equality. Every odd wall word has two spin lifts, both equally likely under the target and the stated sampler. If the old wall word is $x$, every old wall bond is opened, and each other bond opens independently with probability $t$. The open set $D$ is always nonempty. Conditional on $D$, each odd subset of $D$ is the new wall set with probability $`2^{1-|D|}`$. Indeed the retained signed paths have $`2^{|D|}`$ equally probable orientations, and exactly two realize each such new word. This holds when just one bond opens.

Let $K$ be the independent path-edge transition with $K(0,1)=t/2$ and $K(1,1)=1/2$. Given the same openings it makes all subsets of $D$ equally probable. For odd $x,y$ the cycle kernel is therefore exactly $`2K^{\otimes n}(x,y)`$. The possible empty-open-set correction on an unfrustrated cycle vanishes here. The product kernel satisfies detailed balance with Bernoulli($p$) walls for $p=t/(1+t)$, so restriction gives detailed balance with the product law conditioned odd. An exact count kernel on odd $`j,\ell`$ is
```math
 T_{j\ell}=\sum_{d=\max(j,\ell)}^n
 \binom{n-j}{d-j}t^{d-j}(1-t)^{n-d}\binom d\ell\,2^{1-d}.
```
The wall law remains exchangeable, so count iteration computes the whole moment. [Open-chain transition of Du, Zheng and Wang](https://arxiv.org/abs/cond-mat/0603038)

Condition on the initial wall position. In the unconstrained product chain after $`s\ge1`$ steps a typical site has probability $`u=p(1-\alpha^s)`$ and the distinguished site has probability $`u+\alpha^s`$. Averaging its uniform position, the mass of $y$ with $j$ walls equals $`B_s(y)=P_u(y)L_s(j/n)`$, where $`P_u`$ is the independent Bernoulli law and
```math
                 L_s(x)=1+\frac{\alpha^s(x-u)}{u(1-u)} .
```
The slope prices the one initial wall. The minimum of $`L_s`$ on $`[0,1]`$ is at least $1/2$, since $`u+\alpha^s\le1/2`$.

For fixed initial wall position, condition backward in the product chain on a next word at time $i+1$. At each of the $n-1$ ordinary sites, the probability of a previous one is $`u_i/[2P_{u_{i+1}}(y_e)]`$, where the denominator uses the one-site law and $`u_i=p(1-\alpha^i)`$. For $`i\ge1`$ this lies between $t/4$ and $1/2$. The magnitude of that bit's conditional sign mean is at most $1-t/2$. The distinguished bit contributes magnitude at most one. Independence gives conditional probability of odd previous parity between $`(1-\eta_n)/2`$ and $`(1+\eta_n)/2`$ for $`\eta_n=(1-t/2)^{n-1}`$. The backward Markov property gives these same uniform bounds as successive intermediate parities are prescribed. Averaging the initial position and charging the factor two per restricted kernel yields, for **every** odd endpoint,
```math
  2(1-\eta_n)^{s-1} B_s(y)\le Q_s^{\rm wall}(y)\le2(1+\eta_n)^{s-1}B_s(y).
```

## Reverse moment including the odd tail

Put $a=(1-p)^2/(1-u)$, $b=p^2/u$, $A=a+b$, $w=b/A$. Using $`2B_s`$ as a denominator gives the exact proxy moment
```math
 \widehat C_s=\frac{2}{(1-(1-2p)^n)^2}
      \sum_{j\ {\rm odd}}\binom nj\frac{a^{n-j}b^j}{L_s(j/n)} .
```
The actual moment lies between $`\widehat C_s/(1+\eta_n)^{s-1}`$ and $`\widehat C_s/(1-\eta_n)^{s-1}`$. More explicitly, for polynomially many sweeps and some $`\rho_t<1`$,
```math
 C_s=\frac{A^n}{L_s(w)}
       \left[1+O_t\!\left(\frac{\alpha^{2s}}{n}+(s+1)\rho_t^n\right)\right].
```
To obtain this expression take $`J\sim{\rm Bin}(n,w)`$ conditioned on odd parity. Because $`t/2\le u\le p`$, $w$ stays in a fixed compact subinterval of $(0,1)$. The parity has probability $(1-(1-2w)^n)/2$. Its conditional mean fraction equals $`w(1+(1-2w)^{n-1})/(1-(1-2w)^n)`$. Its mean squared displacement from $w$ is $`O_t(1/n)`$ by dividing the unconditional variance of $J/n$ by the odd probability. The first and second derivatives of $`1/L_s`$ are respectively $`O_t(\alpha^s)`$ and $`O_t(\alpha^{2s})`$. Taylor expansion about $w$ now gives the formula, including the singleton factor at fixed $s$.

Finally $`A=1+(p-u)^2/[u(1-u)]`$, with $`p-u=p\alpha^s`$. The factor $`L_s(w)`$ is bounded above and below and tends to one as $`s\to\infty`$. This gives the polynomial and bounded thresholds and the limit $`e^{tv}`$, since $p/(1-p)=t$. For larger sweep budgets the same criteria follow by monotonicity of the reverse moment under a common invariant kernel, applying Cauchy–Schwarz on each transition fiber. At zero sweeps a target word of weight three has zero proposal probability.

Run the following from the repository root.

    python3 -B experiments/frustrated_cycle_cluster.py

Direct enumeration of retained signed bonds and spin lifts verifies all 4,080 one-step wall entries on lengths three through six at three rational edge odds. Five sweeps in each case verify every atom bound and both moment bounds. At $n=48,t=1/3$ the exact count recurrence gives $7.233521245$, $1.195960897$, $1.019058344$ and $1.002066970$ after one through four sweeps, rounded to nine decimals. [Signed-bond and count checks](../experiments/frustrated_cycle_cluster.py)
