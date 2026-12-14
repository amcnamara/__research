# How many initial defect patterns recover the faster cluster burn-in?

Take the homogeneous active law $P$ at fixed $`0\lt t<1`$ on the connected chain of $k$ frustrated signed triangles joined by bridges. A sampler chooses one of $R$ fixed minimum-error configurations with arbitrary weights, then runs $s$ ordinary signed Swendsen–Wang sweeps. All bridges start satisfied, and each triangle has exactly one defect at its chosen initial position. Let $`C_{\rm unif}`$ be the full active relative second moment when the $k$ starting positions are chosen independently and uniformly. Set
```math
 \alpha=(1-t)/2,\quad \beta=(1-t)(1-t/2),\quad
 \gamma=(1-t^2)/4,\quad v=\frac{3}{3+t^2},\quad w=k\beta^{2s}.
```
At the first integer $s$ with $`k\alpha^{2s}\le\ln k`$, the sharp leading seed budget for a polynomial full active moment is
```math
                   \boxed{\displaystyle \log_2 R=(1+o(1))\,\frac{k\beta^{2s}}{v\ln 2}.}
```
Every successful sequence of menus has at least this leading rate. A sequence of equal-weight menus attains it with $`C/C_{\rm unif}\to1`$. The statement also holds whenever $`s\to\infty`$, $`k\alpha^{2s}=O(\log k)`$ and $`w/\log k\to\infty`$. The canonical first integer fixes the polynomial tolerance and the rounding. There $`w=\Theta_t(k^{1-\rho}(\ln k)^\rho)`$ for $`\rho=\ln(1/\beta)/\ln(1/\alpha)\in(0,1)`$. Thus a sublinear number of uniformly random bits suffices, and a logarithmic number fails. The existence proof selects a fixed codebook for each size. [Full starting laws and block transitions](cluster-recoloring-on-a-frustrated-cactus.md)

## A ternary channel on the singleton positions

Write $`\ell=\beta^s`$ and call a triangle visible when its final wall state is a singleton. Under $P$ it is visible with probability $v$. From any fixed starting singleton it is visible with probability $`v_s=v+(1-v)\gamma^s`$, independently across triangles, even after mixing the starting positions. Conditional on visibility and starting position $x$, its likelihood for final position $y$ relative to a uniform ternary symbol is
```math
        W(x,y)=1+\delta(3\mathbf1_{\{x=y\}}-1),\qquad \delta=\ell/v_s .
```
A triple state contributes likelihood one. For a complete triangle endpoint $y$ with visible set $J$, the likelihood of a seed vector $x$ relative to the independently randomized initial law $`\bar Q`$ is $`L_x(y)=\prod_{i\in J}W(x_i,y_i)`$. A menu has density $`G(y)=\sum_x w_xL_x(y)`$ relative to $`\bar Q`$. All starts give the same bridge laws and fair root after the first sweep. These identities follow from the exact single-triangle transition. [Fixed-defect law](cluster-recoloring-on-a-frustrated-cactus.md#spin-lifts-and-the-four-state-block)

## Necessary seed rate

For each listed start $x$ score each visible match by $2$, each visible mismatch by $-1$, and each triple by zero. Under $P$ the scores are independent with mean zero and variance $2v$. Under the proposal from start $x$ they are independent with mean $`2\ell`$. Suppose $`C(P,Q)\le k^D`$ for a fixed $D$. Put $`c_D=3\sqrt{(D+2)/2}`$ and $`a=2k\ell-c_D\sqrt{k\ln k}`$. This is positive for all sufficiently large $k$. Let $F$ be the union over listed starts of the events that their total score reaches $a$.

Under each component, Hoeffding's inequality on its own score gives $`Q_x(F^c)\le k^{-(D+2)}`$. The same holds after mixing, so Cauchy–Schwarz gives $`P(F^c)\le\sqrt{C(P,Q)Q(F^c)}\le1/k`$. Under $P$, Bernstein's inequality and a union bound give
```math
     1-1/k\le P(F)\le R\exp\!\left(-\frac{a^2}{4vk+4a/3}\right).
```
Since $`\ell\to0`$ and $`w\gg\ln k`$, this implies $`\ln R\ge(1-o(1))w/v`$. The argument uses joint scores for the whole initialization and permits every choice of mixing weights.

## Covering the likely masks and charging the rare ones

Choose codewords independently and uniformly in $`\{1,2,3\}^k`$. For each fixed endpoint $y$ of visible size $m$, $`\mathbb E_x L_x(y)=1`$. Tilting the seed law by $`L_x(y)`$ makes its number of visible matches binomial with parameters $m$ and $`(1+2\delta)/3`$. Under this tilt the mean of $`\ln L_x(y)`$ is $`m d(\delta)`$ with
```math
 d(\delta)=\frac{1+2\delta}{3}\ln(1+2\delta)
                +\frac{2(1-\delta)}{3}\ln(1-\delta)
           =\delta^2+O(\delta^3).
```
Its variance is $`O(m\delta^2)=O_t(w)`$ because each visible log factor has range $`\ln((1+2\delta)/(1-\delta))=O(\delta)`$. The following truncation works under this changing channel and controls a reverse second moment. Random-codebook concentration also appears in channel resolvability. [Cuff, *Soft Covering with High Probability*](https://arxiv.org/abs/1605.06396)

Put $`h=\delta^{1/3}`$, $`\theta=w^{-1/8}`$ and $`A=\exp(k(v+h)d(\delta)+w^{2/3})`$. For every endpoint with $`m\le k(v+h)`$, the tilted probability of $`L_x(y)>A`$ is $`O_t(w^{-1/3})`$ by Chebyshev. Therefore the uniform-seed expectation of $`Z=L_x(y)\mathbf1_{\{L_x(y)\le A\}}`$ is at least $`1-O_t(w^{-1/3})`$. Take $R$ to be the smallest power of two at least $k^2 A$. For the independent codewords apply the multiplicative Chernoff lower-tail bound to $`Z/A\in[0,1]`$. Their average unscaled $Z$ is less than $`1-2\theta`$ with probability at most $`\exp(-c_t k^2\theta^2)`$. There are at most $4^k$ endpoints and $`w\le k`$, so some menu has $`G(y)\ge1-2\theta`$ on every such endpoint. Repetitions are allowed and can be combined as weights. The log menu size is
```math
        \ln R=k(v+h)d(\delta)+w^{2/3}+O(\ln k)=(1+o(1))w/v .
```

For the full moment, normalize $`P^2/\bar Q`$ to a probability law. Its number $M$ of visible triangles is binomial with parameters $k$ and
```math
     \widehat v=\frac{v^2/v_s}{v^2/v_s+(1-v)^2/(1-v_s)}
                =v+O_t(\gamma^s).
```
Its visible symbols are conditionally uniform, and its root and bridges factor out. Hence $`C(P,Q)/C_{\rm unif}`$ is exactly the expectation of $1/G$ under this tilt. On every mask the mean of $G$ over its uniform visible positions is one, so the ratio is at least one by Jensen. For the upper bound, $`G\ge(1-\delta)^k`$ everywhere, including the endpoint with all singletons. Since $`|\widehat v-v|\le h/2`$ eventually, Hoeffding gives
```math
 \frac{C(P,Q)}{C_{\rm unif}}
       \le \frac{1}{1-2\theta}+
               \exp(2k\delta-kh^2/2)=1+o(1).
```
Here $`\delta\to0`$, $`h^2=\delta^{2/3}\gg\delta`$, and $`k\delta^{2/3}\to\infty`$. The fully randomized bridge cost is polynomial when $`k\alpha^{2s}=O(\log k)`$. This completes the upper bound for the full active law.

Run the finite controls from the repository root.

    python3 -B experiments/frustrated_cactus_seed_budget.py

The checker compares 75 joint-menu reverse moments with direct global spin-and-bond iteration and verifies 216 exact truncated likelihood masses. On two triangles three equally likely seeds can give uniform singleton marginals on both triangles while tying their starting positions together. At $t=1/3$ their moment is $1.174397133$, $1.017851485$ and $1.001801434$ times that of independent seeds after one, two and three sweeps. [Reproducer](../experiments/frustrated_cactus_seed_budget.py)
