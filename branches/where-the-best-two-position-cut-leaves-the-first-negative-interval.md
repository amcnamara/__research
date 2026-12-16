# Where a local cut leaves the first negative interval

December 16, 2026. Family 947, BIAS, r1871.

On the [fixed-distance protected law](the-exact-price-of-seeing-changes-on-a-fixed-set-of-public-vertices.md), let $N$ be the number of eligible vertices and $r$ the even number of changes. We use the notation there. The $q$ distinguished vertices are measured by the support of the nonlinear observations, with unrestricted ordinary parity. The stated matching reader uses at most $`\max(0,2q-2)`$ individual table positions. Here $q$ is fixed. Its success before clock rounding is $`(1+\mu_q)/2`$.

When $`r/N`$ has a fixed positive limit below one half, there are three regimes. The extra response can leave the ordinary exponent unchanged, improve that exponent strictly while leaving an exponentially small bias, or give a constant advantage. When $`r/N\to0`$ we instead get a sharp **relative** correction to the exact finite optimum without observations. In particular, at full alphabet $`N=d`$ and the maximum $`r=2k`$, any fixed number of corrections still has superpolynomially small guaranteed advantage on the comparison law. An inverse polynomial advantage on the actual words there would already imply $`\mathrm{NP}=\mathrm{RP}`$.

## Exact finite identities

Let
```math
     Y_i=K_r^N(i)/\binom Nr,\qquad
     C_j(w)=K_{r-j}^{N-q}(w)/\binom Nr .
```
For a specified subset $U$ of the $q$ sites of size $j$, Fourier inversion on the distinguished sites gives
```math
 C_j(w)=2^{-q}\sum_{T\subseteq[q]}(-1)^{|U\cap T|}Y_{w+|T|}.        \qquad (1)
```
Indeed the normalized character on a mask using outside weight $w$ and inside set $T$ is the sum over all visible hit sets with the indicated signs. The score to minimize is
```math
 F_q(w)=C_0(w)-\sum_{j=1}^q\binom qj|C_j(w)|,\qquad
 \mu_q=-\min_w F_q(w).
```
It is symmetric around $`(N-q)/2`$ because reflection multiplies $`C_j`$ by $`(-1)^j`$. In particular $`\mu_0=-\min_i Y_i`$, and $`\mu_q\ge\mu_0\gt0`$ by the ordinary mask and the zero average of $Y$ under binomial weights.

For comparison [Ning, Koolen and Zhang, Corollary 3.5](https://arxiv.org/pdf/2605.28402#page=9) give ordinary unnormalized lower bounds on the smallest eigenvalue. [Kirshner and Samorodnitsky, Sections 2.2–2.3](https://arxiv.org/pdf/1909.11929#page=19) give root and norm estimates, including polynomial-factor attainment between consecutive roots in their Corollary 2.16. For the ordinary exponent the first negative interval suffices by those estimates and the first-root asymptotic. We include a direct calculation because the extra response can move the relevant weight **outside** that interval, even by a linear distance.

## A fixed positive fraction

Assume $`r/N\to\alpha\in(0,1/2)`$. Define
```math
 \begin{aligned}
 c&=1-2\alpha,\qquad \beta=\tfrac12-\sqrt{\alpha(1-\alpha)},\\[0pt]
 R(x)&=\frac{c+\sqrt{c^2-4x(1-x)}}{2(1-x)}\quad (0\le x\le\beta),\\[0pt]
 J(x)&=\int_0^x\log_2 R(t)\,dt,\qquad
 \theta_q=2^{1-1/q}-1\quad(q\ge1),\qquad \theta_0=0.
 \end{aligned}
```
The function $R$ decreases from $c$ to $`\sqrt{\beta/(1-\beta)}`$. Stop at
```math
 x_q=\begin{cases}
  0 & \theta_q\ge c,\\[0pt]
  \beta & \theta_q\le R(\beta),\\[0pt]
  \theta_q(c-\theta_q)/(1-\theta_q^2)&\text{otherwise}.
 \end{cases}
```
Then
```math
 \lim_{N\to\infty}\frac{\log_2\mu_q}{N}=J(x_q),\qquad
 \lim_{N\to\infty}\mu_q=\max\{0,1-2(1-\alpha)^q\}.               \qquad (2)
```
In particular $`J(\beta)=(1-H_2(\alpha)-H_2(\beta))/2`$ for binary entropy $`H_2`$. This follows by substituting $`x=t(c-t)/(1-t^2)`$ and integrating by parts. With $`t=R(x)`$, the integral is
```math
        x\log_2 t+1-H_2(\alpha)
          -(1-\alpha)\log_2(1+t)-\alpha\log_2(1-t).
```

### Following the positive ratios

Use the [three-term recurrence](when-two-positions-beat-ordinary-parity-at-the-full-public-distance.md#ordinary-parity-on-this-law) with $`c_N=1-2r/N`$. For $`t_i=Y_i/Y_{i-1}`$,
```math
         t_{i+1}=\frac{c_N-(i/N)/t_i}{1-i/N}.
```
On any compact subinterval $`[0,x]`$ with $`x\lt\beta`$, these ratios converge uniformly to $`R(i/N)`$. To verify this, first take the moving larger fixed point using $`c_N`$. It is decreasing and starts at $`t_1=c_N`$. Induction bounds the ratios below by this fixed point, since the update is increasing in the preceding positive ratio. On and above the larger root, its derivative in the ratio is bounded by a constant strictly below one on this compact interval. The fixed point changes by $`O(1/N)`$ at a step. The geometric error sum proves the assertion. Thus normalized logs of $Y$ there converge to $J$ by summation. For $`w/N\to x\lt\beta`$ equation (1) gives
```math
 \frac{C_j(w)}{Y_w}\longrightarrow
  \left(\frac{1+R(x)}{2}\right)^{q-j}\left(\frac{1-R(x)}{2}\right)^j .
```
All these limits are positive. Consequently $`F_q(w)/Y_w`$ tends to $`2((1+R(x))/2)^q-1`$.

For any $`x\lt x_q`$ this argument excludes negative scores up to $`\lfloor xN\rfloor`$ for large $N$. All later terms up to the midpoint have magnitude at most a constant times $`Y_{\lfloor xN\rfloor}`$ by the decreasing energy in the same recurrence and $`1-c_N^2`$ bounded below. Use reflection for the other half. This proves the upper bound on the exponent by approaching $`x_q`$ from below. At $`x_q=0`$ the upper bound is trivial. When $`x_q\lt\beta`$ the ratio limit is strictly negative for any fixed $`x\in(x_q,\beta)`$. Approach from above for the lower bound, including at the boundary $`\theta_q=c`$.

### The ordinary endpoint

For completeness let $i$ be the first nonpositive index of $Y$. Then $`i/N\to\beta`$. The positive barrier gave one direction. Just above $`\beta`$ but below one half, the positive-ratio update subtracts a quantity bounded below by a positive constant on any closed interval strictly inside that range. Indeed for every positive $t$ and $`x=j/N`$, the decrement is at least
```math
              \frac{2\sqrt{x(1-x)}-c_N}{1-x}.
```
The entering positive ratio is bounded by $`c_N/(1-x)`$ up to an inessential one-step shift. Hence positivity cannot persist over that interval.

We have $`|Y_i|\le\mu_0`$ and by the recurrence $`Y_{i-1}\le (N-i)\mu_0/i`$, since $`Y_{i+1}\ge-\mu_0`$. Backwards from this pair to $`\lfloor(\beta-\epsilon)N\rfloor`$, one step increases the maximum magnitude by at most a constant depending only on $`\beta`$ for $`0\lt\epsilon\lt\beta/2`$. There are $`(\epsilon+o(1))N`$ steps. The positive-ratio estimate and then $`\epsilon\downarrow0`$ prove the lower exponent $`J(\beta)`$ for $`\mu_0`$. This suffices whenever $`x_q=\beta`$.

Finally every unbounded sequence of weights up to the midpoint gives vanishing scores, by the initial geometric decrease and the same energy bound. At a fixed weight $w$, $`F_q(w)\to c^w(2(1-\alpha)^q-1)`$. Taking $w$ zero when the factor is negative proves the second limit of (2).

## A sparse set of changes

Assume now $`\delta=2r/N\to0`$, with even $`r\ge2`$. For fixed $q$,
```math
     \frac{\mu_q}{\mu_0}
          = 1+\binom q2\delta+O_q(\delta^{3/2}).                \qquad (3)
```
Here and below constants depend only on $q$. We give the local estimate also for scores using arbitrary signs in the interval $`[-1,1]`$ on each nonempty visible subset. This is useful when the signs are obtained as inner products.

Put $`\mu=\mu_0`$. By reflection consider $`w\le (N-q)/2`$. A score $L$ is $`C_0(w)`$ plus a signed combination of the remaining $`C_j(w)`$, with at most $`\binom qj`$ coefficients of magnitude at most one for each $j$. It is a linear combination of the $`Y_{w+i}`$ for $`0\le i\le q`$, of total coefficient one and bounded absolute sum. Suppose $`L\le-\mu+O_q(\delta\mu)`$.

**Location.** The preceding positive-ratio barrier, now with $`c_N=1-\delta`$, works without any contraction estimate strictly before the discriminant vanishes. For $`i/N\le 1/2-2\sqrt\delta`$ it bounds the ratios between $`1-O(\sqrt\delta)`$ and one. If all the required terms were in this range they would be positive and mutually within a relative $`O_q(\sqrt\delta)`$, excluding our score. Thus $`w/N=1/2+O(\sqrt\delta)`$.

**First differences.** Write $`Y=Y_w`$, $`D=Y_{w+1}-Y_w`$. Uniformly for any fixed $`|j|\le A`$,
```math
      Y_{w+j}=Y+jD+O_A(\sqrt\delta\,|D|+\delta |Y|).
```
This follows by a bounded number of forward and backward steps since
```math
 Y_{i+1}-Y_i
      =\frac{i}{N-i}(Y_i-Y_{i-1})-\frac{N\delta}{N-i}Y_i .       \qquad (4)
```
Using only $`0\le j\le q`$, the assumed score gives
```math
       0\le Y+\mu\le C_q(|D|+\delta |Y|+\delta\mu).
```
For $`A\gt 4C_q+4`$ use both $`\pm A`$ and $`Y_{w\pm A}\ge-\mu`$ to get
```math
      A|D|\le Y+\mu+O_A(\sqrt\delta\,|D|+\delta|Y|).
```
First absorb the small multiplier on $`|D|`$ with $A$ fixed. Substitute in the previous inequality, using $`|Y|\le Y+\mu+\mu`$. Hence
```math
                 |D|+Y+\mu=O_q(\delta\mu).
```

**Second differences.** In this bounded neighborhood (4) now gives second difference $`2\delta\mu+O_q(\delta^{3/2}\mu)`$. Put $`a=(1-D/(\delta\mu))/2`$, a bounded real. For bounded $j$ we have
```math
 \begin{aligned}
    Y_{w+j}&=Y+\delta\mu(j^2-2aj)+O_q(\delta^{3/2}\mu),\\[0pt]
    Y&\ge-\mu+\delta\mu\left(a^2-\mathrm{dist}(a,\mathbb Z)^2\right)
                 -O_q(\delta^{3/2}\mu).
 \end{aligned}                                                   \qquad (5)
```
Use the nearest integer to $a$ for the second line. Equation (1) then gives, for indices present, with additive errors $`O_q(\delta^{3/2}\mu)`$,
```math
 \begin{aligned}
 C_0&=Y+\delta\mu\big((q^2+q)/4-qa\big),\\[0pt]
 C_1&=\delta\mu(a-q/2),\\[0pt]
 C_2&=\delta\mu/2,\qquad C_j=0\quad(j\ge3).
 \end{aligned}                                                   \qquad (6)
```
These are the Fourier coefficients of a quadratic in $`|T|`$ in (1).

To bound $`F_q`$ below, compare with the ordinary character that uses all or none of the $q$ local bits to obtain the desired sign at one hit. This loses nothing on the singletons. At two hits the possible improvement is at most $`2\binom q2 |C_2|`$. All higher terms are within the stated error. Conversely take $w$ to be an index of the minimum $`-\mu`$ in the first half. This score itself meets the assumption, with every sign positive. Flip just the signs on the pairs of hits. The improvement is $`2\binom q2 C_2`$, which proves (3). At $`r=2`$, even $N$ and $`q\le N/2`$, this calculation is exact with no error. The minimum is at $`N/2`$, $`\mu=1/(N-1)`$ and $`C_2=1/\binom N2`$.

### Size of the sparse advantage

For the full sparse regime,
```math
 (N+1)^{-1}(r/N)^{r/2}e^{-O(r)}
      \ \le\ \mu_0\ \le\ (r/N)^{r/2}e^{O(r)} .
```
For the upper bound use the location estimate at the minimum. By reflection take $`w\le N/2`$. Bound the coefficient of degree $r$ in $`(1-t^2)^w(1+t)^{N-2w}`$ by evaluating its unsigned majorant at $`t=\sqrt{r/N}`$ and dividing by $`t^r`$. The majorant is at most $`e^{O(r)}`$, and $`\binom Nr\ge(N/r)^r`$. For the lower bound use the central index $`\lfloor N/2\rfloor`$, of absolute normalized value $`\binom{\lfloor N/2\rfloor}{r/2}/\binom Nr`$. If positive, the zero binomial mean charges at least its mass to negative values, and the central probability is at least $`1/(N+1)`$. Elementary binomial estimates suffice.

Consequently when $`r=2k`$ and $`N/k\to\infty`$, for any fixed physical budget $h$, the [upper comparison with the legal actual inputs](the-exact-price-of-seeing-changes-on-a-fixed-set-of-public-vertices.md#allowing-the-chooser-to-see-the-formulas) at $`q=4h`$ uses a superpolynomially small threshold above one half. The only scored displacements have **exactly** $`2k`$ changes. No mixture over easier distances is needed. If instead $`N=O(k)`$, the ordinary reader already obtains inverse polynomial advantage, since the integer numerator of its negative minimum has magnitude at least one and $`\binom Nr\le2^N`$. The improvement for a fixed number of local vertices is quantified separately by (2) and (3).

## A visible change in the reader

At $`\alpha=1/4`$, the ordinary minimum has base-two logarithm per vertex tending to about $`-0.08293`$. With two special vertices it tends to about $`-0.04793`$. The latter is attained by a correction on **two individual physical positions**. At $`\alpha=1/8`$ these two exponents coincide. At $`\alpha=3/8`$ the correction already gives a limiting positive bias $`7/32`$ while the ordinary bias decays exponentially. These comparisons on the ideal law transfer to the simultaneous test. A uniform ordinary reader matching the larger guarantee on all actual quarter-density prints would, by the preceding reduction, give randomized polynomial-time SAT search. One can use $k$ a power of two so $`N=8k`$ fits the block and arity conventions. Padding the unique source to these sizes increases the number of source names at most quadratically up to a constant.

[Exact calculations and numerical limits](../experiments/a_transition_in_the_size_of_the_two_change_advantage.py), signed `6cc099da6`, passed on a clean archive. All 594 two-change checks agree with the closed formula. At quarter density and $`N=8192`$ the ordinary minimizing weight is 569. Outside the two special sites it drops to 353. The ratio of biases is strictly between $`2^{313}`$ and $`2^{314}`$ by integer comparisons. The quadrature illustrates (2) only. Neither the root asymptotics nor the sparse expansion has been formalized.

```sh
python3 -B experiments/a_transition_in_the_size_of_the_two_change_advantage.py
```

The visible-vertex budget and the physical position budget must still be distinguished in using these formulas. The ordinary spectral comparisons are granted. Priority of the response estimates is open.
