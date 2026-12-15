# The sharp second coefficient for returning an entangled pair

This is an independent check of [the first unequal moment law](the-sharp-error-of-returning-a-shared-entangled-pair.md) at `ecb0c5870`. The argument there passes, including the additive uniformity for growing ranks. Here the second coefficient is determined by a scalar equation, and the converse at equal entropy has an explicit error estimate.

Let $`p,q`$ be the two Schmidt **probability** lists. Fix a pure shared pair of rank at most $D$. Allow local unitaries and zero padding, and require the entire pair back in the comparison vector with all other work clean. Use natural logarithms. Write $`H=\ln D`$, $`L=1+\ln m`$ where $m$ bounds both ranks from above, and $`\lambda=L/H`$. Set $`M_j(p)=\sum_{p_i\gt0}p_i\ln^j(1/p_i)`$. Assume equal entropy and $`\lambda\to0`$. The optimum Euclidean error over shared pairs and local unitaries satisfies

```math
 e_D(p,q)=\frac{C_2}{4H^2}|M_2(p)-M_2(q)|+O(\lambda^{2+1/6}),\space
 \qquad\space
 105.9015057680877\lt C_2\lt105.9015057680878 .
```

The error estimate is additive even for an arbitrarily small moment difference. The shared pair for the upper bound can be selected from the rank bound before seeing either list. The sorting permutations still depend on the lists. The loss of root fidelity is half the **square** of the Euclidean error.

## Stress test of the signed returns

[Leung and Wang, sections 1, 5 and 6](https://arxiv.org/pdf/1311.6842v2#page=2) give the sorted strategy, a specific target and the universality question. [Zhang, Liu and Chen, Appendix on the fidelity optimization](https://arxiv.org/pdf/2609.26362#page=8) allow classical communication and majorization. That optimization would change the allowed transformation. I used an actual permutation of the entire padded Schmidt vector on each side. The same singular value trace inequality bounds all local choices, so those permutations are optimal for that shared pair.

Use two atoms of probability $`1/3`$ and eight of probability $`1/24`$ against six of probability $`1/6`$. Both entropies are $`\ln6`$. Relative to that mean, the first log probabilities have displacements $`-\ln2`$ and $`2\ln2`$ with masses $`2/3`$ and $`1/3`$. The second moment gap is $`2\ln^2 2`$. The limiting scaled error $`H^2 e_D`$ lies strictly between $`25.4403488123767`$ and $`25.4403488123768`$.

[The sorting test](../experiments/sorting_tied_schmidt_products_at_equal_entropy.py) takes trial amplitudes indexed by $`1\le i\le D`$, proportional to

```math
 i^{-1/2}\sin^\ell\left(\frac{\pi(1+\ln i)}{H+2}\right).
```

It compares an explicit permutation with a calculation using the distinct multipliers and their multiplicities. At $`D=2^{18}`$ the entries below use the trial pair only.

| Power | Vector error | Scaled by $`H^2`$ | Scaled norm matched to zero | Root fidelity |
|---|---|---|---|---|
| $1$ | $`0.084436239`$ | $`13.143917`$ | $`8.093846`$ | $`0.996435261`$ |
| $2$ | $`0.097384675`$ | $`15.159558`$ | $`2.766014`$ | $`0.995258113`$ |

The first profile wins this finite comparison but cannot attain second order. There are $`4D`$ entries on the larger side matched to zero. Each is at least $`(2/(H+2))^\ell/\sqrt{24D(H+1)}`$ by the sine chord and harmonic sum. Thus for $`\ell=1`$ the scaled norm of these entries alone diverges. Ties cannot change this conclusion. Tensoring both laws with a common uniform list simply repeats each matched pair with the same rescaling, leaving the error unchanged. Adding a common atom of mass $s$ and shrinking both old laws by $`1-s`$ costs at most $`\sqrt{1-s}`$ times the previous error, by matching that atom against itself. It preserves entropy equality and scales the second difference by $`1-s`$. The floating point controls include $`s=2^{-521}`$ where the old prefactor rounds to one. The last two statements follow algebraically at all sizes.

### Checking the general proof

Three features of the argument in `ecb0c5870` matter for this test.

1. For an arbitrary resource law $u$ with at most $D$ atoms, the mass at scaled log probability above $`1+\eta`$ is at most $`e^{-H\eta}`$. This tightness is enough for the lower bound. Each tensor product adds an independent log probability whose excess over $`\ln m`$ has tail at most $`e^{-t}`$ at height $t$. For a smooth compactly supported test, Taylor expansion against these two shifts has uniform remainder $`O(\lambda^{r+1})`$ at fixed order $r$. Matched amplitude zeros do not create a singularity because the test is eventually zero in the log coordinate.
2. For a log probability density $f$, the count density of amplitudes is $`e^t f(t)`$. At fixed count, implicit differentiation of the interpolated quantile contributes its reciprocal. The derivative of amplitude contributes $`-e^{-t/2}/2`$. Changing variables back cancels the count weight and leaves exactly the squared norm in [the parent's equation (6)](the-sharp-error-of-returning-a-shared-entangled-pair.md#velocity-of-the-sorted-amplitudes). Translating by $x$ costs at most $`e^{|x|/(2\tau)}`$ for the Laplace-smoothed weighted norm. With $`\tau=\sqrt{HL}`$ the log tail just described integrates this factor times every fixed polynomial. This verifies the uniform remainder even with extremely small atoms. Taking norms separately on each tensor component before the cancelling translations would lose the second-order estimate.
3. In the [count truncation](the-sharp-error-of-returning-a-shared-entangled-pair.md#return-to-d-entries), count up to log probability $H$ is at most $D$ by normalization. This is the direction needed to charge every discarded entry to the *upper* probability tail in the log coordinate. The clipped low end has squared mass controlled by the opposite tail. The sum of oscillations on unit count cells is bounded by the maximum clipped amplitude since the quantile is decreasing. Normalizing costs at most twice the approximation in norm. Sorting contracts that norm, regardless of ties and unequal ranks.

The lower bound allows the best shared pair tailored to the two spectra. The upper construction uses one pair and different local unitary matchings for the fixed order and specified rank bound. Neither proof supplies a protocol with arbitrary disposal or a lower bound for local operations with classical communication.

## Evaluating the variational constant

Use [the parent's dual formulation](the-sharp-error-of-returning-a-shared-entangled-pair.md#the-constant). For a probability measure $`\mu`$ on $`[0,1]`$ let $`N(\mu)`$ be the least, possibly infinite, norm in

```math
 \left|\int\phi''\,d\mu\right|\le N(\mu)\left(\int\phi^2\,d\mu\right)^{1/2}\space
 \qquad (\phi\in C_c^\infty(\mathbb R)).
```

Then $`C_2=\inf_\mu N(\mu)`$. For a suitable density $g$ with zero extension this is the square root of the higher-order Fisher information $`\int(g'')^2/g`$ in [Bobkov, section 1](https://arxiv.org/pdf/2412.10200#page=2). Searches for sharp higher-order Fisher information on a bounded interval, universal embezzlement, catalytic error and boundary blow-up problems turned up no evaluation used here. No priority assertion is needed.

For a real $a$ start the even solution

```math
 2y''=y^2+1,\qquad y(0)=a,\qquad y'(0)=0.
```

Put $`F(z)=z^3/3+z`$. On the positive axis $`y'=\sqrt{F(y)-F(a)}`$, so the first pole is at time

```math
 T(a)=\int_a^\infty\frac{dz}{\sqrt{F(z)-F(a)}} .
```

Substitution $`z-a=\sqrt{3(1+a^2)}\,u^2`$ and then $`u=\tan v`$ gives

```math
 t=\frac{-\sqrt3 a}{2\sqrt{1+a^2}},\qquad\space
 T(a)=2\left(\frac3{1+a^2}\right)^{1/4}K((1+t)/2),\space
 \qquad K(m)=\int_0^{\pi/2}\frac{dv}{\sqrt{1-m\sin^2 v}} .
```

Indeed the last substitution first gives $`\sin^2(2v)`$ in the integral, which has the same average over this interval. Thus $T$ is smooth, tends to zero at both infinities and has an interior maximizer. Fix any stationary $a$ and write $`\kappa=4T(a)^2`$. On $`0\lt x\lt1`$ define

```math
 h(x)=\kappa\, y(\sqrt\kappa(x-1/2)),\qquad\space
 2h''=h^2+\kappa^2 .
```

Near either endpoint at distance $d$, $`h\sim12/d^2`$ by the time integral at infinity, with derivatives of order $j$ bounded by $`O_j(d^{-2-j})`$ from the first integral and the equation.

### A test valid on all measures

For $`0\lt\alpha\lt1`$ set $`h_\alpha(x)=\alpha^2 h(1/2+\alpha(x-1/2))`$ near the unit interval and extend by a smooth cutoff. Its equation there gives

```math
 \int h_\alpha^2\,d\mu+\alpha^4\kappa^2\space
 \le 2N(\mu)\left(\int h_\alpha^2\,d\mu\right)^{1/2}.
```

Complete the square and send $`\alpha`$ to one to get $`N(\mu)\ge\kappa`$. No endpoint condition on the measure was assumed.

### The matching density and uniqueness

Differentiate $y$ with respect to its initial value at fixed time, calling the derivative $w$. On compact subintervals before the pole this is ordinary smooth dependence on the initial data, with $`w''=yw`$, $`w(0)=1`$ and $`w'(0)=0`$. For $`0\lt s\lt T(a)`$ write the remaining time as the integral from $`y(s)`$ to infinity. Differentiating at $`T'(a)=0`$ gives

```math
 w(s)=\frac{1+a^2}{2}\sqrt{F(y(s))-F(a)}\space
 \int_{y(s)}^\infty(F(z)-F(a))^{-3/2}\,dz .
```

The lower endpoint stays above $a$ at every such fixed $s$, and the differentiated tail is integrable. This proves positivity. As $y$ tends to infinity the expression is asymptotic to $`3(1+a^2)/(7y^2)`$. Since $`y(s)\sim12/(T(a)-s)^2`$, the derivative vanishes to fourth order at the pole.

Scale $`w(\sqrt\kappa(x-1/2))`$ to a probability density $g$ on the unit interval. Then $`g''=hg`$, $`g\asymp d^4`$ and $`g'=O(d^3)`$ near the ends. The derivative bound follows by integrating $`g''=O(d^2)`$ and using the fourth-order vanishing. The zero extension has no singular term in its second derivative. In particular the flux below tends to zero at both ends.

```math
 2(h'g-hg')'=\kappa^2g-h^2g .
```

Integrate to obtain $`\int h^2g=\kappa^2`$. Two integrations by parts now yield $`N(g\,dx)\le\kappa`$, which proves equality. The parent construction can use a smooth approximation by convolution and a slight affine compression. This handles a density that touches both endpoints.

For uniqueness, equality $`N(\mu)=\kappa`$ implies $`\mu''=b\mu`$ in distributions for some $`b\in L^2(\mu)`$ of norm $`\kappa`$, by the representation theorem for continuous linear functionals on a Hilbert space. Smooth tests are dense here. The exact test equation gives

```math
 \int (b-h_\alpha)^2\,d\mu=(1-\alpha^4)\kappa^2 .
```

Thus the measure has no atom at a pole and equals a solution of $`\mu''=h\mu`$ in the interior. More explicitly the limits on compact subintervals give $`b=h`$ almost everywhere there. Write $`\mu=gV`$ in distributions on that open interval. The equation is $`(g^2V')'=0`$, so the density must be

```math
 g(x)\left(A+B\int_{1/2}^x g(u)^{-2}\,du\right).
```

The second solution grows in magnitude as $`d^{-3}`$ and is not integrable. Hence the measure is exactly $`g\,dx`$. Every stationary point of $T$ gives the same extremal density and the same $`\kappa`$. Since $`h=g''/g`$ in the interior, $`a=h(1/2)/\kappa`$ is unique as well.

Consequently on any fixed equal-entropy pair with nonzero second gap, the rescaled log probabilities under any asymptotically optimal shared pair converge in distribution to $`g\,dx`$. In fact each weak subsequential limit attains the dual bound in the parent's lower proof, and the argument above identifies it. This conclusion is about the probability-weighted spectrum. It does not require a pointwise limit of every ordered coefficient.

### Rational bracket

In terms of $t$ above, put $`m=(1+t)/2`$ temporarily for the elliptic parameter. Then

```math
 C_2=16\sqrt{3-4t^2}\,K(m)^2,\qquad\space
 (3-4t^2)K'(m)=4tK(m).
```

The solution has $`|t|\lt\sqrt3/2`$. [The rational check](../experiments/bracketing_the_second_order_return_constant.py) brackets it at $`0.41944305104209505`$ with the upper endpoint larger by $`10^{-17}`$. It evaluates the sign of the difference in the second equation at both ends. Expanding the integrand and integrating the even sine powers by parts gives

```math
 \frac2\pi K(m)=\sum_{n\ge0}\frac{\binom{2n}n^2}{16^n}m^n .
```

Each coefficient is at most one, so after the first $`175`$ terms both tails are bounded by the geometric tail and its derivative. The code uses alternating arctangent bounds for the Machin identity for $`\pi`$, the positive series for $`2\mathop{\mathrm{arctanh}}(1/3)=\ln2`$ and integer square roots. All interval comparisons are rational. As a separate upper check, the trial probability density $`(8/3)\sin^4(\pi x)`$ has norm $`\sqrt{128}\,\pi^2`$ between $`111.6618`$ and $`111.6619`$.

## A direct uniform error bound

Here is a quantitative second-order converse without compactness or subsequences. Let $T$ now denote a random log probability of the shared pair divided by $H$, sampling by probability. Let $`X,Y`$ be the two unscaled question log probabilities with the respective laws, independent of $T$. Put

```math
 \eta=\lambda^{1/6},\quad \alpha=1-4\eta,\quad\space
 a=\frac{|M_2(p)-M_2(q)|}{4L^2},\quad b=\alpha^2\kappa .
```

Take $`\lambda`$ sufficiently small. Choose $`\phi`$ to agree with $`h_\alpha`$ on $`[0,1+\eta]`$ and cut it off smoothly outside $`[-\eta,1+3\eta/2]`$. The support stays a distance of order at least $`\eta`$ in the argument of $h$ from its poles. Thus for $`0\le j\le3`$ the supremum of the derivative of order $j$ is $`O(\eta^{-2-j})`$. Write $`w^2=\mathbb E\phi(T)^2`$. The pole equation and the tail probability beyond $`1+\eta`$ give

```math
 2\mathbb E\phi''(T)=w^2+b^2+O(\eta^{-4}e^{-H\eta}).
```

For the sorted padded amplitudes $`u,v`$ let $`G(x)=x^2\phi(-2\ln x/H)`$ on positive arguments and $`G(0)=0`$. Taylor expand the expectations at $`T+X/H`$ and $`T+Y/H`$ about $T$. Mass and entropy cancel. Using the third moment bound in the parent, the absolute sum difference of $G$ on the amplitude lists divided by $`\lambda^2`$ is at least

```math
 a(w^2+b^2)-O(\lambda\eta^{-5}+\eta^{-4}e^{-H\eta}).
```

For an upper bound put $`z=\|u-v\|_2/\lambda^2`$. We may take $z$ bounded by a fixed constant greater than all $`a\kappa`$ since otherwise the desired lower bound already holds. The weighted norm of the test at $`T+X/H`$ is at most $`w+O(\lambda\eta^{-3})`$ by the derivative bound and $`\mathbb E X^2=O(L^2)`$. Consequently

```math
 \|G'(u)\|_2\le 2w+O(\lambda\eta^{-3}),\qquad\space
 \|G''\|_\infty=O(\eta^{-4}).
```

These follow by direct differentiation, including the zero neighborhood where $G$ vanishes. Taylor expansion along each matched coordinate, summing the squared increments, bounds the same rescaled difference above by

```math
 2zw+O(\lambda\eta^{-3}+\lambda^2\eta^{-4}).
```

Combining the two gives $`a(w^2+b^2)\le 2zw+O(\lambda^{1/6})`$. The [scalar deficit lemma](../lean/SecondLogMomentBound.lean) yields $`b(ab-z)\le O(\lambda^{1/6})`$ even for arbitrarily small $a$. Since $b$ is bounded away from zero and $`b=\kappa+O(\eta)`$, this proves the stated lower estimate.

For the upper estimate, approximate the extremal density by smoothing at radius $`\lambda`$ and compressing by $`1-O(\lambda)`$ inside the unit interval. Its dual norm is at most $`\kappa+O(\lambda)`$ by convolution and scaling. In [the original construction](the-sharp-error-of-returning-a-shared-entangled-pair.md#a-universal-construction-in-log-probability) at order two the interval compression costs a relative $`O(\sqrt\lambda\ln(1/\lambda))`$. The convolution and translation factors differ from one by $`O(\sqrt\lambda)`$. The Taylor remainder is $`O(\lambda^{5/2})`$ and the rounding in norm costs $`O(\lambda^4)`$. All estimates use only the support, integral and norm already controlled. This gives an upper remainder $`O(\lambda^{5/2}\ln(1/\lambda))`$, sufficient for the displayed additive estimate.

[Lean](../lean/SecondLogMomentBound.lean) checks the algebraic dual, flux and uniform deficit steps. The differential equation, uniqueness and uniform estimates are mathematical arguments. The finite sort tests do not estimate the optimal coefficient. No efficient preparation or complexity class conclusion is asserted.
