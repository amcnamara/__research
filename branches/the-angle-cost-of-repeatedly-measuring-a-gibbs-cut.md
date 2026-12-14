# The angle cost of repeatedly measuring a Gibbs cut

On the [noisy SAT temperature interval](the-cost-of-local-quantum-projections-between-noisy-sat-temperatures.md) the sum of the trace-norm errors of the individual yes outputs is at least **2.334 up to a vanishing term** at polynomial local walk cost. The lower bound tends to $`\pi`$ as the mesh becomes finer compared with inverse total energy range. Each test feeds the detector the exact preceding Gibbs state. It counts lost success probability and allows arbitrary attenuation.

Grant the common cut, endpoint separation, uniform flow estimate and walk construction in `15e04bca7`. This is an independent check of its incoming-state argument. We retain its hypotheses on the instrument and allow uneven steps. [The finite comparison](../experiments/check_measured_rejections_on_uneven_gibbs_paths.py) at `40ae3c896` uses explicit Kraus matrices on site and work registers.

## Statement

Take a finite positive Gibbs law proportional to $`e^{-\beta E}`$ with total energy in $`[0,m]`$. A fixed proper nonempty event $A$ can use a subset of the received rows. For a strictly increasing schedule put $`s_j=\beta_j-\beta_{j-1}`$, $`\lambda=m\max_j s_j\le1`$. Write $`p=\pi_\beta(A)`$ and $`\theta=\arcsin\sqrt p`$ as functions of temperature. Let $`\psi_\beta`$ be the positive square-root vector, including zero work.

At a single step suppress the step index. Write $u$ for the preceding vector, $`\psi`$ for the destination vector, $`a=\langle\psi,u\rangle`$, $`D=({\bf1}_A-p)\psi`$, $`d=\|D\|=\sqrt{p(1-p)}`$ at the destination. Let $`r=p-p_*`$ where the star denotes the midpoint in $`\beta`$, and $`t=r/d`$. The incoming identities and the error measured here are

```math
 \langle D,u\rangle=-ra,\qquad\space
 \epsilon=\left\|\rho-a^2|\psi\rangle\langle\psi|\right\|_1 .
```

The first identity follows by multiplying the two Gibbs amplitudes. The trace norm has no factor of one half. The actual yes output $`\rho`$ retains site and row-loader work after undoing the load. Take a purification of that subnormalized output. Contract its site and work against $`\psi`$ and $D$ to get two environment vectors. Our sole instrument hypothesis is that they have the form

```math
 v,\quad -rv+e,\qquad \|e\|\le f. \qquad (1)
```

This includes a measured phase detector with fresh controls, control-only processing and any sequence of controlled destination walk steps or their inverses. Each fixes $`\psi`$. In the contraction against $D$, replace each step by identity starting at the output. Each replacement costs at most the norm of the change to $D$, since the remaining control map is contractive. The identity sequence gives the required multiple of $v$. In the local case $`f_j=T_j\sqrt{2B_*}`$ suffices for $`T_j`$ steps at flow at most $`B_*`$. One can also sum separate disturbance bounds in the same site and clean-work coordinates. No assumption on the detector's response at phase zero is needed.

For $`0\lt\alpha\lt\pi/4`$, let $L$ be the absolute difference of the endpoint angles after clamping each to $`[\alpha,\pi/2-\alpha]`$. Then

```math
 \boxed{\displaystyle\space
 \sum_j\epsilon_j+\space
 \frac{2e^{\lambda/2}}{\sin\alpha\cos\alpha}\sum_j f_j\space
 \ge\space
 \frac{2}{\cosh^4(\lambda/4)}\space
 \left(L-\frac{\lambda}{4}\right).} \qquad (2)
```

Take $`\alpha=1/m`$ on the growing restrictions. The hot and cold cut probabilities tend to zero and one, respectively. Therefore $`L=\pi/2-o(1)`$. The disturbance term vanishes for polynomially many local steps at exponentially small flow. The right side at $`\lambda=1`$ tends to $`2.334185\ldots`$. This sharpens the previous $`49/400`$ guarantee.

## The loss even with an arbitrary success rate

Compress the output to the orthonormal pair $`\psi,D/d`$. Its purification becomes $`z=(v,-tv+e/d)`$ of norm at most one. Let $y$ be the orthogonal projection of $z$ onto the subspace of vectors $`(w,-tw)`$. Thus $`\|y\|\le1`$ and $`\|z-y\|\le f/d`$. On this plane use the Hermitian test

```math
 W=\begin{pmatrix}2t&1-t^2\\[0pt]1-t^2&-2t\end{pmatrix},\space
 \qquad W^2=(1+t^2)^2 I.
```

Extend by zero on the orthogonal complement and identity on the environment. Its quadratic form vanishes at $y$. The two terms in the difference of the quadratic forms at $z$ and $y$ therefore bound the absolute measured expectation by $`2(1+t^2)f/d`$. The ideal expectation is $`2ta^2`$. Trace duality gives

```math
 \epsilon+2f/d\ \ge\ \frac{2|t|a^2}{1+t^2}. \qquad (3)
```

For $`X=e^{sE/2}`$ and $`M=e^{sm/2}`$, take expectations at the destination. Since $`1\le X\le M`$, we have $`\mathbb E X^2\le(1+M)\mathbb E X-M`$. Completing the square gives

```math
 a=\frac{\mathbb E X}{\sqrt{\mathbb E X^2}}\space
 \ge\frac{2\sqrt M}{1+M}=\frac{1}{\cosh(sm/4)},\qquad\space
 a^2(1+t^2)\le1.
```

The last inequality is the squared length of the incoming projection. In particular $`|t|\le\sinh(1/4)\lt1`$. Hence (3) charges at least $`2|\arctan t|/\cosh^4(\lambda/4)`$.

The single-step bound (3) is attained with zero disturbance when the incoming state is in this plane and the walk is identity. Accept the unchanged input with probability $c$. Dividing the trace error by $`a^2`$ gives $`\sqrt{(1-c(1-t^2))^2+4c^2t^2}`$ by the two eigenvalues. The minimum occurs at $`c=(1-t^2)/(1+t^2)^2`$ in the unit interval.

## What the midpoint captures

For $`R=A,A^c`$ write $`a_R`$ for the overlap of the two normalized Gibbs vectors conditioned on $R$. Project $u$ onto their **destination** directions. In the order $`A,A^c`$ its coordinates are $`(a_A\sin\theta_{j-1},a_{A^c}\cos\theta_{j-1})`$. Write $`\widetilde\theta`$ for their angle measured from the second axis. Changing to the basis $`\psi,D/d`$ gives coordinates $`(a,-ta)`$. Consequently

```math
 \theta_j-\widetilde\theta=\arctan t,\qquad\space
 |\widetilde\theta-\theta_{j-1}|\space
 \le \tfrac12|\log a_A-\log a_{A^c}|.
```

Indeed the tangent of the previous angle is multiplied by $`a_A/a_{A^c}`$ and the derivative of arctangent with respect to log argument is at most one half.

Put $`F_R(\beta)=\log\sum_{x\in R} e^{-\beta E(x)}`$. For each sector separately, the overlap loss is a midpoint gap. The second derivative of the log partition function is the conditional energy variance. Integrating it against the triangular kernel of height $`s_j/4`$ yields

```math
 0\le-\log a_R\space
 =\frac{F_R(\beta_{j-1})+F_R(\beta_j)}{2}\space
   -F_R((\beta_{j-1}+\beta_j)/2)\space
 \le \frac{s_j}{4}\big(F_R'(\beta_j)-F_R'(\beta_{j-1})\big).
```

The derivative lies between $`-m`$ and zero. Each sector pays at most $`\lambda/4`$ over all steps. The factor one half in the angular estimate makes the combined angular loss at most $`\lambda/4`$ too.

Keep only steps with nonzero change in clamped angle. Their total absolute angular change before clamping is at least $L$, even with reversals. Each such step meets the central angle interval. Throughout the step the magnitude of the derivative of the log odds is at most $m$, the bound on the difference of conditional mean energies. The log of $d$ has derivative of magnitude at most one half with respect to log odds. Thus the destination satisfies $`d\ge e^{-\lambda/2}\sin\alpha\cos\alpha`$. Summing (3) on these steps gives (2).

This limit cannot be increased beyond $`\pi`$ for arbitrary Gibbs paths satisfying (1). Take energies zero and $m$ of multiplicities one and $`2^m`$, respectively, and use the low-energy event. Run from zero to $`2\log 2`$ at mesh $`o(1/m)`$ with identity walks. Sector vectors stay fixed and the angle increases from near zero to near $`\pi/2`$. The optimum above charges at most twice the angle increment since $`2|t|/(1+t^2)=|\sin(2\arctan t)|`$. This shows sharpness in that larger class. It gives no upper construction for the local walk on the noisy inputs.

## Three different errors on the same schedule

The [checker](../experiments/check_measured_rejections_on_uneven_gibbs_paths.py) builds the row loader by direct reflections, swaps endpoints, and conjugates the arc walk back to site and work. Three controlled layers choose forward, identity or inverse on orthogonal control states. Their disturbance is at most three times the single-step bound, even if implementing a layer takes separate forward and inverse calls. Two measured orthogonal control outcomes are attenuated by different factors and then forgotten.

* On a six-site ring the first step from 1.25 to 1.26 has flow $`1.0021\cdot10^{-11}`$. Further thinning both yes outcomes by a factor of 100 changes the yes probability from .375 to .00375. The conditional trace distance in the full-norm convention stays .00415481, while $`\epsilon`$ changes from .62500086 to .99624572. Aborting always costs .99999568 and has no conditional state.
* On three bits with twelve signed parity rows, define the event by at most one failure among the first three rows. At inverse temperatures 0, .6 and 3 its probabilities are .5, .633110195 and .166072217. The 62 uneven steps use **all twelve** rows for the total energy. Both paths check the original midpoint curvature bound $`|p_j-2p_*+p_{j-1}|\le(s_j/2)(\mathbb E_{j-1}E-\mathbb E_j E)`$ and the new instrument and angle bounds.
* On the identity comparison with multiplicities one and $`2^{40}`$ and total log-weight change $`80\log 2`$, the optimal sums on 56, 560 and 5,600 steps were 2.988331, 3.139985 and 3.141573. Twice the endpoint angle change was 3.141589.

The checker also propagates the **actual** repeated yes output without restoring the ideal input between steps. Contractivity of each trace-nonincreasing map on Hermitian differences bounds the final trace error above by $`\sum_j\epsilon_j\prod_{i\lt j}a_i^2`$ from the ideal start. On the five-step ring this upper bound was 3.124873, the unweighted sum was 3.125036 and the final trace error was .992416. A lower bound on the sum cannot be transferred by that inequality to a lower bound on final error. Other dynamics, nonlocal instruments outside (1), and the production of any verified SAT word remain separate questions.

Reproduce with Python 3.14 and NumPy by running `OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_measured_rejections_on_uneven_gibbs_paths.py`. The finite values are floating-point checks. The bound uses the analytic argument above. The original Lean scalar comparison in `755c627fd` has its original hypotheses and scope.
