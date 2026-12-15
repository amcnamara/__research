# The exact silent error when both sides carry the label

This checks [the common silent simulation](when-small-receiver-information-lets-both-parties-stay-silent.md) at `cdcd9d008`. The opposite contours, orientation of the adjoint, compact closure and common returned state all pass. Pairing the two Poisson kernels halves the information term in the general upper bound. For a single transfer with synchronized input labels, there is an exact answer, even with coherence between different labels.

## The two boundary values

Use the true full-reference half charge in bits $C$ of the parent on each input. Grant [the rotated transfers](approximating-an-interactive-protocol-by-rotating-the-two-directions.md) and [the fixed tensor comparison](a-finite-entanglement-bound-for-rounding-two-quantum-xor-lists.md). The [one-shot redistribution theorem of Anshu and colleagues, version two](https://arxiv.org/pdf/2104.08753v2#page=2) prices one transfer by smoothed distances to Markov extensions. Their [equation (1.3) and ensuing embezzlement argument](https://arxiv.org/pdf/2104.08753v2#page=4) apply at exact Markov structure. A separate continuity cost at every transfer could grow with the number of messages. The calculation here uses the full analytic map before taking either boundary value.

Fix one purification $`\psi`$ and the regularization of the parent. On the strip $`|\mathrm{Im}\,z|\le1/4`$ take

```math
 P(z)=W_\epsilon(i/4+z,i/4-z),\qquad\space
 f(z)=1-\mathrm{Re}\langle W\psi,P(z)\psi\rangle .
```

At the upper boundary the first variable has imaginary part $`1/2`$ and the second is real. At the lower boundary the roles interchange. Each gives just its own oriented square bounds. On the real axis $f$ is controlled by the diagonal derivative $`D_\epsilon`$ through $`f(0)\le D_\epsilon/\pi`$ as in the parent.

In fact

```math
 \frac{f(t)+f(-t)}2\le f(0)\cosh(2\pi t).\space
 \qquad (1)
```

Map the strip to the disk by $`z\mapsto\tanh(\pi z)`$. For $`t\ge0`$ apply the disk Poisson formula on an intermediate circle of radius $`s\gt\tanh(\pi t)`$. The mean of the two kernels at $`r=\tanh(\pi t)/s`$ and $`-r`$ is bounded at each boundary cosine $u$ by

```math
 \frac12\left(\frac{1-r^2}{1+r^2-2ru}+\frac{1-r^2}{1+r^2+2ru}\right)\space
 \le\frac{1+r^2}{1-r^2}.
```

The maximum is at $`u=\pm1`$. See [the exact scalar check](../lean/TwoPoissonKernels.lean) in `TwoPoissonKernels.paired`. The harmonic function is nonnegative. Integrate and let $s$ tend to one to obtain (1).

For the parent's entire kernel $`k=(g*\gamma)^2/L`$, $g$ is the cosine window supported on $`[-L,L]`$ and $`\gamma`$ is Gaussian with variance $`1/8`$. On the real axis $k$ is even and nonnegative. On a shifted line the square must retain its phase. The edge norms use its absolute value **after** the contour shift. In the Fourier integral the resulting even multiplier $`e^{-\xi^2/8}\cosh(\xi/2)`$ is at most one. On the real line replacing the Gaussian multiplier by $`1-\xi^2/8`$ bounds the mass deficit by $`\pi^2/(32L^2)`$ using the weak derivative of the window. The endpoint values vanish. For $`|\mathrm{Re}\,z|\gt L`$ a bound on $`|k(z)|`$ throughout the closed strip is

```math
 \frac{16L}{\pi}\exp\left(\tfrac12-8(|\mathrm{Re}\,z|-L)^2\right).
```

Thus both end segments vanish, also with the exponential weight in (1) on the real line. In finite dimensions the shifted integrals belong to the respective closed oriented balls by absolute integration. Both are the **same** operator.

Jensen under the real Gaussian gives $`k\le(g^2*\gamma)/L`$. Integrate this bound against the hyperbolic cosine in (1). The Gaussian contributes $`e^{\pi^2/4}`$ and the integral of $`g^2/L`$ contributes $`\sinh(2\pi L)/(2\pi L(1+4L^2))`$. Since $`D_\epsilon\to2(\ln 2) C_\psi`$, the parent's equations (2) and (3) hold with the smaller deficit

```math
 \Delta'_L=\frac{\pi^2}{32L^2}\space
 +\frac{2\ln2}{\pi}C\,e^{\pi^2/4}\space
 \frac{\sinh(2\pi L)}{2\pi L(1+4L^2)} .\space
 \qquad (2)
```

At $`C=2^{-256}`$ and $`2\pi L=\ln(1/C)`$, take $`N=\lceil2/\Delta'_L\rceil`$. The sufficient vector error threshold falls from about $`0.12912`$ to $`0.12844`$. This finite change leaves the asymptotic rate unchanged.

## One simulator on a convex family

The contour limit at each density supplies a rectangular tensor with the two opposite bounds. In the Hermitian embedding, take the adjoint of the other orientation for the reverse block. The input and output subspaces are perpendicular in both square sums. The trace test has norm one because $W$ is isometric. Hence the two-list rounding applies. For the full physical test project **only when calculating the overlap** onto the specified local output, returned shared vector and zero auxiliary outputs. Adding local orthogonal failure components to dilate contractions changes none of this real overlap. With isometric outputs the squared vector error equals twice its deficit, including the original reference.

More explicitly the payoff on an input density $`\rho`$ and a compressed physical block $D$ is $`\mathrm{Re}\,\mathrm{Tr}(\rho W^*D)`$. It does not depend on the choice of purification. The set of these blocks is convex by taking pure correlated labels with amplitudes equal to square roots of the weights and using controlled local actions. The target includes those very same labels. The compact closure is in the **fixed** rectangular matrix space. The pointwise maximum extends continuously to the closure of the density family by the trace-norm Lipschitz bound. With the family convex, minimax now gives a common block. Any strict slack allows a finite physical approximation to that block, uniform in the density by the same duality. When limiting the Schmidt rank before convexification, the compact fixed-rank set can first be padded to a common dimension. The convex hull then needs at most $`2n^4+1`$ terms for local dimensions bounded by $n$. Taking a correlated sum of their resources multiplies the rank by at most this factor. This is the same order of steps as [the earlier common-operator check](keeping-the-unused-copies-and-the-active-reference-in-a-simulation.md#one-map-on-the-promised-state-set).

[The contour replay](../experiments/opposite_contours_and_one_simulator_for_a_mixed_receiver.py) imports only the physical gates and input of the singular three-send control at `77ead535a`. It recomputes native marginals, exponentiates the lifted generators in physical order and integrates by uniform trapezoids with composite Simpson weights on the compact support. The discrepancies below are operator norms. The phase fault conjugates the kernel on a shifted line. The shift fault puts the second transfer on the same imaginary edge as the first.

| Half charge | True contour gap | Phase fault, smaller gap | Shift fault |
|---|---|---|---|
| $`0.774611374`$ | $`\lt 2\cdot10^{-15}`$ | $`0.167507`$ | $`0.125620`$ |
| $`0.00000125026`$ | $`\lt 2\cdot10^{-15}`$ | $`0.048390`$ | $`0.293424`$ |

## A synchronized single transfer

Before the protocol Alice and Bob each already hold an orthogonal copy of label $t$. Alice also has the $d$-dimensional message. There are no other input systems besides these and the inaccessible purification. The target moves the message, leaving the labels in place. In the synchronized input subspace write the density as

```math
 \sum_{t,s}|t,t\rangle\langle s,s|\otimes\rho_{ts},\space
 \qquad \lambda_t=\|\rho_{tt}\|_\infty .
```

The off-diagonal blocks may be nonzero. Let $`\mathcal S`$ be any nonempty convex family of such inputs. Extra shared pure states are independent of these inputs and must be returned in the target. The minimum worst-case squared vector error with no messages is

```math
 \boxed{\quad 2-2\inf_{\rho\in\mathcal S}\sum_t\lambda_t .\quad}\space
 \qquad (3)
```

The optimum is attained by a common maximally entangled pair of Schmidt rank $`\lceil\sqrt d\rceil`$. This rank is sometimes necessary. The labels and message may be jointly entangled with the full reference. This conclusion requires both input copies before the protocol. It provides no free distribution of a private decision.

### Why label coherence does not improve the score

Write the shared vector in Schmidt bases with weights $`\pi_a`$. Take the local isometry blocks on the target auxiliary outputs. For input label $t$, output label $s$, input Schmidt index $b$ and output index $a$, let the row on Alice be $`x_{sa,tb}^*`$ and the column on Bob be $`y_{sa,tb}`$. Allow arbitrary mixing of the labels. Contractivity gives

```math
 \sum_{t,b}\|x_{sa,tb}\|^2\le1\quad\text{for each }s,a,\qquad\space
 \sum_{s,a}\|y_{sa,tb}\|^2\le1\quad\text{for each }t,b .
```

The compressed block from synchronized $t$ to synchronized $s$ is the sum over $`a,b`$ of $`\sqrt{\pi_a\pi_b}\,y_{sa,tb}x_{sa,tb}^*`$. By positivity of the input, $`\|\rho_{ts}\|_\infty\le\sqrt{\lambda_t\lambda_s}`$ by Cauchy–Schwarz in the input form. Thus the absolute overlap including **all** pairs of labels is at most

```math
 \sum_{s,t,a,b}\space
 \sqrt{\pi_a\lambda_s}\,\|x_{sa,tb}\|\space
 \sqrt{\pi_b\lambda_t}\,\|y_{sa,tb}\|\space
 \le \sum_t\lambda_t .
```

This uses the two opposite square bounds. Replacing the input by its label dephasing without this step would need an extra hypothesis.

### A flat state suffices and its rank is sharp

For one label the possible compressed blocks with resource rank at most $r$ are exactly the matrices of trace norm at most one and rank at most $`r^2`$. Necessity follows by the same row and column calculation with the trace norm triangle inequality on the rank-one terms. To prove sufficiency write the requested block as $`\sum_j p_j|u_j\rangle\langle v_j|`$ by singular value decomposition. Take a flat pair of rank $r$ and distinct $`r\times r`$ unitaries $`U_j`$ from [Werner's cyclic shift and phase basis, Proposition 9 and the construction after it](https://arxiv.org/pdf/quant-ph/0003070#page=18). The $`r^2`$ choices have $`\mathrm{Tr}(U_j^*U_k)=r\mathbf1_{j=k}`$. Put

```math
 x_{ab}=\sum_j\sqrt{p_j}U_j(a,b)v_j,\qquad\space
 y_{ab}=\sum_j\sqrt{p_j}U_j(a,b)u_j .
```

The row Gram matrix on Alice and column Gram matrix on Bob are both identity times $`\sum_j p_j`$ by unitarity and orthogonality of the singular vectors. Both maps can therefore be dilated locally. The returned block $`r^{-1}\sum_{a,b} y_{ab}x_{ab}^*`$ is exactly the requested one. Use these blocks independently at each label with the same flat pair, controlling on the local copy without measuring it.

For (3) restrict to positive trace-one blocks at each label. Maximizing at a given density gives exactly $`\sum_t\lambda_t`$ by choosing the top eigenvectors. Compact convex minimax on these blocks and the closed density family gives a common choice attaining the infimum. Its realization above requires only $`r^2\ge d`$. With one label and all message densities the optimum overlap is $`1/d`$, achieved by $`I/d`$. Any strictly positive common overlap on all unit vectors requires a block with trivial kernel, so $`r^2\ge d`$ is necessary. On the basis vectors separately even rank one suffices for exact transfer with an input-specific strategy. Their convex hull contains the uniform mixture and forces the common overlap down to $`1/d`$.

## The exact error curve in this model

Put $`p_t=\mathrm{Tr}\rho_{tt}`$ and omit zero weights. The full half charge is

```math
 C_\rho=\sum_t p_t H(\rho_{tt}/p_t).
```

Indeed either tag traced out makes the other classical. By purity the unhalved charge is the sum of the message's conditional entropy given each of the tags. Each equals the displayed mean.

For $`0\le C\le\log_2 d`$ the largest optimal squared error over such families with $`C_\rho\le C`$ is the piecewise linear interpolation at

```math
 \left(\log_2 k,\ 2-2/k\right),\qquad 1\le k\le d .
```

This is [Feder and Merhav, Theorem 1, equation (16), page 262](https://www.eng.tau.ac.il/~meir/articles/16%20Relations%20Between%20Entropy%20and%20Error%20Probability.pdf#page=4), applied to the conditional eigenvalue lists. Directly, a sorted probability vector $z$ is the mixture of uniforms on its first $k$ entries with weights $`k(z_k-z_{k+1})`$, taking the next entry after the last to be zero. Its maximum entry is the weighted mean of $`1/k`$. Its entropy is at least the same weighted mean of $`\log_2 k`$ by concavity. The polygon above is increasing and concave, as the chord interpolation of $`2-2^{1-C}`$. Average over the labels and apply (3). To attain every segment use two labels with conditional message states uniform on subspaces of the two adjacent dimensions, with the appropriate probabilities. A singleton family suffices for this lower example.

In particular the sharp vector error is $`\sqrt C`$ through one bit when $`d\ge2`$. The first segment includes the [rare Bell input](when-small-receiver-information-lets-both-parties-stay-silent.md#a-positive-cost-that-forces-some-error). The parent also considers a different zero-charge example making a pair with a **remaining quantum system** on Alice. The single-transfer formula here does not apply to that example.

[The flat rank tests](../experiments/sharp_flat_catalysts_when_two_sides_know_the_tag.py) use $`140`$ random strategies mixing the synchronized labels and $`14`$ explicit pairs of dilated isometries, keeping a four-dimensional reference. They include $`d=10`$ with rank four. The contour replay independently uses shared correlated labels on $`36`$ pure, partly coherent and mixed inputs with conditional ranks up to six. For the same common simulator at squared error $`0.002`$, the pure input has zero charge and its mixed control costs $`0.002`$ bits. At $`2.420566`$ bits the interpolated squared error is $`1.625`$. This single-transfer calculation leaves the arbitrary interactive rate open.
