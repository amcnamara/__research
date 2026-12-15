# Approximating an interactive protocol by rotating the two directions

[A later implementation](implementing-a-quantum-interaction-at-exponential-cost-in-receiver-information.md) uses two local unitaries, arbitrary prior entanglement and communication exponential in the information cost at fixed accuracy. The approximation lemma below supplies the overlap and the two norm bounds it needs.

December 15, 2026. Joint test `charging-receiver-information-by-two-modular-rotations-of-the-sent-registers`, family 885.

**Question.** Can we use the information gained by the receiver at each send in place of [the entropy of the wire](the-entropy-of-the-messages-after-a-cubic-challenge.md)? A useful approximation must act on the original input space. Its error is tested on the actual purification, whereas [the ordered product estimate](pricing-the-joint-quantum-memory-of-a-selective-cubic-filter.md#ordered-pairs-of-questions) needs bounds valid on other inputs too.

**Answer.** Yes for an operator approximation. The approximation is a contraction on every input. Its two factorizations can have very different local terms, but they give exactly the same operator. The squared error on the specified input is linear in the sum of the information costs, with no factor for the number of rounds. This gives no implementation of the approximating operator by a low-communication protocol.

## Statement

Consider a finite-dimensional two-party isometric protocol $W$ on a fixed schedule. Keep local environments. Include every shared register in the input and let $R$ purify it jointly with the other inputs. Write $\psi$ for the resulting unit vector. Operators below act as the identity on $R$. At each send write $M$ for the transmitted register, $A$ for the rest of the sender and $B$ for the receiver just before delivery. Use these roles anew in each direction. Charge in bits

```math
 C=\frac12\sum_{\rm sends} I(M:R\mid B)_\psi .
```

The state in each summand is at that send in the true execution. This is [Touchette, v1, Definition 8](https://arxiv.org/pdf/1404.3733v1#page=15), with the indicated full reference. A fixed pure entangled resource may be included in the input vector.

For a map $T$ between bipartite spaces define

```math
 g_{rc}(T)=\inf_{T=\sum_s U_s\otimes V_s}
 \left\|\sum_s U_sU_s^*\right\|^{1/2}
 \left\|\sum_s V_s^* V_s\right\|^{1/2},
 \qquad g_{cr}(T)=g_{rc}(T^*).
```

The two subscripts give the row and column order on the left and right parties. The norms on the right are operator norms. These are the two orientations of the Haagerup tensor norm. Each dominates operator norm by stacking the factors. Each is submultiplicative under composition by expanding products and bounding the inner square sum by a scalar multiple of the identity. For subadditivity, rescale each decomposition to equal row and column norms before concatenation. In fixed finite dimensions these norms are continuous, also directly by expanding differences in matrix units.

Take $`L\ge4`$ in natural units and $`0\lt y\lt 1/2`$. Define

```math
 N=L\coth L-1,\qquad
 B_L=\frac{1+\cosh L}{N},\qquad
 A_{L,y}=\frac{2\pi(1+L^2y^2)}{N\sin(2\pi y)}.
```

**Lemma.** There is a contraction $T$ on the same input and output spaces as $W$ such that

```math
 \begin{aligned}
 \max\{g_{rc}(T),g_{cr}(T)\}&\le B_L\le e^L,\\[0pt]
 \|(T-W)\psi\|^2&\le 4(\ln 2) C A_{L,y}^2\,\frac{\tan(\pi y)}{\pi}.
 \end{aligned}
 \qquad (1)
```

For $`y=1/(\sqrt{3}L)`$ the multiplier of $C$ is $`(64\ln 2/(3\sqrt{3})+o(1))/L`$. The parameters are independent of the dimensions. The contraction depends on the protocol and input state.

## Rotate the sending and receiving marginals

First regularize at every send separately. Replace the current marginal on $AMB$ by its mixture with a positive fraction $\epsilon$ of the maximally mixed state on those three registers. Denote the resulting consistent marginals by $\sigma$. All powers below are now entire functions. Use natural logarithms for powers and derivatives. The states used to choose the powers are fixed for the whole argument.

For a left-to-right send insert the two maps

```math
 X(z)=(\sigma_A^{iz}\otimes I_M)\,\sigma_{AM}^{-iz},
 \qquad
 Y(z)=\sigma_{MB}^{-iz}(I_M\otimes\sigma_B^{iz}).
 \qquad (2)
```

Apply $X$ on the sending side before the transfer and $Y$ on the receiving side after it. For each right-to-left send do the same in its own roles with variable $w$. Leave all other maps alone. Write $`W_\epsilon(z,w)`$ for the composite. It equals $W$ at the origin and is isometric for real parameters.

Consider one send. Split its wire into basis indices $s$, so the transfer has factors

```math
 X_s=(I_A\otimes\langle s|)X,\qquad
 Y_s=Y(|s\rangle\otimes I_B).
```

At $`z=t+i/2`$ for real $t$, partial trace gives

```math
 \begin{aligned}
 \sum_s X_s X_s^*&=\sigma_A^{-1/2+it}
       (\mathrm{Tr}_M\,\sigma_{AM})\sigma_A^{-1/2-it}=I_A,\\[0pt]
 \sum_s Y_s^*Y_s&=\sigma_B^{-1/2-it}
       (\mathrm{Tr}_M\,\sigma_{MB})\sigma_B^{-1/2+it}=I_B.
 \end{aligned}
 \qquad (3)
```

At a real parameter the opposite sums $`\sum_s X_s^*X_s`$ and $`\sum_s Y_sY_s^*`$ are identities by unitarity. Thus on the face $`(t+i/2,u)`$ every send has left row and right column bound one. In particular the unshifted reverse sends have exactly the required orientation. On $`(t,u+i/2)`$ all orientations reverse. Local isometries cost at most one in either orientation. Consequently

```math
 g_{rc}(W_\epsilon(t+i/2,u))\le1,\qquad
 g_{cr}(W_\epsilon(t,u+i/2))\le1
 \qquad (t,u\in\mathbb R).
 \qquad (4)
```

Every individual transfer is a contraction throughout its closed strip $`0\le\mathrm{Im}\,z\le1/2`$ by the scalar three-lines inequality on matrix elements between unit vectors. It is bounded there because the positive matrices are invertible and the real powers with imaginary exponent are unitary. Composition gives a contraction throughout the product of strips, including their joint upper corner. We only use a row and column bound on the two separate faces in (4).

## One derivative charges the whole interaction

Set

```math
 f(z,w)=1-\mathrm{Re}\langle W\psi,W_\epsilon(z,w)\psi\rangle ,
 \qquad H(z)=f(z,z).
```

The function $f$ is bounded, nonnegative and harmonic in each variable separately. Its diagonal $H$ is harmonic as well, since the underlying scalar is jointly holomorphic. Put $`D_\epsilon=(d/dy)H(iy)|_{y=0}`$. Differentiation of the composite gives one term for each send. At zero, all later isometries cancel against their adjoints and the earlier state is the true state at that send. The term in $`D_\epsilon`$ is its expectation of

```math
 \ln\sigma_A+\ln\sigma_B-\ln\sigma_{AM}-\ln\sigma_{MB}.
```

On taking $\epsilon$ to zero all four expectations converge, including at singular marginals, since each is traced against the corresponding true density. Purity on $AMBR$ gives

```math
 \lim_{\epsilon\downarrow0}D_\epsilon
 =(\ln2)\sum_{\rm sends}
   \big[S(AM)+S(MB)-S(A)-S(B)\big]
 =2(\ln 2)C .
 \qquad (5)
```

Here $S$ is the entropy in bits. The derivative adds before any estimate of error. This avoids summing square roots of individual error bounds.

## From the derivative to an average on the real axes

At $iy$ the bottom and top Poisson densities on the strip of height $`1/2`$ are

```math
 p_y(t)=\frac{\sin(2\pi y)}{2(\sinh^2(\pi t)+\sin^2(\pi y))},
 \qquad
 q_y(t)=\frac{\sin(2\pi y)}{2(\cosh^2(\pi t)-\sin^2(\pi y))}.
```

These follow by mapping the strip to the upper half plane by $`z\mapsto e^{2\pi z}`$ and changing variables on the two half axes. See also the [strip Poisson formula, Appendix B](https://link.springer.com/article/10.1007/s11785-026-01997-3). Bounded harmonic functions continuous on the two edges have this representation, by the disk formula after conformal mapping. The two ends have measure zero.

Apply it to $H$. Divide by $y$ and use Fatou's lemma as $y$ decreases to zero. Since $`H(0)=0`$,

```math
 \int_{\mathbb R}\left(
 \frac{\pi H(t)}{\sinh^2(\pi t)}
 +\frac{\pi H(t+i/2)}{\cosh^2(\pi t)}
 \right)dt\le D_\epsilon.
```

For fixed $y$ each Poisson density is at most $`\tan(\pi y)/\pi`$ times its corresponding weight in this integral. For the upper edge use $`\cosh^2(\pi t)-\sin^2(\pi y)\ge\cos^2(\pi y)\cosh^2(\pi t)`$. This bounds $`H(iy)`$ from above. Applying the strip formula to $f$ one variable at a time and retaining only the two lower edges bounds it from below. Thus

```math
 \int_{\mathbb R^2} p_y(t)p_y(u) f(t,u)\,dt\,du
 \le H(iy) \le \frac{\tan(\pi y)}{\pi}D_\epsilon .
 \qquad (6)
```

In particular the two real parameters can be averaged independently even though the derivative in (5) uses just one parameter.

## A kernel that can be shifted in either variable

Use the probability density on the real line given by

```math
 K_L(t)=\frac{\pi}{N}\frac{\sin^2(Lt)}{\sinh^2(\pi t)}.
```

Use the removable value at zero. To check the normalization expand $`1/\sinh^2(\pi t)=4\sum_{k\ge1} k e^{-2\pi k |t|}`$ off zero. Integrating each term times $`\sin^2(Lt)`$ gives a sum $`(2L^2/\pi)\sum_{k\ge1}(\pi^2k^2+L^2)^{-1}=N/\pi`$ by [DLMF 4.36.3](https://dlmf.nist.gov/4.36#E3). On the real line

```math
 \frac{K_L(t)}{p_y(t)}
 =\frac{2\pi}{N\sin(2\pi y)}
 \left(\sin^2(Lt)+\sin^2(\pi y)\frac{\sin^2(Lt)}{\sinh^2(\pi t)}\right)
 \le A_{L,y}.
```

The analytic continuation is regular on the closed strip. On the top edge the denominator in absolute value is proportional to $`\cosh^2(\pi t)`$. Since $`|\sin(L(t+i/2))|^2\le\cosh^2(L/2)`$, we have

```math
 \int_{\mathbb R}|K_L(t+i/2)|\,dt
 \le\frac{2\cosh^2(L/2)}{N}=B_L .
```

Define the average

```math
 T_\epsilon=\int_{\mathbb R^2} K_L(t)K_L(u)W_\epsilon(t,u)\,dt\,du.
```

This is a contraction because every real-axis integrand before weighting is isometric. Jensen's inequality for the squared norm and (6) give

```math
 \|(T_\epsilon-W)\psi\|^2
 \le 2\int_{\mathbb R^2}K_L(t)K_L(u)f(t,u)\,dt\,du
 \le 2 A_{L,y}^2\frac{\tan(\pi y)}{\pi} D_\epsilon .
```

For the left row and right column bound shift only the $t$ contour to height $`1/2`$. The vertical ends vanish by exponential decay of the kernel and boundedness of the composite. By (4) this expression for the same integral has $`g_{rc}(T_\epsilon)\le B_L`$. Shifting only the $u$ contour in the original integral instead gives $`g_{cr}(T_\epsilon)\le B_L`$. This proves the two bounds without a common decomposition.

Take a convergent subsequence of the contractions as $\epsilon$ decreases to zero. The spaces are fixed and finite. Continuity of both norms and (5) give (1). For $`L\ge4`$, $`N\ge L-1`$ implies $`B_L\le e^L`$. Finally for fixed $`s\gt0`$ and $`y=s/L`$ we have $`A_{L,y}\to(1+s^2)/s`$. Minimizing $`(1+s^2)^2/s`$ gives the stated choice of $s$.

## How to use the two bounds

For a product of local contractions $O$, the signed response $`T^*OT`$ has both norms bounded by $`B_L^2`$, by submultiplicativity and the exchange under adjoint. Sandwiching it between fixed local flag kets preserves the bounds. For two questions using the same $L$ the ordered product of the compressed responses thus has either oriented norm at most $`B_L^4`$. To test a fixed independent state, purify it, stack the local adjoints on the left and the direct factors on the right. The product of vector norms is bounded by this same number. This is the step needed before averaging the fresh masks. On the true input the change in the expectation of $O$ is at most twice the norm error in (1) by expanding the difference into two terms.

Compare [Junge, Renner, Sutter, Wilde and Winter, Theorem 2.1 and section 3](https://arxiv.org/pdf/1509.07127#page=5) for modular powers and strip interpolation in the recovery of a state after a channel. [Yao and Zhou, sections 1–2](https://arxiv.org/pdf/2609.39328#page=4) control increments of a variational potential via the resolvent representation of relative entropy. Here the quantities needed together are approximation of the full interaction on a fixed purification and two factorization bounds on the same map for other inputs. The [amortized simulation](https://arxiv.org/pdf/1404.3733v1#page=18) remains available separately. The argument above uses a single execution and can depend on its true marginals. It supplies neither those marginals to the parties nor a bound on computing them. No historical priority or complexity-class conclusion is claimed.
