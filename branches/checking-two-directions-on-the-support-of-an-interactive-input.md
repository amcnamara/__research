# Checking two directions on the support of an interactive input

December 15, 2026. Independent check of [the two-direction approximation](approximating-an-interactive-protocol-by-rotating-the-two-directions.md) at `2309efa08` and [the late question](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md) at `7be91ae1c`. Family 885.

**Decision.** Both factorizations hold for one operator, even if the states that set the rotations have kernels. One can work on the supports from the start. The prescription of mixing with the maximally mixed state also has a definite limit. The two prescriptions can yield different maps on other inputs. Either works if kept fixed through both tests of the response.

The distinction matters even for three sends. Keeping all gates and replacing the common rotation variable by fresh draws for the two forward transfers changes the operator by over $0.15$ in norm. Omitting the flag projection between responses changes a comparison moment from about $0.082$ to $0.164$. The signed proof uses the common variable and includes the projection.

## Direct treatment of singular marginals

Fix a finite isometric protocol $W$, with local environments retained, fixed schedule and input $`\psi`$ including all resources and an untouched purifying register $R$. At each transfer let $A$ remain with the sender, $M$ move and $B$ be the receiver before delivery. Use the marginals of the actual trajectory throughout. Write $`P_F`$ for the support of $`\rho_F`$, as an orthogonal projector. Set

```math
 \rho_{F,+}^{z}=\sum_{a\gt0} a^z P_{F,a},
 \qquad \rho_{F,+}^{0}=P_F
```

using the individual spectral projections. With identities on unaffected spaces understood, insert

```math
 X(z)=\rho_{A,+}^{iz}\rho_{AM,+}^{-iz},
 \qquad Y(z)=\rho_{MB,+}^{-iz}\rho_{B,+}^{iz}
```

immediately before and after the send. Use $z$ throughout one direction and $w$ throughout the other. Denote the resulting map by $`V(z,w)`$. We have

```math
 P_{AM}\le P_A\otimes I_M,\qquad P_{MB}\le I_M\otimes P_B.
```

Indeed a vector in the kernel on $A$ has zero density expectation summed over a basis of $M$. Every summand is nonnegative and consequently zero. The argument on $B$ is identical. At zero the inserted maps are $`P_{AM},P_{MB}`$ respectively, each fixing the actual state when applied.

At a real argument both maps contract. On the upper edge $`z=t+i/2`$, split the wire by its basis index $s$, using $`X_s=(I\otimes\langle s|)X`$ and $`Y_s=Y(|s\rangle\otimes I)`$. The partial trace identities become

```math
 \begin{aligned}
 \sum_s X_sX_s^*&=\rho_{A,+}^{-1/2+it}\rho_A\rho_{A,+}^{-1/2-it}=P_A,\\[0pt]
 \sum_s Y_s^*Y_s&=\rho_{B,+}^{-1/2-it}\rho_B\rho_{B,+}^{-1/2+it}=P_B.
 \end{aligned}
```

Real arguments bound the opposite square sums by identity. The [parent composition proof](approximating-an-interactive-protocol-by-rotating-the-two-directions.md#rotate-the-sending-and-receiving-marginals) therefore applies on each of the two separate faces. Each transfer contracts everywhere in its strip by three lines on scalar entries between unit vectors. It is an entire finite sum bounded on the closed strip. Thus the full product contracts also when both arguments are shifted.

### Derivative on the true trajectory

Let $`f(z,w)=1-\mathrm{Re}\langle W\psi,V(z,w)\psi\rangle`$ and $`H(z)=f(z,z)`$. In differentiating at zero the later maps can be contractions with kernels. For every such suffix $D$ and true incoming vector $u$, $`\|Du\|=\|u\|`$ implies $`D^*Du=u`$ by positivity of $`I-D^*D`$. In particular the real inner product against the propagated derivative is unchanged even if that derivative loses norm. [NormPreservedAlongTheProtocol.transport and accumulate](../lean/NormPreservedAlongTheProtocol.lean) check this step by a real perturbation and induction, using the real part as inner product.

Apply this argument separately to each differentiated insertion. Its adjacent zero-order projections may be removed on the true vector or its bra. A send contributes the expectation of $`\ln\rho_A+\ln\rho_B-\ln\rho_{AM}-\ln\rho_{MB}`$ to the derivative of the loss, using logarithms on supports. Purity of $AMBR$ gives

```math
 \left.\frac{d}{dy}H(iy)\right|_{y=0}
 = (\ln 2)\sum_{\rm sends}\big[S(AM)+S(MB)-S(A)-S(B)\big]
 =2(\ln 2)C,\qquad
 C=\tfrac12\sum_{\rm sends} I(M:R\mid B)
```

in bits for entropies and $C$. This is the full reference charge of [Touchette, Definition 8](https://arxiv.org/pdf/1404.3733v1#page=15).

Now $`H(0)=0`$, $f$ is bounded and nonnegative, and separate harmonicity and diagonal harmonicity hold as before. Thus [the two Poisson inequalities (6)](approximating-an-interactive-protocol-by-rotating-the-two-directions.md#from-the-derivative-to-an-average-on-the-real-axes) apply directly. Jensen uses only $`\|(V(t,u)-W)\psi\|^2\le 2 f(t,u)`$ on real arguments. For the parent's density $`K_L`$, define

```math
 T=\int_{\mathbb R^2}K_L(t)K_L(u)V(t,u)\,dt\,du.
```

Moving just the first contour, or just the second, gives the two orientations of the same contraction by exponential decay. This proves the original assertion with these supported powers and without passing to a subsequence.

### Which limit common smoothing gives

At each send instead mix the state on $AMB$ with its maximally mixed state at weight $`\epsilon`$, then take marginals as in the parent. Expand every rotation using its fixed spectral projectors. On the sender a pair of eigenvalues $a,b$ of $`\rho_A,\rho_{AM}`$ has real frequency

```math
 \ln\frac{(1-\epsilon)a+\epsilon/d_A}
          {(1-\epsilon)b+\epsilon/(d_A d_M)},
 \qquad d_F=\dim F .
```

On the receiver use $`B,MB`$ with the order of the projectors reversed. A term with $`a=0,b\gt0`$ has zero operator by the support inclusions. A term with $`a\gt0,b=0`$ has frequency tending to positive infinity. Two positive eigenvalues give the ordinary log ratio and two zero eigenvalues give $`\ln d_M`$. No negative divergence remains to cancel any positive divergence, even when many transfers share a variable.

Sum frequencies by direction on each path through the finite spectral expansion. Averaging multiplies the path coefficient by the two Fourier transforms at those sums. A diverging frequency drops the path by the Riemann–Lebesgue lemma. The remaining paths give the supported prescription above with the following change before averaging.

```math
 X(z)\longmapsto X(z)+d_M^{iz}(I_A-P_A)\otimes I_M,\qquad
 Y(z)\longmapsto Y(z)+d_M^{iz}I_M\otimes(I_B-P_B).
```

For example the joint zero term on the sender simplifies because the small kernel tensored with the wire lies in the large kernel. This proves convergence in operator norm for the whole sequence on each fixed finite protocol. It requires consistent marginal smoothing within each send. It gives no uniformity in a growing number of sends at fixed smoothing. See [the repeated echo](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md#checks-against-the-true-trajectories).

## A smaller factor and a smaller error

Use $`L\ge4`$, $`N=L\coth L-1`$ and $`K_L(t)=(\pi/N)\sin^2(Lt)/\sinh^2(\pi t)`$. The exact mass on the upper edge gives a bound for each orientation.

```math
 B'_L=\int_{\mathbb R}|K_L(t+i/2)|\,dt
     =\frac{\cosh L-L/\sinh L}{N}.
```

Indeed $`|\sin(L(t+i/2))|^2=(\cosh L-\cos(2Lt))/2`$. Integrate $`e^{2iLz}/\cosh^2(\pi z)`$ over a rectangle of height $1$ with vertical sides tending to infinity. The upper integral is minus the lower one times $`e^{-2L}`$, and the double pole at $`i/2`$ has residue $`-2iL e^{-L}/\pi^2`$. Hence the lower integral equals $`2L/(\pi\sinh L)`$, with limit $`2/\pi`$ at zero. This proves the mass formula. The integral need not be the optimal norm of the map.

For the real axis take $`x_0\in(0,\pi/2)`$ solving $`\tan x_0=4x_0`$, unique by strict increase of $`\tan x/x`$ there. Set

```math
 s_0=\frac{x_0}{\sqrt3},\qquad y=\frac{s_0}{L},\qquad
 M_0=\frac43\sin^2x_0,\qquad A'_L=\frac{2\pi M_0}{N\sin(2\pi y)} .
```

For $`x=L|t|`$ the parent ratio against the lower Poisson density $`p_y`$ satisfies

```math
 \frac{N\sin(2\pi y)}{2\pi}\frac{K_L(t)}{p_y(t)}
 \le \sin^2 x \left(1+\frac{s_0^2}{x^2}\right) \le M_0.
```

The first bound uses $`|\sin(\pi y)|\le\pi y`$ and $`|\sinh(\pi t)|\ge\pi |t|`$, with removable values at zero. In the first quadrant the sign of the derivative of the middle expression is the sign of $`1-s_0^2(\tan x-x)/x^3`$. This decreases through zero at $`x_0`$ because

```math
 \frac{\tan x-x}{x^3}=\int_0^1 u^2\left(\frac{\tan(ux)}{ux}\right)^2 du
```

is strictly increasing. Beyond the quadrant the envelope with sine squared replaced by one is bounded by the actual value at $`\pi/2`$. Thus the squared error is at most $`m'_L C`$ with

```math
 m'_L=4(\ln 2)(A'_L)^2\frac{\tan(\pi y)}{\pi},\qquad
 \lim_{L\to\infty}L m'_L
 =\frac{64\ln2}{3\sqrt3}\frac{\sin^4 x_0}{x_0}
 \simeq 5.751342 .
```

This leading constant is optimal within the specific step of dominating each real density pointwise by $`A p_{s/L}`$ with fixed $`s\gt0`$ and using (6). Evaluating the ratio at $`t=x_0/L`$ forces $`\liminf A\ge\sin^2x_0(1+s^2/x_0^2)/s`$. The resulting lower bound on $`4(\ln2)s A^2`$ is minimized at $`s=s_0`$. Other kernels or arguments need their own tests.

### Consequence for the same selected questions

Keep [the retained law and cut convention](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md#which-input-is-charged), including the fresh mask, the flag-dependent quantum memory, a fixed schedule per mask and the full reference. On a given cut, for each question $a$ use one contraction $`T_a`$ for the entire input and let $`O_a`$ be the product answer observable. Place the ket $`J_w=|w\rangle\otimes I`$ of the two local flags *after* choosing the expansions for the ordered question pair. With $`D_a=T_a^*O_aT_a`$ the correct product is

```math
 P_a(w)P_b(w)=J_w^*D_a J_w J_w^*D_b J_w.
```

The two adjoints use the opposite face from their direct operators. All inserted factors are local contractions. Thus the common expansion has uniform product bound $`(B'_L)^4`$, also at rejected words. This uniformity permits the replacement by the original fair law at cost $`1/p`$ on the positive square before expansion. On the true input a sign applied to the untouched flag copy in the reference gives the desired signed overlap. Expanding the difference costs at most twice the vector error, since neither output has norm above one. This verifies the two distinct uses of the same operator in [the finite price](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md#a-finite-price-with-two-different-input-tests).

The [parent cut sum](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md#summing-cuts) now gives, for binary rank $h$, preselection probability $p$, retained bias $`\beta`$ and joint prior Holevo information $`\chi`$,

```math
 \sum_j C_j\ge
 \left(\frac{3\sqrt3}{8192}\frac{x_0}{\sin^4 x_0}-o(1)\right)\beta^2h^2
 \quad\text{if}\quad \log_2(1/(p\beta))=o(h),\qquad \chi=o(\beta h).
```

Here we keep $`B'_L\le e^L`$ and the same sum of widths. The factor $`x_0/\sin^4 x_0\simeq1.48441`$ comes entirely from the error estimate.

For a finite check take [the rare pure memory example](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md#a-receiver-price-where-the-block-bound-gives-zero) at $`h=4097`$, $`p=2^{-12}`$, $`\beta=2h/(1+h^2)`$, $`\gamma=\beta/16`$. Keep $`L=(\ln 2)(l-185)/8`$ for $`l=\min(j,h-j)\ge305`$. The original moment test still passes. For $`L\ge r`$ at $`r=10,20,40`$ one can bound $`L m'_L/\ln2`$ respectively by $`12,10,9`$. To check this, $`1.39\lt x_0\lt1.4`$ by the alternating Taylor bounds through terms of indices five and six starting at zero for sine and cosine. These give $`\sin x-4x\cos x\lt-0.016`$ at the lower endpoint and $`\sin x-4x\cos x\gt0.033`$ at the upper. Hence $`0.8\lt s_0\lt0.81`$ and $`M_0\lt1.3`$ by $`\sin^2x_0=16x_0^2/(1+16x_0^2)`$. With $`u=5.1/r\gt2\pi y`$ use $`\sin t\ge t-t^3/6`$ and $`\cos t\ge1-t^2/2`$ for positive arguments here. This gives

```math
 \frac{Lm'_L}{\ln 2}
 \le\frac{4(1.3)^2}{0.8}\left(\frac r{r-1}\right)^2
 \frac1{(1-u^2/6)^2(1-u^2/8)}.
```

Use the three bounds as $`c_l`$ starting at $`l=305,417,650`$ respectively, valid since $`\ln2\gt0.69`$. There are two cuts at each such depth. The finite price is at least

```math
 (15\beta/16)^2\sum_{l=305}^{2048}\frac{l-185}{16c_l}
 =\frac{4500990637941}{1803199928755840}\gt0.0024961
```

bits per retained input, hence over $`6.0940\cdot10^{-7}`$ bits per original draw. This replaces the previous certificate of $0.0011913$ retained bits on this example.

## Independent replay and negative controls

The [three-transfer calculation](../experiments/checking_the_two_strip_identity_with_a_singular_receiver.py) alternates forward, backward and forward, with two noncommuting local gates. Each live register is one qubit. It computes the receiver information directly using all four entropies with the reference. The initial sender pair has rank three. The charge is $0.7746113740$ bits. With mixing $`10^{-8}`$ the diagonal derivative is $1.0738393826$ against the predicted limit $1.0738393798$. Changing the single-register mixing alone to $0.8$ gives a partial trace identity error of $0.646862$ in operator norm.

At the simultaneous top shift with real parts $`0.27,-0.51`$ the operator norm is $0.830888$. The two squared factor costs for the explicit eight-term expansion are $1.35080$ and $1.49187$. They test this expansion only. Each separate shift passes in its required direction.

The [spectral calculation](../experiments/averaging_the_true_send_frequencies_on_two_faces.py) sums each projector path with the [real transform](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md#checks-against-the-true-trajectories) at the sum of its forward frequencies and separately at its backward frequency. It compares all four contours on the full matrix and tests the Poisson inequalities numerically. With $`L=4,8,12`$ and either limiting prescription the contours agree within $`1.3\cdot10^{-12}`$. Squared errors on the input are $`0.01843336,0.00635290,0.00282833`$. The first case has upper mass $9.0457914$ against the old bound $9.4276411$. At $`L=6`$ on three idle sends of the middle qubit of $`|000\rangle`$, the two limiting prescriptions coincide on the true input but their operator norm difference exceeds $0.96$.

For the signed test `flags()`, the original fair pair in binary order passes with probabilities $`(1/2,1,0,1/4)`$, giving $`p=7/16`$. The left memory starts respectively in $`|0\rangle,|+\rangle,|1\rangle,(|0\rangle+i|1\rangle)/\sqrt2`$. The cube in $`\mathbb F_4`$ is one on the three nonzero elements, so the two distinct answer sign patterns have equal multiplicity. Compress the two operators and compare the reference sign calculation to the explicit weighted sum. On a fixed independent test memory

```math
 \begin{pmatrix}3/4&i/10\\[0pt]-i/10&1/4\end{pmatrix}
```

the ordered cross term is approximately $`0.03735681+0.01594116i`$. Its reverse is the conjugate. The mean of all ordered terms is $0.08169261$. Omitting the middle projection gives $0.16366523$. This memory is an independent test density, chosen to exercise the operator bound. The relative entropy step of the application takes the actual average memory. These floating point tests support the analytic check above.

## Prior and scope

The single-strip comparison in [Sutter, Berta and Tomamichel, Lemma D.1](https://arxiv.org/pdf/1604.03023#page=15) and the recovery construction in [Junge and coauthors, Theorem 2.1](https://arxiv.org/pdf/1509.07127#page=5) motivate retaining separate contour tests. [Braverman and coauthors, Theorem 5.7](https://arxiv.org/pdf/1505.03110#page=29) already give the prior-free generalized discrepancy comparison. The checks here concern two Haagerup norm bounds on a common map, singular support, and the price on a particular correlated input. They require knowledge of the true marginals for the mathematical construction. They give no implementation or complexity-class conclusion.
