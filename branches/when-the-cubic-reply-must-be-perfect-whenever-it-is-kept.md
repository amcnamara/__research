# When the cubic reply must be perfect whenever it is kept

[Perfect correction with no rejection](correcting-a-fully-supported-noisy-cubic-answer.md) costs the square root of the crossover probability times the quadratic cut scale in the noisy example. The perfect phase allows a true reverse charge.

Require zero wrong replies and allow rejection after interaction. In the [uniform mask model](when-a-uniform-cubic-question-is-correlated-with-the-private-input.md), let the joint information between the question and the entire private input be at most $`(1-\delta)p\ln2`$ nats. Here $p$ is the actual probability of a reply, $`0\lt\delta\le1`$ and $`\log(1/(\delta p))=o(h)`$. Use the fair product marginal on the flags independent of the joint memory. Then the total receiver information on one attempt satisfies

```math
 \sum_j C_j=\Omega\!\left(\frac{\delta p h^2}{1+\ln(1/\delta)}\right).
```

The previous three-outcome estimate paid $`\delta^2`$. The [bounded tilt](charging-the-deficit-of-joint-information-in-a-cubic-answer.md) instead pays $`\delta`$ at biases bounded away from one, but its constant diverges here. We obtain the displayed estimate by separating the incorrect subspace from both the correct and the rejected outcomes. The logarithmic factor is necessary for the abstract comparison by squared isometry error. We have no interacting protocol that realizes the corresponding saving. The best upper bound here remains $`O(\delta p h^2)`$.

## A comparison with a vacant answer direction

[Audenaert, Theorem 1 (6) and the commuting equality pair (7)–(8)](https://arxiv.org/pdf/quant-ph/0610146v1#page=2) give sharp entropy continuity and the binary entropy loss in two dimensions. This suggests testing the exact endpoint with a small wrong probability. The given distance in that theorem is trace distance. Here a particular change of output realizes the loss at the scale of **squared** vector error.

Order four coordinates as correct, wrong, rejected and a second correct answer. Fix $`0\lt q\lt1/2`$. On the fitted output let

```math
 \rho=\mathrm{diag}(p(1-q),pq,1-p,0),\qquad
 \tau=\mathrm{diag}(p/2,p/2,1-p,0).
```

The signed mass under $`\tau`$ is zero. Write $`H(q)=-q\ln q-(1-q)\ln(1-q)`$. Then $`D(\rho\Vert\tau)=p(\ln2-H(q))`$. A right-angle rotation $U$ of the wrong coordinate to the vacant correct one gives an always correct reply when kept, without changing $p$. It costs

```math
 e=\|(U-I)\sqrt\rho\|_2^2=2pq.
```

The missing entropy divided by $e$ is $`H(q)/(2q)`$, unbounded as $q$ decreases. With $`\delta=H(q)/\ln2`$, the error has order $`\delta p/\ln(1/\delta)`$. An incomplete rotation leaving fraction $s$ on the wrong coordinate costs $`2pq(1-\sqrt s)`$ and has wrong mass $`pqs`$. Positive $s$ violates the exact promise. These diagonal states and the unitary only test the information inequality. They do not specify a distributed implementation of the rotation.

## Pinching and retaining the correct and rejected directions together

Let $`C,B`$ be the orthogonal projectors onto the correct and wrong replies. Write $`G=I-B`$. These projectors include the external target comparison. Use general density operators $`\rho,\tau`$ supported as $`\mathrm{supp}(\rho)\subseteq\mathrm{supp}(\tau)`$. Assume that $U$ is unitary with $`\mathrm{tr}(B U\rho U^*)=0`$, and write $`p=\mathrm{tr}(C U\rho U^*)`$. For $`0\lt\theta\lt1`$, put

```math
 a=\ln(2-\theta),\qquad r=-\ln\theta,\qquad
 T=D(\rho\Vert\tau)+(1-\theta)\mathrm{tr}((C-B)\tau).
```

We show

```math
 a p\le T+(131+r)e .
 \qquad (1)
```

Put $`b=\mathrm{tr}(B\rho)`$, $`F=a C`$ on $G$, and use subscripts for the unnormalized compressions $`\rho_G=G\rho G`$ and similarly for the other blocks. By [Müller-Hermes and Reeb, v3 Theorem 1](https://arxiv.org/pdf/1512.06117v3#page=2), pinching into $`G,B`$ can only decrease relative entropy. The two subnormalized expressions

```math
\begin{aligned}
 S_G&=D(\rho_G\Vert\tau_G)-\mathrm{tr}(\rho_G F)
       +\mathrm{tr}(\tau_G e^F)-\mathrm{tr}\rho_G,\\[0pt]
 S_B&=D(\rho_B\Vert\tau_B)+r b+\theta\,\mathrm{tr}\tau_B-b
\end{aligned}
```

are nonnegative. For either pair $D$ denotes the unadjusted trace of the log difference against its first argument. For $`S_B`$ this is the nonnegative generalized entropy relative to $`\theta\tau_B`$. For $`S_G`$ use the [fixed test and commutator transport](charging-the-deficit-of-joint-information-in-a-cubic-answer.md#moving-the-commutator-to-the-actual-state). The same proof applies to arbitrary positive masses. In the root comparison use the scalar inequality $`s\ln(s/t)+t-s\ge0`$ after normalizing the two operators, with $`s=\mathrm{tr}\rho_G`$ and $`t=\mathrm{tr}(M^2)`$. More explicitly, [the affinity inequality (2.9)](https://arxiv.org/pdf/1402.3840v2#page=4) gives

```math
 D(\rho_G\Vert M^2)\ge-2s\ln\!\left(\frac{\mathrm{tr}(\sqrt{\rho_G}M)}{s}\right)
 \ge 2s-2\mathrm{tr}(\sqrt{\rho_G}M).
```

The zero-mass case is immediate. Take $`\tau_G`$ positive definite first and pass to the supported limit. Thus with $`R=\sqrt{\rho_G}`$ there are nonnegative $`x,y`$ such that

```math
 x^2+y^2\le S_G,\qquad
 z=\|[R,F]\|_2\le 2a x+\sqrt8\,\exp(2a)y.
```

One can take a convergent subsequence of the bounded pairs in the singular limit. Adding the two pinched slacks gives

```math
 S_G+\mathrm{tr}(\rho_G F)\le T+r b.
 \qquad (2)
```

This is where the full coefficient $r$ is restricted to the wrong mass.

## Why a conditional normalization is unnecessary

Set $`X=G\sqrt\rho,\ Y=U\sqrt\rho,\ \Delta=Y-X`$. Perfect conditional correctness gives $`BY=0`$, so

```math
 \|\Delta\|_2^2+b=e,\qquad
 Y^*Y-X^*X=\sqrt\rho B\sqrt\rho\succeq0.
```

Write the left polar decomposition $`X=RL`$ with $L$ a contraction and $`XL^*=R`$. The change of the bounded test has quadratic term $`\mathrm{tr}(F\Delta\Delta^*)\le a\|\Delta\|_2^2`$ and cross term $`2\mathrm{Re}\,\mathrm{tr}(\Delta L^* R F)`$. Interchange $`R,F`$ in this last expression, paying at most $`2\|\Delta\|_2 z`$. The resulting expression is

```math
 \mathrm{tr}\big((Y^*Y-X^*X-\Delta^*\Delta)L^* F L\big)\le a b,
```

by the positive difference of trace $b$. Hence

```math
 a p-\mathrm{tr}(\rho_G F)\le a e+2\|\Delta\|_2 z .
```

Use (2) and absorb the last term by completing squares against $`x^2+y^2`$. This gives (1), since $`a+4a^2+8\exp(4a)\le\ln2+4(\ln2)^2+128\lt131`$. [Lean](../lean/PinchTheWrongReply.lean) checks `PinchTheWrongReply.absorb` and `charge` from these scalar premises. A positive actual wrong mass invalidates both $`BY=0`$ and the stated split of $e$.

## Application to the actual charge

The question is a uniform public binary functional $A$ asking for $`(-1)^{A(x^3)}`$, where $x$ is an affine function of the flag word $W$ of binary rank $h$. The flags have a fair product marginal independent of the joint memory $E$. Charge $`I(A:WE)`$ using the entire private input. The protocol gives local signs or rejects. Only the external comparison sees the target. At each cut the half receiver charge $`C_j`$ in bits uses the full conditional purification, the mask probabilities and every actual send, including on failures.

Use the [same two fitted outputs with a reject space](charging-the-deficit-of-joint-information-in-a-cubic-answer.md#returning-to-the-cubic-answer). Thus $`\rho`$ is the fitted output on the true source, $`\tau`$ uses the same isometry on the independent source $`\rho_A\otimes\rho_{WE}`$, and $U$ maps the fitted output isometry to the actual one. Include a classical flag copy for testing and trace out the rest of the purification in (1). Then

```math
 D(\rho\Vert\tau)=I(A:WE)\le(1-\delta)P,\quad
 P=p\ln2,\quad e\le m_L C_j,\quad
 \mathrm{tr}((C-B)\tau)\le B_L^2 2^{-R_j}.
```

Here $`R_j=(l-1)/2`$, $`l=\min(j,h-j)`$ after the $j$-th independent column, with $`B_L\le\exp(L)`$ and $`m_L`$ the squared-error coefficient for the overlap before Jensen. If the last upper bound is at most $`\delta p/8`$, take $`\theta=\delta/4`$. Then $`ap\ge (1-\delta/4)P`$ since $`-\ln(1-\delta/8)\le\delta/7\lt\delta\ln(2)/4`$, and $`T\le(1-3\delta/4)P`$. It follows that

```math
 C_j\ge\frac{\delta p\ln2}{2(131+\ln(4/\delta))m_L}.
 \qquad (3)
```

Use $`L=(\ln2)(R_j-D)/2`$ above $`\sqrt h`$, where $`D=o(h)`$ grows faster than $`1+\log(1/(\delta p))`$. The [same bandwidth sum](charging-the-deficit-of-joint-information-in-a-cubic-answer.md#returning-to-the-cubic-answer) at $`y=1/(\sqrt3L)`$ has $`\sum 1/m_L=(3\sqrt3/1024+o(1))h^2`$, proving the lower bound. The result also applies at any cut meeting the same signed-mass hypothesis by another valid estimate. Merely having a uniform marginal mask is insufficient.

## A genuine return with a final filter

Use the [padded nonzero label](when-a-uniform-cubic-question-is-correlated-with-the-private-input.md#a-silent-source-at-the-threshold) with $h$ variable bits. Set a shared silent mode with probability $`(1-\delta)p`$. Its one-bit advice is the target multiplied by a private fair pad, and the pad site always gives the exact sign. This uses precisely the allowed dependence. On a disjoint mode of probability $`\delta p/(2t)`$, run the [coherent return](information-received-after-a-late-cubic-parity-challenge.md#what-the-return-costs) with active coin probability $`0\lt t\le1/2`$. Choose $t$ so the two mode probabilities sum to at most one. Otherwise reject without interacting. Orthogonal mode copies persist at both ends with the same scheduled messages, using dummies on inactive branches.

After uncomputing the message, the home coin is $`\sqrt{1-t}|0\rangle+S\sqrt t|1\rangle`$ with the true sign $S$. Accept by the diagonal filter with amplitudes $`\sqrt{t/(1-t)},1`$ and read the sign in the complementary basis. This reports with probability $`2t`$ and never errs. This is unambiguous discrimination. The two states have overlap $`1-2t`$, giving exactly the [Ivanovic–Dieks–Peres rate for equal priors, (18)](https://arxiv.org/pdf/quant-ph/9808018v1#page=3). The filter works with that same success probability on each sign, regardless of the actual sign prior. The overall reply rate is exactly $p$. Decreasing the first amplitude by a relative $`2^{-8}`$ gives a wrong mass $`t\,2^{-17}`$ within active trials with no change of communication. This distinguishes exact and nearly perfect answers.

The price of all attempts, using the conditional information split on the two copies and the actual return cost, is at most

```math
 \frac{\delta p}{2t}\frac{h-1}{2}\big(ht+H_2(t)\big).
```

At $`t=1/2`$ this includes the ordinary mixture for every $p$. Thinning the answer with small $t$ also lowers the probability of acceptance on each paid trial. It gives no logarithmic saving in this upper bound.

The [experiment](../experiments/pinching_wrong_answers_after_a_cubic_reply.py) tests the binary gap at $`p=1/64,1`$, then checks (1) on $`144`$ coherent matrices with singular true densities and a nontrivial reject space. At $`q=2^{-4},2^{-12},2^{-32}`$, the binary deficit divided by squared error in nats is $`1.87033,4.65882,11.59035`$ for either rate. The pinching step can lose information, by at least $`0.0797`$ nats in this finite sample.

For a physical control the code uses the eight masks on a three-dimensional field, two variable flags and a separate pad. In an active trial Bob phases only from his bit, the public mask and the received prefix or blank. The outbound and return marginal calculations agree with direct purification at the actual receiving side. The [supported Fourier average](checking-two-directions-on-the-support-of-an-interactive-input.md) has one variable per direction. At $`t=1/8`$ the active half charges are $`0.0625`$ and $`0.1983911108`$ bits. The final filter keeps $`1/4`$ with zero errors. At $`L=4`$ the fitted active output alone has correct mass $`0.22572349`$, wrong mass $`0.00120671`$ and missing norm squared $`0.02586557`$, which goes to rejection. The remaining mass is rejected by the filter. The perturbed filter incurs true wrong probability $`2^{-20}`$ on active trials using the same fitted map before readout. With $`p=1/64`$ and $`\delta=1/4`$ the full receiver charge is $`0.00407642`$ bits.

Separately at $`h=4097,p=1/64,\delta=2^{-14}`$, use $D$ the nearest integer to $`-\log_2(\delta p)`$ plus five, and $`l\ge61+2D`$ in (3). Using $`m_L\le19\ln2/L`$ at $`y=1/(2L)`$ gives a lower bound of $`0.00012201`$ bits. The ordinary mixture gives an upper bound of $`4.00293`$ bits and the filter at $`t=1/8`$ gives $`4.00523`$. This is a sum of bounds without a large simulation. The possibility of saving a logarithmic factor in an actual protocol remains open. No conclusion on complexity classes follows.
