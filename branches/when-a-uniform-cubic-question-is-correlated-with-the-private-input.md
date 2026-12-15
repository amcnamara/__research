# When a uniform cubic question is correlated with the private input

[A fixed test on both outputs](charging-the-deficit-of-joint-information-in-a-cubic-answer.md) matches the classical mixing order for shrinking deficits when bias stays bounded away from one. This uses the overlap defect before dropping any rejected output.

The mask, the flags and the memory can be independent in every pair while jointly providing a perfect silent answer. Here is a threshold that includes weak replies and rejection. Write

```math
 d(t)=\tfrac12\big((1+t)\ln(1+t)+(1-t)\ln(1-t)\big)
```

with the continuous value at $`1`$. For probability $p$ of a reply and retained bias $`\beta\gt0`$, joint question dependence of $`P=p\,d(\beta)`$ nats suffices for silence on a growing family. If the dependence is at most $`(1-\delta)P`$, for fixed $`\delta\gt0`$ and $`\log(1/(p\beta))=o(h)`$, the ordinary product input requires summed receiver information of order at least $`p\beta^2 h^2`$ bits. The finite lower bound below loses a factor $`\delta^2`$. This is a communication result given a particular input law and external score.

## The source and the charge

Use the [cubic reply with abort](charging-the-attempt-when-a-cubic-answer-can-abort.md#the-execution-and-what-the-verifier-can-use). At the input let $A$ be the public mask, $W$ the classical flags and $E$ the entire other distributed input. Allow a joint law $`\rho`$, classical in $`A,W`$ and quantum on $E$. The marginal of $A$ is uniform on all binary linear functionals on the field. Put

```math
 \tau=\rho_A\otimes\rho_{WE},\qquad
 \Lambda=D(\rho\Vert\tau)=I(A:WE)
```

in nats. For the first bound $`\rho_{WE}=\pi_0\otimes\rho_E`$, with $`\pi_0`$ the fair product law. Independent of the question, the affine map $`x=x_0+\sum_i v_i w_i`$ into $`\mathbb F_{2^b}`$ has binary rank $h$. The target is $`S_a(w)=(-1)^{a(x^3)}`$. Advice, modes, shared records or randomness correlated with this experiment must appear in $`WE`$. Independent entanglement can be included in $E$ for free. Any earlier selection cost to prepare this input is separate.

[Hall and Branciard, Section III](https://arxiv.org/pdf/2007.11903#page=4) price setting dependence for separable explanations of the CHSH correlations. Their information variable motivates charging the mask against the **joint** available input. Their classical response model does not bound active messages in the presence of noncommuting memory.

Given $a$, use a fixed interactive protocol with retained environments and charge at cut $j$

```math
 C_j=\tfrac12\,\mathbb E_a\sum_{\rm sends}I(M:R\mid B)
```

in bits, using the receiving side $B$ before delivery and a purification $R$ of the actual conditional input $`\rho^a_{WE}`$. Include a copy of $W$ on the reference. Include all attempted messages, even on failures. The reply is a product of local signs with rejection if any site abstains. Local procedures may depend on the public mask and their own registers. Compare with the target externally on the untouched copy. In particular no verifier may consult both sides' flags to choose the responding trials. Count probabilities before any conditioning on the reply.

## The same operation on two different inputs

Fix a cut after the $j$-th independent column, $`1\le j\lt h`$, and let $`l=\min(j,h-j)`$, $`R_j=(l-1)/2`$. Fit the [two-direction contraction](approximating-an-interactive-protocol-by-rotating-the-two-directions.md) $`T_a`$ on each true conditional input, with both oriented norms at most $`B_L\le e^L`$, $`L\ge4`$. Its mean squared vector error is at most $`m_L C_j`$, where

```math
 A_{L,y}=\frac{2\pi(1+L^2 y^2)}{(L\coth L-1)\sin(2\pi y)},\qquad
 m_L=\frac{4\ln 2}{\pi}A_{L,y}^2\tan(\pi y),\qquad 0\lt y\lt1/2 .
```

The [supported powers](checking-two-directions-on-the-support-of-an-interactive-input.md) also work. Keep this **same** family on $`\tau`$, including its behavior off the support on which it was fitted. No approximation quality on $`\tau`$ is needed. By the [product-input bound (3)](charging-the-attempt-when-a-cubic-answer-can-abort.md#a-verifier-price-on-the-original-product-input), its signed mass on $`\tau`$ is at most $`B_L^2 2^{-R_j}`$. That argument only uses the two factorizations, the affine map, the product reference law and a signed product observable for each mask.

Suppose this upper bound is at most $`\eta=\delta p\beta/32`$, $`0\lt\delta\le1`$, and $`\Lambda\le(1-\delta)P`$. We claim

```math
 m_L C_j\ \ge\ \frac5{128}\delta^2 P . \qquad (1)
```

Write $`u_\pm^2=p(1\pm\beta)/2`$ for the actual correct and incorrect masses and $`c_\pm^2`$ for their counterparts under $`T_a`$ on $`\rho`$, taking nonnegative roots. By the [two accepted amplitudes](charging-the-attempt-when-a-cubic-answer-can-abort.md#comparing-two-accepted-signs), $`m_L C_j\ge\sum_\pm(u_\pm-c_\pm)^2`$. On either law the fitted test is a common three-outcome measurement. Add all missing norm to rejection. We can copy the classical input $W$ first on both laws and use the copy only for the external correct or incorrect comparison.

Put $`\lambda=(1-\delta/8)\beta`$, $`w_\pm=\ln(1\pm\lambda)`$. Apply [Müller-Hermes and Reeb, v3 Theorem 1](https://arxiv.org/pdf/1512.06117v3#page=2) to this measurement. Tilt its three probabilities under $`\tau`$ by $`1+\lambda,1-\lambda,1`$ respectively. Nonnegativity of relative entropy to the normalized tilt yields

```math
 \sum_\pm c_\pm^2 w_\pm\le\Lambda+\ln(1+\lambda\eta)
 \le(1-\delta+\delta/16)P .
```

Indeed $`d(\beta)\ge\beta^2/2`$ by its second derivative. The two actual moments satisfy

```math
 \sum_\pm u_\pm^2 w_\pm\ge(1-\delta/8)P,\qquad
 \sum_\pm u_\pm^2 w_\pm^2\le2P .
```

The first follows by concavity in $`\lambda`$ between zero and $`\beta`$. For the second replace $`\beta`$ by $`\lambda`$ in the probabilities, since $`w_-^2\ge w_+^2`$. The difference between $`2d(t)`$ and the mean squared log under probabilities $`(1\pm t)/2`$ starts at zero and has derivative $`(\ln^2(1-t)-\ln^2(1+t))/2\ge0`$. Also $`d(\lambda)\le d(\beta)`$.

For $`s_0=\delta/8`$ both weights obey $`1+s_0 w_\pm\ge1/2`$ since $`\delta\ln(8/\delta)\le3\delta+1-\delta`$. Complete a square to get

```math
 s_0 u^2 w\le (u-c)^2+s_0 c^2 w+2s_0^2 u^2 w^2 .
```

The slack is $`(u-c-2s_0wu)^2/2+(1/2+s_0w)(u-c)^2`$. Adding the two inequalities gives (1). [Lean](../lean/JointCubicQuestion.lean) checks `JointCubicQuestion.single` and `deficit` from the stated real moment bounds. No rank inequality or entropy claim is assumed to have been formalized there.

## Summation and prior memory

Take $`D=o(h)`$ growing faster than $`1+\log(1/(\delta p\beta))`$, when the latter is sublinear. Use $`L=(\ln2)(R_j-D)/2`$ on cuts with $`L\ge\sqrt h`$. Then the required independent comparison holds eventually, $`\sum L=(\ln2/16+o(1))h^2`$, and $`Lm_L\to64\ln2/(3\sqrt3)`$ at $`y=1/(\sqrt3 L)`$. Thus

```math
 \sum_j C_j\ge
 \left(\frac{5\cdot3\sqrt3}{128\cdot16\cdot64}-o(1)\right)
 \delta^2 p\,d(\beta)h^2 .
```

More generally let the marginal flag law satisfy $`\mu\le2^s\pi_0`$, and bound the initial flag information in the joint memory by $`\chi=I(W:E)`$ in bits under $`\rho_{WE}`$. On the same family of fitted operations use the [prior-memory test](charging-the-attempt-when-a-cubic-answer-can-abort.md#prior-selection-and-memory) on $`\tau`$. It suffices that

```math
 \epsilon=2^s B_L^4\,2^{-R_j},\qquad z=\eta-\sqrt\epsilon\gt0,\qquad
 z\log_2(z/(e\epsilon))\gt\chi .
```

This test averages ordered independent masks against $`\rho_{WE}`$ after separating $A$ from $`WE`$. Its second moment makes no promise for the original dependent law. Let $D$ also grow faster than $`s+\chi/(\delta p\beta)`$, again assuming sublinear growth. Halving $L$ before discarding short cuts makes $`\epsilon\le2^{s-D}`$ and yields half the displayed leading coefficient. Both charges are per initial attempt after any prior selection.

## A silent source at the threshold

Use $h$ fair bits for the low coordinates of $x$ in a field of dimension $`h+1`$ and fix its high bit to one. Add an independent pad bit with zero affine column, whose sign is $U$. Draw a uniform mask independently of the flags. At the pad site supply a prior trit, rejecting with probability $`1-p`$, otherwise storing $`U S_a(w)`$ multiplied by an independent sign of mean $`\beta`$. Multiplication by $U$ at the site gives the answer. Other sites always give the positive sign.

For each mask, averaging the pad hides the answer. For each flag word, $`x^3\ne0`$ so the uniform mask hides it as well. All three pairwise marginals factor. But the joint cost is exactly $`p\,d(\beta)`$ nats, and the receiver cost vanishes. The experiment specifies the joint source. It does not assume a way to create this trit locally from independent resources.

For an intermediate budget, use a common independent mode. With probability $`1-\delta`$ use this source. Otherwise use an independent shared trigger of rate $p$ and the [coherent cubic return](information-received-after-a-late-cubic-parity-challenge.md#what-the-return-costs). Dummy messages match the schedules and both sides retain their mode copies. The charge splits by mode as in the [announced branch calculation](charging-the-attempt-when-a-cubic-answer-can-abort.md#when-a-measured-announcement-can-be-used). This gives joint cost $`(1-\delta)P`$ and receiver cost $`O(\delta p\beta^2 h^2)`$ for subexponential reciprocal bias. The two powers of $`\delta`$ do not yet match as the budget approaches its threshold.

## Direct controls

The [calculation](../experiments/a_uniform_cubic_mask_correlated_with_two_private_inputs.py) first replaces the nonrejecting bit by a qubit with density $`(I+rX+tUS_a(w) Z)/2`$, using Pauli matrices. The same answer has bias $t$, while the joint information in bits is

```math
 p\,\frac{d(\sqrt{r^2+t^2})-d(r)}{\ln2} .
```

At dimension $`3`$ and $`5`$, rate $`1/64`$, bias $`0.6`$, the silent cost is $`0.0043448735174`$ bits at $`r=0`$ and $`0.004664183827`$ at $`r=0.4`$.

For an interacting test in dimension $`3`$, the pad and first label bit are on the left, the remaining bit on the right. A shared trigger of rate $`1/64`$ activates two modes. A fraction $`(0.6-t)/(1-t)`$ of triggers send a copy of the first label bit, so the receiver computes the target from its actual input and the mask. This mode uses the average qubit. Other triggers send the qubit's computational bit combined with the pad, and the receiver gives that sign. Nontriggers send a dummy. In the second acceptance test a fair shared coin also rejects half the triggers on masks with low bit one. The trigger, mode and coin copies persist on both sides. The mask dependence of the qubit is still paid on the extra rejects.

The replay purifies each conditional block, checks the conditional mutual information against four marginal entropies and integrates the supported one-send rotation by its [Fourier transform](checking-two-directions-on-the-support-of-an-interactive-input.md). The shared classical block labels can be conditioned on throughout. Use $`L=4,t=0.3,r=0.4`$, with bias $`0.6`$ in both rows. These information columns use bits.

| Actual rate | Joint information | Silent threshold | Receiver charge | Actual signed mass | Fitted on true law | Same map on independent law | Refitted on independent law |
|---|---|---|---|---|---|---|---|
| $`1/64`$ | $`0.00062511406`$ | $`0.00434487352`$ | $`0.00712627014`$ | $`0.009375`$ | $`0.00920248`$ | $`0.00665048`$ | $`0.00652262`$ |
| $`3/256`$ | $`0.00062511406`$ | $`0.00325865514`$ | $`0.00534470261`$ | $`0.00703125`$ | $`0.00690183`$ | $`0.00498788`$ | $`0.00489197`$ |

The operator norm of the difference after refitting reaches $`0.02142`$ in these rows. The common test in the second row has three-outcome relative entropy $`0.00030420417`$ bits. These small ranks test the comparison itself.

As a separate numerical certificate, take $`h=4097`$ with the same rates and leakage. At $`\delta=1/2`$ use $`L=(\ln2)(l-31)/4`$ for $`l\ge91`$, giving $`B_L^2 2^{-R_j}\le2^{-15}\lt\eta`$. The [finite bandwidth estimate](pricing-a-late-cubic-answer-by-receiver-information-under-rare-advice.md#a-receiver-price-where-the-block-bound-gives-zero) at $`y=1/(2L)`$ gives $`m_L\le19\ln(2)/L`$. Summing (1) with $`d(\beta)\ge\beta^2/2`$ gives respectively $`18300447/12451840`$ and $`54901341/49807360`$ bits per attempt as lower bounds. These follow by summation without a large state simulation. No complexity-class implication or physical implementation of the fitted operations follows.
