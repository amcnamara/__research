# Two forward runs charge an imperfect cubic reply

Allow the product of the local signs to be wrong with **mean** probability $`\epsilon`$ on the [same noisy cubic input](correcting-a-fully-supported-noisy-cubic-answer.md#registers-and-protocol). For every fixed $`0\le c\lt1`$, taking $`\epsilon\le c q`$ leaves the order of the [exact information price](too-few-messages-to-correct-a-rare-cubic-error-cheaply.md) unchanged. At $`\epsilon=q`$, a silent reply suffices.

In detail, $h$ ordered fair bits are the variable coordinates of a field label $w$ with leading coordinate one. A uniform public binary linear mask $a$ specifies $`S=(-1)^{a(w^3)}`$. Give the first site a fair pad $U$ and $`T=USZ`$, where the independent noise $Z$ is negative with probability $`0\lt q\le1/2`$. The sign $`UT`$ is already correct with probability $`1-q`$. Keep both inputs. Each site must give a sign. There is no rejection. Entanglement independent of the private input is free. All protocols have finite retained local dilations and a fixed schedule given the mask. Count every actual delivery across each cut in either direction, with at most $`t\ge1`$ per cut.

Sum the information $`I(M:R\mid B)/2`$ in bits for messages $M$ received by a side holding $B$, using the full purification $R$ of the actual law at the given mask. Write $`C_j(a)`$ for this sum at cut $j$ and $C$ for the sum over cuts averaged over masks. As $h$ grows,
```math
 C=\Omega_c\!\left(h^2\sqrt q\right),
 \qquad C=\Omega_c\!\left(h^2 L(t+1)\right)
 \qquad (1)
```
for every protocol at the specified mean error. The first bound has no message condition. The second uses the single-AND price $L$ of the [exact reduction](too-few-messages-to-correct-a-rare-cubic-error-cheaply.md). Assuming the [Yao–Zhou v2 preprint, Theorem 1.1](https://arxiv.org/pdf/2609.39328v2#page=4) on worst-case AND, the optimal cost is
```math
 \Theta_c\!\left(h^2\max\{\sqrt q,1/t\}\right)
 \quad\text{when}\quad \log\min(t,1/\sqrt q)=O(h).
```
The upper is the exact protocol. The [older bound with logarithmic loss](https://arxiv.org/pdf/1505.03110v1#page=34) instead gives $`L(t+1)=\Omega(1/(t\log^8(2t)))`$ by the uniform-prior comparison there. For example, at $`q=2^{-h}`$ and $`t=h`$ even this earlier result makes the limited cost asymptotically larger than the unrestricted upper. A single procedure with a large expected number of rounds is outside the fixed cap.

## Why the imperfect return can be avoided

Fix a mask and cut. Write $e$ for its true error, identical across cuts at the same mask. Put $`\ell=\min(j,h-j)`$. Choose Alice to be the smaller side. Her references $`R_A`$ contain the copies of her word bits and, if present there, both pad and tag. Thus $`\log\dim R_A\le\ell+2`$. Bob has the other references $`R_B`$ for the purpose of an information calculation only. Start with the canonical coherent purification of the classical inputs.

Give both sides additional safe local copies of their classical inputs that they never use. This preserves the output law and can only decrease the full receiver charge by the [spectator inequality](too-few-messages-to-correct-a-rare-cubic-error-cheaply.md#which-distributions-can-pay-for-the-protocol). Tracing Alice always leaves $`R_A`$ classical, even if the original protocol consumed her input. Denote the safe cost by $`C'_j(a)`$.

Compare two forward executions, starting with this same purification and with the purification multiplied by $S$ on the reference. Write $`J=I(R_A:B R_B)`$ and $`J^S`$ for the respective values at a common time. The receiver charges coincide exactly on each wire, since the two pure states differ only by a reference unitary. On a message to Bob, the increase of $J$ is at most $`I(M:R\mid B)`$, by the chain rule. On a message away from Bob, the decrease of $`J^S`$ is at most the same charge with Alice receiving, by the chain rule and purity. Local isometries preserve both quantities. Therefore
```math
 J^S_{\rm in}-J_{\rm in}
 \le 2 C'_j(a)+J^S_{\rm out}-J_{\rm out}.
 \qquad (2)
```
Each wire paid just once. The independently tested [failure of a reverse charge with phase error](the-cost-of-reversing-a-noisy-cubic-answer-at-every-cut.md) is compatible with (2).

The initial difference is exactly the [two opposite mixture entropy difference](correcting-a-fully-supported-noisy-cubic-answer.md#opposite-mixtures-for-the-noisy-answer). Safe copies are local isometries, and either orientation gives the same difference. Indeed, conditioned on Alice's classical reference label after tracing Alice, Bob and his reference are pure apart from the fixed marginal of shared entanglement. The two initial right entropies agree with the corresponding left entropies by purity. For rank $r$ of the cross term at this mask and cut, the difference is at least $`2\sqrt{q(1-q)}(r-2)`$.

At the output, multiply each local state of the first run by its answer sign. These local phases preserve $`J_{\rm out}`$. The overlap with the second output is now $`1-2e`$, by summing over the orthogonal flag labels. Hence on $`R_A B R_B`$ the trace distance is at most $`z=2\sqrt{e(1-e)}`$, and the angular distance at most $`\arcsin z`$. This uses absolute overlap even if some masks are answered incorrectly more often than correctly.

The marginal entropy of $`R_A`$ is unchanged. Apply two conditional entropy estimates with $`R_A`$ **classical** and $`B R_B`$ fully quantum. Set $`b=\ell+2`$. By [Tan and Tan v1, Corollary 2, equation (70)](https://arxiv.org/pdf/2610.25299v1#page=12) and [Winter v6, Lemma 2](https://arxiv.org/pdf/1507.07775v6#page=2),
```math
 |J^S_{\rm out}-J_{\rm out}|
 \le \min\{(b+2)\arcsin z,\ b z+(1+z)H_2(z/(1+z))\}.
 \qquad (3)
```
The earlier [Liu et al. comparison](https://arxiv.org/abs/2210.04874) with classical conditioning would require a different register order. No dimension of the players' work appears here.

For completeness, the angular estimate needed from the Tan and Tan preprint follows directly on this path. Take the unit-speed great circle of length at most $`\arcsin z`$ between the two pure outputs, choosing a global phase for nonnegative overlap. Every point still has the same copying constraint on Alice's unused input and $`R_A`$, so its reduction $`\rho`$ to the displayed registers is classical on $`R_A`$. Mix in a fixed infinitesimal amount of maximally mixed state using a separate orthogonal purification flag, retaining vector speed at most one. Put $`\sigma=I_{R_A}\otimes\rho_{B R_B}`$. For eigenvalues $`p_i,s_j`$ of the regularized $`\rho,\sigma`$ and their bases, give the log ratio $`V=\ln(p_i/s_j)`$ weight $`p_i|\langle i|j\rangle|^2`$. Then
```math
 \mathbb E e^{-V}=\dim R_A,\qquad
 \mathbb E e^V=\mathrm{Tr}(\rho\sigma^{-1}\rho)\le1 .
```
The last inequality uses $`\rho\le\sigma`$ blockwise. For $`d=\dim R_A`$, the expected hyperbolic cosine of $`V+\frac12\ln d`$ is at most $`\sqrt d`$. By convexity of $`x\mapsto\cosh\sqrt x`$ on nonnegative inputs, the root second moment of the centered log ratio is at most $`\mathrm{arcosh}\sqrt d`$. This second moment is also the expectation of $`(\ln\rho-\ln\sigma+\tfrac12\ln d)^2`$ in $`\rho`$, by expansion in the two eigenbases. Differentiating the conditional entropy gives in natural units the inner product of this centered log difference on the purified vector with its velocity, taking minus twice the real part. The scalar centering vanishes by normalization. Integrate the speed bound, let the regularization vanish and convert to bits. The coefficient is at most $`2\log_2(2\sqrt d)\le b+2`$. This also explains why the safe copy matters.

Uniformly, (3) is at most $`(\ell+O(\log(\ell+2)))z`$. For $`z\le1/b`$ use $`\arcsin z\le z/\sqrt{1-b^{-2}}`$. Otherwise expand the binary entropy term as $`(1+z)\log_2(1+z)-z\log_2 z`$. Use concavity of $`\sqrt{e(1-e)}`$ over masks and the [summed rank deficit](what-it-costs-to-read-an-orthogonal-sign-across-a-cubic-cut.md#the-whole-line) at most $`5/3`$. With $`K=\lfloor h^2/4\rfloor=\sum_j\ell_j`$, (2) gives
```math
 C\ge (K-5/3-2(h-1))\sqrt{q(1-q)}
       -(K+O(h\log h))\sqrt{\epsilon(1-\epsilon)} .
 \qquad (4)
```
Since $`\epsilon(1-\epsilon)\le c(2-c)q(1-q)`$ for $`\epsilon\le c q`$, this proves the first assertion of (1) uniformly down to arbitrarily small $q$. A fixed coefficient below one is essential to this inference.

## Randomizing the rare input

Return to the prefix as Alice and grant the [isotropic rectangles of the exact reduction](too-few-messages-to-correct-a-rare-cubic-error-cheaply.md#a-whole-inner-product-inside-one-cut). Within one rectangle of coordinate dimension $`d\ge\lceil r/2\rceil`$, the sign on $`(X,z)`$ is $`s(X)(-1)^{X\cdot z}`$. Below $z$ denotes the suffix coordinate. Keep $`m=d-2`$ virtual input bits on each side. As before choose a uniform rectangle, uniform invertible binary matrix $G$, fair sign $g$, and now also a uniform independent suffix translation $b$. Use
```math
 X=G(x,1,0),\quad z=G^{-{\mathsf T}}(y,0,1)+b,\quad
 s'=s(X)(-1)^{X\cdot b},\quad U=g s',\quad T=g .
```
Everything except $`x,y`$ in the choices is input-independent. Alice knows the translation and her own coordinate, so can compute $`s'`$ locally. For every fixed pair,
```math
 S=s'(-1)^{x\cdot y},\qquad Z=(-1)^{x\cdot y}.
```
With just the random basis the two orbits have sizes $`(2^d-1)(2^{d-1}-1)`$ and $`(2^d-1)2^{d-1}`$. Under translation **both** cases give uniform nonzero $X$, independent uniform $z$, and a fresh fair pad at every physical word. Thus, conditional on either noise sign, the synthetic law is precisely the true law restricted to nonzero $X$. The retained fraction is $`\alpha=1-2^{-d}`$ in each case. The excluded zero vector accounts for the factor $`\alpha`$.

Let $`e_0,e_1`$ be the error rates of the physical protocol under these two laws. Every fixed virtual input of parity $i$ now has error $`e_i`$ after randomization. With $e$ the original mask's mean error,
```math
 \alpha ((1-q)e_0+q e_1)\le e .
 \qquad (5)
```
This charges the rare orbit with its actual probability. It does not assume a promise for any individual physical word.

Use a scalar $`s=(1+c)/2`$ from now on and set $`\alpha_0=(1+s)/2`$. At least a fraction $`\kappa=1-c/s`$ of masks satisfy $`e\le s q`$. Keep these masks in the lower bound. Take $`d_0\ge3`$ fixed so $`1-2^{-d_0}\ge\alpha_0`$, and keep cuts with $`d\ge d_0`$. Then
```math
 e_0+e_1\le s/\alpha_0,\qquad
 e_0\le 2q,\qquad
 \delta=1-s/\alpha_0\gt0 .
```
The threshold argument only needs a gap between $`e_0`$ and $`1-e_1`$. Either error by itself can exceed one third.

## Charging the messages on the right distribution

Run the randomized inner product experiment on the product of uniform three-corner AND laws. Only the parity-zero orbit is charged. Implement each public choice by a pure shared label with orthogonal copies retained on **both** sides. The two conditional entropies of any message given sender remainder and given receiver average over settings, since tracing the other side removes the cross terms and the conditioning register includes the setting. For fixed settings use safe spectator copies of $`x,y`$. By the spectator inequality and concavity of the original cost in its input law, the virtual cost so far is at most
```math
 C_j(a)/(\alpha(1-q)).
```
Indeed the original law dominates the mixture at this weight. The real players had no copy of the extra settings.

Correct Alice's local product by $`s'`$ and send a coherent basis copy to Bob. Retain both original output signs. The sender conditional entropy is at most zero by the retained copy. Bob's sign predicts Alice's with error $`e_0`$ under this law, so the receiver conditional entropy is at most $`H_2(e_0)`$ by measurement and binary Fano. The extra cost is at most $`H_2(e_0)/2`$, even if the sign itself is fair. Bob obtains a bit with mean $`e_0`$ on every parity-zero input and $`1-e_1`$ on every parity-one input.

Take $`R=\lceil3/\delta^2\rceil`$ independent repetitions in parallel, grouping each corresponding delivery into one register. Bob tests the empirical mean at the midpoint of the two means. These are fixed protocol constants, so this is an existence reduction. At fixed virtual input the answers are independent. Their sample mean has variance at most $`1/(4R)`$. Chebyshev gives error at most $`1/3`$ **on each virtual input**. Each repetition uses the same original physical schedule for the given mask even when its virtual settings differ.

Charge this parallel protocol on a **single** product input of $m$ pairs. Keep untouched input copies, preparing separate local copies for each execution. The joint message conditional entropy given either party's remaining side is at most the sum of the separate conditional entropies given the individual sides, by the chain rule and strong subadditivity. Each individual physical marginal agrees with the corresponding single run because the input is diagonal after tracing its reference. Thus the total charge is at most $R$ times the stated one-run bound. No independence of the messages on a random input has been assumed.

The [opposite-order reference split](too-few-messages-to-correct-a-rare-cubic-error-cheaply.md#splitting-the-message-ledger) now gives
```math
 (d-2)L(t+1)\le R\left(\frac{C_j(a)}{\alpha(1-q)}
                  +\frac12 H_2(e_0)\right).
 \qquad (6)
```
For each coordinate the other shared AND inputs have zero product, so every fixed pair on that coordinate still has worst-case error at most $`1/3`$ after averaging the others. The single extra physical sign delivery is included. There is no coherent reversal.

On each good mask the kept dimensions $`d-2`$, extended by zero at discarded cuts, dominate $`r/2-d_0`$. The total rank deficit on the good masks, weighted by their original probabilities, is at most the full deficit $`5/3`$. Also $`H_2(e_0)\le 2\sqrt{e_0}/\ln2`$ by the order-one-half entropy bound. Thus (6) implies
```math
 C\ge \frac{\alpha_0 L(t+1)}{2R}
       \left(\kappa K/2-5/6-d_0(h-1)\right)-O(h\sqrt q).
```
The error term is $`o(C)`$ by the first part of (1). This proves the capped claim, including when the copy's entropy estimate alone would be too large. A fixed reduction from the silent rate changes the answer. No uniform constant as $c$ tends to one is asserted.

## Evidence

[The physical replay](../experiments/paying_for_one_more_sign_when_a_cubic_reply_can_err.py) tests both parity orbits on the degree eleven mask $`45`$. Across all four rectangles, $`20160`$ bases and $`16`$ translations, the density factors within noise classes improve from $`256/105,256/120`$ to $`16/15`$ on both. At $`q=2^{-24}`$ the rare input can still cost the factor $`17895697.0666\ldots`$ against the full law. A random setting gives cost $`1/6`$ versus $`1/3`$ at a fixed active setting. Two independent settings on the same input give $`1/4`$. On labels with disagreement $`1/8`$ retaining the sender's sign gives $`0.2717822\ldots`$ bits for the extra message. Moving it instead costs $`0.7717822\ldots`$.

The degree three control has mask $`2`$, $`q=1/16`$. Bob phases the wrong-guess direction via a coherent answer, either perfectly or with a conditional miss of $`1/4`$. In the exact case the two charges $`0.668645,0.5`$ are reversed exactly. At average error $`q/4`$ both forward runs pay $`0.668645,0.533919`$. The actual reversed run pays $`0.533919,0.533919`$, rounded. The initial difference in (2) is $`0.396856`$, the output difference $`0.210627`$. At $`h=4097`$, $`q=2^{-640}`$ and $`\epsilon=q/4`$, summing (3) in the finite calculation yields a lower bound above $`0.1240\sqrt q\,h^2`$. Using the mean in (3) is valid here. The function $`\arcsin z=2\arcsin\sqrt{\min(e,1-e)}`$ is concave in $e$, and the other estimate is concave and increasing in the concave function $z$. The numerical evaluations are checks, separate from the proof.

[Four scalar steps](../lean/NoisyCubicForward.lean) check the two-forward subtraction, the two-orbit comparison, the contrast inequality and absorption given their premises. The entropy estimates, embedding and external AND lower bounds remain outside Lean. This is an information tool with no class conclusion.
