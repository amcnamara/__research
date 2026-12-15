# Correcting a padded cubic sign from a local quantum state

[Orthogonal signs held at different sites](what-it-costs-to-read-an-orthogonal-sign-across-a-cubic-cut.md) can still require the full quadratic information scale. The local measurement premise is essential.

For a local binary quantum record, the cost of exact correction is controlled by its **root fidelity**. Two positive definite, noncommuting pairs can have the same averaged input and the same advance information yet require costs differing by an unbounded factor.

Use the [noisy return problem](correcting-a-fully-supported-noisy-cubic-answer.md#registers-and-protocol). Place $h$ fair bits on a line, giving the variable coordinates of $x$ with highest coordinate one in $`\mathbb F_{2^{h+1}}`$. Give all sites a uniform linear functional $a$ and require signs with product $`S=(-1)^{a(x^3)}`$ on every input, without abstention. Take the mask independent of the word. At the first site keep the fair independent sign pad $U$. Replace the noisy tag by an arbitrary finite-dimensional system $E$ in one of two known states $`\rho_{US}`$, with no other input advice. All of $E$ is held there.

Write
```math
 F=\|\sqrt{\rho_+}\sqrt{\rho_-}\|_1,\qquad
 \sigma=(\rho_++\rho_-)/2.
```
Price every send by half its conditional mutual information with the full reference given the receiver's previous holdings. Sum across cuts and take the mean over the public mask. Grant independent prior entanglement and exact local operations. The optimal total $C$ satisfies, for $`F\gt0`$,
```math
 \frac{F}{2}\left(\left\lfloor h^2/4\right\rfloor-3(h-1)\right)
 \ \le\ C\ \le\ O\left(F(h^2+h\log(1/F))\right).
 \qquad (1)
```
Consequently $`C=\Theta(F h^2)`$ for $`\log(1/F)=O(h)`$ as $h$ grows. At $`F=0`$ the two supports are orthogonal and the first site answers silently. All logarithms are binary.

## What is already known

The classical word and pad, averaged over $a$, have product law with the fixed memory $`\sigma`$ because $`x^3\ne0`$. The mutual information of the mask with **all** private inputs equals
```math
 \chi=H(\sigma)-\tfrac12 H(\rho_+)-\tfrac12 H(\rho_-).
```
This is exactly the symmetric Holevo information of a binary classical to quantum channel. Grant [Jain and Nayak v4, Theorem 3.2](https://arxiv.org/pdf/quant-ph/0603278v4#page=6) for Uhlmann's equality, [their Lemma 3.6 (5) and Corollary 3.8](https://arxiv.org/pdf/quant-ph/0603278v4#page=7) for $`1-F\le\chi\le\sqrt{1-F^2}`$, and [Wilde and Guha v3, Proposition 1](https://arxiv.org/pdf/1109.2591v3#page=3) for the channel comparison in the squared fidelity convention. In particular, if $`\delta=1-\chi`$ then $`\delta\le F\le\sqrt{2\delta}`$. The gap between these orders is built into the binary information bounds.

[Fuchs and Caves v1, Section II (19)–(24)](https://arxiv.org/pdf/quant-ph/9604001v1#page=5) give a measurement preserving the Bhattacharyya overlap. For the singular case take positive definite perturbations and a convergent subsequence of the diagonalizing bases in the fixed dimension. Both the measured overlap and the trace norm converge. This gives an exact finite measurement even at zero eigenvalues. The receiver cost still requires a protocol on the actual record. Neither the posterior outcome nor the length of a private computation is shared for free.

## A reference split that keeps the purifier outside the protocol

Take the cut after $j$ bits. For each fixed mask denote the left and right words by $`u,v`$ and the sign matrix by $`S_{uv}`$. Grant [the clean reversal inequality (1)](correcting-a-fully-supported-noisy-cubic-answer.md#reverse-charges-on-a-correlated-input) and [the rank and conditional entropy comparisons](correcting-a-fully-supported-noisy-cubic-answer.md#opposite-mixtures-for-the-noisy-answer). Both directions of each original wire are already charged. Exactness lets local sign phases act as a single reference phase and gives the same information on each reversed send.

Choose purifications $`\phi_+,\phi_-`$ on $`EZ`$ with real inner product $F$. For each word and pad use the corresponding $`\phi_{US}`$. Keep the word and pad copies on the reference, so this purifies the stipulated private input. Put $Z$ and the copies of $`u,U`$ on $`R_A`$, and the copy of $v$ on $`R_B`$. In particular no party can choose operations using $Z$.

At the two endpoints of the clean reversal the reduced state on $`R_A`$ is unchanged. Tracing the physical word and pad makes their copies classical and cancels the controlled phase. Alice's physical state is unchanged too, since the phase acts on the reference. By purity, the difference in $`I(R_A:B R_B)`$ is therefore exactly the change in $`H(B R_B)`$, even when tracing $E$ leaves $Z$ mixed. Any independent resource cancels in this difference.

Identify right word and copy pairs with single basis labels. Set $`K=S^*S/2^h`$ and let $Q$ project onto the uniform vector on the right. In the right density the overlap between the vectors at $`v,v'`$, for fixed $`u,U`$, is
```math
 \frac{1+F}{2}+\frac{1-F}{2} S_{uv}S_{uv'} .
```
Applying the phase exchanges the coefficients. Thus the two right states, apart from independent factors, are
```math
 \tfrac{1+F}{2}Q+\tfrac{1-F}{2}K,\qquad
 \tfrac{1-F}{2}Q+\tfrac{1+F}{2}K .
```
If $r$ is the binary rank of the bilinear part, $K$ is a normalized projector of rank $`2^r`$. The entropy chord in the earlier comparison gives a gain of at least $`F(r-2)`$. The average $r$ is at least $`\min(j,h-j)-1`$. Dividing by two and summing the gains gives the lower side of (1).

## Unknown durations on a public clock

Measure in a fidelity preserving basis, keeping the dilation and its work. For outcome $i$ let $`p_i^+,p_i^-`$ be its two probabilities and omit outcomes with zero total. Define
```math
 w_i=(p_i^++p_i^-)/2,\qquad q_i=\frac{\min(p_i^+,p_i^-)}{p_i^++p_i^-},
 \qquad s_i=2\sqrt{q_i(1-q_i)} .
```
The pad makes $`w_i`$ the true outcome probability even at a fixed mask and word. Predict the more likely padded sign and multiply by $U$. The conditional probability of error given $i$, averaging the actual pad, is $`q_i`$. We have $`\sum_i w_i s_i=F`$ and $`\sqrt{q_i}\le s_i`$.

Use the [exact cancelling and accumulating rotations](correcting-a-fully-supported-noisy-cubic-answer.md#exact-correction-by-repeated-returns) with one public number of steps and distinct private numbers of active steps,
```math
 K_* =2\left\lceil\frac{1}{2F}\right\rceil,\qquad
 k_i=2\left\lceil\frac{1}{2\max(F,\sqrt{q_i})}\right\rceil\le K_* .
```
In branch $i$, rotate the coin by $`\pi/(2k_i)`$ on the first $`k_i`$ steps. Apply the genuine cubic phase on coin one by sending a nonblank prefix and returning it. Apply minus the predicted sign on that component. Once complete, freeze both coin components and send blanks in both directions for all remaining steps, **including on a final coin one**. Every other site follows the same public schedule. All controls can be on the orthogonal recorded outcomes without discarding the input environment.

A correct prediction gives a reflection after each rotation and returns the coin to zero every two steps. A wrong prediction accumulates angle $`\pi/2`$ and gives coin one. This corrects every supported component at every positive even length. Clipping the largest lengths therefore preserves exactness even for a tiny posterior error. The first site flips its predicted sign if required, all others answer positively.

For the nonblank probabilities in each branch put
```math
 e_{it}=\mathbf1_{\{t\le k_i\}}\left(
 (1-q_i)\mathbf1_{\{t\ {\rm odd}\}}\sin^2\frac{\pi}{2k_i}
 +q_i\sin^2\frac{t\pi}{2k_i}\right),\qquad e_t=\sum_i w_i e_{it}.
```
Orthogonal controls and the full flag copies justify this sum. Write $`A_i=\sum_t e_{it}`$. Since $`k_i\sqrt{q_i}\le3`$ and $`k_i(\sqrt{q_i}+F)\ge1`$,
```math
 A_i\le 2/k_i+k_i q_i\le5s_i+2F,\qquad
 \sum_t e_t\le7F .
```
A crossing at cut $j$ in either direction costs at most $`H_2(e_t)+j e_t`$, by pinching blank versus active and using the active dimension $`2^j`$. In particular the entropy uses the **mixture** $`e_t`$. To see that a private stop does not introduce a dependence on the smallest posterior, use binary cross entropy against $`b=F^2/2`$,
```math
 \sum_{t=1}^{K_*} H_2(e_t)
 \le 7F\log(1/b)+K_*\log(1/(1-b))
 = O(F(1+\log(1/F))) .
```
Here $`K_*\le3/F`$. Summing both crossing directions proves (1). The physical volume is $`O(h^2/F)`$ qubits and may be exponential. There is no claim on efficient exact synthesis of the measurement or rotations.

## Same averaged input and advance information

Here are two pairs reaching opposite ends of the known fidelity range up to constants, with **the same averaged density matrix**. They also have the same information about the mask. The pairs are positive definite in dimension six.

For $`z\downarrow0`$ take $`c=1-z^4,\ g=z^2`$. For $`t\in[0,1)`$ and sign $b$ write
```math
 P_t^b=\frac12\begin{pmatrix}
 1+t & b c\sqrt{1-t^2}\\[0pt]
 b c\sqrt{1-t^2} & 1-t
 \end{pmatrix},\qquad
 D_t=(P_t^++P_t^-)/2.
```
The root fidelity of the pair is $`L(t)=\sqrt{1-c^2(1-t^2)}`$, by the two singular values or the determinant formula for qubits. Measuring in the plus and minus basis attains this overlap. Write $`J(t)`$ for its Holevo information,
```math
 J(t)=H_2((1+t)/2)
 -H_2\left((1+\sqrt{t^2+c^2(1-t^2)})/2\right).
```
Use a direct sum of a two-qubit system and a rare one-qubit system. In the two examples the states for sign $b$ are
```math
 \begin{aligned}
 A_b&=(1-z)(D_f\otimes P_g^b)\ \oplus\ z I/2,\\[0pt]
 B_b&=(1-z)(P_f^b\otimes D_g)\ \oplus\ z P_0^b .
 \end{aligned}
```
The mean is $`(1-z)(D_f\otimes D_g)\oplus z I/2`$ in either case. Within each pair the main states do not commute for $`f,g\in(0,1)`$. Choose $f$ by
```math
 (1-z)(J(g)-J(f))=z J(0).
```
This gives equal $`\chi=(1-z)J(g)`$, by reading the two block entropies. The second entropy in $`J(t)`$ is $`O(z^4\log(1/z))`$ uniformly. At $`t=\lambda\sqrt z`$ for fixed $`\lambda`$, the first equals $`1-\lambda^2 z/(2\ln 2)+O(z^2)`$. Values of $`\lambda`$ on opposite sides of $`\sqrt{2\ln 2}`$ therefore bracket a solution by continuity. Taking any solution in a fixed such positive bracket gives $`f\sim\sqrt{2z\ln 2}`$ by the same expansion. Thus $`1-\chi\sim z`$, whereas
```math
 F_A=(1-z)L(g)+z\sim z,\qquad
 F_B=(1-z)L(f)+z L(0)\sim\sqrt{2z\ln 2}.
```
For $`\log(1/z)=O(h)`$, the two optimal information costs are consequently $`\Theta(zh^2)`$ and $`\Theta(\sqrt z\,h^2)`$. The common density is averaged over the mask. The two correlations with the actual mask differ.

## What using one length would cost

Consider the particular prefix protocol that makes a local initial guess, then runs the same positive even number $k$ of rotations on **every** outcome. This restriction still allows $k$ to depend on the public mask. The guess may use that mask, the first bit, pad and local record. All other sites start each outbound sweep with their own bits and clean work and follow the ordinary prefix phase and uncomputation.

At fixed mask let $q$ be the guess error. The nonblank probabilities now sum to
```math
 A=(1-q)\frac{k}{2}\sin^2\frac{\pi}{2k}+q\frac{k+1}{2}.
```
This follows from pairing the complementary angles. The expression increases in $q$. In example $`A_b`$, with probability $z$ the state is a completely uninformative erasure. Let $`d_a\le1/2`$ be the minimal error of deciding the sign just from the mask and first bit. Even the best guess has $`q\ge z d_a`$. Using $`\sin(\pi/(2k))\ge1/k`$ thus gives
```math
 A\ge 1/(4k)+k z d_a/2\ge\sqrt{2z d_a}/2 .
```
For each first bit the squared conditional mean sign averaged over masks is the collision probability of $`x^3`$ on the corresponding $`2^{h-1}`$ words. The polynomial giving a specified cube has at most three roots, so $`\mathbb E_a d_a\ge (1-\sqrt{3/2^{h-1}})/2`$. In particular the mean of $A$ is $`\Omega(\sqrt z)`$.

This is also a lower bound on a physical information cost, after multiplying by the prefix scale. At cut $j$ the suffix side has no advance information about the $j$ prefix bits at the start of an outbound send. A reference copy of that prefix is uniform conditional on the suffix. Measuring the received message reveals all $j$ bits whenever nonblank. Conditional entropy on a blank is at most $j$. By data processing on the message and the reference, its actual half charge is at least $`j e_t/2`$, without assuming the nonblank probability is independent of the prefix. The resulting summed outbound cost alone is $`\Omega(\sqrt z\,h^2)`$. Private lengths therefore change the order on $`A_b`$ within these implementations. This comparison gives no lower bound on the rounds of a general protocol.

## Checks and scope

[The direct calculation](../experiments/two_local_quantum_states_for_a_late_cubic_answer.py) retains both word copies and the full purifying space of the input memory. The coherent sweeps include every uncompleted and blank component. At each send it evaluates the conditional mutual information from four entropies. In the following three-dimensional control, the end component has probability $z$ under both signs. On the remaining two-dimensional block take swapped diagonals $`1-z^8,z^8`$ and a common imaginary off-diagonal entry of modulus half their geometric mean, before scaling by $`1-z`$. This gives a noncommuting, positive definite pair. Both directions and the exact answer were checked over all eight masks in dimension three.

| Rare weight | Private lengths | Outbound bits | Return bits | Both message entropies | Entropy if given the private outcome |
|---|---|---|---|---|---|
| $`1/16`$ | $`16,16,2`$ | $`0.224376`$ | $`0.240001`$ | $`2.195185`$ | $`1.691793`$ |
| $`1/64`$ | $`64,64,2`$ | $`0.074066`$ | $`0.077972`$ | $`0.788128`$ | $`0.592306`$ |

In the last row one posterior is $`2^{-48}`$. One length of $`12`$ with the same local measurement costs $`0.245288`$ and $`0.249194`$ bits. The full unconditional entropy bound already includes the cost of hiding the choice of length. For the six-dimensional examples at $`z=1/1024`$, the two calculated Holevo informations agree within $`10^{-11}`$ at $`0.99902343748`$ bits. Their root fidelities are $`0.00097821`$ and $`0.03677194`$.

[Lean](../lean/PrivateCubicLength.lean) checks the two scalar occupancy comparisons in `PrivateCubicLength.clipped` and `PrivateCubicLength.fixed`. The reference argument, spectral choices and entropy estimates remain mathematical arguments. The measurement and private clock rely on a **local** record. Splitting its two halves across the cut may prevent this measurement even when the joint alternatives are orthogonal. No computational class implication follows.
