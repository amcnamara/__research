# The price of reading an external cubic reference

[The reverse half-bit is necessary](when-returning-the-cubic-tag-costs-half-a-bit.md) at the optimal incoming fee when feedback comes first and leaves the active action hidden at each specified exterior flag.

Fix the [twelve sites at mask 641](a-fixed-number-of-deliveries-keeps-the-tagged-cut-prices-apart.md#input-and-protocol). A player holding the physical receiver side $B$ wants the opposite five-bit action $X$, with erasure allowed. The player has **no access to a purifier in the line problem**. For this diagnostic only, give an external helper the receiver's designated purifying registers $R$. Leave everything else in an untouched system $`E_0`$ purifying $`BR`$, including a register from which $X$ can be read. Allow independent shared pure entanglement and local isometries with all work kept. The forward size $d$ is the product of the dimensions sent by the helper on a fixed schedule. Count each transfer of $M$ to a side holding $Z$ at $`I(E_0:M\mid Z)/2`$ bits on that very trajectory. Measure a label or erasure at the end.

The target is probability $`1/2`$ of a correct action and no wrong label. The direction of the question can be reversed. The following are separate experiments.

| Input at the boundary | Minimum forward dimension | Minimum incoming half-information | Reverse price in the construction |
|---|---:|---:|---:|
| Independent word model of the restored exchange | 6 | 1.25 | 0 |
| True restored exchange, one way | 8 | 1.75 | 0 |
| True restored exchange, feedback allowed | 6 | 1.75 | 0.5 |

The first row uses the usual purification of the receiver word alone. The last two rows use that word and the receiver endpoint references specified below. The three size lower bounds persist at correct mass at least $`1/2-10^{-9}`$ and wrong mass at most $`10^{-9}`$. Incoming information prices are exact for zero error at full target mass. The reverse entry is an upper bound. At either forward dimension six or seven, the true readout requires a positive reverse fee uniformly over all schedules. These extra prices are separate from the [controlled exchange's cost of 22](copying-the-omitted-parity-at-every-middle-prefix.md#symmetrization-reversal-and-a-bypass). The readout replaces the final measurement in the diagnostic. No input-dependent communication with a helper is permitted in the original problem.

## Which guessing bound applies

The squared-dimension price occurs in [Nayak and Salzman v1, Theorem 1.1](https://arxiv.org/pdf/quant-ph/0206122v1#page=2) for a classical message and the forward part of [Lai and Chung v2, Theorem 1](https://arxiv.org/pdf/1809.10694v2#page=1) for leakage. Here the helper may have arbitrary initial correlations with the receiver without knowing the answer classically. Use only
```math
 P_{\rm guess}(X:B_{\rm final})\le d^2 P_{\rm guess}(X:B).
 \qquad (1)
```
Indeed a register of dimension $t$ gives $`\sigma_{BM}\le t\,\sigma_B\otimes I_M`$, by pinching in a basis of $M$ and bounding each diagonal block by $`\sigma_B`$. Replace it by a fresh $`I_M/t`$ to bound the gain in any guessing measurement by $`t^2`$. Lost registers and local operations cannot improve guessing. This proves (1) for arbitrary feedback and even for subnormalized ensembles. It does not charge the more restrictive sum of the two directions that can apply with a different initial resource.

Similarly if a classical variable $L$ can be measured on $`E_0`$, then
```math
 2 C_{\rm in}\ge I(L:B_{\rm final})-I(L:B).
 \qquad (2)
```
An incoming increase is a conditional mutual information bounded by the corresponding full term by processing $`E_0`$. Outgoing transfers cannot increase the information. This argument keeps $`E_0`$ coherent when computing the fee.

### When the conditional erasure experiment applies

Let the conditional states $`\rho_x`$ of $`BR`$, with uniform $X$, be within mean trace distance $f$ of
```math
 p\sigma_x+(1-p)\tau
```
for density matrices $`\sigma_x,\tau`$ with the **same** erasure state $`\tau`$ at every label. Let the $`XB`$ marginal be within trace distance $b$ of the product of its own marginals. Write $`g,w`$ for the correct and wrong probabilities of any helper protocol. Then
```math
 g\le 2f+w/31 + d^2(p/32+b+2f).
 \qquad (3)
```
In the comparison ensemble, the blank part contributes one correct label per $`31`$ wrong ones. Its correct contribution is at most $`(w+f)/31`$. On subtracting the product of the marginals, the blank part cancels exactly. Thus the active **subnormalized** input at $B$ differs from its product with the uniform label by at most $`b+2f`$ in trace distance. Apply (1) just to this summand and return to the original law. The active summand has been used for a comparison only. There is no need to measure an activation bit.

This applies to the [single erasure decoder](one-erasure-flag-from-all-the-cubic-parities.md#returning-from-an-erasure-channel) with $B$ the physical part of the **decoded independent** boundary and $R$ its own word reference. Grant the previous estimate for $f$, which tends to zero with line excess $E$. To see why $b$ also vanishes, the [physical parity estimate](copying-the-omitted-parity-at-every-middle-prefix.md#one-additional-reference-bit) gives $`I(X:B_{\rm real})\le124E`$. Replacing the real boundary by its joint endpoint decoder costs at most $`10\sqrt E`$ in trace distance, also with $X$ measured. That replacement acts by identity on the endpoint inputs and by a common isometry on the interior, up to local coordinates. Tracing the opposite intact endpoint eliminates the entire signed exchange term for each fixed word. Thus its physical receiver marginal given $X$ agrees on the true and independent laws. Taking products costs one more marginal error. In particular $`b\le\sqrt{62E\ln2}+20\sqrt E`$. Any fixed independent factor on the receiver side can be removed in the guessing comparison. Exposing its reference together with the word is already allowed by free entanglement.

Consequently, if $p$ stays positive in the limit and $`g=p+o(1), w=o(1)`$, then $`d\ge6`$ eventually and $`C_{\rm in}\ge5p/2-o(1)`$. For the information bound the output determines $X$ on non-erasure except for a vanishing error. Apply binary Fano on that event, (2) and continuity of conditional entropy on the five-bit alphabet. The same information bound for this readout holds on any actual small-excess prefix, directly by (2) with $`I(X:B_{\rm real})\le124E`$. The state comparison in (3) was only supplied for the decoded case.

## The true reference of the restored swap

Fix the [controlled exchange](copying-the-omitted-parity-at-every-middle-prefix.md#symmetrization-reversal-and-a-bypass) at activation probability $`1/2`$, after both payloads return and before measuring the copied control. Use one untouched copy of each classical input, including the pad if present. For the two tags and four-dimensional payloads at fixed pad $U$ and answer sign $S$, purify by
```math
 |\Omega_{US}\rangle=(|I\rangle+US|G\rangle)/\sqrt2,
 \qquad G=(Z\otimes Z)\otimes F_4 .
```
Here $`|I\rangle`$ pairs each system with its own maximally entangled reference half, $`|G\rangle=G|I\rangle`$ with $G$ on the physical side, $Z$ is the sign diagonal and $`F_4`$ exchanges payloads. Tracing the references gives $`(I+USG)/64`$. The helper gets precisely the receiver-side word, pad if present, tag and payload **references**. All physical copies of the activation $h$ belong to the players, outside the helper. On the true support the activated operation is multiplication by $S$. Thus the two orientations $`i=0,1`$ have signs $`S^h(US)^i`$.

On the complementary system $`E_0`$ measure $h$, the opposite action $x$ and the Bell phase $i$ of the opposite tag and its reference. This does not change the $`BR`$ density when the results are ignored. These labels are independent and uniform. Conditional on them the state consists of the following parts, up to known fixed registers.

* The receiver knows $h$. Its tag with the helper's tag reference is a Bell pair of phase $i$. Their joint payload is a normalized maximally entangled pair in orientation zero and $`I_{16}/16`$ in orientation one. The exchanged orientation has each half paired with an outside system.
* Their word is a maximally entangled state in the computational basis of the six receiver bits. In coordinates $y$ for the five-bit action and $z$ for the remaining bit it has phase
```math
 \left[D(y,z)(-1)^{x^\top y}\right]^{a},\qquad a=i\oplus h .
```
The sign $D$ is the receiver-only part of the printed cubic. The sender-only part is a scalar conditional on the sender word. The pad at a receiving left end contributes an extra maximally entangled bit with phase $i$ because of $`U^i`$. When the pad is on the opposite side the factor is a scalar.

For the left receiver **the extra pad pair itself therefore also carries the tag phase**. The argument below keeps this duplicate phase explicitly. In either direction the physical marginal at the receiver is independent of $`x,i`$ given $h$.

The accessible information variable on $`E_0`$ is
```math
 L=\begin{cases} x & a=1,\\[0pt]\bot & a=0 .\end{cases}
```
Let $`b_*`$ be the conditional probability of failing to return $x$ at activation $`a=1`$, including abstention, and $`r_*`$ the conditional probability of returning any label when $`a=0`$. Then
```math
 g=(1-b_*)/2+r_*/64,\qquad w\ge31 r_*/64 .
 \qquad (4)
```
This uses the full blank ensemble's independence of $x$. At the exact target the output equals $L$, with entropy $`1+5/2=3.5`$ bits. The initial physical side knows nothing of $L$. Equation (2) gives $`C_{\rm in}\ge1.75`$ bits even with feedback. At the stated tolerances both conditional failures are at most $`2.1\cdot10^{-9}`$, and Fano on $`33`$ values gives the corresponding continuous bound. Reweighting the $`33`$ conditional states equally leaves the physical marginal the same for all. The success in this comparison is $`(32(1-b_*)+1-r_*)/33`$, forcing $`d\ge6`$ by (1).

## Why the one-way encoder needs eight dimensions

With no feedback, defer all receiver operations until the last arrival. The helper's whole channel then commutes with every physical receiver unitary, including phase changes of the word. Fix $`h=0`$. Call the $`32`$ active states the first list and the single blank the idle state. In the active states **replace** $`I_{16}/16`$ by the idle payload pair. The error probability on each active letter increases by a factor of at most $`16`$ because the new payload is dominated by $`16`$ times the old one. The two lists now use the same payload. This change is needed even if the helper acts on its payload reference.

For every $v$ in the five-bit space act on the receiver by $`(-1)^{v^\top y}`$. This permutes the first list by translation and generates $`32`$ translates of the idle state. Also the first list and the idle translates in corresponding order differ by one fixed physical unitary, the product of the tag sign, $D$ and, at the left receiver, the pad sign. All these identities hold after the helper's encoding and before the final receiver decoder. This gives binary tests for every pair among $`64`$ states.

* For two active states use the decoder directly.
* For two idle translates first convert to the corresponding active states by the fixed unitary.
* For one of each, translate the idle one back to the actual blank and use the decoder.

Each side's error in every binary test is at most
```math
 \epsilon=\max(2\cdot32\cdot16 b_*,2 r_*).
```
The factor two pays for fixing $h$. Monotonicity of root fidelity under the test bounds each pairwise root fidelity by $`2\sqrt\epsilon`$. Grant the [proof of Montanaro v2, Lemma 3](https://arxiv.org/pdf/1908.08312v2#page=3). Before taking the worst case the sum of all error probabilities of the pretty-good measurement is bounded by the sum of the root fidelities over **ordered** distinct pairs, by the off-diagonal Gram blocks. Dividing by $`64`$ gives average error at most $`126\sqrt\epsilon`$. With the artificial uniform law on these $`64`$ states the receiver initially has the very same density in all cases, even with an arbitrary independent prior. Consequently
```math
 1-126\sqrt\epsilon\le d^2/64.
```
This forces $`d\ge8`$ even at the positive tolerances. In contrast, counting only correct replies in (1) without the erasure component would permit $`d=4`$ at the exact target. Filling abstentions by independent guesses raises that elementary lower bound to five.

### A positive price for feedback at the smaller dimensions

At $`d\le7`$, even if both errors are allowed to be $`5\cdot10^{-10}`$, the reverse half-information must exceed $`\exp(-10^{13})`$ bits. Here the two errors are shortfall of correct mass from one half and wrong mass. This tiny constant is only to exhibit uniform separation.

There are at most two forward sends of dimension at least two, so at most three reverse-only segments. If the sum of all reverse fees were at most that bound, use the [silent simulation at cdcd9d008, equations (2) and (3)](when-small-receiver-information-lets-both-parties-stay-silent.md#claim) on each such segment. Include the entire original state at the start of that segment and its original outside purification. The prior systems are part of this input. In the simulation formulas take $`x=10^{13}`$ and $`N=10^{22}`$. The stated bound on $`\Delta_L`$ is below $`1.3\cdot10^{-25}`$, and $`4\Delta_L(1+\ln N)+8/N\lt10^{-20}`$. Thus vector error $`10^{-10}`$ is available with a fresh shared state for each segment.

Replace segments from last to first. Each comparison then still starts on the true input for that segment and subsequent isometries preserve vector distance. Retain all returned resources. The entire change in each event probability is at most $`3\cdot10^{-10}`$. The result has only forward deliveries and violates the one-way bound just proved. The fixed dimension cap is what permits this use of the earlier simulation even if the number of reverse deliveries grows.

## Matching constructions

### A common code

For $`N\le d^2`$ map $N$ orthogonal reference coordinates $j$ to $N$ distinct normalized Weyl Bell vectors $`w_j`$ on a sent $d$-dimensional system and a retained one of the same size. This uses the [unitary basis in Werner v1, Theorem 1](https://arxiv.org/pdf/quant-ph/0003070v1#page=5). For a uniform phase state with phases $`f(j)`$, the resulting pure state is
```math
 N^{-1/2}\sum_j f(j)|j\rangle |w_j\rangle .
```
The cross operator on the retained system for phases $`f,g`$ is $`I_d\sum_j f(j)\overline{g(j)}/(Nd)`$, since tracing the receiver coordinate forces the two indices equal. Orthogonal phase lists therefore give mutually orthogonal receiver supports of rank $d$ with flat spectra. This is a single isometry on the reference, independent of which phase is present.

On the independent model take a copied fair flag, a plain phase pair at zero and the $`32`$ equally likely character phases at one. Use only the five-bit action reference and $`d=6`$. The receiver reads the orthogonal phase supports at one and abstains at zero. Equation (3) with $`p=1/2,b=f=0`$ requires $`d\ge6`$ even with feedback. In the pure send formula $`2C=H(M\mid B)+H(M\mid R_{\rm kept})`$, the terms are $`\log_2 6+2.5-5`$ and $`5-\log_2 6`$, giving the claimed $`1.25`$. Equation (2) with $X$ gives the lower bound. This model includes the action register and the word reference at the [decoded exchange control](one-erasure-flag-from-all-the-cubic-parities.md#checks-of-the-hypotheses). It omits the physical signed endpoint correlation.

For the real one-way construction include the tag and the five action coordinates in the encoder, $`N=64`$, $`d=8`$. Leave the spare bit, payload and any pad references at the helper. At each physical $`h,z`$ the active phases on the tag coordinate $t$ and action $y$ are
```math
 (-1)^{(1-h)t}D(y,z)(-1)^{x^\top y},
```
and the blank phase is $`(-1)^{ht}`$. These are mutually orthogonal. The physical $z$ is classical after tracing its reference. The same is true for the optional pad, and the physical payload is maximally mixed. Thus the receiver reads $L$ exactly. For $`H(M\mid B)`$ the entropy on the tag and action with the message is $`3.5+3`$, compared to six bits before the send, conditional on the other classical registers. The helper's input is maximally mixed, so $`H(M\mid R_{\rm kept})=6-3`$. The incoming fee is $`1.75`$.

### One feedback qubit

The receiver rephases the physical tag by $`Z^h`$ and sends it to the helper. The helper's Bell test can now read $a$ directly. The sent tag has conditional entropy one given the remaining physical side. Given the helper before delivery it has conditional entropy zero. Indeed the two tag phases are equiprobable and the other helper marginals are maximally mixed at each phase. This transfer costs $`1/2`$.

On $`a=0`$ use a blank symbol. On $`a=1`$ the helper takes the five word-reference action bits in the binary Fourier basis, obtaining $j$. Retain a copy of the symbol and all work. Dense code the $`33`$ possible values on one shared maximally entangled pair of dimension six. The receiver removes $D$ on its own word and measures the action coordinate in the Fourier basis, obtaining $`j+x`$ by binary addition. This gives $x$ exactly. The optional pad does not enter this measurement.

For the forward fee, the symbol is independent of the receiver's remaining physical systems. Conditional on activation and $j$, averaging over $x$ gives a maximally mixed action at each spare value. The physical payload and any pad remain maximally mixed after discarding their references. The symbol is determined jointly by $`E_0`$ and that receiver, since $`E_0`$ can obtain $`a,x`$ and the receiver can then read $`j+x`$ on activation. The two halves of the dense code after delivery store the classical symbol in orthogonal states because its copy remains at the helper. Before delivery the receiver half is independent. The unhalved information increase is exactly $`3.5`$, proving the last row. The reverse fee has not been optimized.

## Replays and scope

[Direct contractions](../experiments/transferring_the_word_reference_of_a_completed_exchange.py) use all $`4096`$ cubic values, both tag orientations and the actual exchange projector. The printed independent successes on activation are $`0.2734375,0.5,0.716796875,1`$ at dimensions three through six for the implemented codes. The true transferred states give entropies $`6.5`$ and $`3`$ on the indicated blocks in both directions, with both spare values and both flags. All $`8192`$ feedback Fourier cases decode. The [Lean 4.19 checks](../lean/HalfErasureReferencePrice.lean) verify the scalar parts of (3), (4) and the two integer thresholds from the comparison inequalities, at trust zero with the standard axioms.

The prior search included assisted state discrimination, interactive min-entropy leakage, quantum side information, state redistribution and dense coding. The squared-size bound and the unitary basis are granted. The extra demand here is that one map on a specified reference must work for the physical orientations, with every false acceptance still counted. These helper bounds give no lower bound on the unrestricted line infimum beyond the previous results. They give no complexity class implication.
