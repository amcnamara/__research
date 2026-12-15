# When returning the cubic tag costs half a bit

[Allowing one parity after the return](what-one-action-parity-can-save-on-the-returned-tag.md) still costs half a bit at six when the nonzero physical spectral ratio is below five, with a two-fifths bound on unrestricted spectra.

Use the [restored exchange at mask 641](the-price-of-reading-an-external-cubic-reference.md#the-true-reference-of-the-restored-swap), in either direction. The readout has an **external helper** holding the designated receiver references. This access is absent on the original line. Keep all work and allow arbitrary independent shared pure entanglement. Write $`C_f,C_r`$ for the incoming and reverse sums of $`I(E_0:M\mid Z)/2`$ in bits. Here $Z$ is the destination before that send and $`E_0`$ purifies the full two-party state.

**Claim.** Send all feedback first and all forward messages second, with forward dimension product $`d\le7`$. Suppose the feedback leaves the helper no information about the active five-bit action at each fixed value of the exterior flags specified below. Require zero wrong answers and correct mass $`1/2`$. Then
```math
                   C_f=7/4\quad\Longrightarrow\quad C_r\ge1/2 .
                   \qquad (1)
```
This applies in particular to arbitrary coherent returns controlled by the physical word while keeping a copy of its computational action coordinate. It allows operations on the tags, pad, payloads and shared resource. The [full rephased tag](the-price-of-reading-an-external-cubic-reference.md#one-feedback-qubit) attains both prices at $`d=6`$. At $`d=8`$ the one-way code attains the same incoming price with no feedback.

The [positive reverse bound](the-price-of-reading-an-external-cubic-reference.md#a-positive-price-for-feedback-at-the-smaller-dimensions) permits interleaving, small errors and unrestricted feedback. The half-bit bound here uses exact equality, including equality of the incoming charge. No stability estimate is claimed.

## The refined flags

Write $h$ for the copied control of the physical exchange, $i$ for the Bell phase of the tag and $`a=h\oplus i`$. Both bits $`h,i`$ are independently uniform. At $`a=1`$ the opposite action $x$ is uniform on 32 values. At $`a=0`$ the input to the two parties is independent of $x$. Thus correct mass one half and no errors force the exact answer $`L=x`$ at one and $`L=\bot`$ at zero, by [the erasure calculation](the-price-of-reading-an-external-cubic-reference.md#the-true-reference-of-the-restored-swap). This gives $`H(L\mid h)=7/2`$.

At $`i=0`$ the payload and its reference are maximally entangled of local dimension four. At $`i=1`$ the density on these registers is $`I_{16}/16`$. Refine the latter by the sixteen equiprobable Bell states labeled by a Hermitian two-qubit Pauli $P$ on the reference. Set $`P=I`$ in the first case. This is a measurement on the exterior partners, or just a pure decomposition of the two-party density. The refined label is $`K=(h,L,P)`$. The two parties receive no announcement of $K$. Before the interaction the helper marginal is independent of $K$, and the physical marginal depends just on $h$.

The feedback hypothesis says that, for each fixed $`h,P`$ on activation, the helper density after the reverse sends is the same for every $x$. This holds if a computational copy of the physical action coordinate $y$ is kept untouched. Indeed $x$ enters only through the character $`(-1)^{x^\top y}`$, which drops out on tracing this copy. The full hypothesis is about the density including all helper work.

We can keep an extra physical copy of $h$. Its joint input with the other registers is already classical in $h$ after tracing the exterior, so tracing the extra copy gives the original two-party density throughout. In the pure send formula $`2C=H(M\mid Z)+H(M\mid Z')`$, where $`Z'`$ is the sender after delivery, this can only reduce each fee by conditioning. The helper marginal and hypothesis are unchanged. Combine all reverse sends and then all forward sends into one in each direction, by deferring local processing of received registers and using the chain rule.

## The helper must preserve its label information

Let $B$ be the physical side before the combined forward send $M$, and $`R'`$ the helper afterwards. In expressions before sending, $`R=R'M`$ denotes the helper after its local encoding. With the exterior measurement used only to expand entropies, the actual charge satisfies
```math
 2C_f=I(K:M\mid B)+I(K:M\mid R')
      +H(M\mid BK)+H(M\mid R'K).
 \qquad (2)
```
The last two terms sum to a nonnegative quantity by weak monotonicity, here zero on the conditional pure states. The first term is at least $`7/2`$ since $B$ knows only $h$ about $K$ and the final receiver reads $`h,L`$. In particular the extra copy could not have reduced the forward price. Equality forces $`I(K:M\mid R')=0`$.

Let $F$ map the helper just before encoding to its retained output $`R'`$. Equation (2) means that $F$ preserves the Holevo information of the refined ensemble exactly. Grant [Petz recovery in Hayden, Jozsa, Petz and Winter, Theorem 3 and equation (9)](https://arxiv.org/pdf/quant-ph/0304007#page=4). One channel after $F$ restores every conditional helper state. It also works on any pair of them. The equality is essential. [Lai and Chung v2, Theorem 1](https://arxiv.org/pdf/1809.10694v2#page=1) gives the forward guessing comparison on its hypotheses, with no such preservation statement. We use the [pinching proof for arbitrary initial correlations](the-price-of-reading-an-external-cubic-reference.md#which-guessing-bound-applies) below.

## A pair of helper states

Fix $h$ and any Pauli choice for the mixed orientation. Take the resulting blank ket $b$ and the active kets $`f_x`$ after feedback, before forward encoding. Up to irrelevant global phases,
```math
                f_x=Z D_x b,\qquad D_x|y\rangle=(-1)^{x^\top y}|y\rangle .
```
These commuting unitaries act on the helper. The involution $Z$ is the product of tag sign, the receiver part of the printed cubic on all six word bits, the optional pad sign when the receiver has that pad, and the chosen Pauli on the payload. This identity holds before feedback by moving the phases across the original paired kets. It persists afterwards since the helper can defer its actions. If $`i=1`$ is the blank orientation, the same Pauli undoes its change. Independent prior registers are identities in both transforms.

Let $`\sigma_0,\sigma_1`$ be the helper marginals of $`b,f_0`$. The hypothesis gives the same $`\sigma_1`$ for every $`f_x`$. Both matrices therefore commute with all $`D_x`$, and $Z$ interchanges them. Restrict the helper to their combined support.

Use [Koashi–Imoto in Hayden et al., Theorem 10, Proposition 11 and the appendix proof](https://arxiv.org/pdf/quant-ph/0304007#page=7). Use specifically the algebra $`\mathcal A`$ given by intersecting the adjoint fixed spaces of **all** channels preserving this pair. On the combined support it has the form
```math
 \mathcal A=\bigoplus_j\mathcal B(J_j)\otimes I_{Q_j},\qquad
 \sigma_a=\bigoplus_j p_{aj}\,\gamma_{aj}\otimes\omega_j .
```
Conjugating the collection of channels by $Z$ preserves it, so $Z$ normalizes $`\mathcal A`$. Conjugation by each $`D_x`$ itself preserves both densities, so $`D_x`$ commutes with $`\mathcal A`$. In particular it acts within each block only on $`Q_j`$.

The composition of $F$ and its recovery fixes the pair. Compress the recovery back to the combined support by a channel acting identically there if needed. Dilate the recovery locally, keeping the actual forward message as an environment register of this composition. For every projection $`E\in\mathcal A`$ the dilation isometry $V$ satisfies
```math
       V^\dagger(E\otimes I)V=E,\qquad (E\otimes I)V=VE .
```
The second formula follows by squaring the norm of the difference. Hence projecting before encoding onto a positive-weight block or a direction of $`J_j`$ preserves perfect decoding on that conditional ket. One could instead project the recovered helper after delivery, where giving any wrong receiver outcome still has probability zero. Inside each block the sending channel to $M$ is insensitive to the $`J_j`$ factor, even with a correlated receiver. Indeed $V$ intertwines all matrix units on $`J_j`$, so there it is identity on $`J_j`$ tensored with a fixed isometry. Trace out the recovered helper and all recovery work. These projections and the recovery are used for comparing states, without giving their results to the actual decoder.

## Two different roles for the active block

Suppose one $j$ occurs with positive weight in both states. Choose a rank-one direction in $`J_j`$ of positive weight in $`\gamma_{0j}`$, writing $E$ for the corresponding projection tensored with identity. Let $`E'`$ use any positive-weight direction of $`\gamma_{1j}`$ in that same block. Normalize the following kets after projecting:
```math
    b_v=D_v E b/\|E b\|,\qquad
    u_x=Z D_x E b/\|E b\|,\qquad
    g_x=D_x E'f_0/\|E'f_0\|.
```
The normalization of $`g_x`$ is independent of $x$. All $`u_x`$ are actual active inputs filtered by $`ZEZ^\dagger`$, which may lie in another block. All $`g_x`$ are actual active inputs filtered by $`E'`$. Both lists decode correctly, and $`b_0`$ decodes as erasure.

Use one forward encoder on the artificial list consisting of the 32 states $`b_v`$ and 32 states $`u_x`$. Initially the receiver has the **same marginal** on all 64 by the displayed formulas. Their final receiver supports are pairwise orthogonal.

* The $`u_x`$ decode directly.
* On $`b_0`$, the conditional helper marginal is the chosen pure direction on $`J_j`$ times $`\omega_j`$. It commutes with $`D_v`$. Thus a receiver unitary on the purifying space implements $`D_v`$ on this ket, by matching Schmidt bases. It commutes with the helper transforms, so before or after the encoder it translates both lists by $v$. To compare $`b_v`$ with $`u_x`$, translate back and use the decoder.
* For two idle translates use $`g_x`$. Remove the pure $`J_j`$ direction in each of $`b_0,g_0`$. The resulting kets both purify $`\omega_j`$, hence one receiver unitary takes the first to the second. It works for every translate because $`D_v`$ acts only on $`Q_j`$ in that block. It works also on the receiver after delivery because the sent channel ignores the pure direction. The active decoder then distinguishes the two translates.

The last comparison uses the **same** block to identify the common density. The artificial guessing ensemble uses the **conjugated** block to keep the physical marginal fixed. Using the same block for both purposes would require an extra equality of marginals.

For the uniform artificial list, orthogonality gives $`1\le d^2/64`$ by the guessing bound. The shared block is impossible at $`d\le7`$. Thus blank and active helper states have orthogonal supports for this choice of flags. At each fixed $h$, only one orientation has a varying payload. Comparing every Pauli against the other orientation proves the same orthogonality for the two mixtures at fixed $h$. The helper has at least $`I(a:R\mid h)=1`$ bit about the refined label after feedback. It began independent of the label. The reverse version of the information bound gives $`2C_r\ge1`$, proving (1).

## Partial returns on the actual signs

[Direct tests](../experiments/translating_one_returned_tag_sector.py) rephase the physical tag by $h$ and use Fourier tag coordinates $`t,s=t\oplus a`$ held by receiver and helper respectively. Keep $t$ coherently. Prepare a purification of a qubit density $`\theta_t`$, apply a $y$-controlled change of basis to its sent half, and send that half back. The helper can undo this change using the word reference. The return fee is
```math
 \tfrac12\left[H((\theta_0+\theta_1)/2)
             -\tfrac12 H(\theta_0)-\tfrac12 H(\theta_1)\right].
```
Indeed the sender retains the purification conditional on $`t,y`$, and the helper sees a fair mixture given $`s,y`$. In both conditional entropies the word coordinate is classical locally after tracing the opposite word. The retained label $t$ or the opposite tag $s$ makes the tag coordinate classical in the corresponding marginal. Both spare values, payload orientations and pad phases are included in the marginal checks.

Pure programs of overlap $`0.8`$ cost $`0.234497797`$ bits. For $`\theta_0=\mathrm{diag}(0.71,0.29)`$ and $`\theta_1`$ with diagonal entries $`1/2`$ and upper off-diagonal $`0.36i`$, the cost is $`0.072158083`$. At fixed helper sector $s$, changing the activation flips the physical $t$. The comparison with a fixed physical marginal must flip $s$ as well.

Try keeping $s$ while sending the action reference by a [Weyl isometry](the-price-of-reading-an-external-cubic-reference.md#a-common-code). At dimensions six and seven use the same 32 Bell words for each $s$. At eight assign different Bell words to all 64 pairs but still retain $s$. Each trial distinguishes the 32 active states perfectly. In all 16 choices of direction, spare, control and physical tag, the blank lies entirely in the active support. The incoming fee in each trial is $`1.699492141`$. The script computes the receiver mixture entropy on action and message, subtracts five and adds $`5-\log_2 r`$ from the helper, before dividing by two. Here $r$ is the dimension of the retained Bell half. The conditional program and remaining physical factors cancel from the two differences.

At dimension twelve, split the sent space into two disjoint six-dimensional spaces by $s$, each with $`r=6`$. The blank becomes disjoint and the incoming fee is $`1.75`$. The earlier one-way code at eight **moves** the tag into the encoding without retaining a copy. It also passes, as do all 8192 Fourier cases of the full-tag return at six.

[Lean checks](../lean/TranslatingOneReturnedTagSector.lean) cover pulling back the pair tests, the dimension inequality, zero information loss and the final half-bit bound. The entropy, recovery and operator arguments above are mathematical proofs with the cited inputs. The prior search included assisted state discrimination, one-way local operations, dense coding, interactive min-entropy and sufficiency of quantum channels. The distinguishing step here is the choice of two filtered active sectors on the actual erased ensemble. Exact forward optimality with feedback learning part of $x$, interleaving or positive slack remains outside (1). This diagnostic gives no extra access in the line problem and no class implication.
