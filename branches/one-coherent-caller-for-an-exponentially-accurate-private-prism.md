# One coherent caller for an exponentially accurate private prism

Fix any rational $`c>0`$. For a generated family of regular three-check affine files of size $N$ and delay $t=N/8$, the following assertion is equivalent to $`\mathrm{SAT}\in\mathsf{BQP}`$.

> Uniform polynomial-size explicit private circuits reproduce, to trace distance at most $`2^{-cN}`$ for each class, the output of **one fixed caller**. That caller superposes every allowed short subset, keeps its index untouched, and requests the whole file in public order after the choice.

The caller depends only on length. Its circuit can be public. Its retained register must remain outside the implementation. The common circuit through the cut is identical for both classes, and the two purified disclosure circuits and their inverses are available by description. The same equivalence at zero error uses $`\mathsf{EQP}`$ in the [exact gate convention](what-it-costs-to-switch-an-affine-prism-file-in-private.md). No efficient circuit for this task is established. Under the external premise $`\mathsf P=\mathsf{BQP}`$, existence of the bounded-error implementation would imply $`\mathsf P=\mathsf{NP}`$.

The family can depend on $c$. The result uses [e2fa3010's encoder](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md) where only a small fixed entropy rate is lost. [9352f8aa's reader](the-protected-phase-on-uniform-reached-syndromes.md) already achieves exponential accuracy with a particular exponent on the earlier cubic layouts. Those layouts have different distance and entropy parameters.

## The retained index and the clock

Let $M$ be the public binary check matrix with one marked coordinate $p$ and file $`w=M^\top x+h\mathbf e_p`$ for a uniform seed $x$ and disclosed class $h$. The ideal targeted output uses a single such file from the beginning. The interface is the [uniform history experiment](how-long-a-coherent-prism-can-delay-choosing-its-answer.md#what-must-remain-private). Write $`\mathcal B`$ for the weight-at-most-$`t`$ ball in $N$ bits and $A$ for its cardinality.

1. Prepare the uniform superposition of the $A$ ranks. At a rank spelling subset $a$ use its sites in increasing order with minus responses, then the first address with plus responses until there have been exactly $t$ calls.
2. Keep the rank read-only and use fresh address and response registers per call. Compute and reverse the preparation using only the rank and public time. A legitimate response restores the work to zero after this reversal, leaving phase $`(-1)^{a\cdot w}`$. Retain all returned registers until the end even for a faulty answer. The caller never uses them to choose or prepare another call.
3. Supply the class externally. Read the full file using fresh basis queries. Only the joint state of the **rank and classical file** needs to be tested. Other records can be discarded.

The theorem holds for either of two initialization conventions.

* Use exact equal weights on $`\mathcal B`$ as the specified test state. Ordinary decision need never prepare that state. One can implement an arbitrarily accurate approximation by retaining independent candidate registers, preparing fair binary ranks of length $`\lceil\log_2 A\rceil`$, taking the first valid rank and coherently separating the good component. For example, put the valid rank into a separate output by a controlled swap within the first valid trial. On success this rank is uniform and factors from the trial index and the other registers, since all successful ranks have the same number of completions per trial. With $j$ trials failure has mass at most $`2^{-j}`$. Tracing the success flag leaves trace error at most that mass.
* For an exact bounded circuit over fair Hadamard coins, use one such trial and **keep the entire rank**. Map excess ranks to the singleton at the last position. The legitimate sublist has uniform weights and total mass greater than $1/2$. The test is now on the whole larger register. This version needs no approximation or precise rotation in the caller.

Binary Pascal counts and lexicographic subset unranking require only polynomially many operations on $O(N)$-bit integers. The address, plus or minus preparation and clean reversal at each of the $t$ times have polynomial cost. The rank can be entangled with the private memory only through those calls. An equivalent realization keeps a second copy of the rank isolated and controls the preparations by the first, provided the joint coherence of the two copies is tested.

## Two selected arms inside the caller

At a forced step of the SAT reduction let $e$ be a real lift, $`Me=\sigma`$ the public target, and $`\beta=e_p`$ the unknown answer. Write $`a_z`$ for the public shift at rank $z$ from the [two-arm construction](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#counting-the-reached-set-and-the-two-arms). Its $2^r$ ranks give $`2^{r+1}`$ **distinct** legal histories

```math
 a_z,\quad b_z=a_z+e .
```

Let $T$ be this union of records, using only the valid ranks in the binary version. Write $P$ for its total probability. With $`h_2`$ binary entropy and $`0<\epsilon\le\min(c,1/8)`$ in the encoder,

```math
 P=\frac{2^{r+1}}{A}
 \quad\text{or}\quad
 P=\frac{2^{r+1}}{2^{\lceil\log_2 A\rceil}},
 \qquad r\ge N(h_2(1/8)-\epsilon),\qquad P\ge 2^{-\epsilon N}.
```

The physical history is a subset, so the permutation of the caller's original rank order into the two arrays above exists. The hidden lift enters only the analysis. No circuit searches for the second array.

The implementation cannot change the marginal probabilities of the untouched rank. Postselecting $T$ in the correct and implemented outputs therefore gives probability exactly $P$ on **both** sides. Projecting and dividing by that common probability gives conditional trace distance at most $`\delta/P`$ for unconditional distance $`\delta`$. This simple estimate would require $`\epsilon\lt c`$. Coherence with the rest of the caller gives a sharper estimate.

## A sharp cost for losing the relative sign

For a fixed class $h$, let $`\phi_a`$ be the pure common prefix on all registers except the rank along schedule $a$. Keep any discarded environment as inert work. Let $`V_h`$ be the purified ordered disclosure using fresh registers. Pad both suffixes to common registers, using a basis label $w$ for the returned file. Include copies needed to realize dephasing.

An invalid $w$ could spoil the comparison between an unknown short representative and a public long one. Replace it for sign computation by

```math
 \widehat w_h =
 \begin{cases}
 w & w+h\mathbf e_p\in\mathop{\mathrm{im}}\nolimits M^\top,\\[0pt]
 h\mathbf e_p & \text{otherwise}.
 \end{cases}
```

This is a polynomial elimination test. Keep $w$ itself. In the accuracy argument apply the visible diagonal sign $`(-1)^{a\cdot\widehat w_h}`$ controlled by the rank and disclosure, then trace everything except the rank. The ideal result is the pure initial rank state $`|u\rangle`$. The actual result $`\rho`$ is within trace distance $`\delta`$ of it by contractivity. Its matrix entries are the probability-amplitude weighted inner products of the unit vectors

```math
 g_a=(-1)^{a\cdot\widehat w_h}V_h\phi_a ,
```

where the sign acts on the returned basis label. Define the average paired loss

```math
 \lambda_h=2^{-r}\sum_z \frac{\|g_{a_z}-g_{b_z}\|^2}{4}.
```

In the rank space, this is the conditional probability of the antisymmetric part on the designated pairs inside $T$. For $`0\lt P\le1`$ and $`0\le\lambda\le1`$ put

```math
 F(P,\lambda)=
 \frac{P\lambda+\sqrt{(P\lambda)^2+4P(1-P)(1-\sqrt{1-\lambda})^2}}2 .
```

**Claim.** The full test forces

```math
 \delta\ \ge\ F(P,\lambda_h)\ \ge\ \tfrac12\sqrt P\,\lambda_h .
```

To see this, take the two unit vectors obtained by restricting $u$ to $T$ and its complement and normalizing them. In the first direction the actual diagonal is at most $`P(1-\lambda_h)`$, since $`P\lambda_h`$ mass lies in the orthogonal antisymmetric subspace. The other diagonal is at most $1-P$. By positivity the real part of the actual off-diagonal is at most $`\sqrt{P(1-\lambda_h)(1-P)}`$. In any nonnegative real unit direction on these two axes the expectation of $`|u\rangle\langle u|-\rho`$ therefore dominates the quadratic form of

```math
 \begin{pmatrix}
 P\lambda_h & \sqrt{P(1-P)}(1-\sqrt{1-\lambda_h})\\[0pt]
 \sqrt{P(1-P)}(1-\sqrt{1-\lambda_h})&0
 \end{pmatrix}.
```

Its largest eigenvalue is $F$, with a nonnegative optimal direction. The corresponding binary projection is a valid trace-distance test. For $P=1$ the first direction suffices. The last bound follows from $`1-\sqrt{1-\lambda}\ge\lambda/2`$ inside the square root.

## Extracting the bit without postselection

Solve $`Ml=\sigma`$ by ordinary elimination. The representative $l$ can be long and can have the wrong marked bit. On any output basis string use

```math
 D_h(w)=(-1)^{l\cdot\widehat w_h+h l_p},
 \qquad U_h=V_h^\dagger D_h V_h .
```

The repair makes the following identity valid even on a malformed answer. For some $x$ we have $`\widehat w_h=M^\top x+h\mathbf e_p`$, so

```math
 (-1)^{(a_z+b_z)\cdot\widehat w_h}
 =(-1)^{e\cdot\widehat w_h}=(-1)^{h\beta}D_h(w) .
```

Take $`\Phi_a`$ to be the normalized sum of $`|z\rangle\phi_{a_z}`$ over the ranks $z$ and similarly $`\Phi_b`$ for the other arm. The average paired loss gives exactly

```math
 (-1)^{h\beta}\mathop{\mathrm{Re}}\nolimits\langle\Phi_b|U_h|\Phi_a\rangle
 =1-2\lambda_h .
```

The actual decision algorithm generates just $`\Phi_a`$. Compute each known shift from $z$, run its sorted prefix with the same fresh registers, and undo the caller's preparations as above. The actual state on a branch really is $`\phi_{a_z}`$. Each private gate sees only its private system and the current query, with identical preparation and timing. Neither the retained rank nor its prior distribution is a service input. The original caller's reversible address computation can be run with the lexicographic rank of $`a_z`$ and then that rank can be erased from $z$. This does not erase returned response garbage or assume it was clean.

Interfere the two $`U_h`$ on this prepared state with a fresh control. The success probability for $`\beta`$ satisfies

```math
 \left\|\frac{U_0\Phi_a+(-1)^\beta U_1\Phi_a}2\right\|^2
 \ \ge\ \max(0,1-\lambda_0-\lambda_1)^2
```

by projecting onto $`\Phi_b`$. For $`\delta\le2^{-cN}`$ each loss is at most $`2\delta/\sqrt P\le 2^{1-cN/2}`$. This gives constant advantage once $N$ exceeds a fixed threshold. Handle smaller residual instances by direct evaluation or pad them with unused input blocks. All circuit descriptions, controlled forward and reverse gates, the ordered reads, elimination and reversible arithmetic are charged. No witness, projection onto a rare event, inverse of an unknown device, or preparation of $`\Phi_b`$ is required.

Use the [forced-bit reduction](the-forced-sat-phase-at-any-fixed-rate-of-syndrome-entropy-loss.md#one-observation-that-retains-the-sign), testing the final assignment and bounding first error by repetition. Computations on invalid descriptions are polynomially clocked, with no correctness requirement. At zero error this step is exact. Conversely the [SAT phase compiler](what-it-costs-to-switch-an-affine-prism-file-in-private.md#from-a-phase-reader-to-a-compiler) handles every caller. At bounded error take ordinary quantum SAT on the short-word verifier, coherently repeat with majority to decision error at most $`2^{-2cN}/4`$, phase and uncompute. The vector error is at most $`2^{-cN}`$ by orthogonality of the retained syndrome labels. This uses $`O_c(N)`$ repetitions. Exact SAT permits an exact phase.

## Tight error for this decoder

For arbitrarily large examples take $N$ a multiple of 24 and each check the sum of its position and the next two cyclic positions. Both degrees equal three. The kernel consists of the four period-three words from an even-weight triple. Every nonzero difference has weight $2N/3$. With $t=N/8$ every short history has a distinct syndrome, the mark at position zero changes on the kernel, and a history can be recovered by testing all four initial bit pairs in the recurrence.

Number positions from zero. Use either singleton $e$ at zero or one. Let $`a_z`$ contain position two and an arbitrary subset of positions three through $t$, so there are $`2^{t-2}`$ independent ranks, and $`b_z=a_z+e`$. All histories fit. Neither arm includes the filler singleton. The union mass is $`2^{t-1}/A`$ in the uniform case, or $`2^{t-1-\lceil\log_2 A\rceil}`$ in the binary case. Both decay exponentially.

Use the actual [Walsh seed implementation](what-it-costs-to-switch-an-affine-prism-file-in-private.md#from-a-phase-reader-to-a-compiler) with one additional qubit initially zero. Before transforming the seed to disclose the file, recover the history from its syndrome and rotate the extra qubit by $`\theta`$ on the first arm and $`-\theta`$ on the second. Here a real plane rotation of angle $`\theta`$ takes the initial axis to $`(\cos\theta,\sin\theta)`$. Reverse the angles in class one. Off the arms do nothing. Uncompute the history and perform the ideal marked phase and seed transform. All address tests and inverses have polynomial circuits. For the exact example at $`\theta=\pi/8`$ include the controlled real plane rotation of that angle in the finite gate set. A rotation available only up to a global phase would need a separate phase correction before being controlled. Over the original universal gate set the curve describes arbitrarily close approximations, with gate synthesis charged at the requested precision.

After the visible history correction, the rank vectors factor from the file except for these flags. The mass lost to the antisymmetric component is $`P\sin^2\theta`$. The symmetric component on $T$ is multiplied in amplitude by $`\cos\theta`$. The outside component is unchanged. For $`0\le\theta\le\pi/2`$ the positive part of ideal minus actual has precisely the single positive eigenvalue $`F(P,\sin^2\theta)`$ when there is any loss. Thus even the original joint rank and file distance is exactly this quantity. Conjugating the character by the seed transform translates a first-arm syndrome to its paired syndrome. The flag is then rotated twice in the same direction, since the second-arm inverse reverses the opposite angle. The two class outputs have relative sign $`(-1)^\beta`$ and flags at angles $`\pm2\theta`$. Success is $`\cos^2(2\theta)`$, attaining the decoder bound through $`\theta=\pi/4`$.

In particular success is exactly one half at $`\pi/8`$, with trace error of order $`\sqrt P`$. These examples test the dependence of **this paired decoder** on the full-caller error. Linear recurrence already solves their underlying decision problem.

## What the written-caller simulator can do

With the class given to an offline computation, sample the file, run all ordered controlled responses on that file, and output the rank and disclosure. This costs polynomial time. Even when the caller computes a later classical choice, the [written interval simulator](simulating-a-written-caller-of-interleaved-affine-prism-files.md) gives its final channel by reversing caller operations. In this test only a private implementation has to yield both $`V_h`$ on one common initialized prefix, with the rank isolated. A final-channel description need not provide that factorization. Access to both independent simulated outputs does not identify the needed relative sign on a shared preparation.

There is also an exact private solution for this caller if the rank is fully dephased in the final test. Give identity replies on its prefix and sample the requested class honestly at disclosure. Ordered plus and minus answers on a true file would have contributed only a global phase on each classical branch after undoing preparation. The final dephasing removes that phase. The same argument works on any single fixed classical schedule of this form. The surviving coherence between the tested histories is essential.

## Replays

[Checker](../experiments/check_one_uniform_caller_at_the_affine_prism_cut.py), signed 050c690e. Run with Python 3 and NumPy. The clean archive also passed the [written branch instrument](../experiments/check_entangled_interleaved_affine_prism_callers.py) and [affine sampling](../experiments/check_near_uniform_protected_syndromes_by_affine_sampling.py) regressions.

* Two disjoint circulants of lengths nine and seven give $N=16$, $t=2$, 137 distinct short syndromes and marked distance six. The written fixed-class replay and clean private prefix agreed on all 17,956,864 rank, seed and class triples. The written crossing test selected the prescribed guess on both classes.
* At targets 259 and 385, the marked bits are zero and one. The first arm consists of bitmasks 0, 4, 8 and 16. Its four partners use the respective singleton. The union mass is $8/137$ or $1/32$. The long representative toggles a marked kernel direction. Direct full-length Walsh transforms, inverse rotations and both disclosures reproduced the formula at six angles per sign. At $`\pi/8`$ the measured distances were 0.0226300885274 and 0.0157288436464 for the two rank conventions. Each decision probability was 0.5 within $`10^{-12}`$.
* Another 272 complex Gram tests varied the weights across pairs, allowing nonorthogonal error directions. The bound held in all numerical tests. The growing examples checked the four kernel words and the fraction arithmetic through $N=2400$.

[Lean correction](../lean/OneCallerCharacter.lean), signed ce7c16e4. In a fresh directory with the pinned Lean 4.19.0 run `LEAN_PATH=. lean --trust=0 -DwarningAsError=true -o NAME.olean NAME.lean` on `ShortParityBoundary`, `TranslatedPrismPackets` and `OneCallerCharacter` in order. The five new reports use at most `propext` and `Quot.sound`. The theorem `allRepresentatives` characterizes when the unmodified test is invariant under every kernel change, and `paired` handles every returned string given a sound membership test. The row-space computation by elimination, trace comparison and circuit implementation remain separate arguments.
