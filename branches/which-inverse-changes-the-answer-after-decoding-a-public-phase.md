# Which inverse changes the answer after decoding a public phase?

December 16, 2026. QBIAS, family 947. Use the [proper one-hot inputs and original binary hashes](recovering-in-the-requested-one-hot-bucket.md#a-fixed-input-and-two-laws). Try [decoded interference for the affine bank of ORs](dual-channel-decoding-for-an-affine-bank-of-ors.md#preparing-the-affine-word). Grant the decoder the whole received string, the full hash matrix, unlimited computation, and as much retained work as desired.

**Decision.** Any classical decoding permutation in the phase experiment below gives exponentially small verified success conditional on forcing. This holds for **every** input error amplitude, even entangled across blocks, and with no covariance or graph assumption. The same obstruction holds for preparing a coherent distribution of decoded labels and keeping the recording, or reversing its preparation by a single canonical reflection. For a general inverse the clean forward state alone does not determine even the verified rate. With identical clean states the inverse can encode a solver. We exhibit the cost explicitly.

Here the decoder is designed before seeing the right side. The circuit gets that side as a phase. The [earlier retained rank test](decoding-the-work-left-by-a-phase-on-the-public-right-side.md) imposes no comparable restriction at large rank. The test here concerns mixing between characters of the public right side. An extra direct XOR in the final work alone is irrelevant since the test can be applied before that XOR.

## A fourth moment for the actual hash

Use $`S\subseteq\mathbb F_2^n`$, $`W=|S|\gt0`$, active rows $`Hx=b`$ of width $m$, $`Q=2^m`$, $`D=2^n`$, $`\mu=W/Q`$. Fix everything else including both the question mask and trial bit as in [the original experiment](one-witness-from-the-average-over-forced-histories.md#one-activated-input). Here $D$ counts **all** data labels. No rank hypothesis on $H$ is needed.

Write $`\Lambda(S)`$ for the maximum of

```math
 \mathbb E_y\Big|\sum_{x\in S} w_x \chi_y(x)\Big|^4
 \quad\text{over}\quad
 \sum_{x\in S}|w_x|^2=1,\qquad \chi_y(x)=(-1)^{y\cdot x}.
```

This is the fourth power in [Kirshner and Samorodnitsky, version 2, Proposition 1.1 and Lemma 1.4](https://arxiv.org/pdf/1801.08507v2#page=2). Grant their uncertainty inequality. The expansion over additive quadruples allows replacing the coefficients by their magnitudes, hence also bounds complex coefficients. The exact sparse case below also follows directly from their lemma on the embedded set $`\{(x,Hx):x\in S\}`$, which has the same fourth moment. We need a weighted estimate on all work components, allowing arbitrarily small nonzero entries.

For each right side suppose the last operation on the candidate is a Walsh on the data labels $y$. Write $`a_{y j}(b)`$ for the amplitudes immediately before it, with $j$ recording any retained work. Allow subnormalized vectors by retaining the actual joint mass of any success flags. Define

```math
 \widehat a_{y j}(s)=\mathbb E_b\chi_s(b)a_{y j}(b),\qquad
 L^2=\sum_{y,j}\Big(\sum_s|\widehat a_{y j}(s)|\Big)^2 .
```

If $p$ counts joint success under uniform $b$ on any subset of the verified words, then

```math
                   p\le L\sqrt{\Lambda(S)/Q}.                  \qquad (1)
```

To see this, project the output onto the counted events $`x\in S,\ b=Hx`$, writing $`v_{xj}`$ for its amplitude at the correct right side, zero outside the events. Put $`p_j=Q^{-1}\sum_x|v_{xj}|^2`$. Apply the inverse data Walsh and take the same average transform in $b$. The dual amplitude is

```math
 g_{ysj}=\frac{1}{Q\sqrt D}\sum_{x\in S}\chi_{y+H^\top s}(x)v_{xj},\qquad
 \sum_{y,s}|g_{ysj}|^4\le \frac{\Lambda(S)p_j^2}{DQ}.
```

The sum over $y$ is unchanged by each shift. The inner product with $`\widehat a`$ at this $j$ is $`p_j`$ by projection and Parseval. With norms over $`(y,s)`$, two Cauchy applications give

```math
 p_j^4\le \Big(\sum|\widehat a_j|\,|g_j|\Big)^4
 \le\|\widehat a_j\|_1^2\|\widehat a_j\|_2^2\|g_j\|_4^4 .
```

If $`L_j^2`$ is the $j$ summand of $`L^2`$, then $`\|\widehat a_j\|_1^2\le D L_j^2`$. Divide by $`p_j^2`$ when positive and sum the resulting bounds on $`p_j`$ by Cauchy using $`\sum_j\|\widehat a_j\|_2^2\le1`$. This proves (1). [Lean](../lean/VerifiedFourierMass.lean) checks the weighted pairing, cancellation and summation. The transform and fourth moment hypotheses are mathematical inputs there.

One may instead finish by a Walsh on $`D'=2^{n-m}`$ free coordinates and the fixed change of variables $`x\leftrightarrow(Hx,Bx)`$ for independent rows. In the formula for $g$ replace $D$ by $`D'`$ and the frequency by $`B^\top y+H^\top s`$. The joint frequency pair runs through the entire dual once. The same calculation gives (1).

For a Sidon source, Proposition 1.1 gives $`\Lambda(S)\le3`$. For one triple exactly one of whose literals is true, affine coordinates identify the choices with $`T=\mathbb F_2^2\setminus\{0\}`$. The fourth moment for one letter is $`3-2\sum_x|w_x|^4`$ for nonnegative coefficients of unit norm, maximized at $`7/3`$. The fourth-moment bound multiplies on products. Indeed apply it first in one variable, take the $`L^2`$ norm over the other variables of the sum of squared coefficient functions and use the triangle inequality. Products attain equality. Thus on $k$ such independent triples,

```math
                W=3^k,\qquad \Lambda(S)=(7/3)^k .
```

The original binary rows restrict to independent uniform binary rows on the two-bit coordinates, with an affine change of right side. Both the emission and the actual sign computation must use the corresponding original names.

Suppose $`L\le L_0`$ uniformly. Force implies a nonempty bucket with constant output bit. Its chance conditional on width, averaged over rows and masks, is at most $`\min(\mu,6/\mu)`$ by the [original estimate](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced). Therefore the joint successful and forced mass given width is at most $`\min(A\sqrt\mu,6/\mu)`$ where $`A=L_0\sqrt{\Lambda(S)/W}`$. If $`A\gt0`$, split at $`\mu=(6/A)^{2/3}`$ and sum the two geometric series over widths. Each width has weight at most $`5/q`$, total forcing probability at least $`3/(32q)`$, $`q=2^{\lceil\log_2(n+2)\rceil}`$ for the original number $n$ of source names. Hence the conditional verified success obeys

```math
                \delta\le O\big((L_0^2\Lambda(S)/W)^{1/3}\big).
                \qquad (2)
```

This includes zero and redundant widths. The same result holds at a uniform per-width bound on the root mean square of $L$. The sign method pays for verification and the public masked label on verified words and a fresh fair bit otherwise, including both trial conventions. Applying a phase and reversing this computation makes the clean entry equal to the forced sign times the joint verified probability at that history. No correctness on flexible histories has been substituted for verification.

## What a decoder can change

Start from normalized amplitudes $`\alpha_e`$, independent of $b$, and a uniform label $s$ with phase $`\chi_s(b)`$. Compute $`y=e+H^\top s`$, replacing $e$. At fixed $y$, the amplitude at $s$ is

```math
 Q^{-1/2}\chi_s(b)\alpha_{y+H^\top s}.
```

Apply a classical permutation of the residual labels depending arbitrarily on $y$, such as $`s\mapsto s+d(y)`$. Every output row sees only one character in $b$, so $`L=1`$. Coherent character phases and arbitrary initialized prior amplitudes before such permutations are also allowed when each resulting row still carries just one character. This proves the exponential bound $`O((7/9)^{k/3})`$ on the one-hot family. In particular changing tie rules, abandoning covariance, or globally optimizing the input amplitudes cannot rescue this experiment.

More generally a matrix $`M(b)`$ acting on the amplitudes has a nonnegative comparison matrix $`C_{ij}=\sum_s|\widehat M_{ij}(s)|`$. Convolution bounds the new $L$ by $`\|C\|_{2\to2}L`$. For a fixed matrix this cost is precisely [Stahlke, Definition 5](https://arxiv.org/pdf/1305.2186#page=10), also used in [the local simulation comparison](sparse-coherent-simulation-of-robust-terminal-oracle-bits.md). The present test never needs efficient path sampling. Starting at a unit vector independent of $b$, arbitrarily many phase calls on known character labels cost one each, as do fixed permutations and diagonal phases. Even allowing $`o(k)`$ additional single-qubit Hadamards after this start gives exponentially small verified mass on the three-choice example. The final Walsh readout in (1) is already included. Basis changes used in directly reading $b$ must be accounted for.

Now for each $y$ prepare a quantum distribution of corrections $r$ with a unitary $`U_y`$ on clean work, add the result by XOR to the old label, and optionally run $`U_y^*`$ on that work. Denote by $`\xi_{y,r}`$ the component of $`U_y|0\rangle`$ with correction $r$, and by $`\eta_{y,r}`$ the same vector after the optional reversal. They have squared norm $`\pi_y(r)`$ and are orthogonal over $r$ at fixed $y$. The map on the previous label is

```math
 |s\rangle\longmapsto\sum_r |s+r\rangle\,\eta_{y,r}.
```

In a common work basis $j$ its entrywise absolute matrix has squared spectral norm

```math
 C_y^2=\sum_j\Big(\sum_r|\eta_{y,r,j}|\Big)^2
 \le\Big(\sum_r\sqrt{\pi_y(r)}\Big)^2 .
 \qquad (3)
```

Indeed the Gram of its columns is nonnegative with this constant row sum by translation. Therefore $`L\le\max_y C_y`$. Without the reversal the correction remains in disjoint rows, giving $`C_y=1`$. A sampler returning at most $K$ possible corrections per string has $`C_y^2\le K`$ even after the inverse. More generally keep the $K$ most probable corrections at each $y$. The squared error in the whole state is exactly the average omitted mass under the received distribution of $y$, since the correction sectors are orthogonal before reversal. If that mass is $`\epsilon`$, the square root of the full verified probability under the tested distribution is bounded by $`\sqrt\epsilon`$ plus the square root of the joint bound for the kept substate. For the conditional version use the omitted mass under forcing as well. In particular an inverse-polynomial conditional success rate requires a corresponding tail beyond exponentially large lists at some histories.

For a single Householder inverse $`I-2|w\rangle\langle w|`$ with $`\|w\|=1`$, even exponentially many corrections are insufficient. The entrywise absolute matrix is bounded entrywise by $`I+2|w|\,|w|^\top`$, of norm three. The sampler up to the uncomputed recording has cost one, so $`L\le3`$. This includes a canonical preparation of any nonnegative real distribution by reflecting the starting vector into its square root. Column phases that amount to monomial changes of basis do not increase this estimate. We make no assumption that such a reflection has a cheap gate implementation.

## Identical forward states, different verified answers

To test the unrestricted inverse, use independent rows on the two-bit coordinates, and choose $B$ as above. Decompose $`y=H^\top l+B^\top t`$. Use a flat **error spectrum** $`\alpha_e=1/\sqrt D`$ on these coordinates. The incoming state factors into uniform $y$ and the character state of the old label. For a table of free labels $`z_h`$ indexed by the $Q$ right sides, choose $`z_0=0`$. Let $F$ denote the normalized Walsh on the correction register, and $`X^l`$ translation. Consider

```math
 U_y=X^l F\Phi_t,\qquad
 \Phi_t|h\rangle=\chi_t(z_h)|h\rangle.
```

For every table and every $y$, the entire clean state $`U_y|0\rangle`$ is uniform, even with the same global phase. The XOR kickback acts as $`Z_b|r\rangle=\chi_b(r)|r\rangle`$ on the computed correction. Directly,

```math
 U_y^* Z_b U_y|0\rangle=\chi_l(b)\chi_t(z_b)|b\rangle .
```

Thus the final Walsh on $y$ returns exactly the point with coordinates $`(b,z_b)`$, keeping the correction record and the character state of the old label. The fixed zero table just returns a linear section. A table made by exhaustive solution search at every nonzero right side hits every nonempty such bucket. Both have $`C_y^2=L^2=Q`$. Substituting $F$ alone, still identical on clean input, returns the all-zero pair word, which violates all the ORs.

One may compute a table entry reversibly in superposition by scanning the free words for that right side. Charge the scan, verification, uncomputation, and both directions of the complete sign circuit. At widths near $`\log_2(3^k)`$ the scan has exponential length in $k$. It is finite also on empty buckets and can fail fairly on singular rows. If this computation were available at polynomial cost on the hard instances, the necessary signal would already be supplied. The example prevents deducing either a success guarantee or an exponential obstruction from clean correction distributions alone.

[The circuit replay](../experiments/testing_both_extensions_of_the_same_path_to_a_public_offset.py) checks 96 complete contractions on the two- and three-block instances, including a dependent row, classical corrections, reflections, dense complex unitaries, and the three uniform-output extensions. It verifies 160 numbered signed trials. At three blocks and four independent rows the trials have two empty, nine mixed and five forced right sides per polarity. The uniform error input with $F$, the zero table, and the lookup table hits respectively zero, three and thirteen of the sixteen right sides. Among the five forced it hits zero, zero and four. With no inverse all three uniform-output cases give the same failed data output. This is a finite comparison with the original verifier.

[The general decoded interference construction, version 1, Theorem 3.3](https://arxiv.org/pdf/2611.12718v1#page=22) takes block success as a premise and permits quantum processing of the received string itself. Its Theorem 5.2 assumes local conditions. Our correction argument only addresses the displayed operations controlled by the received string. The Fourier estimate (1) applies more broadly, but a large $L$ is compatible with any performance. No obstruction to arbitrary uniform public circuits follows.
