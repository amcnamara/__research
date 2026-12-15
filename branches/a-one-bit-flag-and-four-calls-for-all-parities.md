# A one-bit flag and four calls for all parities

A single classical flag sent over prior entanglement can enable the full order of the late parity correlation. For the same receiving state, the best free correlation has order $`1/s`$, whereas four coherent calls give order $`1/\sqrt s`$, with $s$ the number of possible words. Both outcomes of the flag count. In this construction the unsuccessful outcome contributes exactly half the free correlation.

## Model and comparison

Use the [signed history experiment](a-late-parity-of-one-hidden-activation-word.md#physical-entry-and-checks) for a uniform word $`x\in\mathbb F_2^k`$, $`k\ge2`$, $`s=2^k`$. Every sign $`y_j(x)=(-1)^{j\cdot x}`$ for $`j\ne0`$ is represented by a public payload drawn from its conditional law. The sender sees the whole file and can determine $x$ exactly before sending one classical bit. The reader holds the bit and its share of the prior state. Only then is the uniform nonzero request $j$ drawn. Compare the best free measurement of that memory with the best sign correlation allowing any finite number of late coherent bit calls, under zero mean active query weight on one fixed sign. The paying sign $`h\in\{-1,1\}`$ can be chosen either way. There is no later message.

The [dimension bound](the-dimension-of-a-late-parity-memory.md#from-a-parity-to-a-full-word-measurement) grants [Nayak and Salzman, version one, Theorem 1.1](https://arxiv.org/pdf/quant-ph/0206122v1#page=2) on whole-word decoding with entanglement and qubit communication. For one **classical** bit, the corresponding probability is at most $`2/s`$ before calls. In fact the unnormalized conditional states $`R_{x,0},R_{x,1}`$ of the receiver sum to its fixed marginal $\tau$ before receiving the flag. For any decoding effects $`M_{x,b}`$ summing over $x$ to identity for each $b$, one has

```math
\frac1s\sum_{x,b}\mathrm{Tr}(M_{x,b}R_{x,b})
\le\frac1s\sum_{x,b}\mathrm{Tr}(M_{x,b}\tau)
=\frac2s.
```

This includes mixed prior states and all payload randomness. Hence the [initial parity collision budget](the-dimension-of-a-late-parity-memory.md#what-the-fresh-calls-preserve) has $`z\le 1/(s-1)`$, bounding every such late correlation by $`\sqrt{2/(s-1)}`$. This caps the gain too. In contrast, at a fixed **retained** dimension, [the gain on the same memory](which-parity-questions-can-start-a-call.md#statement-and-model) is at most of order $`1/s`$.

The state preparation is a single use of [the Jain–Radhakrishnan–Sen protocol as given by Bab Hadiashar, Nayak and Renner, Section 2.6, equation (2.6) and steps 1–2](https://www.math.uwaterloo.ca/~anayak/papers/BNR18.pdf#page=13). We grant the entire steering step. Their step 2 prescribes a maximally mixed output on failure. To compare with the **best** decoder of the available resource, here we retain the raw receiver system including its residual coherence after failure.

## The two flag blocks

Before the file is known share the pure state

```math
\frac{|\bot,\bot\rangle}{\sqrt2}+
\frac1{\sqrt{2s}}\sum_z |z,z\rangle .
```

The Schmidt rank is $`s+1`$, the entanglement entropy in bits is $`1+k/2`$, and the marginal is $`\tau=\mathrm{diag}(1/2,1/(2s),\ldots,1/(2s))`$. The sender projects onto $`(|\bot\rangle+|x\rangle)/\sqrt2`$ and reports success or failure. This produces unnormalized blocks

```math
|a_x\rangle=\frac12\left(|\bot\rangle+\frac1{\sqrt s}|x\rangle\right),
\qquad
R_{x,1}=|a_x\rangle\langle a_x|,\qquad
R_{x,0}=\tau-R_{x,1}.
```

In particular the flag alone is independent of $x$, with success probability $`(s+1)/(4s)`$. Each normalized success state is dominated by $`(4s/(s+1))\tau`$. The call budget uses these unnormalized blocks throughout.

For any fixed nonzero $j$, put $`A=\mathbb E_x y_j(x) R_{x,1}`$. The signed failure block is exactly $`-A`$. In the basis of the blank, the unit vector with entries $`y_j(x)/\sqrt s`$ and the uniform unit vector over labels, the restriction of $`4s^2 A`$ is

```math
\begin{pmatrix}
0&s&0\\[0pt]
s&0&1\\[0pt]
0&1&0
\end{pmatrix}.
```

The orthogonal remainder is a sign involution. Thus for $`u=\sqrt{s^2+1}`$ each block contributes $`d/(4s^2)`$ to the optimal correlation with $`d=2u+s-2`$. The full free optimum equals $`2d/(4s^2)`$. Indeed for any signed mean the spectral sign measurement realizes its trace norm.

## Four slots and an optimal late measurement

On failure use the optimal free measurement. On success, activate only the label subspace spanned by words $z$ with $`y_j(z)=h`$. Leave the blank and all other labels alone. On the enabled component we want to erase the label, while preserving a separate output coordinate $E$ orthogonal to the original receiving space.

Split off the enabled component by the known request parity of the register, and apply the binary Walsh transform there. On the actual input the label $x$ has become the vector with entries $`y_i(x)/\sqrt s`$ indexed by histories $i$. Apply a phase $`y_i(x)`$ at each of those addresses coherently. Apply Walsh again to obtain a fixed zero label, retaining the enable bit. This is $E$. The blank has not been marked.

On the [two-entry public list family](which-parity-questions-can-start-a-call.md#physical-test-and-checks), use four slots. For each history $`i\ne0`$, use the absolute positions in arm zero for entry zero in lists zero and one, digits four and five. If $a$ is the ternary offset with default one, each phase $`2a-1`$ uses one bit call with a fixed phase correction. The product gives $`y_i(x)`$ on either physical trial. The addresses depend only on the public chart and the coherent index. Compute and uncompute each address reversibly, with logarithmically many address bits in the explicit layout and polynomial local time. History zero has known phase one and skips every call. There is no unit-cost oracle for a parity of rows.

On the cheap sign every call has weight zero. On the paying sign the success label has squared weight $`1/(4s)`$ before the transform, including the success probability. Each of the four calls uses the fraction $`1-1/s`$ of that weight. Thus the conditional mean total weights are zero and $`(s-1)/s^2`$, despite four slots. Computing the phase by other perfectly readable sources could require a longer reversible scan and uncomputation.

For the final success measurement write $C$ for the uniform unit vector over the cheap labels. Multiply the signed mean by $`4s^2h`$. Its restriction to the blank, $E$ and $C$ is

```math
\begin{pmatrix}
0&s^{3/2}/2&-s/\sqrt2\\[0pt]
s^{3/2}/2&s/2&0\\[0pt]
-s/\sqrt2&0&-1
\end{pmatrix}.
\qquad (1)
```

The remaining nonzero eigenvalues are minus one on $`s/2-1`$ directions. The displayed block has determinant zero, trace $`s/2-1`$ and difference between its two nonzero eigenvalues

```math
v=\sqrt{s^3+9s^2/4+s+1}.
```

Taking the spectral signs, including the orientation $h$, and adding the failure block gives

```math
\beta_{\mathrm{late}}=\frac{d+v+s/2-1}{4s^2},
\qquad
\beta_{\mathrm{free}}=\frac{2d}{4s^2}.
\qquad (2)
```

These measurements use the known request and dimensions alone. They are stated in the query model with unrestricted file-independent gates.

### No longer schedule helps this encoding

Dilate a proposed reader to isometries with common output space. For every cheap-sign input, every pure column of either flag block must have zero active amplitude at every slot. As in the [cross inner product argument](the-dimension-of-a-late-parity-memory.md#what-the-fresh-calls-preserve), the circuit on their span is the same no-call isometry for every file.

For failure the cheap supports span their entire block. Indeed the kernel of each residual is the line spanned by $`\tau^{-1}a_x`$, since $`\langle a_x|\tau^{-1}|a_x\rangle=1`$. Distinct cheap words give different lines and $`s/2\ge2`$. Failure cannot improve upon its free term.

For success let $P$ be the projection onto the span of cheap vectors in the initial flag block. Every paying $`a_x`$ has the same projection $`P|\bot\rangle/2`$ since the paying label is orthogonal to every cheap vector. Its norm is also fixed. Thus each paying column can only change the direction of a fixed-length component orthogonal to the common isometric image of this span. Any single choice of that direction gives the same trace norm for the signed success mean if used by every paying column, since a joint unitary can take any such direction to another while fixing the span. Arbitrary choices per file give a convex combination of these signed means, with the same fixed cheap term in each. Convexity of the trace norm gives the upper bound. The four slots align all paying columns and attain it. Even mixing the flag blocks cannot help, by the triangle inequality on their contributions.

### Interference and strictness

The gain in (2) is positive because

```math
(v-2u-s/2+1)(v+2u+s/2-1)=(s-2)(u-1)^2.
```

It is asymptotic to $`1/(4\sqrt s)`$, while the free optimum is asymptotic to $`3/(2s)`$. This attains the order of the universal one-bit upper bound on the gain. The result compares the two receivers of this same flag and marginal. A different encoder sending one bit with no entanglement can already attain order $`1/\sqrt s`$ of the late correlation by [a quadratic grouping](the-dimension-of-a-late-parity-memory.md#an-encoder-that-needs-no-later-calls).

For a control, measure the enable bit before the erasure and retain the result. The two sectors can still be processed separately, but (1) loses the entry joining the blank and $E$ and its transpose. Even the best terminal measurement of these dephased outputs yields only

```math
\frac{d+s-1+\sqrt{2s^2+1}}{4s^2}.
```

This is strictly below the free optimum, since $`(2u-1)^2-(2s^2+1)=2(u-1)^2\gt0`$. This tests dephasing this operation, without a claim about every reader having intermediate measurements.

## Checks

The [encoder and reader](../experiments/one_classical_flag_for_every_hidden_parity.py) and [checks](../experiments/check_both_outcomes_of_the_parity_flag.py) formed both flag blocks, verified the unchanged receiver marginal after forgetting the message, checked the support condition and compared full signed trace norms with (2). Both paying orientations passed each nonzero request from one through seven hidden bits. The one-bit case is an arithmetic control with zero gain, outside the failure-span argument. The middle three sizes used actual signed positions and $2576$ verified logical lifts. The other sizes used phase truth tables. The scalar rates were also checked through sixty bits.

| Hidden bits | Free correlation | Four slots | Enable bit measured | Positions |
|---|---|---|---|---|
| $3$ | $0.172848$ | $0.198875$ | $0.158134$ | $368$ names |
| $4$ | $0.089966$ | $0.118690$ | $0.081750$ | $393$ names |
| $5$ | $0.045914$ | $0.072362$ | $0.041576$ | $442$ names |
| $7$ | $0.011658$ | $0.029081$ | $0.010529$ | Truth tables |

[Lean 4.19](../lean/OneParityFlag.lean) checks the difference identity and both strict comparisons at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The support, communication and optimality proofs remain mathematical. This is a late-answer experiment on a prescribed source. It gives no general SAT algorithm or complexity class implication.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_both_outcomes_of_the_parity_flag.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/OneParityFlag.lean
```
