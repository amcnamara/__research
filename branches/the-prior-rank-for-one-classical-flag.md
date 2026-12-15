# The prior rank for one classical flag

[One transmitted bit](a-one-bit-flag-and-four-calls-for-all-parities.md) can let a reader improve its correlation on a later parity question by order $`1/\sqrt s`$, where $s$ is the number of possible words. That encoding uses prior Schmidt rank $`s+1`$. The minimum rank for this order of improvement grows as $`\sqrt s`$.

## Price at every rank

Let $`k\ge2`$, $`s=2^k`$ and $`r=s-1`$. The word $x$ is uniform on $`\mathbb F_2^k`$. Before the file is drawn, share a pure state of Schmidt rank at most $R$. The sender sees the full [file of signed activations](a-late-parity-of-one-hidden-activation-word.md#physical-entry-and-checks), then sends one classical bit. The receiver keeps that bit and the whole available receiving system. Only then draw a uniform nonzero binary mask $j$. The target sign is $`y_j(x)=(-1)^{j\cdot x}`$. Permit arbitrary finite coherent calls to individual bits of the file, with mean total active weight zero on one specified sign. All records of both outcomes of the one-bit message count. No return communication is allowed.

The gain of a protocol is its mean correlation minus the best correlation attainable on the same receiving memory without fresh calls. Denote its supremum by $`G_R`$. The upper bound applies to any payload law on the promised signs, the lower to the signed two-entry lists. For every $`R\ge2`$,

```math
\frac{\min(R,\sqrt s)}{200s}
\ \le\ G_R\ \le
\min\left(\frac{8R}{s-1},\sqrt{\frac{2}{s-1}}\right).
\qquad (1)
```

Independent shared coins made available to both decoders do not change these bounds. The construction for mean gain uses none. With no entanglement, $`G_1=0`$. A classical value compatible with the cheap sign cannot activate any call. If it is incompatible, the target is already determined.

### Two different upper bounds on the same call

The [one-bit decoding bound](a-one-bit-flag-and-four-calls-for-all-parities.md#model-and-comparison) grants the entanglement-assisted [Nayak–Salzman comparison](https://arxiv.org/pdf/quant-ph/0206122v1#page=2) and uses the sharper classical-message success bound $`2/s`$. Thus the sum of initial nonconstant parity collision terms is at most one. This implies the second upper bound in (1).

For the first bound absorb fixed local preparation and its ancillas into the late circuit. The two received blocks on the original Schmidt space have total dimension at most $`2R`$. If local encoding operations on the receiver are required before the request and discard data, the comparison must use the same record for the free decoder. Here the record is the complete receiving system at the instant of transmission, with all later receiver operations available to both strategies.

For request $j$ project off the span of the initial states compatible with the cheap sign. Let $`w_{xj}`$ be the mean mass in this projection given the word. By the [weighted support argument](which-parity-questions-can-start-a-call.md#from-possible-calls-to-added-correlation) the difference between the actual and a no-call response is at most

```math
4\sqrt{\Pr[w_{xj}\gt0]\,\mathbb E w_{xj}}.
```

The first factor under the root is at most $`4R^2/r`$ by retained dimension and orthogonality of the masks. The second is at most $`1/r`$ by the one-bit collision bound. This gives $`8R/r`$. Using the dimension for both would lose a factor growing as $`\sqrt R`$.

## Steering the two halves

Grant the single-copy [Jain–Radhakrishnan–Sen protocol in Bab Hadiashar, Nayak and Renner, Section 2.6, equation (2.6)](https://www.math.uwaterloo.ca/~anayak/papers/BNR18.pdf#page=13). We keep the residual on failure as in the [full-word control](a-one-bit-flag-and-four-calls-for-all-parities.md#the-two-flag-blocks). Choose a power of two $`N\ge2`$ such that $`2N+1\le R`$ and $`N^2\le s`$. Use two disjoint subvectors $a,b$ of $x$ of alphabet size $N$, ignoring the other bits. In the label basis consisting of a blank and two disjoint alphabets $A,B$, use the pure prior state

```math
\frac{|\bot,\bot\rangle}{\sqrt2}+
\frac1{2\sqrt N}\sum_{z}
\left(|A,z\rangle|A,z\rangle+|B,z\rangle|B,z\rangle\right).
```

The marginal $\tau$ has weight $`1/2`$ on the blank and $`1/(4N)`$ on each other label. This has rank $`2N+1`$ and entropy $`1+\tfrac12\log_2(2N)`$ bits. Test on the sender side for the unit vector

```math
|\bot\rangle/\sqrt2+(|A,a\rangle+|B,b\rangle)/2.
```

Send the test outcome. On success the unnormalized column is

```math
|v_{ab}\rangle=\tfrac12|\bot\rangle+
\frac{|A,a\rangle+|B,b\rangle}{4\sqrt N}.
```

Its squared norm is $`1/4+1/(8N)`$. On failure the unnormalized state is exactly $`\tau-|v_{ab}\rangle\langle v_{ab}|`$. For every nonzero request the signed means on the two outcomes are opposites. Hence both contribute equally to the optimal free measurement.

### Correlation on each class of request

Write $`\chi_c(a)=(-1)^{c\cdot a}`$ and similarly for the second alphabet. For a request using only the two subvectors with nonzero restrictions $c,d$, the signed success mean has only two opposite rank-one terms, between the two normalized character vectors. Both have coefficient $`1/(16N^2)`$. Thus its trace norm is $`d_2=1/(8N^2)`$.

For a request on only one subvector, say the first, multiply its signed success mean by $`16N^2`$. In the normalized character basis the first alphabet experiences the permutation adding $c$. Its character $c$ is joined to the trivial character, the blank and the second trivial character with respective coefficients $`1,2N,1`$. These four positions form a star, with the remaining $`N-2`$ positions in transpositions. The trace norm before rescaling is therefore

```math
d_1=\frac{2\sqrt{4N^2+2}+N-2}{16N^2}.
```

Ignored bits give zero signed mean on any request involving them. The exact free correlation is

```math
F=\frac{2}{r}\left(2(N-1)d_1+(N-1)^2d_2\right).
```

Including both outcomes, $`F\lt2/r`$, using $`\sqrt{4N^2+2}\lt 2N+1`$.

Use the optimal free strategy on the failed block, and also on success unless both restrictions are nonzero with no ignored bits. In this last case, let $h$ be the paying sign and project coherently onto

```math
\frac{1}{\sqrt{2N}}\sum_z
\left(\chi_c(z)|A,z\rangle+h\chi_d(z)|B,z\rangle\right).
```

The amplitude vanishes on the cheap half. On the paying half it equals $`\chi_c(a)/(2\sqrt2 N)`$. Multiply this direction by $`\chi_c(a)`$ using the [four absolute signed positions](which-parity-questions-can-start-a-call.md#physical-test-and-checks) at the mask supported on the first subvector with restriction $c$. This mask is distinct from the target because $`d\ne0`$. Measure $h$ times the exchange of that direction and the blank, giving fair output on the orthogonal complement. The signed mean on this success block is $`\sqrt2/(8N)`$, including the probability of the flag and of the paying sign. Consequently the achieved gain and the conditional mean total weight on the paying sign are

```math
G=\frac{(N-1)^2(\sqrt2 N-1)}{8N^2r},
\qquad
L_h=\frac{(N-1)^2}{2N^2r}.
\qquad (2)
```

There are four coherent slots on the applicable requests. Each has conditional active weight $`1/(8N^2)`$ there on the paying sign and zero on the other sign, including both flag outcomes. Only individual ternary positions are called. Addresses come from the known layout and the mask, with bit length logarithmic in the number of rows. On more general perfectly readable payloads a reversible computation of the same phase can require a full scan and its reversal.

### Fitting the cap

If $`R\ge5`$, take the largest power of two at most $`\min((R-1)/2,\sqrt s)`$. It is at least $`\min(R,\sqrt s)/5`$. Since $`(N-1)^2(\sqrt2N-1)\ge N^3/5`$, (2) gives the required bound.

For $`2\le R\le4`$, use a Bell pair and the real two-bit qubit from the [exact exception](the-dimension-of-a-late-parity-memory.md#the-exact-one-qubit-exception) with cosine $`3/5`$. [Pati, version three, page three](https://arxiv.org/pdf/quant-ph/9907022v3#page=3) gives deterministic remote preparation on this great circle with one classical bit. Explicitly for real unit column $v$ the two test vectors $v,Jv$ are orthogonal, where $J$ is rotation through a right angle. The transmitted bit permits the inverse rotation on the second outcome. Both corrected states equal $v$, and the bit is uniform independent of the file, so the free decoder has no extra information from keeping it. On the first mask the free correlation is $`16/25`$ since the two opposite coherences on the paying half cancel. The phase from the second mask raises this to $`4/5`$. Keep all other measurements optimal and free. Ignoring the other bits gives overall gain $`4/(25r)`$, enough for (1).

### Optional per-request guarantee

No rotation is used above for a uniform request. For a fixed request averaged over the word one can share an independent uniform scalar from the multiplicative group of the field of size $s$. Identify words with a binary basis of that field. If $U$ is multiplication by the scalar, encode $`Ux`$ and translate the request to $`U^{-T}j`$. Translate each auxiliary mask $i$ back to $`U^T i`$ before generating the four actual addresses. The group acts regularly on nonzero masks because for distinct scalars the difference of their multiplication matrices is invertible. This gives exactly the same gain and conditional weights for each original request, with the same free decoder baseline conditioned on the scalar.

This option assumes a shared classical choice with $r$ values and entropy $`\log_2 r`$ bits, in addition to the prior pure state. It is not sent in the one-bit flag. One can sample it with rejection of the zero word if variable time is allowed. A bounded fair-bit clock cannot sample this law exactly for $`k\ge2`$. Alternatively take $`k+t`$ shared fair bits and reduce the resulting integer modulo $r$. Each scalar then has between $`1-2^{-t}`$ and $`1+2^{-t}`$ times the uniform probability. The request-specific gains and costs are nonnegative, so this also bounds their distortion. The zero-weight condition remains exact.

## Verification

The [prior and spectrum calculator](../experiments/limited_prior_rank_for_one_classical_flag.py) and [signed replay](../experiments/check_half_label_steering_on_signed_activations.py) checked $60180$ size allocations and twelve density-matrix controls. Both paying orientations passed. At five bits the shared scalar test used the field defined by $`X^5+X^2+1`$ and checked all $961$ directed request pairs exactly once. At rank nine each old request gets mean extra correlation $0.01056242$. The three through five bit tests used $2576$ real signed logical lifts. The smaller and larger controls used the ideal four-phase product.

At $64$ possible words the first three lines use (2). The last uses the [earlier full-word flag](a-one-bit-flag-and-four-calls-for-all-parities.md#four-slots-and-an-optimal-late-measurement). The entries include failure and compare each protocol with its own best free receiver.

| Prior rank | Free correlation | Added correlation | Total |
|---|---|---|---|
| $5$ | $0.009410$ | $0.000907$ | $0.010317$ |
| $9$ | $0.015810$ | $0.005197$ | $0.021007$ |
| $17$ | $0.019585$ | $0.015668$ | $0.035253$ |
| $65$ | $0.023195$ | $0.022093$ | $0.045288$ |

[Lean 4.19](../lean/TwoSteeredLabels.lean) checks the scalar gain and joint support comparisons at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The operator and steering arguments remain mathematical. The theorem concerns a pure prior of bounded Schmidt rank. A prior with many tiny Schmidt coefficients can have smaller entropy than its rank would suggest. No matching entropy lower bound or class implication is asserted here.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B experiments/check_half_label_steering_on_signed_activations.py
cd ../math
lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/TwoSteeredLabels.lean
```
