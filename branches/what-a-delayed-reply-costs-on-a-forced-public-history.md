# What a delayed reply costs on a forced public history

December 15, 2026. Family 947. Independent check of [the aggregate extraction argument](one-witness-from-the-average-over-forced-histories.md) at `7e4f1f797`, `33f58362f` and `9b682a606`.

The deterministic timeout works with only the promised conditional mean. The amount of signed score it can remove is sharp even when every live bucket has exactly one witness. On the three-word control every singleton answer was wrong. After delaying the most useful responses, the verified probability per unconditional coherent attempt was still at least $`0.204748`$.

## Input and prior checks

Grant the public activation layout, tag decoder and forced mass estimate in [the parent calculation](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced). The seed $`\sigma`$ selects a width and affine rows on the unknown witness. A uniform mask $h$ and polarity $z$ specify the two trials of the next bit $`z+h\cdot E(x)`$, where $E$ is the tag of a surviving witness $x$. All strings are sampled unconditionally. Let $F$ denote a forced bit and $`p=\Pr(F)`$. A dead history has no answer and a flexible one admits either bit.

[Valiant and Vazirani, Theorem 2.5](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=5) concerns isolation by linear rows. Isolation helps lower-bound $p$ but an adversary can answer badly on every isolated word. For noisy parity access, [Adcock and Cleve v1, Theorem 2 and Figure 1](https://arxiv.org/pdf/quant-ph/0108095v1#page=6) use a query and its inverse. [Bennett, Bernstein, Brassard and Vazirani v1, Theorem 4.14](https://arxiv.org/pdf/quant-ph/9701001v1#page=16) give a clean computation after amplification on each input. Here only an aggregate correlation is promised. This led to testing an actual phase return with garbage, without per-input amplification. A passive sample or inaccessible channel inverse does not supply the operation in this check.

## The signed clock

On the forced law write $S$ for the signed success, $`+1`$ or $`-1`$, and $`\tau`$ for elapsed time including preparation. Assume $`\mathbb E[S\mid F]\ge\delta\gt0`$ and $`\mathbb E[\tau\mid F]\le B`$. Apply one deterministic cap $T$ to every request, giving a fair answer on timeout. Let $`S_T`$ include that coin. As in the parent, the loss is at most $`B/T`$, which suffices even if some computations take zero ticks. If every path takes at least one integer tick, the sharper estimate is

```math
 \mathbb E[S_T\mid F]\ge \delta-\frac{B-1}{T}. \qquad (1)
```

Indeed, after averaging the fair coin, the loss on a path is $`S1_{\tau\gt T}`$. Multiplying by $T$ gives at most $`\tau-1`$ even on the negatively signed paths. This reasoning places no clock bound on the complementary law. A reversible implementation of the cap keeps the halt register, measurement outcomes and timeout coin and makes no further calls once the timeout has been reached.

## A direct projection check

Consider the full seed average as a direct sum of vectors with squared norm weighted by the seed law. For each seed define $`r_\sigma(h)`$ as the returned mean sign corrected by $`(-1)^z`$, averaging the polarity and the reader. In the clean component of a computed phase followed by its inverse the amplitudes are $`2^{-D/2}r_\sigma(h)`$ on the $D$ mask bits. Indeed the diagonal phase is conjugated by the bounded computation and its expectation in the prepared input is that same mean sign. Use a retained copy of the control mask throughout. Undo the polarity preparation as well. This is coherent access to a specified reversible circuit or a dilated bounded measured process.

Take a comparison vector with entries $`2^{-D/2}(-1)^{h\cdot a}`$ on the forced masks of a nonempty retained bucket, for any tag $a$ in it. Set every other entry to zero. Discard from this comparison the buckets whose coded affine dimension is at least the decoder parameter $t$. Write $b$ for the unconditional mass of forced histories discarded, so $`b\le2^{-t}`$. These operations define a vector in the proof only.

The comparison has squared norm $`p-b`$. Its inner product with the clean return is at least $`p(\delta-(B-1)/T)-b`$ by (1). In the frequency basis the comparison is supported only at odd sums of at most $t$ distinct surviving tags. To see this, pair a mask with its translate by a forced direction whenever the proposed frequency differs from $a$ on that direction. The remaining frequencies form the affine hull of the tags. In an affine basis of at most $t$ such tags each point uses odd cardinality. Hence the transformed comparison lies inside the successful subspace where decoding yields at least one solution and the original clauses verify it. This proves, for $`p\gt b`$,

```math
 P_{\rm verified}\ge\space
 \frac{\big[p(\delta-(B-1)/T)-b\big]_+^2}{p-b}. \qquad (2)
```

Here $`[y]_+=\max(y,0)`$. This projection prices the forced mass once. No off-promise contribution is assumed to vanish at an individual frequency. No experiment tests membership in the comparison vector. The space used for success includes clean work, so a dirty register is charged as failure.

For the parent's $`T=\lceil4B/\delta\rceil`$ use even the weaker $`B/T`$ loss. For sufficiently large inputs $`b\le p\delta/4`$, hence $`P_{\rm verified}\ge p\delta^2/4\ge 3\delta^2/(128q)`$ with $q$ the parent's number of width choices. This uses one bounded forward call and its inverse per attempt, with polynomial preparation, decoding and verification. Repetition is polynomial at the promised inverse polynomial advantage. An empty source always rejects. The measured list procedure uses fresh callable masks separately. It needs no inverse, but no passive stream conclusion is used here.

## The three-word law and the returned register

The [delayed reader test](../experiments/undoing_a_slow_reader_on_the_forced_history_distribution.py) reconstructs the source clauses by excluding every bad assignment. The sources have words $`(1,2,4)`$, their translate $`(0,3,5)`$ and the empty set. The reader in this finite test is a specified transition table, indexed by public histories. A tick is a table step. Setting up a general activation or computing a general response is still charged in (1).

Compute the exact seed law by propagating a count on subsets through every one of the 16 possible affine rows, including duplicates and the zero row. Stop at each width with its number of width strings and multiply by $`16^{7-m}`$ for the unused tail at width $m$. This counts $`2^{34}`$ seeds for each source. For either three-word source, bucket sizes zero through three have numerators

```math
 (10235191,\ 2947035,\ 1198245,\ 19173961)\space
 \quad\text{over }33554432.
```

The fraction forced at those sizes is $`0,1,1/2,1/4`$ respectively. On forced triples give the correct answer. Give a polarity-independent constant on forced pairs and the opposite answer on every singleton. Thus before delay

```math
 p=33358591/134217728,\qquad\space
 \delta=7385821/33358591.
```

Use $`B=4096`$, giving $`T=74000`$. All positive contributions after polarity averaging and before truncation are on the triples. Of the 512 forced mask and polarity pairs in a triple, return 49 on one polarity at tick 74001, and the rest at tick 8. All other forced histories take one tick. The mean conditioned on forced is about $`4075.271712`$. The cap loses $`0.99380041`$ times the permitted $`\delta/4`$ and leaves signed correlation about $`0.16639831`$.

For each seed class the computation carries the mask, polarity, fair bit, modular clock, timeout flag, history copy, additional nonzero work and answer. It applies the corrected phase and reverses the additions and writes. Omitting the inverse leaves no clean history copy. Undoing the two fair preparations gives four channels. A dense signed dot-product matrix acts on each channel independently. The squared integer numerators sum to $`4096^2`$ over all channels and output frequencies. The sum and difference of the separate fixed-polarity returns reproduce the corresponding channels. Representatives on both sides of the cap also pass the [signed public trial tests](../experiments/naming_a_multiparty_dnf_term_in_public_clause_activations.py) on full candidate words. This last check uses sparse public rows and grants the deterministic expansion.

* With timeouts on all flexible and dead histories, the four clean amplitudes in the triple hull have numerator $`926`$ each over $`4096`$.
* Switch the delayed polarity. On flexible histories return the opposite of the first word's bit, and on dead ones return the character of the encoded word # What a delayed reply costs on a forced public history

December 15, 2026. Family 947. Independent check of [the aggregate extraction argument](one-witness-from-the-average-over-forced-histories.md) at `7e4f1f797`, `33f58362f` and `9b682a606`.

The deterministic timeout works with only the promised conditional mean. The amount of signed score it can remove is sharp even when every live bucket has exactly one witness. On the three-word control every singleton answer was wrong. After delaying the most useful responses, the verified probability per unconditional coherent attempt was still at least $`0.204748`$.

## Input and prior checks

Grant the public activation layout, tag decoder and forced mass estimate in [the parent calculation](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced). The seed $`\sigma`$ selects a width and affine rows on the unknown witness. A uniform mask $h$ and polarity $z$ specify the two trials of the next bit $`z+h\cdot E(x)`$, where $E$ is the tag of a surviving witness $x$. All strings are sampled unconditionally. Let $F$ denote a forced bit and $`p=\Pr(F)`$. A dead history has no answer and a flexible one admits either bit.

[Valiant and Vazirani, Theorem 2.5](https://ics.uci.edu/~vazirani/ValVaz.pdf#page=5) concerns isolation by linear rows. Isolation helps lower-bound $p$ but an adversary can answer badly on every isolated word. For noisy parity access, [Adcock and Cleve v1, Theorem 2 and Figure 1](https://arxiv.org/pdf/quant-ph/0108095v1#page=6) use a query and its inverse. [Bennett, Bernstein, Brassard and Vazirani v1, Theorem 4.14](https://arxiv.org/pdf/quant-ph/9701001v1#page=16) give a clean computation after amplification on each input. Here only an aggregate correlation is promised. This led to testing an actual phase return with garbage, without per-input amplification. A passive sample or inaccessible channel inverse does not supply the operation in this check.

## The signed clock

On the forced law write $S$ for the signed success, $`+1`$ or $`-1`$, and $`\tau`$ for elapsed time including preparation. Assume $`\mathbb E[S\mid F]\ge\delta\gt0`$ and $`\mathbb E[\tau\mid F]\le B`$. Apply one deterministic cap $T$ to every request, giving a fair answer on timeout. Let $`S_T`$ include that coin. As in the parent, the loss is at most $`B/T`$, which suffices even if some computations take zero ticks. If every path takes at least one integer tick, the sharper estimate is

```math
 \mathbb E[S_T\mid F]\ge \delta-\frac{B-1}{T}. \qquad (1)
```

Indeed, after averaging the fair coin, the loss on a path is $`S1_{\tau\gt T}`$. Multiplying by $T$ gives at most $`\tau-1`$ even on the negatively signed paths. This reasoning places no clock bound on the complementary law. A reversible implementation of the cap keeps the halt register, measurement outcomes and timeout coin and makes no further calls once the timeout has been reached.

## A direct projection check

Consider the full seed average as a direct sum of vectors with squared norm weighted by the seed law. For each seed define $`r_\sigma(h)`$ as the returned mean sign corrected by $`(-1)^z`$, averaging the polarity and the reader. In the clean component of a computed phase followed by its inverse the amplitudes are $`2^{-D/2}r_\sigma(h)`$ on the $D$ mask bits. Indeed the diagonal phase is conjugated by the bounded computation and its expectation in the prepared input is that same mean sign. Use a retained copy of the control mask throughout. Undo the polarity preparation as well. This is coherent access to a specified reversible circuit or a dilated bounded measured process.

Take a comparison vector with entries $`2^{-D/2}(-1)^{h\cdot a}`$ on the forced masks of a nonempty retained bucket, for any tag $a$ in it. Set every other entry to zero. Discard from this comparison the buckets whose coded affine dimension is at least the decoder parameter $t$. Write $b$ for the unconditional mass of forced histories discarded, so $`b\le2^{-t}`$. These operations define a vector in the proof only.

The comparison has squared norm $`p-b`$. Its inner product with the clean return is at least $`p(\delta-(B-1)/T)-b`$ by (1). In the frequency basis the comparison is supported only at odd sums of at most $t$ distinct surviving tags. To see this, pair a mask with its translate by a forced direction whenever the proposed frequency differs from $a$ on that direction. The remaining frequencies form the affine hull of the tags. In an affine basis of at most $t$ such tags each point uses odd cardinality. Hence the transformed comparison lies inside the successful subspace where decoding yields at least one solution and the original clauses verify it. This proves, for $`p\gt b`$,

```math
 P_{\rm verified}\ge\space
 \frac{\big[p(\delta-(B-1)/T)-b\big]_+^2}{p-b}. \qquad (2)
```

Here $`[y]_+=\max(y,0)`$. This projection prices the forced mass once. No off-promise contribution is assumed to vanish at an individual frequency. No experiment tests membership in the comparison vector. The space used for success includes clean work, so a dirty register is charged as failure.

For the parent's $`T=\lceil4B/\delta\rceil`$ use even the weaker $`B/T`$ loss. For sufficiently large inputs $`b\le p\delta/4`$, hence $`P_{\rm verified}\ge p\delta^2/4\ge 3\delta^2/(128q)`$ with $q$ the parent's number of width choices. This uses one bounded forward call and its inverse per attempt, with polynomial preparation, decoding and verification. Repetition is polynomial at the promised inverse polynomial advantage. An empty source always rejects. The measured list procedure uses fresh callable masks separately. It needs no inverse, but no passive stream conclusion is used here.

## The three-word law and the returned register

The [delayed reader test](../experiments/undoing_a_slow_reader_on_the_forced_history_distribution.py) reconstructs the source clauses by excluding every bad assignment. The sources have words $`(1,2,4)`$, their translate $`(0,3,5)`$ and the empty set. The reader in this finite test is a specified transition table, indexed by public histories. A tick is a table step. Setting up a general activation or computing a general response is still charged in (1).

Compute the exact seed law by propagating a count on subsets through every one of the 16 possible affine rows, including duplicates and the zero row. Stop at each width with its number of width strings and multiply by $`16^{7-m}`$ for the unused tail at width $m$. This counts $`2^{34}`$ seeds for each source. For either three-word source, bucket sizes zero through three have numerators

```math
 (10235191,\ 2947035,\ 1198245,\ 19173961)\space
 \quad\text{over }33554432.
```

The fraction forced at those sizes is $`0,1,1/2,1/4`$ respectively. On forced triples give the correct answer. Give a polarity-independent constant on forced pairs and the opposite answer on every singleton. Thus before delay

```math
 p=33358591/134217728,\qquad\space
 \delta=7385821/33358591.
```

Use $`B=4096`$, giving $`T=74000`$. All nonzero favorable contributions after polarity averaging are on the triples. Of the 512 forced mask and polarity pairs in a triple, return 49 on one polarity at tick 74001, and the rest at tick 8. All other forced histories take one tick. The mean conditioned on forced is about $`4075.271712`$. The cap loses $`0.99380041`$ times the permitted $`\delta/4`$ and leaves signed correlation about $`0.16639831`$.

For each seed class the computation carries the mask, polarity, fair bit, modular clock, timeout flag, history copy, additional nonzero work and answer. It applies the corrected phase and reverses the additions and writes. Omitting the inverse leaves no clean history copy. Undoing the two fair preparations gives four channels. A dense signed dot-product matrix acts on each channel independently. The squared integer numerators sum to $`4096^2`$ over all channels and output frequencies. The sum and difference of the separate fixed-polarity returns reproduce the corresponding channels. Representatives on both sides of the cap also pass the [signed public trial tests](../experiments/naming_a_multiparty_dnf_term_in_public_clause_activations.py) on full candidate words. This last check uses sparse public rows and grants the deterministic expansion.

* With timeouts on all flexible and dead histories, the four clean amplitudes in the triple hull have numerator $`926`$ each over $`4096`$.
* Switch the delayed polarity. On flexible histories return the opposite of the first word's bit, and on dead ones return the E(1)`$ with the polarity included. The four numerators are now $`(-2146,1950,1950,1950)`$ in the same order. Their sum is unchanged.

The frequencies are $`(147,949,473,767)`$, or $`(1,327,619,813)`$ for the translated source. An independent field-power table gives all 64 singleton and triple sums, including the zero word, with distinct codes. The parent decoder agrees on all 1024 strings. In the timeout case about $`0.78982218`$ of total probability is dirty, yet the unconditional verified mass is $`28815719801113/140737488355328`$. On the empty source the two variants give all dirty and all clean respectively, both with zero verified mass.

## Sharpness for a fixed cap

Use the proper three-variable source whose unique solution is zero. Every live seed is forced and there is no discarded mass. For each given deterministic cap $T$ set $`m=B-1`$ and $`r=\min(\delta,m/T)`$. Choose the following conditional timing law on every live history.

| Probability | Tick | Answer |
| --- | --- | --- |
| $r$ | $`T+1`$ | Correct |
| $`\delta-r`$ | $1$ | Correct |
| $`1-\delta`$ | $1$ | Fair |

The conditional mean is $`1+rT\le B`$. Give independent fair answers on dead seeds. Only the live tag frequency has clean amplitude on a live seed, with value $`\delta-r`$. On dead seeds the entire clean vector vanishes. This attains $`p[\delta-m/T]_+^2`$ in (2). The law can use rational transition probabilities, or dyadic approximations from below for the delay with dyadic $`\delta`$. The example measures the exact worst case for this **clean extraction and deterministic cap**, with the adversary allowed to depend on the announced cap. The source itself is easy to solve.

For $`m\gt0`$ and $`x=\delta T\gt m`$ the identity

```math
 4x^3-27m(x-m)^2=(x-3m)^2(4x-3m)
```

gives the largest worst-case verified probability per unit of cap length at $`T=3m/\delta`$ in the positive real relaxation. For integer $`T\ge1`$ compare the adjacent allowed integers, using monotonicity on either side. This counts the reserved reader slots. Charging equal forward and inverse slots halves all rates. It makes no claim about optimal gate cost, early stopping after verification, or varying the cap across trials.

The [singleton replay](../experiments/a_tight_delay_on_every_live_singleton.py) has $`p=1279/2048`$, $`B=17`$ and $`\delta=1/4`$. Every cap through 64 can lose the entire clean return. Among the first 1024 caps the unique best ratio occurs at 192, giving $`1279/14155776`$ per tick. The original sufficient cap is 272.

[Lean 4.19](../lean/StoppingAForcedParityReader.lean) checks (1) on finite path laws and the scalar cap inequality including equality. From the pinned math workspace run `lake env lean --trust=0 -DwarningAsError=true ../pnp/lean/StoppingAForcedParityReader.lean`. Both `retain` and `cap` report only `propext`, `Classical.choice` and `Quot.sound`. The circuit and projection arguments remain by hand. A reader with the prescribed guarantee is still missing. The quantum implication to $`P=NP`$ still needs the external premise $`P=BQP`$.
