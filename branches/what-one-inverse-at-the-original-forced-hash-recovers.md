# What one inverse at the original forced hash recovers

December 15, 2026. QBIAS, family 947. Suppose a proposed circuit already gives conditional signed mean at least $`\delta`$ on the [public histories](one-witness-from-the-average-over-forced-histories.md#one-activated-input), where $`0\lt\delta\le1`$ is at least inverse polynomial. Can we turn its response into a **verified** answer to this very history? Rerunning search on unrelated hashes might find only words that fail the supplied rows.

Keep the supplied width and every affine row. Use one invocation over new mask and polarity registers and its full inverse. The clean Fourier test of [the earlier proof](one-witness-from-the-average-over-forced-histories.md#one-coherent-attempt), checking also the supplied affine rows, gives conditional verified probability
```math
 \Omega\left(\frac{\delta^2}{1+\log_2(1+\log_2(1/\delta))}\right). \qquad (1)
```
The denominator is necessary for this clean-return rule on actual proper ternary sources with fully specified polynomial circuits. The bound does not concern optimal processing of dirty work, general public computation, or the unconditional probability starting at a fresh seed.

On verification one can return the original mask sign of that word. On failure use a fresh fair bit. This prepares a verified reader with the advantage (1). Its coherent inverse includes the decoding test, the work of the inner forward and reverse calls and both sets of history registers. This conversion does **not** manufacture the initial advantage $`\delta`$.

## Charging the original seed

Fix the satisfiable source on $n$ bits. As in the parent let $`\sigma`$ be the width bits and all affine rows, $X$ the number of survivors, $`p_\sigma`$ the fraction of forced masks and $`p=\mathbb E p_\sigma`$. In particular
```math
 3/(32q)\le p\le18/q,\qquad q=2^{\lceil\log_2(n+2)\rceil}.
```
Let $`g_\sigma`$ be the mean response corrected by the fresh polarity and $`a_\sigma`$ its signed score with zero contribution on nonforced masks, **without** dividing by $`p_\sigma`$. Then $`|a_\sigma|\le p_\sigma`$ and $`\mathbb E a_\sigma\ge\delta p`$. All clocks here are the bounded, uniform reversible clocks of QBIAS. On any branch of the computation every gate needed to prepare the public inputs is included.

For the nonempty bucket write $`A_\sigma`$ for its coded affine hull, so $`p_\sigma |A_\sigma|=1`$. Grant the [character and decoding argument](one-witness-from-the-average-over-forced-histories.md#recovering-from-aggregate-correlation), including [Adcock and Cleve, version one, Theorem 2](https://arxiv.org/pdf/quant-ph/0108095v1#page=6) for a single parity. On buckets with $`X\le t`$ the original transform, with all work returned to its initial state, gives clean amplitudes $`\widehat g_\sigma(a)`$ at the labels $a$. Every label in $`A_\sigma`$ decodes to genuine survivors, so for the verified probability $`b_\sigma`$,
```math
 a_\sigma=p_\sigma\sum_{a\in A_\sigma}\widehat g_\sigma(a),
 \qquad a_\sigma^2\le p_\sigma
 \sum_{a\in A_\sigma}\widehat g_\sigma(a)^2
 \le p_\sigma b_\sigma .
```
The supplied mask is kept separate. The internal transform uses all masks, even when the actual question is forced. Since its candidate success depends only on $`\sigma`$, the desired average is $`\mathbb E[p_\sigma b_\sigma]/p`$. It is the **extra** factor $`p_\sigma`$ that changes the estimate.

### How many widths can matter?

Put $`U_j=\Pr(1\le X\le j)`$ under the unconditioned seeds. For integer $`j\ge1`$,
```math
 U_j\le\frac{16+\log_2 j}{q}. \qquad (2)
```
At a fixed width $m$, with $M$ true source words, put $`\lambda=M2^{-m}`$. The sum over widths with $`\lambda\lt1`$ costs at most two by the first moment. Widths with $`1\le\lambda\lt2j`$ number at most $`2+\log_2 j`$. At $`\lambda\ge2j`$ use variance at most $`\lambda`$ and charge $`4/\lambda`$ for $`X\le j`$. These charges sum to at most $`4/j`$. Divide by $q$ and include at most $`4/q`$ from the extra width-zero chances.

For $`j\le t`$, any $j$ distinct tags are linearly independent. Indeed in a vanishing nonempty sum, the odd power sums vanish and hence all powers through $`2t`$ vanish by squaring. The first as many powers as there are nonzero labels give an invertible Vandermonde matrix with a nonzero column scaling. The zero label alone cannot sum to zero by its leading bit. Thus $`p_\sigma=2^{1-X}`$ through $`X=t`$ and $`p_\sigma\le2^{1-t}`$ thereafter.

Choose $`L=\lceil 2\log_2(128/\delta)\rceil`$, eventually smaller than $t$, which grows quadratically in $`\log n`$. Equation (2) gives
```math
 \mathbb E[{\bf1}_{X\gt L}p_\sigma]
 \le \sum_{j=L+1}^{t}2^{1-j}U_j+2^{1-t}
 \le \frac{2^{1-L}(18+L)}q+2^{1-t}
 \le \delta p/2 .
```
For the middle bound use $`\log_2 j\le j`$ and sum a geometric series and its first moment. For the last bound the first term is at most $`\delta\,33/(8192q)`$ and the second is negligible. None of these tests for $X$ are performed by the circuit.

Consequently
```math
 \left(\delta p/2\right)^2
 \le\left(\mathbb E[{\bf1}_{1\le X\le L}a_\sigma]\right)^2
 \le U_L\mathbb E[p_\sigma b_\sigma].
```
The conditional probability is at least $`3\delta^2/(128(16+\log_2 L))`$, proving (1). This argument keeps the signs of all contributions until Cauchy–Schwarz. The unconditional verified guarantee of the earlier argument remains in force with its original weight. The new advantage can be made robust to inverse-polynomial circuit error by choosing the prescribed precision below the bound.

[OneReturnAtTheOriginalForcedSeed](../lean/OneReturnAtTheOriginalForcedSeed.lean) checks cancellation on a flexible mask given a sign-reversing involution, the hull identity under this character law, the slice inequality and the finite weighted inequality with the original seed weights. The involution here adds the difference of two tags giving opposite signs. Occupancy estimates, field decoding and gate implementation are mathematical arguments.

## Sharpness for the clean test

Use $s$ free names, pin all others to zero and pad each pin by all four signs on two distinct spare names. With $`L_0=2^s`$, take $`n=2^{L_0}`$. One may use the free names cyclically as padding so every name appears. The source has $`L_0`$ witnesses and is easy to solve directly.

Take a seed as active precisely when $`m\le s`$ and the affine rows on the free names have full row rank $m$ in their linear parts. Write $U$ for this unconditioned probability. Each such width has full row rank with probability at least a fixed constant by the independent row product. Hence $`qU=\Theta(1+s)`$, including the extra zero choices. On active seeds $`X=2^{s-m}`$.

Set $`\alpha=2^{1-L_0}`$. On active seeds enumerate those survivors. On forced masks answer the true bit with probability $`2^{X-L_0}=\alpha/p_\sigma`$, otherwise fairly. Use fair replies on all remaining histories. This is a polynomial reversible circuit using $`L_0-X`$ fair bits for the biased branch and a different bit for the fallback. There is no oracle for forcing. The survivors themselves permit the check. The circuit can recognize this source format and default to a fair answer elsewhere.

After correcting the polarity and returning all work, every active seed has clean coefficient $`\alpha`$ at every hull point and zero elsewhere, by character orthogonality. Thus $`a_\sigma=\alpha`$, $`b_\sigma=\alpha^2/p_\sigma`$ there. Both terms vanish elsewhere. The mean and the conditional clean probability are exactly
```math
 \delta=\alpha U/p,\qquad
 \frac{\mathbb E[p_\sigma b_\sigma]}p
 =\alpha^2 U/p=\delta^2\,p/U.
```
Here $`1+\log_2(1+\log_2(1/\delta))=\Theta(1+s)`$ and $`p/U=\Theta(1/(1+s))`$. This proves the claimed order on a sequence with inverse-polynomial bias. It limits this use of the circuit, without limiting a reader that solves the easy source independently.

## Reproduction

The [control](../experiments/pricing_the_clean_inverse_on_the_original_forced_hash.py) uses two free names on a six-name source, a 2,087-name body and 65 mask bits. It checks a representative of every possible mask evaluation on the surviving tags. Equal fiber sizes follow from the verified tag rank. It checks both polarities and both trials on 296 signed lifts. On the three active widths the clean verified probabilities are $`1/8,1/32,1/64`$. Direct transition over all subsets of the four words gives exactly the same mass as the rank recurrence, including dead and inactive cases. The conditional probability over the actual law is $`2654208/47413681`$.

For larger profiles at free dimension $k$, one more affine row keeps dimension with probability $`2^{-k-1}`$, decreases it with probability $`1-2^{-k}`$ and kills the bucket otherwise. The rational calculation through $`s=9`$ bounds a truncated width tail by $`\sum_{m\ge m_0}L_0 2^{-m}/q`$. At $`\log_2 n=4,64,512`$ the respective ratios to $`\delta^2`$ are about $`0.36267,0.17334,0.13169`$. These last figures use the count of widths. They do not require printing the astronomical sources.
