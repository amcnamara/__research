# Sampling a fixed threshold of dependent public characters

Let $A$ have $M$ binary columns $`c_j`$ in dimension $m$ and rank $r$. Keep every printed slot including repetitions. Fix signed integer weights $`w_j`$ and offset $u$. Take the sign of

```math
                 u+\sum_j w_j(-1)^{c_j\cdot x}
```

with either specified convention at zero. Let $f$ be the sign. The requested output has probability $`\widehat f(y)^2`$ on each raw Fourier label $y$. All coefficients are fixed during measurement.

**Result.** There is a classical sampler at TV error $`\epsilon\gt0`$ in time polynomial in the printed length, $`2^h`$ and $`1/\epsilon`$, where $h$ is the largest dimension of a partial syndrome space in the printed order, computed below. Always $`h\le M-r`$, so logarithmically many independent relations suffice **without any supplied order**. For exact sampling replace the accuracy dependence by a polynomial dependence on the sum of absolute weights. Rationals may first be cleared by a common positive denominator of polynomial bit length. The exact numerical bound then refers to those cleared weights. A public decoder and verifier can follow the draw with the same absolute event error.

The [Gaussian odd-XOR sampler](testing-a-public-sign-circuit-for-the-hidden-fourier-word.md#averaging-the-coefficients) applies after averaging ideal coefficients. Here even an exact draw for the independent-slot threshold, projected to the right label, can be wrong by TV $1/4$. We use an exact linear constraint and normalize before projecting.

## Restrict the vector before measuring

For a slot string $t$ write $g(t)$ for the sign of the same sum with $`t_j`$ in place of the dot product. The attainable strings form $`C=\mathrm{im}(A^\top)`$. With normalized Walsh coefficients on each cube,

```math
           \widehat f(y)=\sum_{z:Az=y}\widehat g(z).
```

This follows by expanding $g$ in characters and substituting $`A^\top x`$. Squaring individual summands first drops their interference. Instead take the unit vector $`2^{-r/2}\mathbf1_C g`$ in the slot basis. At slot frequency $z$ its Walsh amplitude is

```math
      2^{-(M+r)/2}\sum_{t\in C}g(t)(-1)^{z\cdot t}
          =2^{(r-M)/2}\widehat f(Az).
```

Indeed the uniform input $x$ induces uniform $t$ in $C$. Each reachable raw label has $`2^{M-r}`$ preimages, and no other raw label has any mass. Thus sampling this vector and reporting $Az$ is exact. A sparse code does not require postselection on a sample from the full cube.

## Build the partial sums

Use binary elimination on the columns to build a check matrix $H$ whose rows are a basis of $`\ker A`$. Hence $`C=\ker H`$. Just after slot $j$, retain the partial syndrome from the first $j$ check columns. It must belong to the span of the remaining check columns. The reachable syndromes are exactly the intersection of those two spans. Let $h$ be the maximum of their dimensions over the cuts. Gaussian elimination computes all dimensions and tests viability without enumerating unreachable syndromes.

Start at syndrome zero and sum $u$. Extend a prefix by a bit, XOR its check contribution, add the corresponding signed weight, and reject an unextendible syndrome. In the exact version the state also holds the whole partial sum. With $`W=\sum_j |w_j|`$, a layer has at most $`2^h(2W+1)`$ states. A large offset only affects bit length. At the end use the exact tie rule. There is one path per codeword.

The weighted approximation has two earlier ingredients. [Gopalan, Klivans and Meka, Theorem 4.2](https://arxiv.org/pdf/1008.3187#page=9) gives a monotone branching program approximant under a small-space input law. Here the uniform code law has a sequential generator on the viable syndromes by weighting each transition by the number of completions. The conditional accept probabilities of a threshold are ordered by partial sum. That theorem already allows one-sided approximate recognition under this law. For a direct implementation we adapt the [cumulative rounding on cactus cycles](sampling-minimum-join-fourier-words.md#additive-ties-of-arbitrary-binary-size) to the reachable syndrome at each cut. The extra step is using this distributional approximation in the normalized constrained Walsh draw.

### Rounding in each syndrome

Assume $`M\ge1`$ and $`0\lt\epsilon\le1`$. Set $`\delta=\epsilon^2/(4M)`$. Within each new syndrome sort the provisional sums coming from the previous rounded layer. Count prefixes with multiplicity. Under the uniform code law these counts normalized **within that syndrome** give the exact conditional masses, since each has exactly the same number of completions. Isolate any value of mass greater than $`\delta`$. Within each remaining run group consecutive values greedily subject to total mass at most $`\delta`$, rounding down to the first sum in the group. Two consecutive maximal light groups have combined mass exceeding $`\delta`$, so each syndrome retains $`O(1/\delta)`$ groups. Store the resulting transition for every viable bit.

For the same input path the rounded sum never exceeds the true one. At step $j$ and any threshold the conditional cumulative probability has increased by at most $`j\delta`$ within any reachable syndrome. To prove this, first condition on the predecessor syndrome and next bit. The earlier prefix distribution within the predecessor is unchanged by that bit or the remaining checks. Both sums then shift by the same weight. Mixing the old comparisons with the common conditional weights preserves the bound. Rounding crosses at most one nonsingleton group at any threshold, which adds at most $`\delta`$. This argument works with either strict or weak inequalities. At the last layer monotone coupling therefore gives sign disagreement at most $`M\delta`$.

The two normalized slot vectors differ in Euclidean norm by at most $`2\sqrt{M\delta}=\epsilon`$. Walsh transformation preserves this norm, and the TV of squared coordinates is at most the norm difference by Cauchy–Schwarz. Projecting and checking a word cannot increase TV. This avoids any dependence on the minimum nonzero margin of the sum, and includes exact integer ties.

## A bounded draw from the actual signed vector

Let $`T_i(v,t)`$ denote the successor from state $v$ on bit $t$ at slot $i$, with a dead continuation interpreted as zero amplitude. Build the suffix Gram matrix $`K_j`$ after $j$ slots, indexed by pairs of states. At the last layer it is the outer product of the sign outputs. Work backward by

```math
 K_{i-1}(v,w)=\sum_{t=0}^1 K_i(T_i(v,t),T_i(w,t)).
```

The entry sums the products of the continuation values on the **same** remaining string. In particular the root entry is $`2^r`$. Given the first $j$ Fourier bits let $a(v)$ be the signed count of prefixes reaching $v$, with sign the character of those bits. Start with one. For a proposed next Fourier bit $b$, propagate every state through both viable transitions, adding $`(-1)^{bt}a(v)`$ at the successor. The prefix has mass

```math
                    2^{-r-j}a^\top K_j a ,
```

by summing over the unspecified Fourier bits using Walsh orthogonality. This is the doubled contraction used in [Fourier word sampling](sampling-minimum-join-fourier-words.md#right-graphs-of-bounded-treewidth), here on the restricted sign vector. At each split the two masses sum to the parent by the sum and difference identity for each remaining suffix.

Use $M+r$ fair bits to choose one integer uniformly below $`2^{M+r}`$. At layer $j$ the interval length is $`2^{M-j}a^\top K_j a`$. Subdivide by the two next lengths, follow the selected interval, and XOR $`c_{j+1}`$ into the raw result when taking child one. No approximate conditional division or unbounded retry occurs. With maximum layer size $S$, the backward tables and a draw each use $`O(M S^2)`$ arithmetic operations in addition to state acquisition. Signed counts and Gram products have $`O(M+\log(S+1))`$ bits. Elimination, sorting, partial sums and rational bin comparisons are polynomial in the listed parameters and the offset and coefficient bit lengths. A constant rule on an empty list gives raw zero directly. For inverse-polynomial genuine verification probability one may choose TV smaller than half that probability and verify each candidate independently. This does not assume success after conditioning on an exponentially rare event.

## Checks on fixed coefficients

Run `python3 -B experiments/sampling_a_fixed_threshold_of_dependent_public_characters.py --physical`. The [sampler](../experiments/sampling_a_fixed_threshold_of_dependent_public_characters.py) preserves every printed column. In these tests the six-bit decoder takes the product of corresponding low and high bits on a twelve-bit label, then XORs with 34. The [mounted original tests](listing-heavy-words-across-many-controlled-pairs-of-sweeps.md) accept only 35, accept 35 and 28, or accept no word. All 64 completions per source were scored on the 577,080 clauses per file. The table shows the first two accepted masses, which coincide on these small examples. The third always vanishes. Both tie conventions give the displayed answers. The comparison draws from the unrestricted slot spectrum and only then projects.

| Columns in order | Coefficients | Constrained | Unrestricted slots | Raw TV |
| --- | --- | ---: | ---: | ---: |
| 1, 2, 4, 8 | 1, 1, 3, 3 | 0 | 0 | 0 |
| 1, 1, 64, 2 | 1, 1, 3, 3 | 1/4 | 1/8 | 1/4 |
| 1, 1, 64, 2 | 1, −1, 3, 3 | 0 | 1/8 | 1/4 |
| 1, 64, 2, 67 | 1, 1, 3, 3 | 1/2 | 3/8 | 1/4 |
| 1, 64, 2, 67 | 1, −1, 3, 3 | 1/4 | 3/8 | 1/4 |

For the [fixed exception](testing-a-public-sign-circuit-for-the-hidden-fourier-word.md#averaging-the-coefficients), no printed term decodes to 35. With positive duplicate weights two amplitudes of magnitude $1/4$ at raw label 67 reinforce. After reversing one weight they cancel. The final two rows show that coalescing duplicates cannot replace accounting for relations. A further 270 cases with zero through eight columns verified both endpoints of every positive sampler interval against direct Walsh totals.

For twelve unit columns and their sum, use thirteen 1,000-bit positive weights at seed 374, with offset making the sum tie at input 35. There is one relation. The target probabilities on the first two verifiers are $8321/524288$ and $1191/65536$. At requested TV $1/2$, the largest layer had 512 states, 1,792 provisional values merged and 18 of 4,096 signs changed. Actual TV was $2639/65536$ with probabilities $4039/262144$ and $9217/524288$. At requested TV $3/4$ the largest layer had 256 states, 34 signs changed, and actual TV was $8105/131072$. Twelve sampler ranks at each tolerance, including both outer endpoints, agreed with independent cumulative sums of the rounded raw amplitudes squared at both aliases.

Finally concatenate disjoint shifted copies of columns 1, 2, 4, 7 with weights 1, 1, 3, 3 under **one** threshold. Twenty and forty copies respectively have ranks 60 and 120 with 20 and 40 independent relations. At most two syndromes are possible at any cut in that order. Exact maximum layer sizes were 158 and 318. At the integer part of one third of the full draw range the actual raw labels were 140737488355328 and 128.

[Two Lean checks](../lean/ConstrainedFourierIntervals.lean) cover the conditional cumulative error step and the exact pair of child sums. Lean 4.19 at trust zero reports propext and Quot.sound, additionally Classical.choice for the conditional inequality. The state construction and Walsh transfer are proved above. No efficient order search at arbitrary width or unrestricted threshold sampler is asserted.
