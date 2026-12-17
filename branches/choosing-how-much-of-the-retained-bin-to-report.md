# Choosing how much of the retained bin to report

December 17, 2026. BIAS, family 947, r1875.

Use the [single retained statistic](what-one-reply-can-use-from-the-old-measurements.md), kept after the early measurements but before the late coefficients of the genuine power address. The old clauses have uniform independent flips. There are $`N=m^2`$ roots with $`m=2^k`$. Put $`\sigma=\sqrt{k}/m`$. All masks, copies and the fixed number $h$ of corrected taps on the printed instance stay available. Fix any public and private tapes for the upper bound. Take a power of two $B$ for the number of possible retained values and allow a reply with at most $R$ possible values, $`2\le R\le B\le N`$, also a power of two. The receiver can send anything from the exterior after the late draw. Only the retained value may carry old information into the reply. Multiple alternating messages with the same bound on the total old reply alphabet fit the model by listing all leaves with the exterior fixed. Charge timing if visible.

Write $`e=(d)_{2k}/d^{2k}`$ for the chance of distinct hits and put $`U=-\mathbb E S_{\rm act}/e`$, using the [actual signed score](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) with misses at zero. Then the maximum $U$ has order

```math
           \min\left(1,\sqrt{\frac{kR+B\log R}{N}}\right).             \qquad (1)
```

As before the upper bound grants arbitrary computation, including access to the old word before retention. Attaining the order requires only polynomial work **if** the old processor can obtain the first $`\log_2 B`$ canonical root readings within that bound. The construction uses that facility on the earlier parity sources. It does not give a method of computing them on arbitrary unique inputs. Its pointwise lower bound holds on the eligible keys of a typical exterior. If (1) dominates $`\sqrt{k}/m`$ by a growing factor, its matched score $`\mathbb E(S_{\rm syn}-S_{\rm act})/e`$ has the same leading value as its $U$ by the [uniform pure upper bound for negative fresh signs](a-polynomial-choice-at-the-best-fresh-address-score.md#the-array-reduction) and the specific positive mean checks below.

## A partial input bound

Permit the charges below to apply just on an arbitrary subset of the old inputs specified before the late draw. Let its probability be $`\delta`$. Include the indicator without renormalizing. For each possible report let $I$ be the expectation of its **pure** parity under independent high and low labels and initial latent vector, retaining the hit indicator. Select this number according to the actual report. The mean actual score on the subset differs from its weighted mean $I$ by at most

```math
        C_h\sqrt{\delta(kR+B\log R)/N}
           +C_h\mathbb E[{\bf1}_{\rm subset} |I|]/k + O_h(m^{-6}).     \qquad (2)
```

For this and the later use, the fresh mean at the selected corrected report differs from $I$ by at most $`O_h(\sqrt{k}/m+|I|/k)`$ pointwise outside an exceptional draw of arbitrarily small fixed inverse polynomial probability. This is the [same-report comparison](charging-a-correction-against-the-same-printed-parity.md#two-computable-baselines), taking larger constants in the moment tails. The negligible ideal Krawtchouk error in (2) can also use $`m^{-8}`$ by taking the central and adjacent-ratio split at a smaller fixed base. In detail, in the recurrence for orders at most $`2k`$ the second coefficient is $`O(1/k)`$. Use base $`1/32`$ when the imbalance is below $`1/128`$ and account for the finitely many visible shifts, which add $`O_h(1/d)`$. The positive ratio bound otherwise uses a different constant. Since $`I\ge-O(m^{-8})`$, (2) proves the upper bound in (1).

Apply the [old-part calculation](what-one-reply-can-use-from-the-old-measurements.md#from-old-summaries-to-disjoint-bins), leaving the probability outside the subset in an inactive bin. Old evaluations using the same root and suffix are averaged before invoking low independence. The total low error over retained values remains bounded by $`O_h(Bk^6 m^{-12})`$, since only one report is applied to a value. Use the same random rounding of part weights to disjoint bins, including the inactive outcome. Let $`n_i`$ denote the size of active bin $i$, possibly zero. Then $`\mathbb E\sum_i n_i=N\delta`$. It suffices to price the centered deviations, as the ideal correction error already has the stated relative bound. No union over the random bin assignments is required.

## Any subset of the bins

For a diagonal or marked coefficient profile let $G$ be its bounded function of a high list. In the marked case it can depend separately on the root and bin. The same profile is used across all bins assigned its report. For each nonempty bin let $`X_i`$ be its sum of centered evaluations divided by $`\sqrt{n_i}`$. Set it to zero on empty bins. We claim that simultaneously for every profile and every nonempty subset $J$ of bins of size $l$,

```math
                \sum_{i\in J} X_i^2 \le C_h\big(k+l\log(e_0B/l)\big),   \qquad (3)
```

where $`e_0=\exp(1)`$. The failure probability can be taken below $`m^{-8}`$. All profile counts and likelihoods in this argument are before the late data and conditional on the appropriate freeze. Integrate that freeze for each support as in the [low-label argument](the-price-of-improving-a-prescribed-public-advantage.md#first-average-the-low-labels).

Let $`p=\lfloor T/2\rfloor=\Theta(k)`$, where $T$ is the guaranteed order of high independence. First price one family of $`\exp(O_h(k))`$ profiles of bounded functions. For each specified subset $A$ of size $s$, the [multinomial calculation](what-one-reply-can-use-from-the-old-measurements.md#mean-square-over-bins) gives

```math
             \left\|\sum_{i\in A}X_i^2\right\|_p\le C_h(p+s).
```

Take $`H=\log(e_0 B/l)`$ and **cap the sample size** at $`s=\min(l,\lceil p/H\rceil)`$. For any $J$ as in (3), the average sum over all its $s$-subsets is $`(s/l)\sum_{i\in J}X_i^2`$. Apply Jensen and sum the $p$-th powers over **all** $s$-subsets of the $B$ bins. We obtain

```math
 \left\|\max_{|J|=l}\sum_{i\in J}X_i^2\right\|_p
      \le \frac ls\left(\frac{\binom Bs}{\binom ls}\right)^{1/p} C_h(p+s)
      \le C'_h(k+lH).
```

Indeed the ratio is at most $`(e_0B/l)^s`$, $`sH\le p+H=O(k)`$ and $`pl/s\le p+lH`$. This includes a single winning bin, where $s$ is exactly one. See [average and sublist](../lean/SelectingRootSubsets.lean). Markov with a large fixed constant pays the claimed failure including the $B$ choices of $l$.

### Every profile, even in very small bins

Use a coarse envelope to avoid losing a logarithm. Let $W$ be the sum of the minority fractions in the groups not touching the marked vertices, as for [the second moment](what-one-reply-can-use-from-the-old-measurements.md#mean-square-over-bins). For $`j=\lfloor W\rfloor\ge1`$, round each such minority **count** down to a multiple of

```math
                 \max(1,\lfloor j L/(2M)\rfloor),
```

where $M$ is the number of groups and $L$ their size. The rounded fractions sum to at least $`W/2`$. Their integer step counts sum to $`O(M)`$, also at step one. For $`j=0`$ use all zeros. Let $Z$ be twice the product of one minus twice each rounded fraction over groups receiving exactly one visit. Then $`|G|\le Z\le 2`$ and $`\mathbb E Z\le v=C\exp(-\gamma j)`$ for an absolute $`\gamma\gt0`$ by the singleton argument. The family of envelopes has size $`\exp(O_h(k))`$. Thus (3) holds simultaneously for their standardized centered sums $`Y_i`$.

Put $`Q_i=(|X_i|-|Y_i|)_+`$. Since the absolute uncentered sum for $G$ is bounded by the uncentered sum for $Z$, we have

```math
             Q_i\le \min(|X_i|,2\sqrt{n_i}\,v).
```

In the independent experiment the Bernstein estimate at order $`2a\le 2p`$ gives $`\|X_i\|_{2a}\le C(\sqrt{av}+a/\sqrt{n_i})`$. If $`n_i\ge a/v`$, this costs $`O(\sqrt{av})`$. Otherwise the constant cap costs that much already. This split is the scalar comparison in [envelope](../lean/SelectingRootSubsets.lean). In **each monomial** of the multinomial moment for the $`Q_i^2`$ use the corresponding upper bound, either $`X_i^{2a}`$ or the constant raised to that power. These bounds are polynomials of total degree at most $`2p`$ in the list evaluations across the bins. Their moments transfer. Thus the subset estimate for the $`Q_i^2`$ holds with the right side multiplied by $`C v`$ before the Markov step. No independence of the clipped variables has been used.

The number of profiles in this range of $W$ is at most $`\exp(C_h k\log(j+2))`$, by counting minority units. Thus an extra factor $`(j+2)^{C'_h}`$ at Markov suffices, uniformly bounded after multiplication by $v$. Use $`X_i^2\le2Y_i^2+2Q_i^2`$ to finish (3).

For a fixed choice of the reports let $`J_a`$ be the bins assigned report $a$ and $`l_a=|J_a|`$. Apply Cauchy to the sum of the errors times $`\sqrt{n_i}`$ over bins. The resulting squared bound before division by $N$ is at most

```math
     C_h\Big(\sum_i n_i\Big)
               \left(Rk+\sum_{a:l_a>0} l_a\log(e_0 B/l_a)\right)
           \le C'_h\Big(\sum_i n_i\Big)(Rk+B\log R).
```

For a convex or signed contraction of profiles, use the triangle inequality for the Euclidean norm within each assigned subset. The sum of absolute Fourier weights is bounded by one for each row pair and there are only constantly many visible terms. The same estimate follows. Take the expectation over rounding and apply Jensen. This proves (2), including arbitrary adaptive choices among the reports.

## Making use of the answer alphabet

The $`kR`$ term follows by sending the first $`\log_2 R`$ root bits themselves and applying the [indicated-bin parity](how-much-of-the-old-source-must-reach-the-last-parity-choice.md#giving-a-gain-only-on-the-indicated-bin). This construction uses a distribution on balanced masks plus a correction on all masks. For the matched claim one can use directly that its root coefficients are a common nonpositive value on the indicated bin and zero elsewhere. Conditional on the old answer the fresh signed value is multiplied in magnitude by at most $`1/R`$ relative to that common value, counting all eligible points at weight one before normalization. The old answer designation in this construction is independent of the late draw. In the range where this term dominates the prescribed scale and is used, $`R\to\infty`$.

For the other term put $`D=N/B`$, $`A=\lfloor\sqrt{\min(D,\log_2 R)}\rfloor`$. Use the first $`\log_2 B`$ canonical root bits as the retained value. Draw $`R-1`$ independent balanced group masks. For each bin and candidate compute $`X=D^{-1/2}\sum_{i=1}^D\epsilon_i`$, where the signs are that mask's parity readings on the group changes of the bin. Accept with weight

```math
             w(X)=\exp(-(X+A)^2/(2b)),
```

for a sufficiently large absolute constant $b$. Use independent trials, including across candidates in the same bin. Send the index of the first accepted candidate for every bin to the old side. Reserve the final index for fair parity if none is accepted. Receive only the index designated by the retained value. Thus all bins can use different sampling probabilities while the same short list of candidates serves all of them.

### Independent signs

First suppose the signs are independent fair. Jensen gives

```math
          \mu=\mathbb E w(X)\ge\exp(-(A^2+1)/(2b))\ge R^{-1/16}.
```

Use brackets for expectation tilted by $`w/\mu`$, and put $`u=-[X]\ge0`$, by reflection. Also $`[|X|]\le u+1`$, because

```math
            2\mathbb E[X_+ w(X)]
             = \mathbb E[|X|w(|X|)]
             \le\mathbb E|X|\,\mathbb E w(|X|)\le\mu .
```

Here the functions of $`|X|`$ are oppositely ordered. Write $`X_-=X-\epsilon_1/\sqrt D`$ for the sum omitting the first term. The odds for that sign conditional on the others give

```math
              u=\sqrt D\,[\tanh((A+X_-)/(b\sqrt D))].
```

Since $`|A+X_-|\le2\sqrt D`$ and $`|\tanh y-y|\le y^2`$ by Taylor, use $`[X_-]=-(1-1/D)u`$ and $`[|X_-|]\le u+2`$ to obtain

```math
            b^2u\ge b(A-u)-2(A+u+2),\qquad
            u\ge A/(2b).
```

The implication for $`b\ge16`$ is [drift](../lean/SelectingRootSubsets.lean). Thus every individual root has tilted mean at most $`-A/(2b\sqrt D)`$.

### The actual distribution of a proposed mask

Fix a balanced mask before the high draw. Its signs have the independent moments through $T$. Put $`j=\lfloor k/1024\rfloor`$. Replace the exponential by the first $j$ terms. For $`t=(X+A)^2/(2b)`$, the absolute Taylor error is at most $`t^j/j!`$. The bounded-sign moment estimate gives

```math
             \|t^j/j!\|_2
            \le \left(\frac{C(j+A^2)}{bj}\right)^j \le m^{-20}
```

upon choosing $b$ large enough, since $`A^2\le 2k`$. Here $b$ is large and fixed, unlike an increasingly narrow window. Multiplying by a specified root sign costs no more. The paired polynomial degree is within $`4j+2\le T`$. The [balanced-mask covariance estimate](one-public-parity-law-with-equal-gain-at-every-legal-address.md#why-balanced-masks-suffice) therefore applies to the mask averages of both polynomials, with variance $`O(km^{-8})`$ because their second moments are bounded. With tolerance $`m^{-3/2}`$, union over at most $N$ bins and $N$ individual readings costs $`O(km^{-3})`$. Return to the actual weights by the squared error bound. All recovery and group tests have the [original exceptional costs](what-one-reply-can-use-from-the-old-measurements.md#one-bit-for-all-bins).

Consequently on a typical exterior each bin has acceptance probability at least $`\mu/2`$ per attempt and every root has accepted mean at most $`-A/(4b\sqrt D)`$. Indeed the relevant numerator has magnitude at least a constant times $`R^{-1/16}/\sqrt D\ge m^{-9/8}`$. The chance of accepting at least one candidate is bounded below by a positive absolute constant. Conditional on acceptance the first hit has exactly the tilted distribution in the ideal-coin protocol. Each distinct key in this bin has this same expectation bound. This proves the second term of (1).

Compute the probabilities by rational approximation. One can take $b$ an integer, compute the square root by bisection and set probabilities to zero for $`t\gt 32k`$. On the remaining range take $`O(k)`$ Taylor terms with a sufficiently large fixed multiplier and enough bits for errors below $`m^{-12}`$. Clip the probability to $`[0,1]`$ and round to a dyadic mesh at that accuracy. Round the uniform balanced choices with equally many slots per mask and fair overflow of probability below $`m^{-12}`$. The cost even over $`BR\le m^4`$ trials is negligible. Use the previous public caps and fail fairly on malformed data. Each reported candidate is balanced, so its independent fresh sign is negligible by the central Krawtchouk estimate. The [absolute deviation of any pure fresh mean](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#the-estimate-to-replace) is $`O(\sigma)`$ on the good event, including for adaptive winners. This proves the matched claim.

The [Lean checks](../lean/SelectingRootSubsets.lean) concern the stated scalar and finite average steps. The moment proof, uniform comparison and sampling law here are analytical. The one-bit replay in the parent tests the same input and placement convention with different weights. We do not infer a general old-side algorithm.
