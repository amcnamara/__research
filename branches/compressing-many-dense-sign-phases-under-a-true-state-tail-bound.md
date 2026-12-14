# Compressing many dense sign phases under a true-state tail bound

Consider the [correlated dense-sign sampler](sampling-a-dense-score-on-an-already-correlated-state.md). Its width estimate grows by a polynomial factor in the **current** bond at each phase. The following condition on the true circuit suffices to run polynomially many phases. No bound on the Schmidt tails of an approximate circuit is an assumption.

### Scope and known operations

Supply a normalized state up to global scale by a nonzero matrix product with rational complex entries, $n$ ordered qubits, $m$ dense quadratic sign phases of bounded real cut rank in that order, and arbitrary products of one-site unitaries in between or after them. A common normalization per local matrix may again be implicit. Each phase and its following one-site gates form a step. Use $`n,m\ge1`$, $`0\lt\epsilon\le1`$, and a supplied integer $`r\ge1`$. Put

```math
 \alpha=\frac{\epsilon}{128mn},\qquad
 \tau=\frac{\alpha}{\lceil\sqrt r\rceil}.
```

At each step end, across each initial segment in the given order, require the square root of the sum of squared Schmidt coefficients beyond the first $r$ of the **true** state to be at most $`\alpha`$. Then the final measurement admits a bounded classical sampler to TV error $`\epsilon`$, polynomial in the input size, $r$ and $`1/\epsilon`$ for fixed real cut rank. One-site gates do not affect this tail. No promise is required about a local gate expansion inside a dense sign. The supplied initial matrix product can have arbitrary explicit bond.

[Vidal, Theorem 1 and note 11](https://arxiv.org/pdf/quant-ph/0301063#page=3) gives the small Schmidt rank comparison and discusses approximate ranks. [Bachmayr and Schneider, Proposition 3.2 and Lemma 3.3](https://arxiv.org/pdf/1501.07714#page=8) already give nonexpansive soft thresholding of hierarchical tensors without increasing the other singular values. Their shrinkage gives a direct alternative in exact real arithmetic. On each cut it changes a true state by at most $`\sqrt r\tau+\alpha`$, by charging the leading directions separately. The surviving rank is bounded by squared norm divided by $`\tau^2`$. For hard rank truncation also grant [Liu and Barber, Lemma 8](https://arxiv.org/pdf/1804.08841#page=18) on relative concavity for real matrices and the cost of keeping more directions.

We give a projection method with bounded rational computations and no gap test. It keeps the learned sign operation, controls truncation against the true circuit, and resets the bit length as well as the bond. This is an application of low-rank simulation to learned phases.

### What can go wrong with hard rank

Compare diagonal amplitude matrices proportional to $`(N,1,0)`$ and $`(N,20/29,21/29)`$, with the same normalization $`1/\sqrt{N^2+1}`$ for positive integers $N$. The first is the target. Keeping just the two largest entries of the second multiplies squared error by $641/261$ before any renormalization, even as the initial error tends to zero. In contrast subtracting $1/100$ from the three nonnegative entries and flooring at zero before applying the common scale decreases the error here. This example rules out nonexpansion of the hard rank-two projection. It does not demonstrate exponential accumulation.

### An additive estimate for a projector

At one cut view states as matrices, using Frobenius norm for vector distance and spectral norm for operator estimates. Let $X$ denote the true state and $S$ the current approximation, possibly after truncating several earlier cuts. Let $P$ be any left orthogonal projector with

```math
 \lVert (I-P)S\rVert_{\mathrm{op}}\le\tau .
```

Choose $Q$ projecting onto the top $r$ right directions of $X$, or all available directions if fewer. The algorithm never needs $Q$. Decompose

```math
 (I-P)X=(I-P)(X-S)Q+(I-P)SQ+(I-P)X(I-Q).
```

The first term costs at most the old error inside the removed left space. The second has rank at most $r$ and spectral norm at most $`\tau`$. The third costs at most $`\alpha`$ by the true tail hypothesis. The error in the kept left space is unchanged. Taking the Euclidean norm of these two orthogonal parts gives

```math
 \lVert PS-X\rVert_F\le
 \lVert S-X\rVert_F +\sqrt r\,\tau+\alpha .
```

In particular the cost is at most $`2\alpha`$ **in addition** to the incoming distance. The [two Lean checks](../lean/StablePrefixProjection.lean) cover the norm sum and combining the squared losses given these individual bounds. Both passed Lean 4.19 at trust zero with `propext`, `Classical.choice` and `Quot.sound`. The matrix and algorithmic steps are proved here.

### A small explicit subspace with no spectral gap promise

Sweep from left to right. Maintain a physical left basis whose Gram matrix is within operator distance $1/2$ of the identity. Initially the basis is the unit scalar. Adjoin the next bit to double the number of columns. Call this enlarged basis $W$ with $d$ columns and Gram matrix $G$. At this cut write $`S=WTY`$ where $T$ includes the current site and the small transfer from the previous cut and $Y$ contains the unchanged suffix. Assume $`\lVert S\rVert_F\le2`$, checked by contraction. During the search let $P$ project onto the columns of $`WA`$, initially empty, and put

```math
 U=(I-P)SS^*(I-P).
```

The span can be extended whenever the following test finds a direction. For all $d$ coordinate seeds $`W e_i`$ take $`h=\lceil\log_2(16d)\rceil`$ powers of $U$, or one more. Ignore zero results. Use any resulting vector with Rayleigh quotient at least $`\tau^2/4`$. One can accept earlier after any positive number of powers if this test passes.

If the top eigenvalue $`\lambda`$ exceeds $`\tau^2`$, its unit eigenvector lies in the span of $W$. Some seed has overlap at least $`1/(2\sqrt d)`$ with it, by the lower Gram bound. In the powered seed, the corresponding squared component is at least $`\lambda^{2h}/(4d)`$. The entire squared contribution below eigenvalue $`\lambda/2`$ is at most $`4(\lambda/2)^{2h}`$ by the upper Gram bound. Thus at least half the powered mass has eigenvalue at least $`\lambda/2`$, and the test passes. Failure certifies the desired residual spectral bound. The residual trace alone also suffices for stopping when at most $`\tau^2`$.

For a passing direction take its physical unit vector $v$. It is orthogonal to the current kept span. Round its $d$ coefficients in basis $W$ toward zero on a dyadic grid of spacing at most $`\tau^2/(1024d^2)`$, separately on real and imaginary parts. This is exact by comparing rational squares with the squared norm used for normalization. The coefficients before rounding have norm at most two. The physical perturbation is at most $`e=\tau^2/(256d)`$ by the upper Gram bound. Append this rounded column to $A$. Each off-diagonal Gram entry against the earlier kept columns has magnitude at most $`2e`$, since their norms are at most two and the unrounded vector was orthogonal to them. Diagonal deviation is at most $`3e`$. The row sum of deviations stays below $1/2$, so the invariant holds for the enlarged basis.

For accounting, orthogonalize just this new vector against the current span and normalize. The resulting unit vector is within $`2e`$ of $v$ by the contraction and reverse triangle inequalities. Rayleigh quotient changes by at most $`4e\lVert U\rVert_{\mathrm{op}}\le16e`$. Thus the increase in captured squared Frobenius mass is at least $`\tau^2/8`$. With initial squared mass at most four the new rank cannot exceed $`32/\tau^2`$.

### Rational transfer and length control

All tests occur in the coordinates of $W$. Put $`C=T(YY^*)T^*`$, computing the suffix Gram by summing the two alternatives at each remaining site. For nonempty $A$ put

```math
 H=(A^*GA)^{-1}A^*G,\qquad D=I-AH.
```

At the empty span take $`D=I`$. The coordinate action of $U$ is $`DCD^*G`$, with inner product given by $G$. Power tests therefore need only $d$-dimensional rational matrices. No possibly tiny gap governs the number of powers. Use the rounded columns in $A$ for the **exact** projector, so the new state at this cut is $`(WA)(HT)Y`$. Store $A$ as the two blocks for the next output core and pass $`HT`$ forward. The earlier cores are unchanged, bounding all earlier bonds.

Here are the bit costs that matter over a growing number of steps.

1. The bound on $d$ uses only the previous **compressed** width in this sweep, beginning at two. Every stored $A$ has the small dyadic grid above. The Gram recurrence uses these rounded columns only. Its bit length grows by a polynomial amount over $n$ sites by clearing common denominators. Each $H$ is computed anew from these Grams and rounded columns by determinants of polynomial bit size.
2. The carry is a product of at most $n$ transfer matrices interleaved with original cores. After clearing one denominator per factor, the bit cost is a sum of per-factor costs and logarithms of the numbers of summed paths. In particular the next inverse involves **no** unrounded carry. The powers at one cut multiply this cost by at most a polynomial, and the newly selected column is rounded before computing the next projection.
3. At the final site round the whole remaining core to Frobenius error at most $`\alpha/2`$, costing at most $`\alpha`$ in the state by the left Gram bound. A dyadic grid of spacing at most $`\alpha/(8b)`$ works for final left width $b$. The old core has norm at most four by the lower Gram bound and the state norm check. All stored cores now have bit sizes bounded solely by the accuracy and dimension parameters, independent of the incoming bit sizes. For one site the same argument starts and ends with the scalar left basis.

### Full simulation and verification

Normalize the supplied input once to vector error at most $`\alpha`$, multiplying one core by a dyadic approximation to the inverse square root of the contracted squared norm. Do **not** renormalize at intermediate steps. Scalar normalization factors for one-site unitaries can similarly be combined into a single positive factor per product, absorbing a global phase. Approximate that factor to relative error at most $`\alpha/2`$, costing at most $`\alpha`$ on vectors of norm at most two. Squared norms and squared factors are positive rationals of polynomial bit length. Locating the leading binary digit and rounding by integer square comparisons requires polynomially many bits, even before the first compression.

At every phase learn against the current state, using its normalized diagonal law for panels. Use the [correlated bound](sampling-a-dense-score-on-an-already-correlated-state.md#charge-a-whole-phase) at normalized error $`\alpha/2`$ and conditional failure probability $`\epsilon/(8m)`$. Applying the learned phase to the unnormalized state then costs at most $`\alpha`$ on a good draw. The exact phase followed by the exact local basis change preserves existing vector distance. After this operation compress as above. The total vector error on good draws is bounded by

```math
 \alpha+m(2\alpha+2(n-1)\alpha+\alpha)\le 4mn\alpha .
```

All partial bounds are below $1/2$, so checks for state norm outside $`[1/2,2]`$ or empty retained span are harmless along good runs. In particular a zero projector that met the residual condition would violate the distance bound. On failure return a fixed word. The same limits keep time bounded without any tail promise. Each sign diagram multiplies the bond by at most the [previous polynomial in the entering bond](sampling-a-dense-score-on-an-already-correlated-state.md#charge-a-whole-phase). At the next call this entering bond is again at most $`32/\tau^2`$. The largest initial or compressed bond therefore bounds the learner's argument for **all** calls.

Normalizing only for measurement costs at most twice the accumulated vector error in TV. Allocate another $`\epsilon/8`$ for coupling all dyadic draws, using the previous midpoint method with $`n+\lceil\log_2(8(mnK_*+1)/\epsilon)\rceil`$ bits when $`K_*`$ bounds every panel size. With the union of bad panels the total TV is below $`\epsilon`$. This holds for the entire output, including an arbitrary classical decoding and verification.

For a uniform polynomial-time construction with inverse-polynomial verified mass $p$ on all YES instances and the rank promise there at $`\epsilon=p/2`$, repetition with independent draws would give an RP algorithm. On a NO instance just run the bounded algorithm and reject every word that fails the original verifier. This implication requires no quantum premise. The score and success hypotheses remain obligations on a proposed SAT construction.

A familiar sufficient condition is logarithmic Rényi entropy at any fixed order $`0\lt q\lt1`$ across every required cut. Grant [Verstraete and Cirac, Lemma 2](https://arxiv.org/pdf/cond-mat/0505140#page=4). Directly, if $`p_i`$ are the squared Schmidt coefficients in descending order and $`T=\sum_i p_i^q`$ is polynomially bounded, then $`p_i\le (T/i)^{1/q}`$. Integration bounds the squared tail by $`T^{1/q}q r^{1-1/q}/(1-q)`$, so a polynomial $r$ suffices. Only step ends need this promise.

### Signed checks

Run `python3 -B experiments/compressing_many_dense_sign_phases_under_a_true_state_tail_bound.py --physical`. The [rational implementation](../experiments/compressing_many_dense_sign_phases_under_a_true_state_tail_bound.py) uses real inputs. Alongside the two hard-rank comparisons it forces the full six powers on a three-dimensional covariance with leading eigenvalues within $`10^{-9}`$ of one another. It keeps two directions with residual trace below $`10^{-8}`$.

The sequence uses 12 qubits and 24 dense phases, alternately flipping the sign at label 1 and at label 0, each followed by Hadamards on all sites. The expanded score is the [isolated-label square](sampling-a-dense-score-on-an-already-correlated-state.md#original-verifier-and-failed-controls). The implementation recognizes this exact square from fields and all printed pairs. The one matching suffix distinguishes all necessary prefix responses. This cheap exact special case removes panel sampling noise so the test measures only compression.

Starting uniform, after each pair the state has one value at label 1 and a common other value. In between it is a combination of the all-zero basis vector and the parity character for label 1. Every exact cut therefore has rank at most two. For a second test add amplitude $`2^{-22}`$ at the all-ones word to the uniform unit vector and renormalize. Unitary evolution keeps the distance to the earlier trajectory at most $`2^{-21}`$, so the rank-two tail at every cut is below $`\alpha`$ for $`\epsilon=1/2`$. The previous two-value formula need no longer hold.

An independent full Walsh calculation gives the true distribution. In the first test a still cheaper exact calculation propagates the two values. Flipping the mark then reflecting about the mean gives the same update as the circuit up to global sign. This comparison is intended to test compression. The chosen mark is public and was selected for verifier passage.

| Added amplitude | Maximum stored bond | Discarded directions summed across cuts | TV | Unique true / sampled law | Two true / sampled law |
| --- | ---: | ---: | ---: | ---: | ---: |
| zero | 2 | 206 | 0.000001916 | 0.15814819 / 0.15814631 | 0.17151091 / 0.17150907 |
| $`2^{-22}`$ | 2 | 216 | 0.000002220 | 0.15814819 / 0.15814601 | 0.17151091 / 0.17150877 |

Both TV entries round upward. Discard counts compare the exact incoming rank at each actual projection with the number of retained columns, including repeated removal of directions introduced by rounding. In these trajectories one power sufficed on each extension. The checker measures both laws against all 64 six-bit completions on each of the three 577,080-clause files after the previous XOR fold. The impossible file gives zero for both laws throughout. It also checks 16 actual cumulative ranks for each approximate output. The verified masses use all measured words.
