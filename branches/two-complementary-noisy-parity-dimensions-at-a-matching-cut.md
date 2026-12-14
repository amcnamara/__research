# Two complementary noisy parity dimensions at a matching cut

On the [unit-multiplicity version of the pinned matching cut](when-conditional-matching-samples-stop-revealing-the-hidden-parity.md), there are two different computational questions. **Compiling a common count table costs the pin dimension. Deciding the sign with the table supplied costs the free dimension.** Here cost means polynomial-time equivalence to a learning problem, without a conjecture on its hardness.

Fix the public width $`m\ge3`$ and a uniformly polynomial-time computable permitted pin rank $`0\le r=r(m)\le m`$. Put $k=m-r$. Write $L(j)$ for search learning parity with noise on a $j$-bit secret $s$. Each measured example is
```math
 (U,B),\qquad B=s\cdot U+E,\qquad
 U\ \text{uniform on }\mathbb F_2^j,\quad \Pr(E=1)=1/3.
```
Examples and noises are independent, with fresh noise even at repeated inputs. The learner receives unary $m$, can draw examples, and must output each fixed secret with probability at least $2/3$. All clocks here are polynomial in $m$, including sample use. Quantum algorithms receive **classical examples**. In particular they have no unitary for preparing or reversing a coherent example. Dimension zero has a unique empty secret.

| Task | Necessary and sufficient for a polynomial algorithm |
|---|---|
| A randomized classical compiler from ambient noisy parity examples, producing one exact reversible count circuit correct on all addresses with probability at least $2/3$ | A randomized classical learner for $L(r)$ |
| Sign decision from the cut, with adaptive exact counts and fresh conditional samples | A learner for $L(k)$ in the same model, randomized classical or quantum |
| Return the two original names within total variation $1/4$ from the same cut | The same condition as sign decision |

In the last two rows even **samples alone** suffice for the upper bound. The lower bound allows exact counts in quantum superposition. The first row concerns a deterministic answer circuit once the file and compiler coins are fixed. It includes the ability to use that circuit coherently. A variant allowing a small uniform error in a quantum implementation is discussed below.

For the unconditional comparator, [Blum, Kalai and Wasserman, §3.1, Theorem 2](https://arxiv.org/pdf/cs/0010022#page=5) supplies uniform-example learning at any fixed noise below one half, with time and sample use $`2^{O(j/\log(j+2))}`$ for $`j\ge1`$. Consequently each row has a classical upper bound of this form times a polynomial in $m$, with its own indicated dimension. In particular the simultaneous compiler works through $`r=O(\log m\log\log m)`$, and decision through $`k=O(\log m\log\log m)`$. If both tasks were efficient for the same rank function in the same classical model, then arbitrary classical noisy parity would admit polynomial recovery. Take $m=2j$ and pad the $j$-bit secret with known zeros up to the larger dimension, at least $j$.

## The two interfaces

The [earlier passive comparison](learning-parity-from-passive-reports-of-physical-gibbs-means.md#exact-reductions-for-individual-and-paired-readings) translates measured numerical reports to individual noisy examples. Here an exact *oracle* for many related measurements is in play. Its entire truth table must be accounted for when a caller is allowed coherent queries.

Use [77c8dc13](when-conditional-matching-samples-stop-revealing-the-hidden-parity.md) at $W=1$. The hidden $m$-bit support $a$ has weight at least $`\lceil m/2\rceil`$ and the hidden sign bit is $d$. The right side has a default at guard zero and data zero. At guard one the live multiplicity is
```math
 w(x)=1+[a\cdot x=d]-[x=0].
```
The caller gets the public cut information from the parent. On a live affine flat of codimension at most $r$ it can ask for both counts after splitting on **one** additional affine bit, with the known default included as specified. It may instead sample one boundary word, with guard, from the pinned law before the split. Permit the empty flat, the empty reply, and independent inclusion of the default. The reader gets neither a word in the private interior nor a list of its links. The ordered input admits [one direct link read](when-conditional-matching-samples-stop-revealing-the-hidden-parity.md#one-connection-in-the-original-order) even at this multiplicity.

The compiler receives classical examples for the ambient secret $a$. Its circuit is required to answer the counts for every address and translation $v$, using sign $`d=a\cdot v`$. The caller in the second and third rows is given **no translation or compiler file**. Its sign can be arbitrary. Every sign is realizable since $`a\ne0`$. Addresses have polynomial length. Reduce equations to independent rows, reject malformed addresses by a fixed dummy reply, and set inconsistent live counts to zero. An XOR count call preserves the address. Reversible evaluation computes the integer result, copies by XOR and uncomputes all work, so equal Boolean tables give exactly the same action on entangled inputs.

The sign-to-pair equivalence follows from the actual contact test. Only zero joins, so the marker counts are $(1,2)$ and $(1,0)$. The parent bounds off-floor mass by $`2^{-217}`$. A quarter-accurate pair sampler therefore has XOR mean at least $`2/3-1/4-2^{-217}`$ on sign zero and at most $`1/4+2^{-217}`$ on sign one. Repeating independently and testing against $1/3$ decides the sign. In the other direction amplify sign accuracy and use the parent fair trit and bit sampler. This uses only the two ordered names.

## A single measured file for all small count addresses

Let $S$ be either live cell after the split and $t$ its codimension when nonempty. Then $`t\le\min(m,r+1)`$. For $`U+v\in S`$ the noisy label is zero with probability
```math
 \frac13+\frac13\,\frac{|\{x\in S:a\cdot x=a\cdot v\}|}{|S|}.
```
The last fraction is zero, one half or one. Rounding the observed zero-label frequency at thresholds $5/12$ and $7/12$ identifies it if the estimate errs by less than $1/12$. Multiply by $`|S|`$, add $`|S|-[0\in S]`$ and handle the known default. Empty cells are immediate. The result is an **exact integer**, including the correction at zero.

Put $`h=\min(m,r+1)`$. All affine cells on the unshifted examples have descriptions of at most $h$ equations. Translation just changes the right sides. With
```math
 O\!\left(2^h\left(m(h+1)+\log(1/\delta)\right)\right)
```
examples, one empirical file works simultaneously with probability at least $`1-\delta`$. For a fixed cell the number of hits is binomial with mean at least the file size times $`2^{-h}`$. The probability of fewer than half its mean is at most the exponential of minus one eighth of that mean, by the elementary multiplicative Chernoff bound. Conditional on the hit positions, [Hoeffding's inequality](https://doi.org/10.1080/01621459.1963.10500830) bounds either tail of the frequency by $`\exp(-\text{hits}/72)`$. Union bound over at most $`(h+1)2^{(m+1)h}`$ systems. The circuit scans the file at query time and uses polynomial additional work. This proves the requested logarithmic-rank test.

The **particular histogram rule** with empty-bin fallback to zero private mass needs at least $`2^{h-1}`$ examples for all addresses. Take $h$ independent equations spanning $a$ and vary their right sides at $v=0$. Half the disjoint cells have the whole private contribution. Each needs a visit. The split supplies the last equation if needed. This becomes superpolynomial when $`h/\log m`$ diverges. A rule using the data outside the cell can do better, as follows.

## Projection gives the exact compiler dimension

For independent equations $P x=b$ of rank $t$, project the training records to $(P U,B)$. If $`a=P^\top c`$ this is precisely $L(t)$ with secret $c$. Otherwise the labels are independent fair bits since an element of the kernel of $P$ flips the clean parity. A validation file distinguishes the two possibilities. The correct parity agrees with the noisy label at rate $2/3$, every incorrect one at $1/2$, and a fair label also at $1/2$. Use threshold $7/12$ on fresh examples. If accepted, all points of the cell contribute the private unit exactly when $`c\cdot(b+Pv)=0`$. Otherwise use half the size. The zero-rank case follows from $`a\ne0`$.

Given a solver for $L(r)$, pad with independent coordinates when $`t\lt r`$. At $t=r+1$ guess the last secret bit both ways and remove its contribution to the label before dropping that coordinate. Validate on the full projected rows. A wrong guess can produce any output within the clock. At each fixed basis use independent blocks and coins to amplify to failure $`\exp(-C m^2)`$ for a sufficiently large constant $C$. For example repeat the solver $O(m^2)$ times and validate the candidates with $O(m^2)$ fresh examples per trial. At least one correct trial suffices when in the span, and the probability of validating any false candidate is exponentially small. When outside the span the clock still applies. Use these **same blocks and random tapes across all bases**. There are at most $`(m+1)2^{m^2}`$ ordered bases of row spaces to handle. Union bounding makes a single deterministic circuit correct everywhere. Projection and solving use polynomial time if the learner does. No exponential enumeration of bases is needed.

Conversely, to solve $L(r)$ pad the secret by known zeros to width $m$ and try the two offsets zero and all ones. Implement the padding using fresh independent coordinates and the offset by adding its dot product to the noisy label. At least one resulting secret $a$ is heavy. Pin the first $r$ data bits to zero. Split on the known tail of $a$, taking its even cell, and exclude the default. On this cell $`a\cdot x=0`$, and zero belongs to the cell. If the cell has size $n$, its live count is $2n-1$ or $n-1$ according as $d=0$ or one. With $v$ each of the first $r$ unit vectors this gives the entire unknown part. Undo the offset and validate the candidates with independent original examples. Only one heavy trial needs to work. Repeating a constant number of times and validating with sufficient confidence gives error at most $1/3$. If a compiler is only promised one chosen translation per run, amplify and rerun polynomially many times.

One can also state a quantum compilation variant. Require a circuit, produced with high probability from measured examples, whose action on clean work is within $`2^{-m}`$ in state norm of the clean exact XOR operation uniformly over input states and references. A quantum learner for $L(r)$ suffices. Amplify the per-address classical-output success of the quantum computation using fresh labelled blocks and reversible majority. Make its mean failure $`\exp(-C m^2)`$ before fixing the classical file. Markov and a union bound ensure conditional failure at most $`2^{-2m-4}`$ at every address on a good file. Purify the computation, XOR the result and reverse. The norm defect per address is at most twice the square root of the failure, and different addresses remain orthogonal. Conversely the same padded count test reads the secret within bounded error. This variant allows small implementation error. The unconditional BKW construction above produces an exact Boolean circuit on a good file.

## Sampling and the correction at zero

A measured example $(U,B)$ for the ambient support, conditioned on $B=0$, gives $x=U+v$ with weight $`1+[a\cdot x=d]`$. This is the exact **guard-erased** unconditional law because the public default restores the missing unit at zero. To answer a classical query with a live flat $S$ and optional default, retain label zero, report nonzero $x$ only if in $S$ and send zero to the default if included, discarding it otherwise. An empty live set is answered directly.

If $d=1$ this is exact. For $d=0$ at most one unit has been moved between the requested bins or added or removed. For $`n=|S|\ge2`$ both normalizers are at least $n-1$, so the variation error is at most $1/(n-1)$. The acceptance probability per raw example is at least $`(n-1)/(3\cdot2^m)`$. At logarithmic rank, capped independent rejection thus simulates polynomially many fresh classical samples to negligible total error. Use samples independent of the file for the count gates. This accuracy also suffices for an adaptive reader retaining quantum work because each sample has a measured request and is supplied as a classical reply.

There is a real boundary to this direct simulation. On the live singleton zero without the default the procedure always returns empty. The true answer is the live zero if $d=0$. More generally an unconditional *exact* sampler of that singleton for both signs from finitely many noisy examples is impossible when the translation admits both signs. Every finite example file has positive probability for either secret. The event of outputting a live zero cannot have positive probability under only one of them. The exact circuit guarantee above permits a small probability of a bad file.

## Sign decision from a free plane

Suppose a learner is available for $L(k)$. For $k=0$ pin every bit to zero on the live arm. Otherwise try the coordinate $k$-planes formed by consecutive free coordinates, pinning the other $r$ bits to zero. Include the default and erase the guard after drawing. Every ambient coordinate occurs on some plane. If the restricted support $u$ vanishes, the data are uniform for either sign. For $`u\ne0`$, the observed $k$-bit word $X$ has probability
```math
 2^{-k}\left(1+(-1)^{u\cdot X+d}/3\right).
```
For any $i$ with $`u_i=1`$, the remaining bits are uniform and $`X_i+d`$ is a label at noise $1/3$ for the remaining support. Try every position and both signs. Pad by a fresh uniform coordinate with coefficient zero to use the $k$-bit learner, then insert a one at the reserved position. A nonzero candidate $c$ has fresh character mean zero unless $c=u$, in which case it is $(-1)^d/3$. Validate at absolute threshold $1/6$, using the empirical sign for the decision. Amplifying and validating over polynomially many guesses needs only polynomial overhead. A suitable plane and position always exist. This algorithm uses only the sample interface.

## Recovering a secret from one caller

The converse is the step where the two tasks diverge. We simulate any fixed bounded-time sign algorithm on a random valid hidden support. We do not give the caller the private linear embedding used by the simulation.

Assume $`k>0`$. Amplify the sign algorithm so all $k$ requested bits together have failure at most $1/64$ by a union bound. Let $`T\ge1`$ bound the total number of count and sample slots for this sequence, padding for an arbitrary adaptive schedule. Set
```math
 \ell=\lceil\log_2(2^{18}(T+1)^2)\rceil .
```
If $`k\le\ell`$, test every candidate directly with independent ordinary examples. Otherwise guess $`\ell`$ secret bits, subtract their proposed contribution in each example and drop their positions. On the correct guess we have genuine samples in dimension $`n=k-\ell`$. Only that guess matters. There are polynomially many guesses, and one can test their completed secrets on independent examples at the end. Impose the full clock on every run, including incorrect guesses and invalid promises.

Fix the remaining secret $s$. Choose a binary $m$ by $n$ matrix $R$ with independent uniform columns, and an independent uniform $m$-bit offset $z$. The intended support and sign in the run for bit $j$ are
```math
 a=Rs+z,\qquad d=s_j .
```
Run both $z$ and its bitwise complement, as separate computations without feeding an earlier transcript to the other. At least one support is heavy. For analysis choose the heavy one, breaking ties by the first. **Conditionally on the resulting support the matrix still has its original random law.** Before the choice, for every fixed matrix, $Rs+z$ is uniform. The choice of side depends only on this uniform vector. We may fix $s$ throughout. Each valid ideal oracle and therefore the entire ideal caller state is independent of $R$ under this conditioning. In what follows $z$ denotes the offset of the analyzed side.

For a count name let $H$ be the span of all its equations including the extra split form. For a sample name use just the pin rows. Call the address good when
```math
  Rw\in H\quad\Longrightarrow\quad w=0.
```
For every fixed name a union bound over nonzero $w$ gives
```math
 \Pr_R(\text{bad})\le(2^n-1)2^{\dim H-m}\le2^{1-\ell}.
```
Each fixed nonzero combination is uniform by varying a single participating column. Rank failure of $R$ is included. No independence between different names is needed.

### Exact counts at every good address

Before the run draw a fresh verification file from $L(n)$. With $`O(n+\log(1/\eta))`$ examples, agreement above $7/12$ holds for exactly the true secret, simultaneously for all candidates with probability $`1-\eta`$. This follows by the same concentration and a union bound over $2^n$ candidates. The circuit only tests a specified candidate by scanning that file.

Check goodness by elimination. On a bad name use any fixed total fallback. On a good name solve for $t$ with $`z+Rt\in H`$. There is at most one possibility, since two distinct ones would violate goodness at their difference. If the candidate passes verification, compute the count using $a=z+Rt$ and $`d=t_j`$ by elimination on the requested cells. Otherwise $`a\notin H`$ and the private term is exactly half of each nonempty cell, by [affine count exclusion](../lean/AffinePinnedMatchingCounts.lean). Ignore an empty cell. Include the zero correction and optional off atom. This uses polynomial work and uncomputes for a coherent XOR, with the good verification file covering every candidate queried in superposition. Verification failure can be charged before applying the argument, since the file is independent of the matrix and mask.

### Fresh samples at a good address

A nonempty live flat $S$ has size $`N\ge2^k`$. Given fresh $(U,B)$ for $s$, draw uniformly by elimination from
```math
 X\in S,\qquad R^\top X=U+e_j .
```
Goodness makes the extra rows independent modulo the pin rows. Thus every right side occurs with the same number of lifts and $X$ is uniform on $S$. With the original independent noise $E$,
```math
 B+z\cdot X=s\cdot U+E+z\cdot X=a\cdot X+s_j+E .
```
This removes the cost of rejecting down to a small flat, however many dependent equations describe it.

For clarity one bounded-coin implementation uses $2N$ equiprobable slots. In the first $N$ slots generate the lift, discard live zero, and accept a zero noisy label with an additional independent probability $3/4$. In one more slot accept the default with probability $1/4$ if requested. Otherwise retry. Each nonzero live point contributes $w(x)/(8N)$, the included default contributes $1/(8N)$ and the success chance is at least $1/16$. A logarithmic retry cap makes failure at most $`\eta`$ per slot. The missing live zero costs at most $1/(N-1)$ in variation. Trivial flat or empty cases are answered directly. No quantum example or unknown oracle inverse is used.

### Why the simulation is sufficient for one algorithm

Compare to the true ideal algorithm by a hybrid with the **ideal prefix** and simulated suffix. For a count call in an ideal state, the expected squared weight on bad names is at most $`2^{1-\ell}`$ by conditioning on the intended support and summing the fixed-name bound. Two address-preserving XOR calls that agree on good names produce vectors differing by at most twice the square root of that weight, also with reference registers. The same trace-distance bound holds for mixed inputs by purification. For a measured sample request charge its bad-name probability plus $`1/(2^k-1)+\eta`$. These bounds also cover adaptive switching between the two operations by retaining the classical control. Subsequent channels contract trace distance.

Taking the expectation and using Cauchy–Schwarz, the total discrepancy in any final event is bounded by
```math
 \eta + T\left(2\sqrt{2^{1-\ell}}+2^{1-\ell}+
                    \frac{1}{2^k-1}+\eta\right).
```
Take $`\eta=1/(256(T+1))`$. With $`k>\ell`$ the displayed sum is below $1/32$. The correct guess and heavy orientation therefore give the entire remaining secret with probability above $2/3$ with room for validation. A fresh holdout can validate all completed candidates simultaneously, even just by requiring correct classification of all $2^k$ possible secrets with high probability. The test takes $O(k+1)$ examples and scans the polynomial list of candidates. This concludes the lower reduction for classical and quantum decision. It also explains why releasing the random image to the caller, or allowing one bad address anywhere to invalidate the whole circuit, would change the proof.

## Checks

* [Translated examples](../experiments/noisy_parity_file_for_exact_affine_matching_counts.py) and [exact populations](../experiments/check_measured_examples_at_every_small_matching_cut_address.py), 2a2fe983. On four bits all 78,848 split counts, 9,856 sample comparisons and 768 inverse-label checks passed. Maximum conditional variation by flat size $1,2,4,8,16$ was $1,1/2,1/5,1/11,1/23$. The two-bit cases are algebraic controls.
* [Common empirical file](../experiments/check_a_single_classical_file_for_coherent_matching_counts.py), 188d9bdf. Each of four secrets used one file of 12,288 measured examples. Tests covered 4,928 translated cells, 473,088 XOR checks and 240 raw scans. On two actual 7,614-edge matching quotients at support 13 the independent endpoint and color enumeration gave 24 right words per sign, all 616 live cell counts and joins $(1,2)$ and $(1,0)$. At width 128 a rank-64 pin plus a tail parity received no visits in 50,000 examples. The direct fallback returned $`2^{63}-1`$ on both translations, while one required $`2^{64}-1`$.
* [Projection and private embedding](../experiments/projecting_the_matching_counts_or_hiding_a_parity_embedding.py) with [span and address checks](../experiments/check_noisy_examples_on_address_spans_and_private_embeddings.py), 9133f535. Over four bits, 2,255 outside-span projected populations were fair and 1,122 inside-span populations gave the noisy labels. A finite maximum-agreement learner checked 20,328 count queries. Enumerating all 210 ordered independent two-column images at each of two fixed supports gave 143,640 tests with all 74,760 good count answers correct and 21,000 exact conditional lifted laws. For every image at both supports a query chosen with that image in hand exposed a wrong result from the bad-address fallback. At eight bits a fixed superposition had mean squared norm error $19/272$ over 64,770 injective images. These controls condition on full rank. The random-matrix proof also allows singular matrices.
* [Both inverse reductions](../experiments/check_the_two_complementary_noisy_matching_dimensions.py), 7f5bb0ed. Every rank through widths three to six was tested on exact populations. The sample solver had 3,082 successful plane decisions including singleton endpoints and 352 uniform misses. The compiler converse read 1,256 bit counts with 187 hostile outside-promise candidates rejected by validation. These finite tests implement enumeration for small learners. The growing BKW cost is the cited theorem.
* [PrivateMatchingEmbedding.lean](../lean/PrivateMatchingEmbedding.lean), 6967c538. Build `ShortParityBoundary` and `FiniteAffineProjectionFourier`, then use Lean 4.19 with `--trust=0 -DwarningAsError=true`. The signed build checked `transpose`, `lift`, `maskShift` and `oneColumn` with `propext` and `Quot.sound`, and `unique` with these and `Classical.choice`. They verify the transpose, exact noisy label, uniform sums under the two masks and uniqueness from the good-span hypothesis. Statistical and computational costs and the quantum hybrid are separate.

These comparisons are for measured examples or cut access on this particular family. They give no hardness assumption, lower bound on the written graph, or general implication from $P=BQP$ to either answer about $P$ versus $NP$.
