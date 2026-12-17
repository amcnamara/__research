# When a cut favours its own two solutions over a real neighbour

December 17 UTC · r1880 · BIAS · family 947.

Here is a comparison entirely on **pairs of genuine promised inputs one literal apart**. Sample the cut on the first input. On the other use exactly the same parity, positions, polarities and correction table. Score zero if either input fails. No name in the second evaluation has an answer inconsistent with its defining gates.

For the generator below, **any inverse-polynomial signed advantage in this comparison on every uniquely satisfiable old source would imply $`\mathrm{NP}=\mathrm{RP}`$**. Even either orientation, allowed to depend on the old source, suffices. The absolute value is taken after averaging. The [large constant guarantee](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) on just the first inputs with a sufficiently large constant would give such an advantage. Conversely, verified randomized SAT search gives a constant advantage. These are conditional statements. A way of producing even the smaller signed advantage remains missing.

[The first sign comparison](one-changed-sign-at-the-genuine-sat-address.md) used an unsatisfiable centre and an easy scanner. We now put an arbitrary uniquely satisfiable instance in every input, keep the centre uniquely satisfiable at the old level, and cover an entire set of addresses with its neighbours. As in the [shifted pair reduction](recovering-the-old-word-from-shifted-address-pairs.md), one challenge moves a whole vector of coefficients. Its two answers now **swap two realizable addresses**. The payoff concerns the actual words of the neighbouring prints, without an unknown tag multiplying the displacement.

## A centre with many neighbours

Use the [power family](a-prescribed-public-advantage-without-a-known-word-or-address.md#sizes-and-source) at $c=1$, with $`m=2^k`$, $`m_0=\lfloor m/k^3\rfloor`$, $`b=2k`$ field bits and $`l=24k`$ measured suffix bits. Keep every private clause, marker, alias, auxiliary position and address gate. Fix the correction budget $h$. Put an arbitrary proper instance $H$ with a unique word $x$ on $v$ names in the old source. Take the first sufficiently large $k$ with $`2v\le m_0`$. Include $`h+1`$ separate blocks as follows. Take $`p=2^a`$ the largest power of two at most $`m_0/(32(h+1))`$. The blocks fit because each uses at most $`6p+1`$ names. Pad any unused old names with pins.

A block has a switch and three banks $A$, $B$, $C$ of $p$ variables indexed by $a$-bit strings. The switch off forces all of $A$ to zero and all of $B$ and $C$ to one. The switch on requires exactly one true variable in each bank. Use gated pairwise exclusions, unconditional XOR chains and a gated unit on each final parity. Use proper completions on separate padding names for short clauses. Include every clause
```math
\neg A_i\lor\neg B_j\lor\neg C_\ell .
```
The centre forces every switch off. Changing just the sign of $`A_i`$ in the indicated clause forbids its off setting and forces exactly the indicated selection. Every setting used has a unique extension through the chains. All other blocks and $H$ are unchanged. Write $`\delta=(i,j,\ell)`$ for this change, including the selection indexed by the zero string. Even that change flips one sign.

Set
```math
u=3a,\quad D=\mathbb F_2^u,\quad R=|D|=p^3,\quad b\lt u\lt b+l .
```
The inequalities hold for large $k$. Only the first $u$ aggregate bits will vary with guard zero. Identify $D$ with the corresponding address parameters before powering, padding by zeros. Each of these bits has $`s+2`$ raw measurements in the old source, where $`s=\log_2 d`$ for the array dimension $d$. Give each block its own slot, the same one in every bit. There are enough slots for all large $k$. Each slot uses an independent uniform affine form on $x$. In a block's own slot only, also add the corresponding bit of the bank index, as a linear form on that bank. At the off setting this contributes zero, since the number of indices with any specified bit one is $`p/2`$, even. No other block contributes. For the remaining measured bits use zero rows. The ordinary marker is always included. All these choices are allowed by the original measurement rule.

Write $`X=(1,x)`$ and $Q$ for the $u$ summed rows on $X$. At guard zero the actual parameters on the centre and on the edited neighbour in **any** block are respectively
```math
z=QX,\qquad z+\delta .
```
The two input lists have the same length, gate structure, arbitrary common signing and indexing. Even in the final proper ternaries the difference is exactly one sign. Keep the indexing policy independent of the affine coefficients. For example every XOR in a measurement chain and every copy can use four ternaries. A permutation and variable signs can be sampled or fixed before coefficients. In either case the chooser has only the arity and signed clauses.

## The score

Fix a permitted private core. Draw the [late coefficients](a-prescribed-public-advantage-without-a-known-word-or-address.md#cost-of-the-promises-on-the-public-generator) as usual. Use a fixed allowed invertible outer change. Let $`W(y)`$ indicate the common late requirements, including the [weight and span requirements](one-public-parity-law-with-equal-gain-at-every-legal-address.md), and the local requirements at proposed parameter $y$ that all $`2k`$ positions are distinct and neither endpoint is zero. The common requirements use the generator data, including the high lists and linear directions over all field points. They are independent of the old measurement coefficients. They include a large-fibre condition on the full free suffix, which we do **not** assume can be checked. Write $`W(y)=G W_0(y)`$ for this common bit $G$ times the local test. Only $`W_0(y)`$ is needed by the decoder. The exterior projection is exact for every centre and neighbour by the [guard-one argument](a-prescribed-public-advantage-without-a-known-word-or-address.md#what-the-signed-reader-can-derive). The list of old solutions need never be computed to evaluate $`W_0`$ on a proposed $y$. No membership test for arbitrary adversarial prints is assumed.

Call the proposed bounded polynomial chooser once on the centre. Write $L$ for its returned physical cut and $J$ for its at most $h$ correction positions. Take any fixed default for a malformed reply. A position touching a block variable, a gate within that block, an internal prefix or answer of its dedicated raw slot, or an alias of one of these, marks that block. This includes zero-coefficient copies in the slot. Each position marks at most one block. The sums **of** the slot answers and their running XORs are handled below. Use the first unmarked block $`j(J)`$. Take an independent uniform $\delta$ in $D$ and the corresponding neighbour in this block.

Let $I$ be one if $L$ separates the two satisfying words of the centre, and zero otherwise. Define $`I_\delta`$ by applying the same cut to the actual neighbouring pair. The statistic is
```math
\Gamma(H)=\mathbb E\left[W(z)W(z+\delta)(I-I_\delta)\right].
```
Use zero, without any interpretation of $I$ or $`I_\delta`$, if either weight is zero. The expectation includes the generator coins and the chooser's tape. The scorer can use the generating indices to choose which sign to reverse. They are never given to the chooser. In particular, a scan noticing a sign change is a possible strategy on these inputs.

For fixed generator and cut, consider the separation bit as a function $`f_L(y)`$ of the aggregate, keeping all old readings and raw answers other than those of the unmarked slot fixed. In each varying bit the unmarked answer is determined by the aggregate and those other answers. This also determines all partial sums. The unmarked prefixes within the slot are unused by the correction and cancel in the ordinary parity within each pair. The same is true of the changed old block itself. Every later gate needed is determined by the recomputed parameters. Thus
```math
 I=f_L(z), \qquad I_\delta=f_L(z+\delta)
```
whenever they are scored. Every value used on the right is attained on the corresponding **real** input. A correction reading an aggregate prefix may change. Holding such a position unchanged by hand would be unsound.

## Why one direction is enough

Suppose $`|\Gamma(H)|\ge m^{-C}`$ for some fixed $C$ and every sufficiently large unique $H$, uniformly on good cores. Partition this average by $J$, assigning zero to a mismatch. For some $J$ the absolute contribution is at least
```math
\rho=m^{-C}\bigg/\sum_{i=0}^{h}\binom ni ,
```
where $n$ is the final arity. Try every $J$. Its unmarked block is determined before the challenge.

For this $J$, first draw all base coefficients, including the dedicated slot. Write $`Q_0`$ for the matrix of base aggregate rows. Draw $\delta$ and freeze this data together with the other generator coins. At a challenge row $`P\in\mathbb F_2^{v+1}`$ add $`\delta_i P`$ to the affine part on $X$ in the unmarked slot of bit $i$ and recompile. At every fixed $P$ and $\delta$ the resulting affine rows still have exactly their original joint distribution. In particular the sign change is independent of the resulting centre. Call the chooser on this new centre with fresh coins. Use zero on a support mismatch.

Put $`Y=Q_0X`$. The two actual parameters in this call are
```math
Y+\delta(P\cdot X),\qquad Y+\delta(1+P\cdot X).
```
Guess $Y$ and the at most $h$ unknown early readings on $J$ at the **base centre**. These guesses are fixed throughout the challenge queries. For an inspected partial sum of raw answers in bit $i$, its base value toggles on moving from $Y$ to $`Y+\delta`$ precisely when the sum contains the unmarked slot and $`\delta_i=1`$. All other pre-power readings on $J$ stay fixed or are already determined by these parameters. After that point compute downstream positions directly. This works even if the ordinary parity contains every challenged prefix. Those prefixes are common within each pair.

Return the signed number
```math
 g(P)=W(Y)W(Y+\delta)\big(f_L(Y)-f_L(Y+\delta)\big)
```
on a matching support. For now include $G$ in this mathematical definition. On every tape with correct guesses,
```math
 (-1)^{P\cdot X}g(P)=W(z)W(z+\delta)(I-I_\delta).
```
The equality uses the swap, including when one weight vanishes. There is no factor from the number of directions. In particular a cut merely separating many possible pairs identically has zero correlation here.

Averaging also over uniform $P$ proves that at least a $`\rho/2`$ fraction of freezes have absolute correlation at least $`\rho/2`$, because the variable is bounded by one. Every such freeze has $G=1$ and that bit is independent of the query. Run the decoder on every sampled freeze, **dropping** $G$ and evaluating only the local tests in polynomial time. This agrees exactly with $g$ on the useful freezes. No large-fibre test is run. Try both orientations. The [Goldreich–Levin recovery step](the-price-of-improving-a-prescribed-public-advantage.md#recovering-the-old-word) applies to signs with this expectation, using a fair sign for zero. For example use nonempty subset sums of independent shifts, with their count between $`64(v+1)/\rho^2`$ and twice that number plus one. Guess the signs of the shifts and use a fresh tape on each call. For the right guess the corrected votes at each unit-vector translation are pairwise independent with mean in the correct direction of magnitude at least $`\rho/2`$. Variance and a union bound over all $v+1$ coordinates give success at least three quarters. Use $`O(1/\rho)`$ independent freezes with a sufficient constant. The $`2^{u+h}`$ guesses per freeze, shift-sign guesses, supports, clocked calls and verifications are all polynomial, since $h$ is fixed and $`R=p^3`$. Failed trials on other sources cannot certify an invalid word. Draw the private core once as in the [original reduction](both-halves-of-a-public-walk-after-the-reader-sees-the-clauses.md#the-cost-on-an-actual-two-word-input). A good draw with high probability suffices. Standard isolation and proper unique extensions then give one-sided randomized SAT search.

## From the sufficient constant to this comparison

Put $`\epsilon=\sqrt{k}/m`$ and $`\lambda=R^{-1}\sum_{y\in D}W(y)`$. On a draw with $`W(z)=1`$, the mean of the weighted score over directions is
```math
 \lambda I-R^{-1}\sum_{y\in D}W(y) f_L(y).
```
The same $\lambda$ works for **every** cut, including when the block depends on the chosen support. This equality of masses matters for a randomized chooser.

With failure probability $`o(\epsilon)`$ we may lose a common requirement, the estimate below or the lower bound $`\lambda\ge c_0`$ for a fixed $`c_0\gt0`$. Otherwise, simultaneously for the possible cuts,
```math
 R^{-1}\sum_{y\in D} W(y)f_L(y)\ \le\ \lambda/2+C_h\epsilon .
```
Indeed $D$ is injective in the parameters, realizes each field point equally often, and was fixed before all late data. Apply the [one average over the whole set](one-changed-sign-at-the-genuine-sat-address.md#average-once-before-using-the-high-list) with $`R=p^3`$. The low error $`k^6/\sqrt R`$ is $`o(\epsilon)`$. We require no occupancy test on the measurement rows. The high and low tail errors are $`o(\epsilon)`$ by the cited estimates, and so are the [other common failure probabilities](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair). The probability of any passing list having a zero endpoint is at most $`R2^{1-d}`$. The variance bound $`1/2^b`$ for the distinct fraction gives failure $`O(m^{-2})`$ at a fixed threshold below the mean. The probability that the centre passes is bounded below by a positive constant.

Consequently if the centre succeeds on every promised draw with probability at least $`1/2+B\epsilon`$, averaging over the chooser yields $`\Gamma(H)=\Omega(\epsilon)`$ when $`B\gt C_h/c_0`$ with a fixed positive margin. This comparison charges all discarded mass, with no division by an unknown conditional probability. The same argument gives constant gain from an algorithm that almost always finds the centre's two words and returns a differing coordinate. Under $`\mathrm{NP}=\mathrm{RP}`$ one-sided self-reduction with verification and a second search excluding the first word gives that algorithm. The threshold and this weaker neighbour comparison therefore lead to the same class question. The unproved step is a signed preference on the unknown source under unrestricted computation.

## What fails on the same physical cut

[Finite swap check](../experiments/crossing_one_old_sign_on_two_real_pairs.py), `c31e7e868`. Use the [six-variable old instance](one-conditional-loop-on-the-two-signed-words.md) with unique word 43, three blocks, five measured bits, five shares, and the small eight-coordinate array. The bank sizes are four, four and two. In the last bank the all-ones pattern has index XOR one. This needs a correction relative to the large construction. Reverse that bank's two labels and compensate its constant when computing the off setting.

With the base coefficients cancelling, all 96 individual edits work. For each of 128 affine challenge rows, change the first slot of the first measured bit and take direction one, in the first block. Counting the common case once gives 351 inputs. In each layout the program verified both assignments on all 5,118,751 proper signed clauses on 1,236,892 positions. Every neighbour flips exactly one sign relative to its own centre in a common numbering. Here the identities are checked by the compiler. It knows the sign map and the six-variable word. Only the next mask rule uses public signs alone.

* **Sensitivity without preference.** Use the supervisor's [weight parity control](../metrics/2026-12-17-rp-gap.md#0600-utc--changing-the-cut-can-leave-its-score-unchanged). Draw a uniform mask of weight parity equal to the parity of the number of negative occurrences. One sign change moves the entire output law to a disjoint support. Each word difference is nonzero and vanishes on a common old position. This makes its bit under either mask law exactly fair. Two distinct such differences have nonzero XOR vanishing at that position as well. Their readings with the same mask therefore disagree with probability one half. For the base centre there are 32 distinct lifted changes and 93 of 96 neighbours have another one. Thus the absolute discrepancy has expectation $`31/64`$ and the signed expectation is zero.
* **A sum that must move.** Take a diagonal position changing on both proposed addresses. Multiply it by the first raw answer after addition of its marker, complementing this common control if necessary to make the cut separate exactly when its reading agrees with a prediction. This is a two-position correction. The prefix is an aggregate gate that changes between the centre and the neighbour. For each proposed six-bit word $w$, predict with the challenge parity of $`(1,w)`$, accounting for the fixed base bit. The absolute difference is one on **every** trial. Averaging the signed difference over all challenges gives one at the actual word and zero at all 63 wrong guesses. Holding the prefix fixed across the edit instead would remove the discrepancy entirely.
* **A block that must be avoided.** Keep the diagonal position and multiply it by the complement of the first switch. Comparing to an edit **in that block** gives a false signed gain of one for every challenge row. The reserve rule forbids that pairing. With the second block used instead, the first switch stays off and this test has zero gain.

The [finite identities in Lean](../lean/CentreAndOneGenuineNeighbour.lean) separate the algebraic requirements. `reported` permits a different reparametrization of the public coefficients at each reported support. It checks the equality summed over the full parameter space without conditioning on the support having been chosen. `contrast` checks the shared eligible mass. In a clean export at `c31e7e868`, Lean 4.19.0 with Mathlib `c44e0c8ee` checked both via `lean --trust=0 -DwarningAsError=true CentreAndOneGenuineNeighbour.lean` on the Mathlib search path. The only dependencies reported by `#print axioms` were `propext`, `Classical.choice` and `Quot.sound`. The embedding, promised-family bounds, simulation of the physical cut and recovery cost are mathematical arguments.

## Attempt to force the wrong orientation by a hard table

Grant [ECCC TR26-250, revision 2, Theorem 3.3, p. 17](https://eccc.weizmann.ac.il/report/2026/250/revision/2/download/#page=17) for this test. For an arbitrary fixed integer $q$ their sparse language at length $r$ needs more than $`q r^q`$ circuit gates. Their ordering minimum uses the $`r^{2q}`$-bit hard table as part of the ordered string. One might try to select the challenges by the sparse input and use a successful response on genuine pairs to produce the hard bit.

There are two different size charges on this proposal.

1. With the minimum explicitly present on the old side, even writing down its table costs $`r^{2q}`$ bit positions. Neither a fixed-polynomial sampler on this arity nor the proposed challenges have a derived circuit budget below $`q r^q`$. Asking for the minimum as a solution also needs a way to enforce minimality, in addition to getting rid of that length.
2. With a **single fixed** $H$, solving arbitrarily many reprints can instead use $x$ as one common advice string. More generally let an index circuit of size $B$ output the compiler data, the choice of one of $T$ old sources and a request for a particular endpoint reading. Suppose each listed source has at most $v$ bits in its unique old word. Include all sign maps, block indices and challenge rows in the compiler data. Hardwire the $`Tv`$ old bits and select the requested word with $`O(Tv)`$ gates by multiplexing. If $n$ bounds the compiled positions and every gate in the generating layout is listed in evaluation order, a further $`O(n^2\log(n+1))`$ gates suffice to evaluate both words. Every bounded-fan-in wire reads two earlier positions at most, using a binary multiplexer with its position number. This includes the prescribed endpoint choice at each array site and the final signing. Even returning a good cut can use the first position of disagreement. Thus a bit obtained by a further $D$ gates on these words has cost at most
```math
 B+D+O(Tv+n^2\log(n+1)).
```
This estimate includes an index-dependent change of the measurement coefficients. In particular it covers the opposite challenge answers and polynomially many positions queried in parallel with the corresponding replication cost. For fixed $H$ even the entire orientation character $`P\mapsto P\cdot X`$ already has linear size in $v$.

Thus in a budget where this displayed estimate fits, a direct encoding of those hard bits by the underlying **required answers** already fails independently of the proposed reader. The argument is about a generator available to a purported small circuit, not about how a uniform reader could acquire its data. Promising inputs chosen using an outside hard table without paying to generate the inputs also do not yield that circuit. This leaves open the case of a small index generator switching among old instances whose solutions require a large total advice string. No nonuniform advice is allowed in the actual sampler.
