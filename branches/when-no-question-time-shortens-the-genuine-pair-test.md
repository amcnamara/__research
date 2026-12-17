# When no question time shortens the genuine pair test

December 17, 2026. BIAS, family 947, r1880.

**Changing the set of old words changes what early replies can buy.** Let $`M=\lfloor m/k^3\rfloor`$ with $`m=2^k`$. On a family of $`2^n`$ changes to the old literal signs, take $`b`$ bits from the old side, $`s`$ bits from the receiver and any interleaving, even after seeing the last random gate. Here $`1\le b\le n\le M`$. With the fixed base solution available as in the [timing test](the-time-of-the-first-answer-on-an-old-product.md#experiment-and-information), put
```math
                     d=\min\{n-b,\ (M-b-s)_+\}.
```
The exponential rate of the signed contrast is $`2^{-d/2}`$, within polynomial factors in $`m`$. Thus $`d=O(k)`$ is exactly the condition for an inverse polynomial in the split model. Even sending almost all $`n`$ bits first cannot change that criterion. For comparison, when $`n-b\gg k`$ the [selector products](the-time-of-the-first-answer-on-an-old-product.md#the-receiver-can-ask-for-exactly-the-missing-terms) allowed every early reply up to $`M-n`$ to remove one bit from the necessary total, up to padding and $`O(k)`$. The obstruction here is to using a short conversation on the genuine pair. A uniform algorithm with unrestricted access to the two parts need not have such a conversation.

## What changes in the signed input

Grant the [original generator and both scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) at $`c=1`$, including the distinctness factors on both draws. Fix any proper unique old formula with solution $`x_0`$. Choose a map $`F`$ from $`n`$ bits to $`M-n`$ bits, and flip literal signs in the old clauses alone by
```math
                         V(y)=(y,F(y)).
```
The uniform seed $`y`$ varies independently of the generator and layout. The solution becomes $`x_0+V(y)`$. There is no additional printed gate. We allow the map and the base solution to be known to both sides.

Use the same [old and receiver data](the-time-of-the-first-answer-on-an-old-product.md#experiment-and-information), including all copies and gates. In particular the receiver gets the whole exterior but may see the changing input only through the conversation. The sender gets $`y`$ and every fixed datum except the reserved measurements. Those consist of the constants and all $`M`$ coefficients in the first $`h+1`$ private summands of each of the $`26k`$ measured bits, where $`h`$ bounds the local correction. Fix all coins first except these and $`y`$. The receiver can see all the reserved draws. Speakers and termination are determined by the path. Charge all communication including decisions to stop. There is no other timing restriction. The receiver chooses the whole parity mask, correction support and truth table after the interaction. Include fallbacks.

For each fixed $`y`$, $`\Delta_y`$ is the genuine minus substituted sign mean for this same action rule, averaged over all original generator coins and tapes without conditioning on successful tests. Use the first common untouched summand index to substitute, as in the [earlier proof](the-time-of-the-first-answer-on-an-old-product.md#recover-the-variance-before-choosing-the-questions). For a suitable single $`F`$ the following holds simultaneously for **every** such conversation with arbitrary computation, even one designed for $`F`$. Write $`N=2^n`$, $`U=2^M`$.
```math
 \mathbb E_y|\Delta_y|
    \le 2^{O_h(k)}
       \left(\sqrt{2^{b+s}/U}+M^{3/2}\sqrt{2^b/N}\right).          \qquad (1)
```
There is no charge here for choosing a dense mask from all the array masks. The first term is what the elementary inner product rectangle bound gives on an input varying through all $`M`$ bits. The second term preserves the correct old answer threshold when the support occupies an exponentially small fraction of that cube. With $`d/k`$ unbounded the [sufficient margin](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) on every actual pair is impossible along a subsequence.

The reverse estimates below allow unlimited computation and common randomness. For each fixed $`F`$ they give a randomized rule at those budgets with
```math
             -\Delta_y\ \ge\ \Omega(2^{-d/2}\sqrt{k}/m)
                     \quad\text{for every }y.                    \qquad (2)
```
Both an upper test at any prescribed inverse polynomial precision and matching access to inverse polynomial gain have polynomial-size versions. The code used in the upper test can be sampled efficiently and the constructions in (2) then run in polynomial time at the cutoff, given the specified data. Knowledge of the base solution is a real premise for general old formulas.

## Sampling Walsh rows with prescribed first coordinates

For a real function $`f`$ on the $`M`$-bit row $`H`$ write
```math
 \widehat f(x)=\mathbb E_H f(H)(-1)^{H\cdot x},
 \qquad \|f\|_j=(\mathbb E_H|f(H)|^j)^{1/j}.
```
The sampling estimate needed is
```math
          \sum_y|\widehat f(V(y))|^2
             \le C\left(\frac{N}{U}\|f\|_2^2+M^3\|f\|_1^2\right)
                         \quad\text{for all } f .                 \qquad (3)
```
This is the form of [Haviv and Regev, v2, Theorem 4.1, equation (7)](https://arxiv.org/pdf/1507.01768v2#page=10) on a Walsh matrix at constant relative tolerance. Their sampling uses independent uniform indices with replacement. We require one index for every initial string and want limited independence for a prescribed precision. The following direct argument proves what we need.

Choose each $`F(y)`$ independently and uniformly. For the limited version take an integer $`1\le J\le M`$, and use only levels $`\lambda=2^{-j}`$ for $`0\le j\le J`$. Normalize $`\|f\|_1=1`$, omitting the zero function. Sample
$`L=\lceil C_0 M/\lambda^2\rceil`$ independent rows with probabilities $`|f(H)|/U`$, retaining their signs. The signed empirical Walsh average approximates $`\widehat f`$ within $`\lambda/8`$ simultaneously at all $`U`$ points for at least one such list. This follows from the bounded-sum tail and a union bound for large absolute $`C_0`$. Thus the level set at absolute value at least $`\lambda`$ is covered by a set $`A`$ at empirical threshold $`3\lambda/4`$, contained in the true level at $`\lambda/2`$. There are at most $`2^{(M+1)L}`$ possible covering sets before choosing $`F`$.

For each fixed covering set let $`Z`$ count the sampled points $`V(y)`$ it contains. Its mean is $`\mu=N|A|/U`$, since the slices by the initial string partition the ambient cube. Put $`t=4(M+1)L`$. If $`N\ge t`$ and the values of $`F`$ are independent through $`t`$ distinct inputs, the expected falling factorial of order $`t`$ of $`Z`$ is at most $`\mu^t`$. At $`Z\ge4\mu+2t`$ the falling factorial is at least $`(4\mu+t)^t`$. The tail is at most $`4^{-t}`$. If $`N\lt t`$, use the trivial bound $`Z\le N`$. A union over the lists and levels suffices to impose all these bounds simultaneously, with failure $`2^{-\Omega(M^2)}`$.

Sum the resulting estimates with weights $`4\lambda^2`$ over the dyadic levels. A value belonging to the level at $`\lambda/2`$ costs at most a constant times its square after geometric summation, and $`t\lambda^2=O(M^2)`$ per level. Parseval gives (3) restricted to sampled values of magnitude at least $`2^{-J}\|f\|_1`$. For $`J=M`$ the discarded squared sum is at most $`N 2^{-2M}\|f\|_1^2`$, which gives (3) in full. The full estimate also applies to complex functions by splitting real and imaginary parts. The same bound summed over the coordinates of a finite Hilbert-valued $`f`$ uses the triangle inequality on the vector of expected absolute coordinates to bound its norm by the expected norm.

For $`J=O(k)`$ one can sample $`F`$ with polynomial seed length and evaluation time by taking the largest required independence order, capped at $`N`$, and evaluating a random polynomial of one lower degree at the distinct binary inputs embedded in a field. Use a binary extension of degree the next power of two at least $`M`$, projecting its output to $`M-n`$ bits. Interpolation gives independence. This is a simultaneous assertion for all $`f`$ on a successful draw, and does not require a procedure to test which draws succeeded.

## A question may arrive after any earlier answer

Use the [single character reduction](the-time-of-the-first-answer-on-an-old-product.md#recover-the-variance-before-choosing-the-questions). Multiply by the sign of $`\Delta_y`$ fixed before all draws. Assign each reported correction to the first untouched private index. For each index vary only the reserved draws at that index, after freezing everything else. At a fixed proposed address $`t`$ and fixed correction support and truth table the two tapped lists are determined by the seed and frozen data. The pure parity contributes just its sign on the changing array at $`t`$. Include the distinctness indicator at the proposal. In the Fourier expansion of the actual address indicator minus the fresh probability, a nonzero frequency yields one uniform row $`H`$ and factor $`(-1)^{H\cdot V(y)}`$. Put all fixed seed signs in $`c_y`$ of magnitude at most one. The common phase including the old base shift can be placed on the receiver side. Sum this estimate over the $`2^{O_h(k)}`$ tests. There is no conditioning on an actual support, response, or promise.

For a given test let $`i`$ range over terminal transcripts. By fixing the path, a transcript holds exactly on a rectangle of seeds $`C_i`$ and exterior draws $`D_i`$. Let $`m_i=|C_i|`$ and $`p_i=\Pr(D_i)`$. Terminal rectangles partition the product and fixing the exterior leaves at most $`2^b`$ transcripts. Hence
```math
        \sum_i m_i p_i=N,\qquad \sum_i p_i\le2^b,
                         \qquad \#\{i\}\le 2^{b+s}.                  \qquad (4)
```
At each transcript take the receiver sign, times the indicator that its action belongs to this test, times the indicator of $`D_i`$ and the common phase. Average conditional on $`H`$, calling the resulting function $`f_i(H)`$. Then $`\|f_i\|_2^2\le p_i`$ and $`\|f_i\|_1\le p_i`$. This conditional averaging is done on the whole exterior law. The probability $`p_i`$ is **not** a conditional probability given a row.

The absolute unnormalized contribution of this transcript is bounded by
```math
 \left|\sum_{y\in C_i}c_y\widehat f_i(V(y))\right|
 \le C'\left(
       \sqrt{N/U}\sqrt{m_i p_i}+M^{3/2}\sqrt{m_i}\,p_i
        \right)+2^{-J}m_i p_i .                                     \qquad (5)
```
Use Cauchy–Schwarz and (3) for the retained coefficients. For the truncated ones use their pointwise bound, giving the final term. Omit this term with full (3). The two essential sums are
```math
     \sum_i\sqrt{m_i p_i}\le\sqrt{2^{b+s}N},
       \qquad
     \sum_i\sqrt{m_i}\,p_i\le\sqrt{N\,2^b}.
```
Both follow from (4) by Cauchy–Schwarz. Divide by $`N`$ to obtain (1). With limited independence add $`2^{O_h(k)-J}`$, as small as any fixed inverse polynomial by choice of $`J=O_h(k)`$ with the multiplier also depending on the desired precision. Truncating only **after** summing squared errors over all $`N`$ seeds could waste a factor exponential in $`b`$. The [Lean lemma](../lean/ChargingAWholeConversationToOneWalshRow.lean) `WalshConversation.account` checks the combination of (4) and (5) including the small terms.

### A final state instead of some replies

With full (3) allow any classical conversation as above, followed by one final state of $`q`$ qubits from the sender. At that stage permit a fresh shared pure state of rank $`K`$ chosen by the public transcript, independent of the inputs given that transcript and the shared data. Take $`b=b_0+q+\min(q,\log_2 K)`$ in (1), with $`b_0`$ actual old bits in the preceding classical conversation. There is no free nonlinear processing of exact probabilities.

Indeed put $`B=2^q`$. At a fixed transcript a seed gives a density matrix $`\rho_y`$ on the sent registers and the receiver's share, whose marginal on that share is a fixed $`\sigma`$. Delaying the receiver operations gives this representation. There is a positive $`W`$ on its support with
```math
               \rho_y\preceq W,\qquad
               \mathrm{tr}(W)\le B\min(B,K).
```
Use the identity for $`K\le B`$. Otherwise take $`B I_B\otimes\sigma`$, by Cauchy–Schwarz across the $`B`$ blocks of a positive quadratic form. Each diagonal block is dominated by the sum $`\sigma`$. Thus $`\|\rho_y W^{-1/2}\|_F\le1`$ since $`\rho_y W^{-1}\rho_y\preceq\rho_y`$. The signed measurement at a fixed exterior is a contraction $`E`$, zero off $`D_i`$. Use (3) in Frobenius space on the conditional average of $`E W^{1/2}`$. Pointwise its pre-average norm is at most $`\sqrt{\mathrm{tr}(W)}`$ on $`D_i`$. Pair with $`\rho_y W^{-1/2}`$ by trace to recover the same contribution. Consequently (5) costs at most $`\sqrt{B\min(B,K)}`$ times as much, giving the claimed bit count. This allows a quantum final answer on live classical rectangles. The [earlier interactive model](when-the-next-question-depends-on-an-earlier-measurement.md#two-normalizations) also lets an earlier measurement influence later communication. The rectangle proof here does not price that use of entanglement.

## Two ways to attain the exponents

Let $`H`$ denote the full linear part of the first measured root bit, summing all its raw chains. We first predict $`(-1)^{H\cdot V(y)}`$, with errors independent of the common random constant in the measured bit. The receiver inserts the base and the constant at the end. Conditional on $`y`$, the whole true address is uniform and independent of the error, by the independent measurement constants. The error is also independent of all subsequent label draws.

If the prediction has correlation $`\beta_y`$ with the desired sign, use the [tested choice of a half of the roots](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#one-question-attains-the-root-term) for the predicted bit, ignoring all other early data. Use fresh coins for the bin law. At zero correlation the joint law of the predicted bit and true address is exactly the product with a fair bit, so the contrast is **exactly zero**. At perfect correlation the genuine root is always in the bin and the substituted root is there with probability $`1/2`$. The same public difference in separation has sign reversed and doubled in the signed measure. With the supplied layout and a fixed late rule even on failed checks, linearity gives
```math
       -\Delta_y=\beta_y\left(p_*\gamma+O(m^{-3})\right),
      \qquad \gamma=\Theta(\sqrt k/m),\qquad p_*=\Omega(1).           \qquad (6)
```
This multiplies the entire error by the correlation even for exponentially small correlations. No conditioning on distinct hits has occurred.

**The total bit budget.** Keep $`b-1`$ positions of $`V(y)`$ to send in the clear. Ask for the coefficients of $`H`$ on the others, leaving $`e=(M-b+1-s)_+`$ coefficients unknown. These are the first questions and one final old bit remains. Let $`v,l`$ be the omitted input bits and their coefficients. Use a public uniform shift $`t`$ on those $`e`$ bits. For a binary string $`u`$, write $`B(u)`$ for the binary sum of products of consecutive disjoint pairs, leaving any last unpaired bit unused. In the last reply send the known contribution of the asked positions plus $`B(v+t)`$. Add $`l\cdot t+B(l)`$ on the receiver side along with the clear contribution. The error sign has mean
```math
   \mathbb E_{t,l}(-1)^{B(v+t)+B(l)+l\cdot(v+t)}
          = 2^{-\lceil e/2\rceil}.
```
Each full pair has mean $`1/2`$ by summing first over the translated pair. A leftover bit also gives $`1/2`$. This uses ordinary quadratic bent signs and polynomial work.

**The old answer budget.** Put $`T=N/2^b`$. Randomly partition the seeds into equal cells of size $`T`$ and report the cell. This part may use unbounded computation. At each $`H`$ let $`\theta_y=(-1)^{H\cdot V(y)}`$ with mean $`\mu`$ over the seeds. By orthogonality $`\mathbb E_H\mu^2=1/N`$. For $`|\mu|\le1/2`$ take the centered sum $`S`$ of $`\theta-\mu`$ in the reported cell. With $`C`$ a uniform $`T`$-subset, let $`S_C`$ denote the same sum. Predict a random sign with mean
```math
           \frac12\left(\mathrm{sgn}(S)-\mathbb E_C\mathrm{sgn}(S_C)\right),
```
taking zero at ties. Otherwise predict fairly. An independent random cell and a fair mixing coin suffice for the centering.

For the cell containing a fixed seed, the expected prediction depends only on its sign. As a function of this sign it is centered when averaged over the population. Its mean at that seed is thus
```math
                 \frac{\mathbb E_C |S_C|}{2T(1-\mu^2)}
                      (\theta_y-\mu).
```
Indeed the covariance with the sign of a random member of a random cell is $`\mathbb E_C |S_C|/(2T)`$ by summing inside the cell. The second moment of $`S_C`$ is $`T(1-\mu^2)(N-T)/(N-1)`$ by sampling without replacement. The fourth moment is $`O(T^2)`$ by exposing the sample in order. The conditional expectations of its final sum have martingale differences bounded by two, since a change of one draw changes the expectation of the remaining total in the opposite direction by at most that change. The bounded difference tail integrated against the cubic weight gives the claim. As $`T\le N/2`$, interpolation gives $`\mathbb E_C|S_C|=\Omega(\sqrt T)`$. Thus the correlation for each seed is $`\Omega(T^{-1/2})`$ after averaging $`H`$ for $`N\ge8`$. For smaller $`N`$, guessing a seed uniformly gives correlation $`1/N`$ at each true seed by orthogonality. The better of these budget constructions proves (2).

There is an efficient version for $`T`$ polynomial in $`m`$ and large $`b`$. Write the seed as a stratum among $`T`$ strata and a $`b`$-bit label. Translate the labels in each stratum independently by a uniform public string and send the translated label. Use majority with fair ties over its $`T`$ completions. Given the true seed and label, the other completions are independent, uniform in their respective strata. The mean sign in each stratum has second moment $`2^{-b}`$ over $`H`$. Thus replacing those signs by independent fair ones costs at most $`T 2^{-b/2}`$ in expected correlation by coupling one at a time. In the fair calculation correlation with the retained sign is $`\mathbb E|\sum_{i=1}^T\epsilon_i|/T=\Omega(T^{-1/2})`$, by symmetry and the second and fourth moments of independent fair signs. For $`b\ge3\log_2 T`$ plus a sufficiently large constant this achieves the same order. For smaller $`b`$ at polynomial $`T`$, $`N`$ is polynomial and the full random partition calculation can be used. Uniform subsets can be drawn with a polynomial cutoff, using a fair fallback on exhausting prespecified rejection trials with failure probability less than $`N^{-3}`$ or smaller. These computations require evaluation of $`F`$ and access to the original base solution.

## A signed check

The [comparison on the actual layout](../experiments/two_messages_on_a_sampled_signed_cube.py) keeps the [same base, gates and diagonal test](the-time-of-the-first-answer-on-an-old-product.md#signed-checks-and-comparisons) and uses a sampled three-bit suffix on all six-bit seeds, $`64`$ changes in nine old positions. Cross them with all $`1{,}024`$ changes of nine coefficients and a constant in one raw chain. Both endpoints in the generated layout of $`1{,}236{,}892`$ names and $`5{,}118{,}749`$ signed clauses are checked through the packed evaluations. The finite mask gives separation $`1`$ at first bit zero and $`0`$ at one, with fair fallback for a prediction of one. With four answer bits the first construction gives

| Question bits | Genuine separation at each seed | Fresh separation |
|---|---|---|
| 0 | $`17/32`$ | $`1/2`$ |
| 3 | $`9/16`$ | $`1/2`$ |
| 4 | $`5/8`$ | $`1/2`$ |
| 6 | $`3/4`$ | $`1/2`$ |

The four-stratum majority, still using four answer bits and no questions, gives genuine separation between $`77783/131072`$ and $`38901/65536`$, inclusive, against $`1/2`$ on the same substituted addresses. Independent confirmation uses the expansion of the four-bit fair-tie majority in signs. The four linear terms have coefficient $`3/8`$, the four triple terms $`-1/8`$. For each retained seed the triple of three other strata can still sum to its changed word. The program counts this event, which is why pairwise orthogonality alone would overstate this vote. This finite check tests the constructions, without certifying asymptotic sampling properties of a particular small table.

I grant the [independent old flips](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#two-budgets-and-a-choice-of-masks) and the [protocol library bound](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md#all-cells-of-a-fixed-partition). The first uses the full old cube. The second relies on many available powers per seed bit. A recent [linear hashing potential, v1, (1)](https://arxiv.org/pdf/2610.34750v1#page=3) controls average loads, whereas the Walsh sample in (3) must handle arbitrary signed functions selected after the sample. The separate charges in (4) and the comparison with (2) are needed in addition to the sampling step. No independent priority judgment. This is a restricted access comparison. In particular a scanner of the old signs and a direct solver on the reduced base need not pay for a transcript at all.

```sh
python3 -B experiments/two_messages_on_a_sampled_signed_cube.py
export LEAN_PATH=$(printf '%s:' "$PWD"/../math/.lake/packages/*/.lake/build/lib/lean)
~/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean --trust=0 -DwarningAsError=true lean/ChargingAWholeConversationToOneWalshRow.lean
```

The combination lemma uses only `propext`, `Classical.choice` and `Quot.sound`. Sampling, the sign transfer and the two algorithms are written arguments.
