# Which early answers buy an extra advantage on the genuine word?

December 17, 2026. BIAS, family 947, r1880.

**Timing at the sufficient scale.** At $`c=1`$ the known and sufficient advantages on the genuine pair differ in the multiplier of $`\sqrt{k}/m`$. On a sampled family of changes to any uniquely satisfiable old formula I get the following price. Count $`b`$ old answer bits. Let the receiver ask $`s`$ bits of questions, using everything on the exterior including the last random gates, before more than $`a`$ old bits have been answered. Let $`u`$ be the logarithm of the available number of cuts. The largest signed difference from the substituted score has order
```math
                  \sqrt{\frac{u}{2^{n-b}}+\frac{s}{2^{n-a}}}.          \qquad (1)
```
Here $`n`$ is the number of independent bits choosing the old changes. The upper bound averages absolute differences over those changes. The two constructions give the order in the useful direction at **every** fixed change after averaging the original draws. All masks and all corrections on a fixed number $`h`$ of physical sites are included at $`u=3k^4`$.

For example put $`M=\lfloor m/k^3\rfloor`$, $`m=2^k`$, $`n=s=\lfloor M/4\rfloor`$, $`n-b=\lceil 2k+3\log_2 k\rceil`$. Even with arbitrarily much computation the upper bound is $`O_h(\sqrt{k}/m)`$ if
```math
                        b-a\ge\log_2(s/k^4).
```
A growing multiplier is attainable in polynomial time on the known control if $`\log_2(s/k^4)-(b-a)\to+\infty`$. The answer and question budgets can be identical in the two cases. A public algorithm that scans the old clauses without respecting the communication bound is outside the argument. The operation required on arbitrary old formulas is still missing.

## Inputs, order and restrictions

Use [the two unconditional scores](the-price-of-improving-a-prescribed-public-advantage.md#the-two-scores) with the distinctness factor, the same fixed layout, and the same [systematic changes](when-no-question-time-shortens-the-genuine-pair-test.md#what-changes-in-the-signed-input). For a fixed proper old formula on $`M`$ bits with unique solution $`x_0`$, change old literal polarities by
```math
                     V(y)=(y,F(y)),\qquad y\in\mathbb F_2^n.
```
The solution becomes $`x_0+V(y)`$. No new clause is added. A choice of $`F`$ will work against every conversation. Use fixed $`0\lt\epsilon\lt1`$, and integer budgets with
```math
\begin{aligned}
    &n+s\le(1-\epsilon)M,\qquad
      0\le a\lt b,\quad 2k\le n-b\le3k,\\[0pt]
    &2048k\le u\le3k^4 .
\end{aligned}
```
Take $`k`$ sufficiently large in terms of the fixed constants. The restriction $`a\lt b`$ leaves at least one old bit that can answer the last question.

1. Grant both parties the layout, base solution, $`F`$, random tapes, and all randomness except $`y`$ and the first $`h+1`$ private summands of each of the $`26k`$ early measurements. Reserve the constants and all $`M`$ coefficients in those summands. The old side sees $`y`$. The receiver sees **all** exterior data including the reserved draws. These are restrictions on the dependence of a reader on its input. The base solution would have to be found for a general implementation.
2. The parties can use any binary conversation with the next speaker and termination specified by the transcript. Pad to $`s`$ questions and $`a`$ old replies in any interleaving, followed by $`b-a`$ further old bits. Charge all control choices. The receiver then returns a parity with correction support and table. Count decisions on failed draws too.
3. Price all actions by their masks on the changing array and their whole corrections. Common linear terms cancel. For the narrower menu assertion, fix a common list of at most $`2^u`$ actions independently of $`F,y`$ and the reserved draws. It may use frozen data and shared coins. The same list is available at every transcript, including fallback. The list rule is fixed before sampling $`F`$. The **choice** from it can use the full draw and transcript. For the unrestricted list the number of array bits is less than $`2k^4+O(k^2)`$ and corrections cost $`O_h(k)`$ bits.

Let $`\Delta_y`$ be the genuine minus substituted sign mean for this same reader on this fixed old input. As in the [earlier reservation](the-time-of-the-first-answer-on-an-old-product.md#recover-the-variance-before-choosing-the-questions), assign a correction to the first common summand number among the $`h+1`$ whose private chains, answers and copies it misses. For the substituted score replace those summand answers by fair bits and recompute the dependent readings. Use the actual reader output on the same print. Average before taking the absolute value.

For a prescribed list rule and base, with high probability over $`F`$, **every** conversation obeys
```math
 \mathbb E_y|\Delta_y|
       \le C_{\epsilon,h}\sqrt{(u\,2^b+s\,2^a)/2^n}.                  \qquad (2)
```
This includes any strategy chosen after learning $`F`$. For the lower bound there are list rules fixed before $`F`$ and communicating procedures attaining
```math
            -\Delta_y\ge c_{\epsilon,h}\sqrt{(u\,2^b+s\,2^a)/2^n}
```
on each input. They also attain this order for the negative of the genuine mean. The [uniform bound on the substituted sign](the-scale-of-one-corrected-cut-on-the-printed-power-addresses.md#transfer-to-the-actual-pair) gives a corresponding upper estimate on the average negative genuine mean with an added $`O_h(\sqrt{k}/m)`$. These statements do not assert a pointwise guarantee over individual generator draws.

The [earlier protocol bound](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md) uses power changes, offers a library and prices all questions as if available just before the last bit. It requires room for many independent points. The [Walsh estimate](when-no-question-time-shortens-the-genuine-pair-test.md#sampling-walsh-rows-with-prescribed-first-coordinates) can lose polynomial factors at the very scale in (1). The next step is to sample **conditional draws on an actual receiver event**. Testing one address character at a time is too expensive here.

## One receiver event

Fix one reservation number. Freeze all other data, including the other summands, except $`F,y`$. Write $`Q`$ for the matrix of remaining uniform coefficients and constants. Work initially on **all** old change vectors $`x\in\mathbb F_2^M`$, even those outside the eventual sample. For fixed action $`j`$ assigned to this reservation, let $`f_j(x,Q)`$ be half the difference of its eligible sign at the actual address and its eligible sign averaged over the substituted address. Use zero for other actions. These functions have modulus at most one. For each fixed $`j`$ they are centered over $`Q`$ and pairwise uncorrelated at different $`x`$. In fact the actual addresses are pairwise independent since the two distinct vectors $`(1,x_0+x)`$ are linearly independent for two distinct changes. At any proposed address solve for the reserved answers. The [private-chain rule](cancelling-the-private-prefixes-on-an-xor-of-majorities.md#from-reported-bits-to-the-paired-calculation) then makes the tapped values and the array change independent of $`Q`$ at each fixed $`x`$. The same action's substituted sign mean is the average over these proposals. This argument uses the actual values of all old and helper bits. In particular the function of the proposal can be different at every $`x`$.

Take **any** receiver event $`D`$ of probability at least $`2^{-s-8k}`$ on this matrix and let $`\nu`$ be the conditional law. The following fact is uniform in the sense that its failure bound is the same for every *fixed* $`D`$. We handle choice of $`D`$ after the sample of old words in a later step.

For a dyadic accuracy $`v`$ between $`m^{-4}`$ and one take $`L=\lceil C_\epsilon M/v^2\rceil`$ independent draws $`Q_1,\ldots,Q_L`$ from $`\nu`$. Put
```math
           K=\lceil 2^{s+\epsilon M/3}\rceil.
```
With probability at least $`3/4`$, for **every** action sequence $`j_1,\ldots,j_L`$, the list of words satisfying
```math
              \left|\frac1L\sum_{i=1}^L f_{j_i}(x,Q_i)\right|
                        \ge v/2                                      \qquad (3)
```
has size less than $`2K`$. In particular a different action may be selected after seeing every draw.

### Proof by sampling the words a second time

For any set $`B`$ of at least $`K`$ words write $`G_B(Q)`$ for the maximum over $`j`$ of the absolute mean of $`f_j(x,Q)`$ on $`B`$. Pairwise uncorrelated centered variables give, for $`v/64\le t\le1`$,
```math
                 \Pr_\nu[G_B\ge t/4]
                    \le\frac{16\,2^{s+8k+u}}{K t^2}
                    \le 2^{-\epsilon M/4}.                          \qquad (4)
```
The first estimate integrates over the **unconditional** law first. Correlations need not vanish given $`D`$.

We need a statement simultaneous in $`B`$ for the empirical frequencies. At a dyadic $`t`$ fix a potential sample $`Q_1,\ldots,Q_L`$. If a set $`B`$ has many hits at $`G_B\ge t`$, there is a sequence $`B'`$ of $`R=\lceil C M/t^2\rceil`$ words, allowing repetitions, with both properties
```math
\begin{aligned}
 G_{B'}(Q_i)&\ge t/2 &&\text{at every such hit},\\[0pt]
 \Pr_\nu[G_{B'}\ge t/2]&\le 2^{-\epsilon M/8}.
\end{aligned}
```
Indeed choose the words independently and uniformly from $`B`$. For each fixed $`Q`$, the probability of an error above $`t/4`$ in any action mean is at most $`2^{u+1}\exp(-Rt^2/32)`$ by the bounded-sum inequality. For large enough $`C`$ this is below $`2^{-2M}`$. Use a union bound on the $`L`$ draws and Markov on the error probability for an independent conditional draw. Together with (4) this gives both properties. No uniform approximation of all possible matrices by a single sequence has been assumed.

There are at most $`2^{MR}`$ possible sequences $`B'`$. For each with the second property the probability that at least $`q=\lceil C'_\epsilon M/t^2\rceil`$ sample entries satisfy the first threshold $`t/2`$ is bounded by
```math
             \binom Lq 2^{-q\epsilon M/8}.
```
Use zero if $`q\gt L`$. Since $`\log_2 L=O_\epsilon(k)`$ and $`MR=O(M^2/t^2)`$, a sufficiently large $`C'_\epsilon`$ makes the union over sequences and levels cost less than $`1/4`$. Choose this constant first and the multiplier in $`L`$ last. Thus simultaneously for all $`B`$ of size at least $`K`$,
```math
  \frac1L\sum_i G_B(Q_i)
       \le v/64+\frac{2}{L}\sum_{t=v/64,\,v/32,\,\ldots,\,1}
                   t\lceil C'_\epsilon M/t^2\rceil
       \lt v/2 .
```
The sum is $`O_\epsilon(M/v)`$. If (3) had at least $`2K`$ words, some $`K`$ would have the same orientation. Averaging on these words would contradict the last inequality. This proves the sampling fact.

## Paying for the presence of the event, even after seeing the old sample

Draw $`F(y)`$ uniformly on $`M-n`$ bits, independently through a polynomial number of distinct $`y`$ specified below. Let $`N=2^n`$. Call a sampled list of $`L`$ matrices good if the conclusion of (3) holds. This property uses the entire cube and is independent of $`F`$.

We claim that except with exponentially small probability over $`F`$, the following holds for every eligible $`D`$ and all choices of at most
```math
                  J_0=\left\lceil(s+8k)/u\right\rceil
```
response functions $`j(Q)`$ with values in the action list. The number of seeds satisfying
```math
              \max_{j(\cdot)}\left|\mathbb E_\nu
                      f_{j(Q)}(V(y),Q)\right|\ge v                   \qquad (5)
```
for this collection is at most $`B_v=\lceil C''_\epsilon(s+8k+u)/v^2\rceil`$.

First fix a **good** list of $`L`$ matrices. Choose at most $`J_0`$ sequences of actions of length $`L`$, padding by repetition. The union $`A`$ of their lists in (3) has at most $`2K J_0`$ words. The expected number of $`V(y)`$ in $`A`$ is
```math
                         2^{n-M}|A|\le 2^{-\epsilon M/2}.
```
This uses $`n+s\le(1-\epsilon)M`$ and the fact that each first string is used exactly once. The probability of at least $`B_v`$ hits is at most $`2^{-B_v\epsilon M/2}`$ by expanding the falling factorial, provided the suffixes are independent through $`B_v`$ distinct seeds. If $`B_v\gt N`$ no failure is possible. Union over the action sequences costs at most $`2^{uLJ_0}`$. Make $`C''_\epsilon`$ large enough that
```math
       2^{uLJ_0-B_v\epsilon M/2}
                   \le 2^{-2(s+8k)L-\epsilon M}.                    \qquad (6)
```
This compares $`uJ_0\le s+8k+u`$ and $`L=O_\epsilon(M/v^2)`$. Taking the largest required independence order over these levels, capped at $`N`$, costs polynomially many random bits using [polynomial evaluation and projection](when-no-question-time-shortens-the-genuine-pair-test.md#sampling-walsh-rows-with-prescribed-first-coordinates).

Now suppose the claim about (5) fails for the chosen $`F`$. Take a witnessing event and functions. For $`L`$ independent **conditional** draws, with probability at least $`3/4`$ the empirical averages approximate all the selected function means on all $`N`$ seeds within $`v/2`$. This follows by the bounded-sum inequality and a union over $`NJ_0`$, increasing the constant of $`L`$ if needed before fixing $`C''_\epsilon`$. With probability at least $`1/2`$ the list is also good. Thus more than $`B_v`$ hits of (3) occur for some choice of $`J_0`$ sequences. With **unconditional** independent draws, the same witness therefore occurs on a good list with probability at least
```math
                        2^{-(s+8k)L-1}.
```
This charges the chance that all draws belong to $`D`$. On the other hand the joint probability over independent $`F`$ and unconditional draws is bounded above by (6), by integrating first over $`F`$ for each fixed good list. Division proves the claim, with room to union over the $`O(k)`$ levels. No union over the descriptions of $`D`$ is needed. Even choosing a different event for each $`F`$ is covered. A direct count of descriptions of the matrices would incorrectly spend a term of order $`kM`$ instead of $`s+8k`$.

The argument was at fixed frozen data independent of $`F`$. Integrate the failure probability over those data and over the fixed number of reservation indices. By Markov, except with probability $`2^{-\Omega_\epsilon(M)}`$ over $`F`$, the failure measure over frozen data is $`2^{-\Omega_\epsilon(M)}`$. Fix such an $`F`$. No sender, conversation or receiver rule needs to be fixed in this averaging.

## All the questions on one print

Stop the conversation after all questions and the first $`a`$ old answers. At each such history $`i`$, the inputs consistent with it form a rectangle of seeds $`P_i`$ and receiver event $`D_i`$. Write $`p_i=\Pr(D_i)`$. Padding gives
```math
              \sum_i p_i |P_i|=N,\qquad
              \sum_i p_i\le 2^a,\qquad
              \sum_i |P_i|\le N 2^s.                                \qquad (7)
```
Indeed fixing one side leaves at most the indicated number of strings from the other. The remaining old answers split $`P_i`$ into at most $`J=2^{b-a}`$ cells independently of the matrix within $`D_i`$. For each cell the receiver response can be an arbitrary function of $`Q`$. It must be a single such function across that cell.

The histories with $`p_i\lt2^{-s-8k}`$ cost at most $`2^{-8k}`$ after averaging, by (7). At every other history, write $`w_y`$ for the absolute conditional mean of the chosen $`f`$ at each seed of $`P_i`$. Group the at most $`J`$ response functions into sets of at most $`J_0`$. Applying (5) to each group gives
```math
      |\{y\in P_i:w_y\ge v\}|
        \le \min\left\{|P_i|,\ C_\epsilon
                            \frac{s+8k+Ju}{v^2}\right\}.
```
Indeed $`\lceil J/J_0\rceil(s+8k+u)=O(s+8k+Ju)`$. Summing the dyadic tail, splitting where the two bounds meet, yields
```math
      \sum_{y\in P_i} w_y
          \le m^{-4}|P_i|+
               O_\epsilon\left(\sqrt{|P_i|(s+8k+Ju)}\right).
```
Multiply by $`p_i`$, sum over histories and apply Cauchy–Schwarz to $`\sum_i\sqrt{p_i|P_i|}\sqrt{p_i}`$. The price after division by $`N`$ is
```math
      m^{-4}+2^{-8k}+O_\epsilon\left(
                 \sqrt{(s+8k+2^{b-a}u)\,2^a/N}\right).
```
This bound takes absolute values after averaging **within** each receiver event, which also bounds the desired mean absolute contrast. Add the exceptional frozen draws, multiply by two, and sum over the $`h+1`$ reservations. Since $`n-b\le3k`$ and $`u\ge2048k`$ the first terms are absorbed in (2).

The [Lean checks](../lean/CountingTheFinalListsAfterSamplingQuestions.lean) `SampledQuestions.few` and `SampledQuestions.prices` verify the one-orientation large set implication and the final weighted history inequality. Neither the sampling argument nor its application to the physical print has been formalized.

## Which part is attainable

For the $`u`$ term use [the alternating mask construction](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#spending-the-larger-mask-list) with [the checks for a dependent list of words](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md#the-mask-term-on-these-same-pins). Reveal the first $`b`$ seed bits, ignoring the questions. There are $`T=2^{n-b}`$ completions. The random palette is chosen independently of the changes. For clarity, the inputs needed by that comparison are as follows.

* Each two completions give independent uniform addresses by the two distinct old words with the constant coordinate. The probability of any full collision is at most $`T^2 2^{-26k}`$. The variance of the live fraction is $`O(T^{-1}+2^{-2k})`$ by conditioning on the two roots being distinct. With high probability the live count exceeds $`T/100`$.
* The high list test still gives at least $`k/2`$ singleton hits at every root with high probability. Condition on the distinct measured points before using the low coefficients. The subspace tail there uses only $`k^4`$ distinct evaluations at a time and the availability of these singletons. Thus the same exceptions bound holds even though all the words come from one sampled graph.
* The [covariance and capped draw](one-parity-for-every-live-completion-of-the-partial-store.md#sampling-on-the-same-list) at moment $`j=\lfloor c_0\min(u,k^4)\rfloor`$ and $`2^{40j+24k}`$ draws uses the independent initial evaluations through $`4j+2`$ points. For sufficiently small fixed $`c_0`$ the masks and fair fallback fit the list. The normalized variance $`2e^{4j}2^{-40j-24k}+2^{-\Omega(k^2)}`$ remains negligible after multiplication by $`O(T^2/j)`$. Thus every live coefficient gets the order $`\sqrt{u/T}`$ on successful tests. Each fixed seed is live with probability bounded below, the checks are simultaneous, and the substituted negative contribution is negligible by the uniform estimate for the nonsingular masks in that comparison. Failed checks use an independent fair mask. The work here can be exponential in $`u`$, and is polynomial in $`m`$ for $`u=O(k)`$.

Use the question construction when $`s\,2^a\ge u\,2^b`$. Reveal $`a`$ seed bits and split the remaining possibilities into $`2^{\lfloor\log_2 s\rfloor}`$ blocks of equal size
```math
                T_0=2^{n-a-\lfloor\log_2 s\rfloor}.
```
There are at most $`s`$ blocks and $`T_0\le 2T/u`$. This case has $`s\ge1`$. Since $`s\le M`$ and $`n-b\ge2k`$, the block count fits. For each candidate compute $`D_i`$, the eligible sign at the parity of the array implementing the nonsingular quadratic $`\sum_j A_{2j-1}A_{2j}`$ on the initial latent letters. Send one bit per block to the old side. Return just the bit for the true block. On a one use this parity, else use the independent fair diagonal. Both choices can be included in the same initial palette. This is [the earlier block test](how-many-old-answers-outlast-a-choice-of-the-entire-protocol.md#what-the-question-buys) with a different vote. We need a guarantee at each seed without any transitive symmetry of the changes.

For the sum $`S`$ in a block, use probability
```math
  \frac{1-\sin(\theta S)}{2},\qquad
  \ell=\lceil4\sqrt{T_0}\rceil,\qquad
  e^{i\theta}=\frac{\ell+i}{\ell-i}.
```
The sine is the imaginary part of a rational complex power at an integer exponent. Exact evaluation and rounding to error $`m^{-6}`$ cost polynomial time in $`m`$. So does enumerating all $`sT_0`$ possibilities when $`F`$ has the sampled polynomial description.

Condition on the measured addresses and hit lists, leaving initial latent coefficients fresh. The probability of any address collision inside the fixed true block is at most $`T_0^2 2^{-26k}`$. Without such a collision, each live entry is a fair sign and they are jointly independent through $`2k^5`$ entries. Indeed the nonzero toggle gives a nonconstant affine derivative of the quadratic and the evaluation sites are distinct. Let $`i`$ be the true entry and suppose it is live. If the $`L_0`$ live signs were fully independent then
```math
     \mathbb E D_i\sin(\theta S)
        =\sin\theta\,(\cos\theta)^{L_0-1}
        =\Omega(1/\sqrt{T_0}).
```
Here $`\sin\theta=2\ell/(\ell^2+1)`$ and $`\cos\theta=1-2/(\ell^2+1)`$, with $`L_0\le T_0`$. For even $`R=2k^2`$, replace the sine by its Taylor polynomial through degree $`R-1`$. After multiplication by $`D_i`$ the expectations coincide by the available independence. In either law the error is at most
```math
           \theta^R\mathbb E |S|^R/R!
              \le (\theta^2 L_0/2)^{R/2}/(R/2)! .
```
The moment bound follows by pairing positions of an even word of signs, or coefficientwise comparison of $`(\cosh t)^{L_0}`$ to $`\exp(L_0 t^2/2)`$. The last expression is negligible. This gives the desired sign at the specific entry. Its live probability is $`p_*=\Omega(1)`$, and collisions and rounding cost less than the gain. The expected absolute substituted mean of the fixed quadratic parity is at most $`2^{-13k}`$ by pairwise independence of the zero-mean initial signs at distinct addresses conditional on the hit lists. Selection can only decrease the bound on this absolute contribution. Thus the order $`1/\sqrt{T_0}`$ is achieved in the claimed direction.

## A wrong vote on a real seed

The [signed vote check](../experiments/when_the_majority_vote_fails_one_signed_word.py) uses the [same reduced base and three diagonal positions](the-time-of-the-first-answer-on-an-old-product.md#signed-checks-and-comparisons) with $`64`$ seed changes and $`1{,}024`$ variations of the first raw summand, on $`5{,}118{,}749`$ clauses. This test deliberately uses the first-bit diagonal in place of the nonsingular quadratic. Its signs are pairwise independent across the seeds. The first block consists of two three-dimensional coordinate spaces meeting only at zero, plus the vector with binary index $`9`$ and appended value $`1`$. On the two spaces append zero. This gives sixteen distinct changed words. Use four questions after $`a`$ early bits and one further reply. Pad the old budget to four.

The conventional majority with a fair tie has mean correlation $`375/2048`$ over the seeds at $`a=0`$. But at seed zero, after multiplying the block sum by its sign, the values $`(-2,0,6,8,14,16)`$ have counts $`(392,392,112,112,8,8)`$. Indeed the two spaces contribute eight each on vanishing directions and subtract one for the shared origin. The extra vector gives a separate fair sign. The hard vote has correlation $`-19/128`$ there, so genuine separation is $`237/512`$ against $`1/2`$ fresh. The bounded vote on the **same sums** gives these lower bounds on genuine separation, rounded down over every seed.

| Earlier bits | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| Worst correlation with the ordinary majority | $`-19/128`$ | $`1/8`$ | $`1/4`$ | $`1/2`$ |
| Separation with the bounded vote | 0.521662 | 0.530350 | 0.552416 | 0.576698 |

Each fresh probability is $`1/2`$. The program integrates the vote probabilities exactly. The finite sign law need not have the higher independence used in the theorem.

```sh
python3 -B experiments/when_the_majority_vote_fails_one_signed_word.py
export LEAN_PATH=$(printf '%s:' "$PWD"/../math/.lake/packages/*/.lake/build/lib/lean)
~/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean --trust=0 -DwarningAsError=true lean/CountingTheFinalListsAfterSamplingQuestions.lean
```

Both declarations report only `propext`, `Classical.choice` and `Quot.sound`. The two applications of sampling use the elementary empirical approximation principle, also used in [Haviv and Regev, v2, Section 3](https://arxiv.org/pdf/1507.01768v2#page=6). Their uniform norm statement alone does not separate the cost of the receiver event from the number of final choices. The [independent-flip comparison](the-price-of-choosing-which-old-bits-to-forget-after-a-question.md#two-budgets-and-a-choice-of-masks) has a different entropy condition. No independent priority determination. The true-word control presumes the fixed base and its solution. Without such data, recovering a word on an arbitrary promised input remains open.
