# Forecasting the private tape from a simulated view

December 15, 2026. Independent check of the endpoint of [uniform posterior training](training-a-uniform-sampler-from-an-advantage-on-two-witnesses.md), signed `36daa0783`. Ticket `checking-private-verifier-views-under-uniform-posterior-sampling`, family 947.

## Hypothesis and conditional conclusions

Grant (1) of the linked argument. Given **any** Boolean circuit $G$, its output $y$ and a unary precision parameter $`1/\eta`$, a single uniform randomized algorithm takes worst-case polynomial time in this input. With $X$ a uniform input of $G$, its output $`X'`$ on $`y=G(X)`$ satisfies

```math
 d_{\rm TV}((G(X),X'),(G(X),X))\le\eta.
```

Failure is allowed within this distance. The parent obtains the hypothesis from a uniform classical polynomial-time filter that retains just one solution with probability at least $`1/2+L^{-a}`$ on **every** sufficiently large description of length $L$ with exactly two solutions, for some fixed $`a\gt0`$. The filter must use the same coins on both words. Its existence remains open.

Consider a classical, plain-model, polynomially bounded interactive proof or argument with a uniform polynomial-time verifier. It can have polynomially many rounds, private coins and an unbounded honest prover. Local random tapes are independent. On each YES instance let $R$ be the verifier's real view including its whole private tape. A uniform simulator given the instance alone produces a view. Every uniform probabilistic polynomial-time test given the instance and view has distinguishing advantage at most $`\epsilon`$ plus a negligible function, on all sufficiently long YES instances. Allow worst-case polynomial time or polynomial expected time on each YES instance for the simulator. Completeness is at least $c$. On every sufficiently long NO instance, any fixed uniform polynomial-time prover succeeds with probability at most $s$ plus a negligible function. Thresholds are known efficiently computable probabilities, possibly functions of the length. All inequalities allow harmless inverse-polynomial slack for rounding these thresholds.

Under the sampling hypothesis, the promise problem belongs to $`\mathrm{BPP}`$ in either regime.

1. **Small simulation error.** Negligible $`\epsilon`$ and inverse-polynomial gap $`c-s`$. More generally a single construction gives success at least $`c-\epsilon-\sqrt{2\epsilon}`$ up to any prescribed inverse-polynomial loss on YES, and another gives at least $`(c-\epsilon)^2`$ to the same accuracy when $`c\ge\epsilon`$. Use either whenever it exceeds $s$ by an inverse polynomial.
2. **Fixed gap with weak simulation.** For any fixed positive gap $`c-\epsilon-s\ge\gamma\gt0`$, even when neither preceding expression beats $s$. This version iterates a bounded test a number of times depending on $`\gamma`$ alone. The algorithm can have a very large polynomial degree. The argument gives no polynomial bound uniform in $`1/\gamma`$.

Here and below an arbitrarily small inverse-polynomial loss means one uniform algorithm for each fixed choice of polynomial precision. No sampling access to $R$, prover witness, external advice, quantum premise or inversion at a prescribed rare output is used.

## What the earlier results give

I searched for instance-dependent one-way functions, universal extrapolation, simulation-based provers, conditional entropy and weak zero knowledge. [Ong and Vadhan, corrected March 23, 2007 full version](https://people.seas.harvard.edu/~salil/research/ZKsymmetric-Mar07.pdf#page=17), Lemma 3.6 and equations (1)–(2), already give the verifier entropy comparison and the split into a statistical problem and instance-dependent one-way functions. Under the sampling hypothesis the latter cannot persist on an infinite set, since a circuit with the instance fixed is a valid query and constant joint error already gives high inversion probability. With the parent's statistical-distance algorithm this covers their negligible-error setting. Their Definitions 2.6 and 2.11 require security against nonuniform machines.

The [correction and restatement of Proposition 3.11](https://people.seas.harvard.edu/~salil/research/ZKsymmetric-Mar07.pdf#page=28) matter. Equation (7) spends a round factor going from a random prefix to one specified round. Equation (11) charges twice the ideal transcript distance at every step in addition to the inversion cost. The conclusion uses a nonuniform prover on infinitely many instances. Here a separate circuit for every prefix length is available, and the distinguishing test charges the weak simulation error once. We never require the ideal conditional verifier to be efficient.

[Chakraborty, Hulett, Khurana and Tomer, v1](https://arxiv.org/pdf/2602.17651v1#page=15), Definition 4 and Theorem 5, use joint distributions with nonuniform extrapolation on infinitely many lengths. [Their Theorem 8](https://arxiv.org/pdf/2602.17651v1#page=22) addresses constant-round public coins and allows inverse-polynomial slack in the full error sum. [Chatterjee, Li and Vasudevan, ITC 2026](https://doi.org/10.4230/LIPIcs.ITC.2026.5), Corollary 38, charge the number of messages minus one times the simulation error for public coins. Lemma 39 and Remark 40 discuss constant rounds and the cost of nested inversions. These comparisons motivate counting the depth of samplers separately from the number of messages. Our fixed-gap argument uses the stronger supplied-circuit hypothesis throughout. I do not replace that hypothesis by the absence of ordinary one-way functions. Priority is unassessed.

## A single forecast table

Write $x$ for the instance. Use a fixed schedule with publicly padded message blocks. Encode lengths, aborts and dummy messages, giving arbitrary bit strings a total interpretation. After an abort the original verdict is fixed and the verifier can ignore later prover bits. Every prover strategy on this encoding gives an original strategy by local encoding and decoding. A prover can decide the bits of its own block one after another before sending it. Append the $t$ fair verifier coins as the final block, after all prover replies. Complete unused coins independently if necessary. Write $`N\ge1`$ for total bits, $I$ for prover positions and $J$ for verifier positions including the final block. Validity requires the original verifier replies, recomputed with the appended tape, to match. The acceptance event $A$ requires validity. Both tests are efficient.

Convert the simulator to a strict sampler $S$ of valid views. Replace a malformed or inconsistent output, or a timeout, by a fixed run using an all-zero prover and tape. For an expected clock, use a polynomial upper bound on its YES expectation divided by a chosen inverse-polynomial tolerance. The timeout probability on YES is below that tolerance by Markov's inequality. Validity repair is efficient and fixes real views. Thus any particular efficient test on $`R,S`$ is covered by the original bound with the added tolerance. On NO only the strict clock matters.

For a **fixed** instance take any strict polynomial-time sampler $H$ of $N$-bit paths, initially $`H=S`$. Use the circuit that maps a padded random tape of $H$ to the prefix before bit $i$. On a given prefix call the joint sampler at tolerance $`\eta`$, then run $H$ on the returned tape and report bit $i$. On a failure or wrong prefix, use any fixed fallback. Write $`p_i`$ for this rule's conditional chance of one. Projection of the joint guarantee gives

```math
 \mathbb E_{u\sim H}\left|p_i(u_{\lt i})-H(1\mid u_{\lt i})\right|\le\eta .\space
 \qquad (1)
```

Only the prefix circuit's own law occurs here. A prefix exponentially unlikely under $H$ can have conditional error one.

Use these randomized rules directly on the prover positions with fresh coins. Call this prover $Q$ and its interaction with the actual verifier $T$. At the verifier positions take a table of independent empirical frequencies $`q_i`$ from $B$ fresh trials per prefix, with $B$ a power of two. A table entry has expected absolute deviation from $`p_i`$ at most $`1/(2\sqrt B)`$. For analysis fix the entire table. Generate a synthetic law $D$ with the prover probabilities $`p_i`$ and verifier probabilities $`q_i`$ at every bit, allowing inconsistent paths. To compare $H$ with $D$, replace the last conditional first and move backwards. Before each replacement the prefix still has law $H$, and the remaining suffix is a common stochastic map. Hence

```math
 \mathbb E_{\rm table}\ d_{\rm TV}(H,D)\space
 \le N\left(\eta+\frac{1}{2\sqrt B}\right).\space
 \qquad (2)
```

Any inverse-polynomial precision is available. For error $`\xi`$, take $`\eta\le\xi/(2N)`$ and $`B\ge (N/\xi)^2`$. A test of one path generates only the entries on that path, independently. The prover never sees the table.

For a valid path $u$, let $`p(u)`$ be the product of the probabilities of its observed prover bits and define

```math
 F(u)=2^t\prod_{i\in J} q_i(u_i\mid u_{\lt i}),\qquad\space
 T(u)=2^{-t}p(u),\qquad D(u)=F(u)T(u).\space
 \qquad (3)
```

Here $`q_i(0\mid h)=1-q_i(h)`$ and $`q_i(1\mid h)=q_i(h)`$. For any honest strategy replace the prover factors by its own conditional probabilities given the public conversation. Indeed, with a prover tape fixed, following any valid path requires exactly its one appended verifier tape and compatibility of each prover message. Averaging over independent prover coins gives the same product law, also for an inefficient prover with memory. Extend its strategy arbitrarily at unreachable histories. Thus

```math
 \mathbb E_R F \le 1.\space
 \qquad (4)
```

The sum on the left is the valid-path mass of the fictitious process that plays this honest prover against the table. In particular (4) needs no conditional sampling of real verifier coins. The $`2^t`$ factor in (3) costs only $`t+1`$ bits. There is no need to know the probabilities $`p_i`$ in (3). They cancel in the likelihood ratio on the valid paths with positive $T$ mass. Products of empirical probabilities have polynomial bit length, and every test below can be rounded to a dyadic probability to any specified inverse-polynomial precision. An implementation uses at most $`NB`$ prefix forecasts per observed path. The prover needs at most $N$.

## What one run guarantees

Set $`H=S`$. For valid paths use test probability $`f=F/(1+F)`$, and on inconsistent strings set $`f=1`$. The inequality $`f\le(1+F)/4`$ on valid paths and (4) give $`\mathbb E_R f\le1/2`$. On **all** paths of positive $`D+T`$ mass, $`f=D/(D+T)`$, including any inconsistent path with $`T=0`$. Consequently

```math
 \mathbb E_D f=\frac12+\frac14\sum_{D+T\gt0}\frac{(D-T)^2}{D+T}\space
 \ge\frac12+\frac12 d_{\rm TV}(D,T)^2 .\space
 \qquad (5)
```

The inequality is Cauchy–Schwarz. Average this calculation over tables. Replacing $D$ by $S$ in the test costs at most $`\xi`$ by (2), even though $D$ and the test use the **same** table. The test on $S$ or $R$ draws a table independently of the view. Its simulation gap is at most $`\epsilon`$ plus time, rounding and negligible errors. By (5) and the triangle inequality,

```math
 d_{\rm TV}(S,T)\space
 \le \xi+\sqrt{2(\epsilon+\xi+\text{time and test errors})}.
```

This proves the first guarantee by also testing acceptance. Taking all controllable errors smaller than the square of a sufficiently small inverse polynomial suffices.

For the second guarantee use $`a=c-\epsilon\gt0`$ and test $`\mathbf{1}_A(1-aF/2)_+`$, where the subscript means the positive part. On $R$ its expectation is at least $`c-a/2`$. On $D$ the expectation is at most $`T(A)/(2a)`$ because $`z(1-az/2)_+\le 1/(2a)`$ for every $`z\ge0`$. Transfer as before to get $`T(A)\ge a^2`$ up to the requested loss. One can round $a$ down before this calculation. Zero is a trivial lower bound.

A separate [Lean calibration](../lean/PrivateTapeLogLoss.lean) checks the original logarithmic comparison. For a true conditional bit probability $r$ and a forecast $p$, smooth to $`q=(1-2\lambda)p+\lambda`$ with $`0\lt\lambda\le1/2`$. Binary relative entropy in nats obeys
```math
 \lambda\,D_{\rm KL}(r\Vert q)\le4(|r-p|+\lambda^2).
```
Thus (1) with $`\eta=\lambda^2`$ costs at most $`8\lambda`$ per bit in expected log loss above the conditional entropy. The bounded tests above avoid adding the simulation error over bits.

## A constant number of changes of sampler

Suppose $`c-\epsilon-s\ge16h`$ for a fixed positive dyadic $h$. Set

```math
 b=s+4h,\quad d=s+8h,\quad k=h/2,\quad\space
 \alpha=h^2/4,\quad m=\lceil16/h^4\rceil .\space
 \qquad (6)
```

Both $`b,d`$ are at most one. There will be $m$ steps. A schedule is simply a fixed binary string specifying low or high at each step. All schedules will be tried. To describe why one succeeds on a YES input, write $`\mu(u)=S(u)\mathbf{1}_A(u)`$ for the subprobability on accepting paths. Start with $`w_1(u)=0`$. Each weight is a randomized function of a single path, always in $`[0,1]`$. Define the number

```math
 M_j=\sum_u\mu(u)\mathbb E w_j(u).
```

It is used only in the proof to choose a schedule. It is never given to any algorithm.

**Low step.** If $`M_j\le b+2h`$, set $`a_j=1,\ f_j=0`$.

**High step.** Otherwise set $`a_j=0`$. Take the target law
```math
 H_j^*(u)=\frac{\mu(u)\mathbb E w_j(u)}{M_j}.
```
Draw from $S$ repeatedly and keep only an accepting path that passes an independent coin of probability $`w_j(u)`$, with new weight randomness per trial. Return the first retained path, or a fixed valid fallback after $`\lceil(1/h)\ln(32/h^2)\rceil`$ trials. This defines a strict sampler $`H_j`$ on every input, for every schedule. On the high step under consideration the per-trial probability is $`M_j\gt h`$. Conditional on success before timeout the distribution is exactly $`H_j^*`$. Timeout costs at most $`h^2/32`$. Thus with (2) applied to $`H_j`$ at $`\xi=h^2/32`$,

```math
 \mathbb E_{\rm table}\ d_{\rm TV}(D_j,H_j^*)\le h^2/16 .\space
 \qquad (7)
```

Use the associated $`Q_j,T_j,F_j`$ and set $`f_j=\min(k F_j,1)`$ on valid strings and one elsewhere. Equation (4) yields $`\mathbb E_R f_j\le k`$ for every table. A fresh $`f_j`$ evaluation is independent of the current evaluation of $`w_j`$ given the observed string. In particular, internal rejection trials generating a forecast for $`f_j`$ never reuse the observed string's random weights.

On either step put $`g_j=a_j-f_j`$ and update

```math
 w_{j+1}(u)=\min(1,\max(0,w_j(u)+\alpha g_j(u))).\space
 \qquad (8)
```

A run on one observed $u$ uses its previous realized weights and fresh test coins at each step. When a sampler needs $`w_j`$ on another path, it reruns only earlier steps.

### Price of every step assuming failure

Suppose every high prover in the selected schedule has $`T_j(A)\le b`$. Then
```math
 \sum_u\mu(u)\mathbb E[w_j(u)g_j(u)]\le a_jd-k-3h^2/4 .\space
 \qquad (9)
```

On a low step the left side is $`M_j\le d-2h`$, which suffices. On a high step abbreviate $`D_j,T_j,f_j`$ to $`D,T,f`$. Pointwise

```math
 D f\ge k\left(\frac{2D}{b}-\frac{T}{b^2}\right).\space
 \qquad (10)
```

In the uncapped case this is the square $`(D-T/b)^2\ge0`$ after clearing the positive denominator. At the cap, including $`T=0`$ on invalid paths, use $`2k/b\le1`$. A valid path with $`T=0`$ has $`D=0`$ as well. Sum (10) over $A$. As $`H_j^*(A)=1`$ and $`T(A)\le b`$, (7) gives

```math
 \mathbb E_{H_j^*,{\rm table}} f\space
 \ge k/b-(1+2k/b)\,h^2/16 \ge k/b-h^2/8.
```

By independence of fresh tests, the left side of (9) is minus $`M_j`$ times this expected score. Now $`M_j\gt b+2h`$ and $`2hk/b\ge h^2`$, proving (9).

### One efficient distinguishing test

Use the interval version of [Zinkevich's projection argument, Theorem 1](https://people.eecs.berkeley.edu/~brecht/cs294docs/week1/03.Zinkevich.pdf#page=3), with a fixed step for this fixed horizon. For a single path and any $`z\in[0,1]`$, including a comparator chosen after seeing all its scores, clipping toward the interval gives

```math
 2\alpha(z-w_j)g_j\space
 \le (z-w_j)^2-(z-w_{j+1})^2+\alpha^2.
```

Sum and take $z$ equal to the indicator of positive total gain. Bars denote averages over all $m$ steps. Pointwise,

```math
 (\bar a-\bar f)_+\le\frac1m\sum_{j=1}^m w_j g_j\space
 +\frac{1}{2\alpha m}+\frac{\alpha}{2}\space
 \le\frac1m\sum_{j=1}^m w_j g_j+\frac{h^2}{4}.
```

The randomized test $`Z=\mathbf{1}_A(\bar a-\bar f)_+`$ therefore satisfies

```math
 \mathbb E_S Z\le\bar a d-k-h^2/2,\qquad\space
 \mathbb E_R Z\ge\bar a c-k.\space
 \qquad (11)
```

The first bound averages (9) and uses that $`\mu`$ has mass at most one, and the second uses (4). This is a test on one observed view. Since $`0\le Z\le\bar a`$, the gap is at most $`\bar a\epsilon`$ plus clock, rounding and negligible errors, by dividing the test by $`\bar a`$ when positive. For $`\bar a=0`$ the test vanishes and (11) already contradicts nonnegativity on $S$. In the other case $`c-d\ge\epsilon+8h`$, so (11) contradicts the bound on the gap once the controllable errors sum to less than $`h^2/4`$ and the length is large enough. At least one high prover therefore has success greater than $`s+4h`$.

### Uniformity, clocks and soundness

The nested computation is finite. The strict sampler at step $j$ uses only $S$ and scores at earlier steps. Fix $x$ and a schedule. If the previous strict samplers and tests have time and tape bounds polynomial in the length, so does computing the weight for a single rejection trial. The rejection cap is a constant. Unroll this strict computation as a Boolean circuit on its random tape, retaining the full tape even when a trial succeeds early. The prefix rule on this circuit, including rerunning the sampler on a returned seed, takes polynomial time by hypothesis. The $`NB`$ calls to construct the observed table entries use fresh coins. Their number is polynomial and they do not require recursive calls at the current step. This proves the induction, with depth $m$ independent of the number of rounds. The weights in (8) are dyadic with polynomial bit lengths, so one can implement their coins exactly. Only a terminal test such as $`Z/\bar a`$ may need rounding. For example, bound the YES timeout and each terminal rounding error by $`h^2/32`$.

For each schedule the test is a uniform algorithm and so is each corresponding prover, including on NO inputs and even if the claimed high steps have zero acceptance mass. No validity or closeness guarantee for the original simulator on NO is used. There are at most $`2^m`$ tests and $`m2^m`$ provers. Taking a maximum of the finitely many negligible bounds still gives a negligible bound, even though the proof's successful schedule depends on the instance. To decide, try **every** schedule, estimating the actual acceptance of each high prover with the original verifier using fresh randomness. Increasing the number of trials per prover to $`O(h^{-2}\log(6m2^m))`$ suffices by the usual independent bounded-sum bound to get simultaneous errors at most $h$ with probability at least $`2/3`$. Compare to $`s+2h`$. NO acceptance rates are at most $s$ plus negligible error by computational soundness. YES has a rate above $`s+4h`$. In the single-run regimes estimate the one prover's rate at precision below a quarter of its inverse-polynomial advantage. Finite exceptional lengths can be hardwired. This completes the conditional decision argument.

## Independent controls

The [rare-prefix check](../experiments/scoring_private_tapes_after_an_exceptional_prefix.py) allows an inverter to fail on a prefix of probability $`2^{-128}`$. The simulator guesses the remaining bit correctly there. A failed forecast can have conditional distance one and still cost only $`2^{-128}`$ jointly. In a second experiment the simulator's seven guesses each match a hidden bit with probability $`3/4`$. The entire public transcript and entire private tape each have the right marginal. Their joint distance from independent guesses is $`8681/16384`$.

The [adaptive test](../experiments/testing_the_joint_likelihood_of_a_private_view.py) exhausts $`256`$ paths on three verifier bits $`x,y,z`$. The interaction is $`a,b,c,d,e`$, with $`b=x\oplus ay`$ and $`d=z\oplus cxy`$. Acceptance requires $`a=0,c=b,e=d`$. The honest strategy always wins. The simulator agrees when the honest replies satisfy $`b=d`$. On the remaining tapes it switches to the wrong opening, or with probability $p$ stays with the honest opening and deliberately loses at the end.

For $`p=0,1/256,1/2`$ the simulator has distance $`1/2`$ from the honest law. With exact conditional probabilities and a rejecting fallback off support, the original prover succeeds with probabilities $`1/4,257/1024,3/8`$. Any initial run of low steps gives a constant positive weight on $A$, so the normalized target remains the same until the first high step. Applying the forecast rule to the exact normalized accepting law raises all three probabilities to $`1/2`$. These are checks before rejection timeout. The middle result illustrates that the loss persists even with a positive probability on the late rejecting branch.

A further $`24`$ empirical tables exercise malformed paths, timeouts, posterior failures and valid rejections. The largest inconsistent mass under $D$ is $`13071127/29043224`$. The check verifies normalization, (3)–(5), the conditional replacement bound and (10) with exact rational arithmetic, including paths inaccessible to the true verifier. [Lean](../lean/PrivateTapeClippedTest.lean) checks the scalar ratio bounds, the capped comparison and the pathwise update. It leaves the sampling algorithm, averaging and class consequence as written proofs.

The [weight recursion](../experiments/replaying_weighted_private_tape_forecasts.py) checks every five-step schedule on a second protocol with two predictions. With two empirical draws per verifier bit and three attempts per call, it sums the entire distribution of earlier weights on each accepted path. All $`32`$ schedules obey the projection inequality, $`26`$ generate random weights, $`22`$ clip below zero, $`16`$ clip above one and $`16`$ encounter zero acceptance mass at a high step. The last group tests the fallback outside the selected schedule. This deliberately coarse experiment checks the normalization and arithmetic only.

The computation for a general shrinking gap in the full weak-error sum remains open here. This also leaves the initial uniform filter hypothesis and the original worst-case witness task open. No priority claim.
