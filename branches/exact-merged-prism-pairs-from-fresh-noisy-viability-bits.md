# Exact merged prism pairs from fresh noisy viability bits

[The one-sided case](logarithmically-many-parities-on-a-merged-serial-matching.md#a-shorter-correction-for-one-sided-error) needs neither the unconditional exceptional scan nor a moved thermal seed. A certified hit and a reciprocal step suffice even at zero temperature.

**Result.** Fix **any** promise subset of the [unpadded serial guards with one permitted successor transposition](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md). Use their registered positive temperature and their two original unobserved names. Let $`c\in\{0,1,2\}`$ count the retained constant primary words. It is computable from the input. Set $`r_c=1/(2(1+c))`$.

The following tasks are equivalent in polynomial time with the running time conventions below.

1. Decide with error at most $1/3$ whether **any nonconstant primary word survives**.
2. Draw the original pair within total variation $`r_c-\epsilon`$, for some known positive inverse-polynomial $`\epsilon`$ on this promise.
3. Draw the original pair **exactly** in expected polynomial time.

For the first task take bounded time. For the second and third, expected polynomial time suffices. Independent fair bits and exact integer arithmetic are allowed. The equivalence holds classically and with quantum subroutines and classical control. Each query to the decision or sampling subroutine uses **the same given input**, with fresh randomness and independent preparations. The algorithms need no guarantee off this promise. They need neither a satisfying assignment nor the decision probability. The output consists only of the two names.

On the full family this preserves the [earlier SAT consequence and sharp midpoint](a-single-merged-cycle-at-the-original-serial-prism-tap.md#the-original-two-name-law). On restricted families the decision might already have a fast algorithm even when arbitrary SAT queries are unavailable. The result supplies no such algorithm for unrestricted SAT.

## From an improved sample to a decision

Write $n$ for the number of primary variables, $N$ for the number of logical spins, $W$ for the number of surviving primary words, and $b$ for the number of private blue forks to pin. The independent default adds one more word. The two output bits have XOR one for the $W$ marked words at the floor. At registered heat its probability is within $`2^{-13N-217}`$ of $W/(1+W)$.

Use the [recovered signed projection and advance](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md#pay-for-the-empty-masks-after-the-swap). There are at most 64 pin patterns. The $2^b$ masks per pattern are computable on the received signed rows. After each mask, the dual-Horn test decides **existence** of an extension. Every live group has size at least the computable integer
```math
 D=\max(1,2^{b+1+\lfloor L/5\rfloor-38}),
```
where $L$ counts core sites shared by the two routes. Thus $`2^b\le 2^{37}D`$.

If $`D\le 4/\epsilon`$, enumerate the masks and decide directly. If $`2^N\le 4/\epsilon`$, enumerate all primary words directly since $`n\le N`$. In the remaining case the thermal error is at most $`\epsilon/4`$, and on YES $`W\ge D`$ so the floor probability exceeds $`1-\epsilon/4`$. On NO the floor probability is $`1-2r_c`$. The XOR from the approximate sampler therefore has mean at most $`1-r_c-3\epsilon/4`$ on NO and at least $`1-r_c+\epsilon/2`$ on YES. Stop each call at $`8/\epsilon`$ times its polynomial mean bound, substituting a fixed pair on timeout. Markov's inequality costs at most $`\epsilon/8`$. Repeating independently $`O(\epsilon^{-2})`$ times and comparing the empirical mean to $`1-r_c`$ gives the claimed decision by Hoeffding's inequality. An exact sampler immediately satisfies item 2.

## Where the missing marked probability comes from

For the reverse implication the [exact decision reader](../experiments/exact_pair_after_one_transposed_serial_prism_successor.py) is the starting point. Merely guessing YES on an empty active sector leaves an unpaid advance. If also $c=0$, any mistaken marked output already overshoots the **entire** marked floor probability. In a black box with two overlapping Bernoulli laws, a positive probability of returning one after finitely many flips for one law gives a positive probability for the other. This rules out correcting a zero solely by such flips. The following calculation uses the actual edited heat.

Put $R=2N+31$, $`q=(524643/2^{27})^R`$. There are $2^f$ compatible logical seeds. In logical units the default and each surviving primary word have common multiplicity $U=a2^v$ with $`a=3^{3+\text{spare}}\ge27`$. All logical seeds have the same number of named lifts. Normalize the floor by $U$, so the unmarked word has weight one.

* If $`c>0`$, keep the floor unchanged. Set $`H=0,\lambda=0`$.
* If $c=0$, lift the default once with any fixed choices in the received shore. Toggle the logical spin of the tapped bundle alone, keeping it in this new state only for the following computation. That bundle has no whole-bundle partner, and its fourteen local comparisons leave either total parity available. The new seed $`w_*`$ is compatible and marked. Its gap $g$ is positive. In the [original zero-field spin score](two-directed-choices-at-the-six-regular-guarded-prism.md#transfer-to-the-signed-pair) a one-spin change costs an odd integer because the vertex term has coefficient minus one and edge terms have coefficient two. The default minimizes cost and maximum degree is three. Hence $`g\in\{1,3,5\}`$.

In the second case put
```math
 H=\lceil\log_2 U\rceil+8Rg,\qquad \lambda=2^{-H}.
```
Move $`U\lambda`$ of $`w_*`$'s logical weight to the marked floor. This is legal since $`U\lambda\le 2^{-8Rg}\lt q^g`$. On a successful hot proposal of precisely $`w_*`$, discard it and restart with probability
```math
 \frac{U\lambda}{q^g}
 =\frac{a}{2^{\lceil\log_2 a\rceil}}
   \left(\frac{2^{19}}{524643}\right)^{Rg}.
```
The shifted floor's **unmarked** probability is now
```math
 p=\frac1{1+W+\lambda}.
```
For $K=n+2+H$ and $`z=2^{-K}`$, both $p$ and $1-p$ are at least $z$. Indeed $`1+W+\lambda\le 2^n+2`$, and the marked numerator is at least $`2^{-H}`$ even if $H=0$. Both normalized thermal bits also have an explicit lower bound, at least $z/2$, since the shift stays within the true masses and the shifted floor arm is used with probability greater than one half.

## A decision with two-sided error

First define an always-terminating draw for a **guessed** decision. Start with $T=1+c$, adding $D$ if the guess was positive. Continue toward an unmarked return with probability $`1/(T+\lambda)`$ and otherwise stop marked. A negative guess has no further tests. For a positive guess scan the actual live groups, subtracting $D$ once from the first weight. For every remaining increment $h$, stop marked with probability $`h/(T+h+\lambda)`$ and otherwise increase $T$ by $h$. Return unmarked on exhaustion, **even if the guessed advance was never paid back**. A correct guess has unmarked probability $p$ by telescoping. The incorrect guess has unmarked probability $x$ given by
```math
 x=
 \begin{cases}
 (1+c+\lambda)^{-1}&\text{false negative},\\[0pt]
 (1+c+D+\lambda)^{-1}&\text{false positive}.
 \end{cases}
```
All positive guesses admit this finite scan. On a mistaken positive guess the nonempty masks need not exist. Exhaustion can cost exponential time. We pay it below.

Take a majority of 29 fresh decisions as one vote. Its error probability $`\rho`$ is at most
```math
 3^{-29}\sum_{i=15}^{29}{29\choose i}2^{29-i}
 <1/32.
```
Take $2d$ such votes, $d=n+K$, with ties interpreted as negative. Let $u$ denote the error probability of that majority on the actual instance. The ordinary draw using the guessed decision has unmarked probability $(1-u)p+ux$.

**A scaled error using only new trials.** Once the true decision is known, use $2d$ fair bits to propose a uniform **answer transcript** of the votes. Reject unless it would yield the wrong final decision. It must have at least $d$ positions disagreeing with the truth. On its first $d$ such positions require independent successes of coins of mean $`8\rho`$. On all other positions require a fresh vote equal to the proposed bit. Return one if every requirement holds. A wrong transcript with $j$ errors contributes
```math
 4^{-d}(8\rho)^d\rho^{j-d}(1-\rho)^{2d-j}.
```
Summing over wrong transcripts gives precisely $V=2^d u$, so in particular $`u\le 2^{-d}`$. This also handles zero error.

For the linear coins one may use [Huber, Theorem 1](https://arxiv.org/pdf/1308.1562#page=4), with slope eight and slack $1/2$ since $`8\rho\le 1/4`$. Our [implementation](../experiments/noisy_survival_at_the_merged_prism_marker.py) calls the archived [scaled_coin](../experiments/known_parent_xor_gas.py). Its [walk proof](physical-xor-tables-with-the-parents-supplied.md) works unchanged from slope eight. For clarity, at level $j$ its slack is $`\eta_j=2^{-j-1}`$, the barrier $`64/\eta_j`$, the slope $`C_j\le8\exp(\sum_i\eta_i/2)<14`$. The step probabilities are proportional to $`C_j\rho,1`$ toward zero and toward the barrier, with bounded expected proposals per step. The quantity $`(C_j\rho)^i`$ at position $i$ is harmonic. At the barrier multiply the slope by $`1+\eta_j/2`$ and continue with probability $`(1+\eta_j/2)^{-64/\eta_j}\le e^{-16}`$. This preserves the value in expectation. The new slack is at least $`\eta_j/2`$. The chance of reaching level $j$ is at most $`e^{-16j}`$, and the mean step count there is $O(4^j)$ by upward drift at least $`\eta_j/2`$. The rational factors have $O((j+1)^2)$ bits. Fair-bit comparisons therefore take bounded total expected bit cost for fixed initial slope and slack, apart from the bounded expected number of base trials. Almost sure termination and bounded harmonic values prove exactness. The [reciprocal coin](../experiments/unscored_affine_guides.py) instead presupposes a lower bound for the success being inverted. It alone cannot license a guessed YES at zero viable mass.

## The rare correction

Use probability $`\beta=2^{-n}`$ for an exceptional draw. Otherwise use the ordinary draw. In the exceptional case enumerate the live groups to determine $W$, hence the true decision. The scaled error coin can now be called, without knowing $`\rho`$ or evaluating any decision probability.

* With probability $`(1-\beta)V`$, draw a bit $X$ of mean $x$ by the wrong-guess formula. Return unmarked with probability $p+z(p-X)$.
* Otherwise return unmarked with probability $p$.

The tilted probabilities belong to $`[0,1]`$ because $`p,1-p\ge z`$. The exceptional mean is $`p+(1-\beta)Vz(p-x)`$, and the total mean is
```math
 (1-\beta)((1-u)p+ux)+\beta\big(p+(1-\beta)Vz(p-x)\big)=p,
 \qquad \beta zV=u.
```
[NoisyMergedPrism.lean](../lean/NoisyMergedPrism.lean) checks legality, mixing, the transcript scaling identity and the marked and total mass transfer. It does not formalize identification of the input or the stochastic algorithms.

For large $H$ the implementation need not construct the dyadic denominator. Sample an index with unit weights $`0,\ldots,T-1`$ and additional weight $`\lambda`$ at $T$, where $T=1+W$ for the exceptional draw. A uniform proposal on these $T+1$ indices with thinning of the last index takes at most two mean trials. Normally index zero selects unmarked. If $X=1$, refuse that index with probability $`z(W+\lambda)`$, implemented by fair zeros, a uniform $n+2$-bit comparison to $W$ and an independent $`\lambda`$-coin on equality. If $X=0$, add probability mass $z$ in numerator units. When $`H>0`$ use label $T$ with conditional probability $`2^{-n-2}`$. When $H=0$ use label one with probability $z$, since a retained constant exists.

## Positive heat, cost and limits

Use the [registered trial](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md#restore-positive-temperature-on-the-edited-measurements) with the corrected shifted floor. Choose the floor arm with probability $a/(a+1)$. Otherwise require $7R+v-f$ fair zeros, a corrected unmarked floor result and $R$ independent successes at $`524643/2^{20}`$. Draw a uniform logical seed satisfying the edited comparisons. Reject gap zero. At gap $`j>0`$ accept with probability $`q^{j-1}`$, including the additional discard at $`w_*`$ if the reserve was used.

Before this last discard the common unit per trial is $p/((a+1)2^v)$. In these units the direct arm contributes $U$ to unmarked and $`U(W+\lambda)`$ to marked. Every positive-gap seed contributes $q^j$ to its own bit. The discard removes exactly $`U\lambda`$ from the marked bit. Thus independent restarts give the original thermal XOR. Draw the first output name fairly and the second by this XOR. Acceptance is at least $a/(a+1)$.

For each pattern the mask enumeration assigns one choice per private blue fork. It then branches on at most the remaining core coordinates. Each tested prefix and each live group count cost polynomial time, so a full scan costs $2^n$ times a polynomial. The exceptional coin pays for this work. The probability of an erroneous ordinary decision is at most $`2^{-d}`$, paying even a full fruitless scan. For a correct positive guess, introducing $`\lambda`$ only reduces every probability of continuing the paid scan. The old [mask and harmonic bounds](exact-two-name-sampling-after-one-serial-prism-cycle-merge.md#pay-for-the-empty-masks-after-the-swap) apply unchanged. The negative guess needs no scan. All counts have polynomial bit length, all uniform indices can use fair-bit rejection, and $d=O(n+N)$ since $`g\le5`$. The mean number of independent calls to the noisy decision is $O(d)$ including restarts. Total expected time is polynomial.

**Why many votes can be needed.** Consider just the architecture above on the equal-size $c=0$ YES and NO inputs, with the same randomized vote test on both inputs. Allow arbitrary stopping, with only fresh decisions of means $2/3$ and $1/3$ respectively to distinguish the two cases inside that test. Let $`t_Y,t_N`$ be its chances of guessing positive. Assume independent repeated trials as above and any correction on the exceptional branch. On NO an ordinary positive guess marks with probability at least $1/2$. Thus exactness and the thermal bound force
```math
 (1-\beta)\frac{a}{1+a}\frac{t_N}{2}\le 2^{-13N-217},
 \qquad t_N\le 8\cdot 2^{-13N-217}.
```
On YES the chance of a marked return per trial must be at least $`(27/28)(1/2-2^{-13N-217})`$. An upper bound is $`t_Y+\lambda+\beta+1/28`$ by splitting off the exceptional branch, heat arm and ordinary negative guess. Hence $`t_Y>1/3`$ when $`n\ge4`$ here. Each stopped transcript of at most $13N$ decisions has likelihood ratio at most $`2^{13N}`$, even with additional fair coins. The probability on YES of guessing positive by then is at most $`2^{13N}t_N`$. This forces $`\Omega(N)`$ mean calls on YES for that blind preliminary test. The same calculation applies to the growing paired [switched controls](a-single-merged-cycle-at-the-original-serial-prism-tap.md). A structural procedure inspecting the input directly can bypass the test.

**Comparison.** The [prior bounded-error SAT construction](exact-physical-sampling-from-a-bounded-error-sat-decision.md) gives exact sampling of full configurations with access to SAT on other instances. Its [executable](../experiments/perfect_sample_from_noisy_witness_trial.py) uses exact base probabilities for transcript evaluation. [Göbel, Liu, Manurangsi and Pappik, §3.1, Algorithm 1](https://arxiv.org/pdf/2410.00882#page=8) grant a direct residual draw when the target and proposal probabilities can both be computed. With a known clocked decision using $s$ fair bits one can choose $`\beta=2^{-n-s}`$, replace $d$ by $n+s+K$, and on that branch enumerate the $2^s$ unamplified tapes in addition to the primary scan. The exact error of the majority is then a binomial tail with polynomial bit length. Enumeration of the amplified tapes would generally lose this time bound. The fresh-trial correction instead uses no clocked transcript evaluation. It covers unknown, even nondyadic, decision probabilities. The only output claimed is the joint pair on the given promise.

## Checks

[Executable checks](../experiments/check_an_empty_activated_sector_under_noisy_prism_decisions.py) at 4d450a65. All six signed 141-primary controls use the original two opposite unit inputs on the switched guard, with $c=0,1,2$. Each was read anew on 16,057,964 logical spins and 50,709,314 numbered comparisons encoded as exact thirty-lane runs and fourteen local checks. The repeated native clauses remain implicit. The test found zero nonconstant groups on all three negative controls. The positive total primary counts were 864,576, 717,121 and 864,578 respectively.

For $c=0$, the two edited slots are 39,341 and 40,600 in zero-based numbering. The false positive at $D=1$ gives unshifted unmarked probability $1/2$ instead of one. The false negative gives one instead of $1/864577$. The positive groups weigh 181,440, 259,200, 276,480 and 147,456. The following are the registered charged-seed controls.

| Viability and polarity | Numbered tap | Gap | Reserve exponent $H$ | Half the vote count $d$ |
|---|---|---:|---:|---:|
| NO, ordinary | 41,416,333 and 41,416,334 | 3 | 771,205,598 | 771,205,882 |
| YES, inverted | 41,414,323 and 41,414,324 | 1 | 257,350,254 | 257,350,538 |

Both runs reconstruct and check the legal default. The packed thermal test supplies this lift and the two exercised energies explicitly after reading the edited program. It forces both retention and removal of the charged seed in the hot subroutine. It does not execute hundreds of millions of noisy votes. Separately, the small tests sum 131,064 transcript cases and 250 tilted tickets, check 12 forced scaled-error tapes and 12 signed mixing identities, using a small $`2^{-9}`$ reserve for rational checks when $c=0$. The $`c>0`$ runs exercise ordinary joint returns and the rare floor branch. The prior transcript-evaluation sampler also passed its three exact corrected masses with 469 copies. Lean 4.19 at a59393aa checks four algebraic statements with only the standard axioms.

```sh
export PYTHONPATH=experiments
python3 experiments/check_an_empty_activated_sector_under_noisy_prism_decisions.py --heat
python3 experiments/perfect_sample_from_noisy_witness_trial.py
# With the pinned mathlib on LEAN_PATH
lean +leanprover/lean4:v4.19.0 --trust=0 lean/NoisyMergedPrism.lean
```
