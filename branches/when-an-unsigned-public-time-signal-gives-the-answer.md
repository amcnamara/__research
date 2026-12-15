# When an unsigned public time signal gives the answer

December 15, 2026. Family 947, BIAS, r1855. This is a sufficient condition on a computation using [the original binary public layout and law](one-witness-from-the-average-over-forced-histories.md#one-activated-input). It needs **no output at all**. A difference in elapsed-time distributions suffices, even with no supplied timing threshold, direction, candidate or label. Merely a difference of conditional mean times with a bound on the mean is vacuous.

One especially small case is the following. On every sufficiently large uniquely satisfiable proper ternary payload with unknown word $x$, add one free bit $u$ and the ordinary product bits $`u x_i`$. Give a uniform classical machine the resulting public trials. Ask only that its elapsed-time distribution on forced histories at width one differ by inverse-polynomial total variation between buckets containing one and two words. Bound its mean time on forced histories by a polynomial. **This would suffice for a uniform polynomial-time signed reader on every satisfiable proper source at the original joint law.** The machine need never estimate the forced sign. The comparison is over its actual deployments, without giving it the bucket type or the force flag.

Below I also allow an uncalibrated dependence on a much larger latent record, and give a version on arbitrary lists without a uniqueness assumption. These are alternative sufficient tests. I cannot construct such a machine on all the required inputs. The rank signal below is real but has a proved failure family.

## Information supplied and charged

Use the [notation and force bounds](a-signed-public-answer-without-knowing-the-selector.md#public-interface-and-comparison), writing $n$ for the payload length and $N$ for the number of source positions **after** adding the bits specified below. Width $m$ includes the original extra mass at zero. There are $`q-1`$ random affine rows and one independent block consisting of the full power mask and its fresh polarity, where $`q=2^{\lceil\log_2(N+2)\rceil}`$. We write the width controls separately from the free bit $u$. Every position in the new source, including every deterministic auxiliary, participates in the affine rows and in the full outer tag $`E_N`$.

The machine sees only the proper public source, ordered positions, fixed layout and current history, equivalently the two signed offset lists with their prescribed defaults. The [literal test](../experiments/check_rank_timing_on_two_signed_products.py) reconstructs the data from the latter. No advice, supplied list of survivors, consistent signs across histories, or hidden initial state is permitted. There must be a single uniform program. Count its steps $T$ in a fixed discrete model with efficient bounded simulation. Include any setup, random generation and preprocessing. Fresh runs use independent fair coins. The algorithm being constructed can run this program again on a legal history of its choosing. Independently supplied passive examples do not give that access.

Let $G$ mean the bucket is nonempty and the requested next bit is constant on it. For each fixed input in the stated test class, assume known bounds $`B\ge1`$ polynomial and $`0\lt\delta\le1`$ inverse polynomial with

```math
 \mathbb E[T\mid G]\le B,\qquad
 I(T;Y\mid m,G)\ge\delta .
```

Information is in bits under the law conditioned on the **event** $G$, with conditioning also on width. It is measured at a fixed source over histories and coins. The unknown variable $Y$ is defined below. Neither party receives it. In particular we do not condition on the entire public seed, which would determine $Y$. There is no time condition off $G$, even on flexible or dead buckets, and no condition on a source outside the test class. These hypotheses concern actual executions. Stability of a proposed abstract response function alone says nothing about its implementation cost.

### Two permitted tests

1. **A pair.** For a uniquely satisfiable payload on $n$ bits, use the proper source with words
```math
 p_0=(x,0,0^n),\qquad p_1=(x,1,x).
```
Use the original clauses on the first $n$ names and the ternary AND tables on the products. Here $`N=2n+1`$. The latent record $Y$ may contain the two evaluations of **every** affine row, even the inactive ones, and the two evaluations of the terminal request including its polarity. This permits arbitrary dependence involving all the projected rows together. Knowing only the survivor count or the forced bit is a coarsening. A machine with the stipulated information on any such coarsening also qualifies.
2. **An arbitrary positive payload.** Add the free bit $u$ and deterministic gates so that on every extended word $w$ there is a known linear projection
```math
 (1,w)\longmapsto E_{n+1}(x,u).
```
Use the actual word and all gate outputs as source names. Take $Y$ to be just the list of surviving extended words with their respective terminal evaluations. No individual row that killed a word is included. The list can be large. The machine can be sensitive to a completely unknown statistic of that list. A guarantee on all sufficiently large positive payloads in this version suffices directly.

One explicit second compiler takes the ordinary [power circuit](../experiments/one_activation_body_for_all_hashes_and_parity_masks.py) on $`n+1`$ bits, with the original payload constraints, and pins the whole inner history and marker to zero. Pinning and padding use proper triples by supplying all signs of distinct spare names. Each legal payload and free bit has exactly one extension. The argument ports feeding the mask products give the whole inner tag, with constant and complemented literals allowed by the leading coordinate. Its size is polynomial. For the small control at $`n=3`$ use the more economical set of all nonconstant squarefree monomials in the four original and free bits. Each product has one deterministic AND definition. Multilinear expansion gives the same projection. The outer experiment is unchanged.

The two tests use different promises and require only the indicated source images. Neither needs a signed predictor as an input. Grant [Goldreich and Levin, Theorem 1 and Section 4](https://www.cs.bu.edu/fac/lnd/pdf/hard.pdf#page=4) for the heavy parity comparison. Their Corollary 1 also treats short strings of hard-core bits of a one-way function using Toeplitz matrices. Here the full hidden vector of the first test can have $`2q`$ bits. Its law is **not** claimed to be pseudorandom when supplied alongside a matrix. The observer sees only the public input. The reduction below prices the unknown dependence, the partial clock and the variable-length survivor list. The [earlier passive two-word calculation](removing-the-seed-from-passive-replies-on-two-satisfying-words.md) instead starts with sampled signed responses.

## The single-row comparison

For the pair at width one the two row tests are independent fair bits, as are the two mask evaluations. The latter are independent of the former. Call a pass of the row $`+1`$, and denote the two such signs by $a$ and $b$. Write $c$ for the sign of agreement of the terminal evaluations. The two events in the opening test have probabilities $`1/2`$ and $`1/8`$ before conditioning on forcing. On a forced history the weights are therefore $`4/5`$ and $`1/5`$. The difference between the two conditional densities is

```math
 2\frac{1-ab}{2}-8\frac{(1+a)(1+b)(1+c)}{8}
 =-(a+b+2ab+c+ac+bc+abc).
```

These seven characters are all usable. If a row part is nonconstant its frequency is $`(1,p_0)`$, $`(1,p_1)`$ or their sum. In the first two cases read $x$ in the original positions. In the last case read $x$ in the product positions. The terminal comparison alone has frequency $`(E_N(p_0)+E_N(p_1),0)`$, with the same sum visible in the linear field block. No witness is needed to **list** heavy characters. The word recovered from each candidate must pass the actual payload.

At this width each of the two events has unconditional mass at least $`1/(16q)`$, while $`\Pr(G)\le18/q`$. Hence each has mean time at most $`288B`$. A known inverse-polynomial total variation gap survives up to a constant factor at a polynomial cutoff by Markov. With the tail represented by one additional outcome, some time bin has an inverse-polynomial gap. The density identity gives a coefficient of magnitude at least an eighth of that gap in the indicator of that bin. Try all bins, using fresh bounded runs. A parity list on the row and mask together, or conditioning on all other seed bits by averaging, suffices. The [Lean file](../lean/SignedClockCharacters.lean) checks the seven-term comparison and the factor eight. Below is the proof without specifying even this particular count comparison.

### A necessary input distinction

Delete just the $n$ product names, keeping $`(x,u)`$. The two conditional masses are unchanged. At width one the public coefficient of $u$ is one on every singleton and zero on every double. Reading it and delaying by one tick gives perfect separation for every $x$. The sole frequency of this pulse is now the known free coordinate, so the decoder loses its premise. In fact, on nonempty buckets at any width, having at least one nonzero entry in that column is equivalent to having one survivor. A count signal asserted on this bare source family alone supplies no such inversion argument.

### Why a mean gap alone would be misleading

For a printed source of length $N$, flip $`2N`$ fair bits. Only on all zeros run a padded exhaustive test of the actual bucket size, and on a singleton add $`2^{2N}`$ more steps. The enumeration of the $`2^N`$ words has polynomial expected cost under this rule, including the arithmetic of the loop counters. Use a fixed schedule for the extra loop, scaling its charge by a polynomial factor if needed. Between the two conditional populations the mean times differ by at least one tick, yet the distributions have total variation at most $`2^{-2N}`$. Policies with just this difference of means would exist regardless of the difficulty of SAT. If instead there is a polynomial bound on a conditional moment of order $`1+\gamma`$ for fixed $`\gamma\gt0`$, a polynomial cutoff can preserve an inverse-polynomial mean gap, since the missing mean above $R$ is at most the moment divided by $`R^\gamma`$. Bounded means separated on this truncated range then imply a total variation gap by division by the range.

## Turning unknown timing dependence into a usable signal

Take either permitted test. We give quantitative losses to avoid any promise of a hidden oracle or an unknown polynomial. For existence of a uniform algorithm it is enough to fix valid polynomial bounds once. We can round $B$ up to an integer and take an explicit rational lower bound for the information.

### Truncation and random signing

At each width in the forced population compare the conditional law of $T$ given $Y$ with its law given just the width. Let $`\eta`$ be their average total variation. Couple $T$ to a variable $`T'`$ with the latter law independently of $Y$ given width, using a maximal coupling for each $Y$. The unconditional disagreement rate in this population is $`\eta`$. This is only a comparison of laws. The simulator does not generate such a coupling. By adjoining $`T'`$ and the disagreement indicator,

```math
 \delta\le I(T;Y\mid m,G)\le
 H(T\mid T',m,G)
 \le h_2(\eta)+\eta\log_2\big(e(1+B/\eta)\big)
 \le (B+6)\sqrt\eta .
```

Here $`h_2`$ is binary entropy. On disagreement the mean of $T$ is at most $`B/\eta`$. The entropy bound for an integer with given nonnegative mean follows by comparing with the geometric distribution of that mean using nonnegativity of relative entropy. For the last inequality use $`h_2(y)\le y\log_2(e/y)`$, $`\log_2(1+B)\le B`$ and $`y\log_2(1/y)\le(2/(e\ln2))\sqrt y`$. The zero endpoint follows by continuity.

Put

```math
 \epsilon=\left(\frac{\delta}{B+6}\right)^2,\qquad
 R=\left\lceil\frac{4B}{\epsilon}\right\rceil,\qquad
 T_*=\min(T,R+1).
```

Run at most $R$ steps and return the last code on timeout, also when the program never halts. On $G$ the two tails together cost at most $`2B/R`$ in average variation, so the new average is at least $`\epsilon/2`$. At each width let $`P_Y,P`$ be the two capped clock distributions on the forced population. Cauchy–Schwarz gives

```math
 \mathbb E[\|P_Y-P\|_2^2\mid G]\ge\epsilon^2/(R+2).
```

Pick a uniform binary key of the length of the code for $`R+1`$. Take the sign of its parity against $`T_*`$. Use one fixed key within an attempt. For a given key let $f$ be the expected sign at each full history over the fresh execution coins. For analysis only let

```math
 g=\tfrac12\,1_G\big(
       \mathbb E[f\mid m,Y,G]-\mathbb E[f\mid m,G]\big)
```

where conditional means on the right refer to the forced population. Set $g$ to zero everywhere else. It is bounded by one, has mean zero at each width and depends on the history only through the stated latent record, width and forcing. Orthogonality of signs (also [the sign averaging lemma](../lean/SignedClockCharacters.lean)) and the lower bound on force yield

```math
 \mathbb E_{\mathrm{key},\mathrm{history}}fg
 =\tfrac12\Pr(G)\,\mathbb E[\|P_Y-P\|_2^2\mid G]
 \ge C=\frac{3\epsilon^2}{64q(R+2)}.
```

Everything needed on the actual machine so far is a key, a step counter and a sign. No estimate of any conditional distribution is required.

### Replace one whole block

Write the independent row and terminal blocks as $`A_1,\ldots,A_q`$. Draw a second independent copy. In the second factor of $`fg`$, replace the blocks in order by this copy, keeping the key and width controls fixed. The last expectation is zero since $g$ is centered at fixed width and is unaffected by which controls represented it. Every difference is an average covariance on a single uniform block. More explicitly, fix all original and second-copy blocks except the one being varied, indexed by $i$. Let $f_i$ use all the other original blocks and $g_i$ use the first $`i-1`$ replacements and later originals. Then for a uniform index the telescope gives

```math
 \mathbb E\ \mathbb E_{A_i}\left[
 (f_i-\mathbb E_{A_i} f_i)g_i\right]\ge C/q .
```

The two functions need not see the same other blocks. Only the first is ever sampled by the algorithm.

In the pair test, $g_i$ depends on at most two linear readings of this block. This works even for inactive rows in the latent record. Every nonzero frequency in their span recovers the unknown word as in the single-row test. For a terminal block the two vectors are $`(E_N(p_b),1)`$, $`b\in\{0,1\}`$. Take $`K=2`$ and there is no discarded tail.

In the arbitrary-list test take an integer $`K\ge2`$ just large enough that $`4(3/4)^K\le C/(2q)`$. This is logarithmic in $n$. For sufficiently large $n$, $`K+1`$ is at most both the inner and outer tag capacities. The finitely many smaller inputs can be decided directly. Here are the precise conditional checks.

* For an inactive row the covariance is zero. For an active row form the parent list satisfying all the other activated rows used in $g_i$. On a parent of size at least $K$ take any $K$ distinct members by a fixed rule using only those rows. Their passing bits on the fresh row are independent and fair. Indeed a dependence of the augmented words would project to a zero sum of distinct inner tags, impossible by the short-sum proof below. Independently their $K$ terminal evaluations are fair independent bits by the outer tag. For forcing with a specified answer, none of the $K$ may both pass and have the opposite answer. Thus the joint probability of a large parent and forcing is at most $`2(3/4)^K`$. This calculation averages over the fresh row **and** the independent mask, before fixing those values. It does not assert that bound separately for each mask.
* For the terminal block, form the actual survivor list under the rows in $g_i$. If it has at least $K$ words, forcing costs at most $`2^{1-K}`$ by the same independent tag readings.

These events cost at most $`4(3/4)^K`$ in the covariance, since $`|f_i-\mathbb E f_i|\le2`$ and $g_i$ vanishes off forcing. On smaller parents $g_i$ depends on at most $K$ linear readings. At an active row these determine the whole remaining list, since the mask and all other rows on its side of the comparison are fixed. At the terminal block the survivors are fixed and the readings give their answers. No distributional assumption on the observer after seeing the data is used.

### Every needed nonzero frequency decodes

Use normalized binary Fourier coefficients. A bounded function of at most $K$ linear readings has support in their span, of size at most $`2^K`$, and every coefficient has absolute value at most one. The constant coefficient disappears in the covariance.

For an active row, a frequency in this span is a sum of augmented vectors $`(1,w)`$. Project to the corresponding sum of inner tags. For the terminal block use the sum of outer tags directly, keeping the parity of the number of summands. In both cases any nonzero frequency with such a representation gives at least one actual payload word.

For clarity, to use the [short odd decoder](one-witness-from-the-average-over-forced-histories.md#every-point-of-a-small-affine-hull), toggle the constant component if the number of summands is even. This toggles inclusion of the zero word and gives at most $`K+1`$ distinct summands. Decode and toggle back. A nonempty even set cannot sum to zero, since the resulting odd set would have the same tag as the singleton zero, contradicting uniqueness. An odd sum already has leading bit one. For the outer decoder check the decoded extended words and extract the original assignment. For the inner decoder the free bit is discarded. Every proposed payload is verified, including on malformed frequencies. In particular the XOR of two witnesses is **not** treated as a witness.

Let $Z$ be the largest absolute nonconstant coefficient of $f_i$ among modes from which this test can obtain a verified word, zero if none. Its definition uses the original side only. By the expansion just given, the small-parent covariance is at most $`2^K Z`$. Hence

```math
 \mathbb E Z\ge \frac C{2q\,2^K}=2\beta,\qquad
 \Pr[Z\ge\beta]\ge\beta .
```

All parameters have polynomial reciprocal cost. The probability is over one ordinary width draw, the other original blocks, the key and the index. The large-parent sets on the auxiliary side have disappeared. There is no need to identify the row that changed the comparison. The [Lean reductions](../lean/SignedClockCharacters.lean) `oneRow` and `replaceBlocks` check the bounded expansion and the telescope under their stated hypotheses.

## Paying for the clock and returning a signed answer

Given the original side, sample signs at legal settings of the one block, with the other blocks fixed. For dimension $d$ choose $l$ with $`2^l-1\ge4(d+1)/\beta^2`$, minimal up to one extra bit. Draw $l$ independent uniform $d$-bit vectors. Probe all their nonempty subset sums and the translates by each coordinate unit, running the clock from scratch even on repeats. Guess the $l$ parities of a heavy mode against the vectors. At the correct guess the expected unshifted signed average is its coefficient. The shifted ones are that same coefficient times the corresponding signs. For each shift separately the terms are pairwise independent, since distinct nonzero subset indices over the binary field are linearly independent in pairs. Variance and the union bound recover every relative sign with probability at least $`3/4`$. Both signs of the coefficient work. Enumerate all the guesses by Walsh sums. Conditional expectation of the time per measured pulse on this new distribution is **not** assumed. Every one of $`(d+1)(2^l-1)`$ measurements simulates at most $R$ steps.

The [implementation](../experiments/recovering_a_witness_from_an_unsigned_public_duration.py) takes a bounded simulator as a premise. The simulator runs the fixed uniform program for a fixed number of steps or until it halts. This needs only a counter and ordinary polynomial simulation overhead. No access to a fictitious transition table implementing a useful answer for free is licensed. One attempt includes preparing the public chart and signed trials, choosing the key, measuring each call including setup, evaluating Walsh sums, decoding, and verifying every proposal until success or exhaustion. All costs are polynomial even on entirely unpromised inputs. With the premise, one attempt yields a verified payload with probability at least $`3\beta/4`$. Repeat to constant success.

For an original requested history, first form the proper payload requiring the original clauses and its particular active affine rows. Introduce parity prefixes deterministically, padding narrow clauses in all signs. A contradictory constant row can be handled by a fixed contradiction. For the second test this is the entire preliminary reduction. For the pair test, isolate a unique payload word first. Use the same binary width law and independent affine rows, conjoining the selected prefix with unique circuit extensions. On a positive input of length $a$ the singleton probability is at least $`3/(32q_a)`$ by the [second factorial moment bound](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced). Run the bounded extractor even if the resulting instance is unpromised. Check each proposed word through the restrictions. A polynomial number of independent attempts gives at least half success on every nonempty original bucket, with polynomial worst-case time. This reduction uses ordinary fresh compilations and calls on the test class. Access only to timings already collected on one instance would not suffice.

On success compute the requested mask bit on the recovered original word, extend the gates and verify the supplied signed trial. On failure return a fresh fair bit. At either forced sign the resulting conditional correlation is at least half. Flexible and dead cases cost no more. The whole argument grants only the observer program. In particular it does not grant a way to obtain a first satisfying word as preprocessing.

### Why the information test is also necessary at the level of existence

If a general BIAS reader exists, cap its conditional time at $`\lceil4B/\delta\rceil`$, guessing fairly on timeout. The forced correlation retained is at least $`3\delta/4`$. Pad the finite simulation to a fixed schedule and let its answer control just one last tick. Given the width and forcing, the correct answer is still fair because of the independent polarity, and is a function of $Y$ and the width. A binary prediction with this advantage has inverse-polynomial information, by the binary entropy bound on its error (or by conditioning on the predicted bit and using concavity). Thus the timing test using the full record is equivalent at the level of existence. To get the more specific count-only signal, a verified search on arbitrary payloads also suffices. Test the existence of **two** different words in the supplied bucket by a proper verifier, and control the final tick by that one-sided test. Use constant amplification. On the pair at width one the singleton versus double timing gap is then constant and independent of the requested polarity.

This gives ways to replace the operational assumption. It supplies no general program realizing them. The [classical extraction implication](one-witness-from-the-average-over-forced-histories.md) still needs a real source-uniform signal. Removal of randomness is a separate requirement for the unconditional objective. Equality of classical and bounded-error quantum polynomial time remains an external hypothesis.

## Finite tests

The [signed clock test](../experiments/check_rank_timing_on_two_signed_products.py) uses an actual polynomial-time statistic on a restricted family. Form the closure at cap three. At width one return the parity of the dimension through degree one after adding the row, using a constant tick count at other widths. A second test reads whether the terminal mask polynomial is nonconstant in the old quotient, before the row. For this second computation require the old quotient to be spanned through the cap by the degree-one classes. In that case products of two linear representatives can always be reduced to linear representatives. Propagate the actual XOR and AND port lists. These tests can be clocked by padding elimination and all operations to a fixed polynomial circuit schedule at each length and delaying by one tick according to the statistic. The implementation checks the tick differences, **not** wall-clock time. It reuses immutable signed clause suffixes, caching repeated reductions only for the test. It never asks for the witness in the observer.

* With true payload word five the seven-name pair has two words, five and $`93`$. Its public body uses $`2\,447`$ names and $`9\,021`$ active clauses. Over all $`256`$ rows and four settings of the separating mask coordinate and polarity, there are $`256`$ dead, $`128`$ flexible and $`320`$ forced at each sign. The first pulse has zero signed correlation. Its only row frequency is $`176`$, the augmented difference. It returns five. The bare control gives frequency $`16`$, only the free coordinate.
* On the terminal block of $`66`$ bits, $`34\,237`$ shifted measurements give the full tag difference and recover the same word. Two separately selected random tapes for the single-attempt wrapper show one miss and one successful terminal call. The supplied-history test restores both external signs for each of the words zero and five, with no claimed word on the two dead trials.
* A nonunique payload with words zero and three gives four extended words, a body of $`19\,197`$ names and $`73\,827`$ active clauses. The measured four-word sum, frequency $`4\,864`$, decodes both payloads. The decoder passes all six nonzero row and terminal modes on the pair and all thirty on this chart. The larger compiler test checks all $`32`$ original-plus-free choices through the inner chart with $`2\,065`$ names and $`8\,253`$ clauses. This last test stops before the larger outer expansion.
* The [separate density check](../experiments/top_degree_cost_of_duplicate_public_bits.py) uses the full eight-bit row and a three-bit terminal restriction, including both polarities. The $`2\,048`$ states give exactly seven nonconstant coefficients in the comparison. Changing the trace on flexible and dead settings leaves the integer-weighted identity intact. The sum is $`-69\,762`$ on both sides. [Six Lean declarations](../lean/SignedClockCharacters.lean) check the stated algebraic steps. The information bound, finite-field argument, scheduling and uniform reductions are mathematical.

```sh
python3 -B experiments/check_rank_timing_on_two_signed_products.py
python3 -B experiments/top_degree_cost_of_duplicate_public_bits.py
```

The restricted statistic does **not** meet the proposed condition universally. The [rank failure on the pair itself](the-missing-top-degree-on-two-public-copies.md) persists despite the products. The first missing operation is to produce a uniform measured distinction on hard positive payloads, or obtain a signed signal by other means.
