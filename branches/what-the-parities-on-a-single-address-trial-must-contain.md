# What the parities on a single address trial must contain

December 17 UTC · BIAS · r1877 · family 947.

Allow the [three adaptive old failure lists](three-adaptive-lists-and-four-fixed-lists-at-an-address.md) to be interleaved with probes of **arbitrary parities** of the query, each chosen from the entire history so far.

1. On a realized transcript the remaining character is either fixed or completely fair after granting an explicit exterior. Thus there is a necessary condition on the actual probe masks for even an uncomputable sign test. This applies to reports of arbitrary length.
2. Append an error-correcting encoding before making the signed old input. Except with exponentially small probability the condition specifies an affine set of original words whose dimension is the intersection dimension on that trial. This tolerates a small linear number of probe answers feeding the choice of the three translations and any number of subsequent probes. A single reached transcript can therefore already contain a short list if the intersection is small.
3. Giving a small linear number of independent uniform parities **before all choices** still gives exponentially small signed gain. Uniformity of the individual parities is insufficient. Two with a prescribed sum can determine the sign exactly. This alternative requires the very alignment we lack on unrestricted sources.

These are conditions on a proposed response on the genuine pair. An unrestricted reader can read every coefficient of the print or attempt verified search. No class conclusion follows.

## One reached transcript

As in the [fixed-frequency comparison](three-adaptive-lists-and-four-fixed-lists-at-an-address.md#which-signed-score), let $u$ be the fresh uniform row and $X$ the recoded old word. All reprints have the **same** displacement $`b=u\cdot X`$. The generator's other data are fixed independently of $u$. Freeze all random tapes. Probe rows and translations can be arbitrary functions of this public input and every prior observation. Observations are single binary inner products with $u$ and three complete named lists of failed old clauses at translated rows. Costs of any computation to produce a response, including failures, still apply. We can include a guessed displacement in the coins. The reader has no other access to $u$. For upper bounds the old solution may be granted before the draw.

Designate a set of disjoint center trees in advance, with either truth value. After observing the path, let $S$ consist of those designated centers where **both** incident clauses are blocked by their two neighbors on all three reached translations. This check needs only $u$ and the reached masks. It does not need $X$. Each such center can flip without changing any named failure at these masks. No two centers share a clause.

Write $T$ for the transcript augmented by the tapes, $S$ and every bit of $u$ outside $S$. Let $H$ be the matrix of all parity probes actually asked, restricted to $S$. Subtract the known exterior from the answers to get $a$. Conditional on $T$, the interior is uniform on
```math
                        \{v:Hv=a\}.
```
Indeed, change the interior to any solution of this system. At each step, unchanged earlier answers give the same next test. Each probe answer persists by its equation. Each list persists by blocking. The definition of $S$ is unchanged, since it uses only neighbors outside the designated centers and the same choices of masks. Conversely each reached probe has to give the recorded answer.

The affine restriction in [Kannan, Mossel and Yaroslavtsev, version two, proof of Theorem 3.4 part 2](https://arxiv.org/pdf/1611.01879v2#page=11), also [Kannan, Mossel, Sanyal and Yaroslavtsev, CCC 2018, proof of Theorem 14 part 2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol102-ccc2018/LIPIcs.CCC.2018.8/LIPIcs.CCC.2018.8.pdf#page=11), suggests taking a constant Fourier coefficient on this fiber. Here the matrix, the remaining coordinates and all three earlier nonlinear observations depend on the path. The preceding induction is needed to apply that calculation.

Write $W$ for the binary row space of $H$. If $`X_S\notin W`$, a kernel vector flips the character and pairs all terms to zero. Otherwise the character is constant. [Lean 4.19](../lean/AdaptiveProbeFibersAtTheGenuineRoot.lean) checks these two finite sums at trust zero under the respective translation hypotheses, with standard axioms. In particular, for an independent fair bit $B$,
```math
 2\,\mathrm{TV}((T,b),(T,B))
 =\mathbb E\left|\mathbb E[(-1)^b\mid T]\right|
 =\Pr[X_S\in W].                                               \qquad (1)
```
Any bounded signed difference in the three-report model is at most the right side in absolute expectation. In particular if one randomly chosen proposed bit determines the transcript, run that random proposal and include it in the tapes. The response times its proposed sign estimates half the two-score difference. The upper bound applies although the actual tester lacks the added exterior. No trial is conditioned on a correct proposal or on a good guess. Equality in (1) concerns the augmented observation.

## Protect all original directions

For original word $x$ of length $n$ let $`y=(1,x)`$, and write $`D=n+1`$. Use a public binary matrix $G$ with $N$ rows, for which every nonzero message maps to weight at least $`N/4`$. For example use the [binary field evaluation and inner characters](two-address-reprints-can-test-a-whole-list-of-coefficient-changes.md#small-agreement-without-the-prime-field-premise). Take a binary extension field of size $Q$ the least power of two at least $`2D`$. Use the bits of $y$ as the coefficients of a polynomial of degree below $D$. At each field point take all $Q$ binary linear functionals of the value. For a nonzero polynomial at most $`D-1`$ positions vanish. Every other position gives exactly half ones. Repeat this whole matrix any polynomial number of times.

Print these affine bits as additional old positions by ordinary XORs and copies, with constants and the usual proper padding fixed uniquely. Apply the [pair recoding](three-adaptive-lists-and-four-fixed-lists-at-an-address.md#the-recoding) to the resulting proper source. Use a center of a positive block of the corresponding bit for each coordinate, with disjoint blocks for repetitions. Thus the designated center word is $`Gy`$. No conditions are imposed on the other measured bits. For a linear fraction of centers in the enlarged size one can first build just one copy of the circuit, then repeat the designations using extra opposite blocks until $N$ dominates the initial recoding size. This costs polynomial size and gives the same signs and unique extension. Its layout is known to the generator. The query still changes the same two private chains and the actual response is still compared to one shared fair displacement.

Put $`p=6561/16777216`$ and $`r=1-p`$. For a fixed policy seeing just the three named lists and no probes, every subset $J$ of designated centers satisfies
```math
                           \Pr[S\cap J=\varnothing]\le r^{|J|}.      \qquad (2)
```
Use the previous [conditional shell proof](three-adaptive-lists-and-four-fixed-lists-at-an-address.md#three-rounds-including-adaptive-choices) tracking $J$. A center surviving all shells lies in $S$. There are no direct reads now, so in the product estimate replace the factor $`1-t/2`$ on a current charge $t$ by $`1-t`$. The conditional inequality is unchanged since the survival probability times the next charge is at least $t$. At the end the product is exactly the indicator of no survivor. This argument never uses the value of the center bit in $X$.

Suppose at most $s$ binary probe answers are used before the final translation. Guess their padded string and simulate the mask choices on each guess, using the actual named lists. For fixed guesses this is a list-only policy. Aborts and malformed or unused paths can be completed arbitrarily. The true sequence is one of these paths. Thus, even though $S$ adapts, a union bound from (2) gives
```math
 \Pr[\mathop{\mathrm{rank}}\nolimits G_S\lt D]
 \le 2^s(2^D-1)r^{N/4}.                                      \qquad (3)
```
Here $`G_S`$ keeps rows in $S$. A rank loss misses the entire support of at least one nonzero codeword. The bound is exponentially small for instance with $`s+D\le pN/8`$. The same calculation works for a menu of $`2^s`$ complete list-only policies, including if an unrestricted computation made the choice. In that last case (1) still separately requires that the probe and list model describe **all** access to $u$.

The actual cost of feeding answers into the choices admits a more precise version. Write $`V_i`$ for translation $i$ and $`R_i`$ for the resulting list. With the tapes $C$ fixed define, on reached paths,
```math
 L=\sum_{i=1}^3 -\log_2\Pr[V_i\mid C,V_{\lt i},R_{\lt i}].
```
The rank loss is at most the right side of (3) plus $`\Pr[L\gt s]`$ without a probe cap. To see this, sample each next translation from that conditional distribution without using the probes, choosing anything on histories of probability zero. This is a randomized list-only policy. At fixed tapes and row, its probability of matching the original path of masks is exactly $`2^{-L}`$. Apply (2) and the rank union bound to this comparison law. The conditional distributions in this argument need not be computable. One can also bound the tail by $`\mathbb E L/s`$ for $`s\gt0`$. This accounts for mask choices predictable from earlier lists even when the probe transcript is long.

On the good rank event form the affine set
```math
 \mathcal A=\{z\in\mathbb F_2^n:G_S(1,z)\in W\}.
```
It may be empty. Otherwise its dimension is exactly
```math
             \dim\left(W\cap G_S(\{0\}\times\mathbb F_2^n)\right).
```
This follows by subtraction and injectivity of $`G_S`$. The set and dimension follow by binary elimination on the reached probe masks. If the original joint total variation is $`\delta`$, the chance that a single reached transcript gives a good rank and $`x\in\mathcal A`$ is at least $`2\delta`$ minus the charged rank loss. The same statement uses the absolute signed residual in place of $`2\delta`$ when only that residual is promised. This is a necessary inclusion, with **no orientation guess and no alphabet restriction**. It differs from [computing compact label correlations](recovering-the-old-word-from-shifted-address-pairs.md#opposite-signals-on-observable-labels).

In particular if the intersection dimension is always logarithmic, the included list is polynomial in size on each good trial. If truncating to that case, subtract the probability of exceeding the cap too. Only exact checking on the old formula can certify any listed word, and all costs for wrong guesses and rejected trials remain. A full set of coordinate queries gives $W$ equal to the entire space and the affine list can then consist of every raw word.

The early feedback charge is needed. Reading the two neighbors in the outgoing center edge before the first translation lets the reader set them both to their literal-false values there. The failure bit then reveals the center. All these probes avoid center coordinates. This can empty $S$ without ever probing a center. It respects (1), and defeats a claim of full column rank with no price for the chosen shifts.

## A bound before drawing the reports

Suppose all probe rows lie in the row space of a prescribed binary matrix $M$ with $h$ rows, fixed independently of the query. Give the whole answer $`Mu`$ first. The reader can choose subsequent masks from that information, the earlier lists and all available public data. For a vector $v$, let $`v_*`$ denote its restriction to the $N$ designated centers. Every signed residual satisfies
```math
 |\Delta|\le
 \sum_{\lambda\in\mathbb F_2^h} r^{\lvert(X+M^{\mathsf T}\lambda)_*\rvert}.       \qquad (4)
```
The exponent is Hamming weight. For fixed reply $a$, run the reader with that reply and let $`f_a`$ be its bounded response to the lists. Expand the indicator of $`Mu=a`$ in binary characters. For each frequency $`\lambda`$ the resulting character of $u$ has target $`X+M^{\mathsf T}\lambda`$. Its correlation with $`f_a`$ is bounded by (2) on the support of the designated part, since one surviving center of coefficient one cancels it. The sum over replies cancels the normalization $`2^{-h}`$. No second factor for adapting to those replies is needed.

For independent uniform probe rows, even if the policy sees the entire matrix, the mean absolute residual conditional on the matrix is bounded by
```math
                 r^{N/4}+(2^h-1)(1-p/2)^N .                      \qquad (5)
```
Each nonzero linear combination is uniform on the designated positions, and the zero combination uses the distance of the affine message. This is exponentially small for $`h\le pN/4`$. Neither the proximity term in (4) nor the joint hypothesis in (5) can be dropped. With $X$ known, one uniform row and that same row plus $X$ are each uniform. Their replies determine the displacement exactly. For an unrestricted signed reader, constructing this alignment without the word is the unresolved step.

## Finite checks

The [test](../experiments/checking_adaptive_linear_readings_after_address_failures.py) uses both signs of a small affine encoding. For two message bits, all eight affine evaluations give target masks $`102`$ and $`90`$. In the signed old source of $`245{,}760`$ sites and $`2{,}503{,}719`$ clauses, the eight selected trees are disjoint. On the chosen exterior, each neighboring pair goes through the three safe settings. All three named lists remain unchanged on the entire eight-bit cube. The test handles private zero modules by their fixed zero assignment. This check is conditional on the displayed exterior and does not estimate its probability. The control using early knowledge of neighbors reads every center.

On both cubes the check takes all $`65{,}536`$ ordered pairs of probes and all their nonempty reply cells. Two independent uniform probes give absolute conditional sign $`765/65536`$ on average. Indeed each of the three nonempty sums of probes can equal the target in $`256`$ ways, with three pair intersections of size one and no triple intersection. Exactly $`18`$ successful ordered pairs leave two affine candidates. Fixing the sum instead gives one, with both individual probe distributions unchanged. Asking for that sum only if the first answer is one and repeating the first row otherwise gives $`1/2`$.

The reduced signed control uses the same [two active sites](three-adaptive-lists-and-four-fixed-lists-at-an-address.md#checks) but rows $`12`$ through $`15`$ and offsets $`0,1,2`$. All three lists on the $`1305`$ designated old rows are identical across this cube. The proposed displacements give calibrated signs $`1/8`$ and $`-1/8`$, so the common fair score is zero. Whenever a sum of the queried parities gives the required sign, use it for orientation. Otherwise use a fair sign. The three resulting true-minus-fair scores are $`9/128`$, $`1/8`$ and $`1/16`$ respectively. Here direct inspection of the small pinned source gives the target. The masks are generator choices. This does not establish a layout-free score on arbitrary inputs.

The archived run from 5075e2387 checked both words on every one of the $`4{,}615{,}660`$ numbered clauses on each of the twelve prints.

```sh
python3 -B experiments/checking_adaptive_linear_readings_after_address_failures.py --literal
```
