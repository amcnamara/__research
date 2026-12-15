# Checking a short list at one random slope of the public reader

December 15, 2026. QBIAS, family 947. Use the [same data access](returning-from-a-neighbor-with-the-original-clause-reflections.md#model-and-an-upper-bound), with arbitrary auxiliary work and coherent controls of the clause reflections. We extend the unique-solution comparison in two ways. Buckets can have many solutions. The upper bound on returning a verified word now gives an algorithm extracting a **larger** verified probability from the very circuit being tested.

Suppose the number of source solutions is at most $`2^{(1-\xi)n}`$ for some fixed $`\xi\gt0`$. This includes sources of bounded occurrence with every name used, by the [disjoint-clause count](simulating-moving-clause-tests-after-eliminating-the-public-hash.md#the-geometry-on-forced-histories). Use the original public history law, with a uniform free basis chosen independently after the affine hash is fixed. Consider one preparation on the free register, with polynomially many controlled tests at common nondecreasing slopes $`u=e^{-\beta}`$ and an actual raw-word verifier. The direct signed mean $`p_{\rm raw}`$, given forcing, is the probability of outputting a verified word. The reader may also require a work flag, and uses a fresh fair answer if it fails. The order and clock may depend on both trials, the mask and the basis. The slope changes used in the sampling rule are public, fixed before measuring the trajectory.

For each fixed $`A\gt0`$ we can choose effective constants $`C,L`$ depending only on the clock, $`A,\xi`$. A different reader runs the **same** preparation up to one sampled prefix. It measures the free register and verifies all candidates within $L$ bit changes. If one succeeds it returns its mask sign, otherwise a fair bit. With its corresponding signed mean $`p_{\rm list}`$,
```math
 p_{\rm raw}\le
 \frac{C^2\log^2 n}{2\xi n}\,p_{\rm list}+n^{-A}. \qquad (1)
```
Thus any inverse-polynomial raw success with specified exponent gives a factor $`\Omega(n/\log^2 n)`$ gain in probability by a single such measurement, allowing polynomial extra classical work. This is a statement about a preparation and its changed output test. The list reader does not itself have the raw-word restriction. One cannot iterate the gain without justifying that premise anew.

[Theorem 3.3 of Bennett, Bernstein, Brassard and Vazirani](https://arxiv.org/pdf/quant-ph/9701001#page=7) tracks the accumulated squared query mass when changing oracle answers. Here all gates stay public and unchanged through the measured prefix. The weight is determined by the motion of the solution rays, so it does not count repeated visits at one slope. [Boixo, Knill and Somma, version one, Theorem V.1](https://arxiv.org/pdf/1005.3034v1#page=22) uses approximate eigenphases and reflections to follow an eigenpath. We have reflections on individual public clauses. No reflection about the solution subspace is supplied.

## Why the balls are disjoint

For a pre-mask seed $`\sigma`$ let $X$ be the number of surviving words. By the [forced-mass identity](one-witness-from-the-average-over-forced-histories.md#how-often-the-next-bit-is-forced), the conditional probability of $`X\gt n^K`$ is at most $`n^{-K}/p`$, where $`p\ge3/(32q)`$ is the unconditional probability of forcing. Choose $K$ large enough for the desired additive error. No approximation algorithm for $X$ is needed. Width $`m\gt(1-\xi/2)n`$ contributes exponentially little by the expected survivor count. Otherwise the free dimension $d$ is at least $`\xi n/2`$.

Write the hash solutions as $`x=b+Ry`$ in this basis. The set $S$ of true surviving free words is fixed as a set of physical assignments before choosing the basis. Any two distinct ones have difference uniform nonzero in the free coordinates. The restriction of any nonconstant literal to the hash solution space likewise has a uniform nonzero linear part. A binomial tail bound and union bound over at most $`n^{2K}`$ pairs and $n$ original names give, except with exponentially small probability, distance at least $`d/3`$ between every pair and weight at least $`d/3`$ for every nonconstant literal's linear part. These tests condition on actual forced histories. Their validity does not depend on a decoding promise. For each fixed $L$, the Hamming balls $`\mathcal B_L(s)`$, $`s\in S`$, are then disjoint at sufficiently large $n$.

## Measuring a prefix

Write $`b_0=C\log n/d`$ using natural logs. A test before $`\beta`$ first falls to $`b_0`$ or below changes the vacuum times arbitrary work by at most $`2\exp(-b_0d/3)`$. Indeed either the forbidden pattern is impossible on the hash, or it tests at least one nonzero form by existence of a survivor. The [zero coset formula](simulating-moving-clause-tests-after-eliminating-the-public-hash.md#physical-implementation) then gives the bound. Telescoping over $T$ visits leaves error at most $`2T n^{-C/3}`$ in vector norm. We may take $C$ large enough to pay also for the polynomial number of survivors. Use $`\beta=b_0`$ as a virtual entrance after these visits and zero as a virtual exit after the last visit. No physical gate is needed at either endpoint. In the empty remaining schedule these endpoints give just one interval.

For any $`s\in S`$, let $`G_s(\beta)`$ be the tilted word with angle coordinate $`\tau=\tanh(\beta/2)`$ as in the previous note. For the current pure joint vector $`\psi`$ define the root sum of squares
```math
 H(\beta,\psi)=\left(\sum_{s\in S}
 \|(\langle G_s(\beta)|\otimes I)\psi\|^2\right)^{1/2}.
```
The work includes every flag, with no division by a branch probability. We use no orthogonality assumption on these tilted words. Each visit preserves $H$ at its own slope since the controlled data operations fix each of the rays and act unitarily on the work there. The entrance value is at most
```math
 \sqrt X\left(2T n^{-C/3}+2^{-d/2}(1+b_0/2)^d\right).
```
At the exit its square is the actual probability of measuring any survivor before further work checks.

Index consecutive changes in the remaining $`\beta`$ by $i$, with lengths $`l_i`$ totaling $`b_0`$. Between these two slopes the state is $`\psi_i`$. To sample the prefix, draw $i$ with probability $`l_i/b_0`$ and measure at that point, counting any nearby checkable word. Let $`p_i`$ be the chance of landing in the union of the balls. All visits at the same slope can be grouped together.

### Pricing the change

On its own ball the norm of a chord of $`G_s`$ is at most $`\sqrt d\, l_i/2`$ by the speed calculation in the [single-solution proof](returning-from-a-neighbor-with-the-original-clause-reflections.md#model-and-an-upper-bound). Cauchy–Schwarz with arbitrary work and disjointness show that all these restricted chords together change $H$ by at most
```math
 r_i=\frac{\sqrt d}{2}l_i\sqrt{p_i}.
```
For the tails, the norm of a tilted word outside its ball is at most
```math
 \left(\binom d{L+1}\right)^{1/2}\tau^{L+1}
 \le (\sqrt d\, b_0/2)^{L+1}
```
by the union bound on $`L+1`$ simultaneous errors in the product measurement. Thus we can add $`2\sqrt X(\sqrt d\, b_0/2)^{L+1}`$ per interval, including virtual ones. After fixing $`K,C`$, choose $L$ to absorb $`T+1`$ such errors to the desired inverse power.

Summing intervals and applying weighted Cauchy–Schwarz gives
```math
 \left(\sum_i r_i\right)^2\le
 \frac{d b_0^2}{4}\sum_i \frac{l_i}{b_0}p_i. \qquad (2)
```
There is no factor $T$ in (2). [OnePrefixOfMonotoneClauseReflections](../lean/OnePrefixOfMonotoneClauseReflections.lean) checks the disjoint vector sum and the finite path inequality, including zero-length intervals. If the total error already exceeds the final norm the bound with an additive error is immediate.

Square the bound on the exit, using the entrance and tail bounds with spare powers. Average over the actual conditional distribution and charge bad seeds by one. This proves (1) since $`d\ge\xi n/2`$. One can compute clipped log-slopes and sample the intervals to arbitrarily small inverse-polynomial probability error using polynomial bits. A short interval with an inaccurate relative length pays only its absolute probability error. We assume the same polynomial-time parameter access as for the preparation. All $`O(n^L)`$ candidates are checked on the source and the supplied affine rows. The test is capped also on dead and flexible histories. Retaining all random bits and classical calculations and reversing the complete computation permits the [usual clean extraction](one-witness-from-the-average-over-forced-histories.md#one-coherent-attempt). On forced histories all accepted words give the required sign.

At the **single** slope $`\beta=\log n/n`$ the entrance calculation needs no early visits. Use just the change from that slope to zero and sample the final state. Before averaging, the leading multiplier in (2) is
```math
 d\log^2 n/(4n^2).
```
At this scale radius one alone gives the same upper bound plus $`o(\log^2 n/n)`$ for a single survivor. For many survivors one can use any sufficiently large fixed $L$ as above.

## Finite check

[The replay](../experiments/measuring_one_prefix_of_a_cubic_reflection_schedule.py) independently constructs a proper twelve-bit input with 44 signed ternaries, three active hash rows and 17,937 activation names. Words 375 and 659 survive at distance nine in free coordinates. Both polarities and both sign trials are checked with a mask where their answers agree and one where they differ. Coherent controls retain four work states throughout. In a 720-visit schedule from $`\beta=0.08`$, raw success is $`0.00774743`$, one sampled prefix with radius one succeeds with probability $`0.0441365`$, and the total chord tail bound for radius four is $`1.61\cdot10^{-6}`$. The test includes cases where the finite upper bound exceeds one. The asymptotic gain starts after the entrance and exceptional masses are small.

For a negative control, put two targets at distance two. At zero their derivative vectors have two shared coordinates. The squared norm of the stacked derivative on the two balls in nine dimensions is $`2.75`$ instead of the single-target $`2.25`$. The disjointness argument cannot just be omitted.

No positive $`p_{\rm raw}`$ on general sources follows from this bound. Making the preparation produce enough nearby mass remains the problem.
