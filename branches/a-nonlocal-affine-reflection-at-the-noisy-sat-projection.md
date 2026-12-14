# A nonlocal affine reflection at the noisy SAT projection

**The first reflected word has a direct classical sampler.** It needs one draw from the previous Gibbs law and at most six proposals in expectation, each consisting of three uniform affine solutions. This is a comparison at the actual adjacent incoming state. It does not supply that state at every step.

**The two conditional reflections also fail to implement the full path to vanishing total error.** They can change linearly many sites, but the revealed hard equations distinguish the two sides of the cut in the [intermediate-temperature calculation](the-cost-of-local-quantum-projections-between-noisy-sat-temperatures.md) at `15e04bca7`. This holds even for a class of adaptive thinnings with exact conditional reflections supplied. It concerns individual projection instruments, leaving the final output of an inaccurate product and general quantum preparation separate.

## Which operation is available

Use the same genuine noisy restriction on the expanding five-use YES family, with retained matrix on $N$ sites, $m$ signed rows and $`E(x)`$ received failures. Write $`w=e^{-\beta}`$ and $`\pi_\beta(x)\propto w^{E(x)}`$. The grid interval runs from cell 2777 to 2778. The [original hard-subset comparison](one-affine-solve-prepares-the-genuine-hot-sat-state.md) gives the joint law

```math
 \Pi_\beta(x,K)\propto (1-w)^{|K|}w^{m-|K|}
                      {\bf1}\{x\text{ satisfies }K\}.
```

Thus $`K\mid x`$ includes each correct row independently with probability $`1-w`$, and $`x\mid K`$ is uniform on the nonempty affine fiber $`F_K`$. This is the same algebra as [the affine heat bath on four-site marks](affine-heat-baths-and-fresh-rank-on-the-original-signed-sat-marks.md), at the received sixty-site weights here. The [cubic subdivision passage](native-passage-of-the-affine-mark-bath-on-coupled-cubic-subdivisions.md) uses different masks and signs. We reuse [the conditional variance identity](subexponential-time-to-a-passing-sampled-word-on-the-genuine-common-scope-sat-family.md#comparing-the-parallel-updates-after-deleting-any-signed-rows). The slow mixing of other cluster dynamics, such as [Gheissari, Lubetzky and Peres, Theorem 1](https://arxiv.org/pdf/1702.05797#page=3), concerns a different mean-field Potts distribution.

At a destination temperature load $K$ coherently from the site word by independent controlled rotations. On the resulting two registers take either of the following operations.

1. For fixed $x$, reflect in the positive amplitude vector for $`K\mid x`$.
2. For fixed $K$, reflect in the uniform vector on $`F_K`$.

Reflection here is twice the projector minus the identity. Both fix the joint state with amplitudes $`\sqrt{\Pi_\beta}`$. For the first operation undo the load, reflect in zero and reload. For the second, reversible binary elimination gives a particular solution and a kernel basis. Uniform free bits, a reversible affine map and erasure of the free indices prepare the conditional state. Use a fixed reflection on inconsistent inputs, which have zero joint probability. Uncompute all elimination work. These operations have polynomial cost on both signs, including inverse-polynomial or exponentially small precision by polynomially many bits. As in [quantum simulated annealing](https://arxiv.org/pdf/0804.1571#page=2), taking a high power counts its constituent steps. No free powering oracle is assumed.

## Exact conditional comparison at the first reflection

Start with positive amplitudes of the true preceding law at $`\beta-s`$, $`0\le sm\le1`$. Load at $`\beta`$. Measuring $K$ now gives exactly the law obtained by drawing the previous site word and then using the destination Bernoulli probabilities. The conditional site amplitudes on $`F_K`$ are proportional to

```math
 f(x)=e^{sE(x)/2},\qquad 1\le f(x)\le\sqrt e\lt5/3 .
```

The site reflection is block diagonal in $K$, so the early label measurement is harmless for this particular joint output law. Conditional on $K$, write $a$ for the uniform mean of $f$ on $`F_K`$. The new site probabilities are proportional to $`(2a-f(x))^2`$. To sample, hold the same $K$ fixed across rejections, draw $`x,y,z`$ independently uniformly in $`F_K`$, and accept $x$ with probability

```math
 \frac{(2f(y)-f(x))(2f(z)-f(x))}{6}.
```

Both factors are positive and at most $`7/3`$. The average numerator given $x$ is the desired squared amplitude. Its uniform mean equals the mean of $`f^2`$, by expansion, hence is at least one. [Lean](../lean/AffineMirrorDraw.lean) at `7234ad9c9` verifies the interval, double sum and norm identity as `AffineMirrorDraw.ticket`, `product_ticket` and `mass`. The output site law also applies after unloading the label conditional on the site and then ignoring the label.

Capping at $b$ trials costs at most $`(5/6)^b`$ in total variation. Computing each acceptance and row probability to additive $`\eta`$ costs $`O((m+b)\eta)`$ in the draw, by coupling, in addition to the preceding sampler's error. For rational weights one can instead compare the acceptance in the quadratic extension generated by $`\sqrt{w_{\rm prev}/w}`$. The sampler draws the preceding word **once**. Resampling it at each rejection can reweight the labels.

This comparison has two limitations.

* If the desired output were simply the destination Gibbs draw, ordinary rejection from the true previous draw, accepting with $`e^{-sE(x)}`$, already has probability at least $`e^{-1}`$. Chaining such requests recursively can be expensive. The reflection calculation matches a different output law. It supplies neither a new equilibrium input nor the phase coherence after measurement.
* Dephasing the site input before the reflection changes the conditional law. At fiber size $d$ a definite input stays put with probability $`(2/d-1)^2`$ and moves to each other word with probability $`4/d^2`$. The difference from the coherent draw is visible on both printed controls below.

## Adaptive positive reports and the remaining weights

Allow a polynomial number of tests in any order. Choose the next row $i$ and probability $r$ using only the received input, previous reports and independent recorded randomness. A satisfied row reports a hit with probability $r$ and a failed row cannot report one. Retests are allowed. Stop at any such history. Include the choices in the transcript $T$. For an unhit row set $`u_i=1-\prod(1-r)`$ over its tests, zero if untested. In the conditional site law enforce every hit row and multiply for each failed unhit row by

```math
                      w/(1-u_i).
```

Indeed on compatible words the transcript likelihood has a constant factor for the hit rows and contributes $`1-u_i`$ for each satisfied unhit row. The formula assumes $`u_i\lt1`$. If $`u_i=1`$ without a hit, the row is forced to fail. It is then known and needs no further test. Arbitrary residuals do not justify a uniform affine solve. For one row at $`w=1/5`$ with one test at $`r=2/5`$, the no-hit posterior has failure probability $`1/4`$, against $`1/2`$ for a uniform site draw. Two opposite copies with no tests instead have constant loss. Sufficient conditions based on the individual weights need not be necessary.

Grant the exact two conditional reflections for the adaptive joint law as well. The second one now uses the positive conditional vector on sites given the full transcript. This may itself be hard to prepare. We bound these stronger gates under a coverage condition.

## Reading the old cut from the reports

Let $`M=\Theta(m)`$ count the raw selected rows in the group of the parent argument, $`m_*`$ its retained count and $`E_*`$ its received failures. Use $`A=\{E_*\le.011M\}`$. The stationary probability of $`E_*/M`$ in $`[.008,.014]`$ is at most $`e^{-10^{-6}M}`$ throughout the interval on the same typical event. Knowledge of this group is needed only for the analysis.

Fix $`0\lt\rho\le1`$. Require at most $`.001M`$ **unhit** retained group rows with $`u_i\lt\rho`$ on each possible transcript. The following randomized statistic of the transcript predicts $`{\bf1}_A`$ to error at most

```math
 B=e^{-10^{-6}M}+3e^{-4\cdot10^{-7}\rho M}.                           \qquad (1)
```

To prove this, give each satisfied row an independent uniform $`U_i`$ on $`[0,1]`$. Simulate its first hit when the cumulative probability $`1-\prod(1-r)`$ first reaches $`U_i`$, using fresh coins after that hit. This realizes every adaptive history. Given the site word and the transcript, these uniforms are independent on their individual intervals, since a prescribed history fixes all choices and imposes just the corresponding interval conditions. On hit rows their conditional distributions are known from the transcript alone.

For every hit row in the group draw its uniform within the recorded first-hit interval. Count those at most $`\rho`$, declaring the low-error event if the count exceeds $`\rho(m_*-.011M)`$. Couple the draws to the original uniforms. The ideal count on all satisfied group rows conditional on $x$ is $`\mathrm{Bin}(m_*-E_*,\rho)`$. The deficit from omitting unhit rows, given both $`x,T`$, is dominated by a binomial with $`\lfloor .001M\rfloor`$ trials at rate $`\rho`$, since $`(\rho-u_i)_+/(1-u_i)\le\rho`$ when $`u_i\lt1`$. Thus a deficit above $`.002\rho M`$ costs at most $`e^{-.001\rho M/3}`$ by the doubled-mean Chernoff bound. The ideal count deviates from its mean by over $`.00099\rho M`$ with probability at most $`2e^{-4\cdot10^{-7}\rho M}`$ by the binomial Bernstein bound. Outside these events and the middle band, the count gives the right side. This proves (1) without conditioning a binomial law on an adaptive transcript.

For the ordinary affine reflection take $`\rho=1-w`$. Even a thinning that brings nearly all residual weights back to the known hot range is covered on the important steps. Begin at the first mesh point at least $`.00049`$ past the hot inverse temperature. For large inputs this is at most $`.00051`$ past it. The endpoint argument in [the group estimate](the-cost-of-local-quantum-projections-between-noisy-sat-temperatures.md#why-dilution-across-clouds-does-not-fill-this-interval) still gives $`p=\pi_\beta(A)=o(1)`$ there. Indeed the aligned log advantage starts below $`-.000021`$ with slope below .022, so is still below $`-.000009`$. At every subsequent destination, $`w/(1-u_i)\ge w_{2777}`$ requires $`u_i\ge 1-e^{-.00049}\gt10^{-4}`$. Hence one may take $`\rho=10^{-4}`$ if all but the stated exceptions attain that residual weight or are forced. This grants the conditional operation even when residual signs or extra pins would invalidate a previous hot-state construction.

## The actual reflection cost

For the joint state $`\Psi`$ at a destination, put $`D=({\bf1}_A-p)\Psi`$. The reflection of labels conditional on sites fixes both vectors. For the reflection $R$ on sites conditional on labels, projection onto the conditional vector replaces the factor $`{\bf1}_A-p`$ by its conditional mean. Therefore

```math
 \|(R-I)D\|^2=4\mathbb E_T\mathrm{Var}({\bf1}_A\mid T)\le4B.
```

The inequality compares the conditional mean-square error to the binary statistic above. The corresponding classical resampling flow is exactly the expected conditional variance. At balanced mass the gap of this two-block chain is at most $`4B`$. The bound holds despite the possibility of replacing the entire site word in one step.

Conjugate each pair of reflections into the common site space with zero work by its own transcript load. Use fresh controls for each requested projection and retain the cleaned system space in the error test. We may mix different allowed transcripts by controlled choices because each conjugated gate fixes the same site state and changes the same centered vector by at most $`2\sqrt B`$ in norm. For a coherent choice among gates this is the maximum bound over orthogonal controls. A hybrid over $`T_j`$ calls costs $`2T_j\sqrt B`$, replacing the local disturbance in [the preceding-state test](the-cost-of-local-quantum-projections-between-noisy-sat-temperatures.md#pricing-the-incoming-states-themselves). With $`\epsilon_j`$ the trace norm error on the **subnormalized** yes output at the true preceding positive state, the same finite sum on the remaining mesh gives

```math
             \sum_j\epsilon_j+2\sqrt B\sum_j T_j\ge 49/400 .
```

The [independent angle comparison](the-angle-cost-of-repeatedly-measuring-a-gibbs-cut.md#statement) at `a896856f` sharpens the sum for uneven meshes with maximal step at most $`1/m`$. Use its hypothesis (1) with disturbance $`f_j=2T_j\sqrt B`$ from this same hybrid, retaining the interval from its first mesh point beyond the hot offset. Its equation (2) gives at least $`2.334-o(1)`$ in summed trace error when $`m\sum_j f_j=o(1)`$.

This rules out vanishing total error for polynomially many such controlled calls whenever $`\rho M/\log m\to\infty`$. The theorem is about these phase filters. Merely supplying arbitrary system gates, changing the transcript rule using unreported information about the word, or keeping many rows at insufficient cumulative exposure changes the hypotheses.

## Finite evidence and access

[The checker](../experiments/two_conditional_reflections_at_the_noisy_sat_projection.py) at `bc3e48f87` checks all eight signings on the three masks of a Boolean triangle. The ordinary and adaptive schedules gave 608 positive histories, 464 conditional distributions and 732 exact acceptance prices. It verifies the conditional variance, threshold reconstruction, both reflections, the incoming mass and the dephased law. Dephasing changed all eight ordinary joint laws, with maximum total variation $`12672/3229249`$.

For the [two numbered endpoint controls](observation-noise-moves-the-full-named-sat-witness-transition.md#exact-and-finite-controls), retain the exact signs, 64 measured rows and one damaged target from each print. Independent proposed error vectors conditioned on consistency give the true hot draw on these finite inputs, succeeding on the first proposal in each replay. Then draw the label from that word at the cold weight. The five outputs are the preceding word, the coherent reflection sampled by rejection, the dephased version, the uniform draw on the same fiber, and an independent update by the previous [affine mark code](../experiments/affine_heat_bath_on_received_signed_marks.py) on the received masks.

| Clauses | Hits | Fiber size | Proposals for reflection | Native losses in that order | Conditional total variation after dephasing |
| ---: | ---: | ---: | ---: | --- | ---: |
| 38,760 | 63 | 32 | 18 | 22, 32, 22, 46, 22 | 0.00063458 |
| 51,000 | 61 | 128 | 1 | 51, 63, 51, 49, 32 | 0.00099946 |

The reflection uses a 96-bit threshold, with at most 500 proposals. The finite initialization cap is 50,000. The conditional variation calculation enumerates each realized fiber in the exact quadratic extension, converting to decimals for display. All ten words passed the strict native cutoff 191.25 on the actual clauses. The table gives no success-rate estimate on growing inputs.

For large instances use the [proved hot initializer](surviving-signed-sockets-at-the-last-noisy-sat-cell.md), with a polynomial clock even on the other sign. Stopping before the path fails to give a passing word with more than exponentially small probability on typical expanding YESs. The [supplied path](exchanging-named-words-across-the-noisy-sat-temperature-transition.md#a-conditional-fine-grid-operation) would have joint all-yes probability at least $`e^{-1/2}`$ from the exact start, followed on typical good YESs by a cold draw passing the full verifier with probability tending to one. Neither the first reflected draw nor the unsuccessful precision transfer supplies this path or a total decision algorithm.

Replay `python3 experiments/two_conditional_reflections_at_the_noisy_sat_projection.py`. With mathlib on the pinned Lean 4.19 search path, `lean --trust=0 lean/AffineMirrorDraw.lean` reports only `propext`, `Classical.choice` and `Quot.sound`. The kernel checks the first-draw algebra. The adaptive probability and circuit arguments are separate.
