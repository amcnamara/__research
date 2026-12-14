# Checking every power of the shared signed SAT clock

The [simultaneous return](one-return-clock-for-single-and-touching-signed-sat-checks.md) uses one time per pulse. On the 239-site control its two lists of 1,134 integer powers are stable under independent absolute errors up to $`2^{-53}`$ in every duration, using the intended exact energy at each input. This covers the entire fitted correction boxes. The resulting high ground overlaps coexist with native passage only about .472437.

A sensitivity test changes a single power. Rounding every time to the nearest multiple of $`2^{-25}`$ or $`2^{-26}`$ preserves all powers. At 27 fractional bits the hot-first pulse at zero-based index 526 moves from 41,622 to 41,623. At 28 fractional bits the original integer list returns. This statement concerns those four deterministic roundings of the centers. It gives no monotonicity in precision.

## One time for all the errors

Take the two weights and [fitted time columns](../experiments/joint_signed_sat_clock_seed.tsv) from `530160fdc`. Grant the existence of the simultaneous zeros in the specified six-dimensional boxes. The [independent calculation](../experiments/check_integer_powers_and_all_directions_of_the_shared_clock.py) uses the original two and four parity coordinates. For a vector $x$ of error bits write $`p_x=w^{|x|}`$. A site toggling mask $m$ contributes on each pair $`y=x\oplus m\ne x`$ the orthogonal projector

```math
 \frac{1}{p_x+p_y}\begin{pmatrix}p_y&-\sqrt{p_xp_y}\\[0pt] -\sqrt{p_xp_y}&p_x\end{pmatrix}.
```

A site touching no check contributes zero in this subspace. The single has sixty identical toggles. In the pair the private masks occur 59 times each and the joint mask once. Let $H$ be the sum, extended over both components. Its norm is at most 179. Begin at the hot amplitudes proportional to $`\sqrt{p_x}\exp(i\pi|x|/4)`$. Each pulse of length $s$ applies the joint unitary $`\exp(isH)`$. The two terms commute and act separately on the two factors. Compute the incoming energy $E$ by adding their expectations **before** that evolution. The ideal unrounded power at $`N=239`$ is

```math
 L=s\sqrt{E(4N-E)} .
```

Indeed the local dispersion is $`\vartheta(u)=\arccos(1-u/2)`$, so the multiplier of the physical power in the continuous time is $`\vartheta'(E/N)/N`$. Computing separate times from the two component energies would change the experiment.

At both centers each component ends within $`2^{-149}`$ in norm of its final ground line. Interchanging the baths at each pulse but retaining the intended final test gives squared residual above .00099 for each component. The nearest half-integer is over $`2^{-14}`$ away from every central $L$. The closest indices are 985 cold first and 526 hot first. Across the four coarser grids the margins still exceed $`2^{-15}`$ for the respective rounded choices.

## Absolute stability

Change every duration by at most $`2^{-53}`$. Telescoping unitaries limits the distance between the two normalized incoming states to $`179\cdot1134\cdot2^{-53}`$. Since $`\sqrt E=\lVert H^{1/2}\psi\rVert`$, the change of the root energy is at most another factor $`\sqrt{179}\lt669/50`$. On $`0\le x\le\sqrt{179}`$ the function $`x\sqrt{956-x^2}`$ is increasing with Lipschitz constant $`\sqrt{956}\lt773/25`$. For instance, compare squares for monotonicity and use the decreasing second factor for the upper slope. Thus even an incoming energy near zero causes no singularity in this comparison. With $`s\le6401`$, the change in $L$ is at most

```math
 (478+6401\cdot414\cdot179\cdot1134)2^{-53}\lt 2^{-14}-2^{-56}.
```

[Lean](../lean/CommonClockTiming.lean) checks the undifferentiated comparison and the final strict margin as `CommonClockTiming.ordered` and `CommonClockTiming.commonClock`, given the squared-energy relations, root-energy change, time bounds and center margin. Lean 4.19 at trust zero reports `propext`, `Classical.choice` and `Quot.sound`. The state variation and matrix enclosures are separate mathematical checks.

## The directions that are released

For the 239-site calculation the original row load and swap restrict exactly to the eight error sectors and their outgoing directions because shifts preserving all three parities commute with each directional operation. The span of their uniform vectors is invariant, including with earlier work retained. Each individual direction within a common toggle class acts identically there. Use the normalized sum of its labels. This keeps six directions, namely hold, the three individual masks of multiplicities 60, 59 and 59, the shared mask of multiplicity one, and 60 untested flips. The last group remains distinct from hold.

Let $A$ be the resulting $`48\times8`$ load. At $x$ its row vector of direction amplitudes has squared entries

```math
 q_m(x)=\frac{n_m}{2N}\frac{p_{x\oplus m}}{p_x+p_{x\oplus m}}
```

for each group of $`n_m`$ moves, including the untested flips. Hold receives the remainder. The permutation $S$ toggles the data by the direction mask, leaving its label intact. Form and square the full matrix $`U=S(2AA^\top-I)`$. Given the required integer $k$, let $`M=U^kA`$. For reflection first left-multiply $M$ by the blockwise operation

```math
 \frac{(a+e_0)(a+e_0)^\top}{1+a_0}-I ,
```

where $a$ is the local column of nonnegative amplitudes and $`e_0`$ denotes hold. In both cases propagate by summing $`M_j\rho M_j^\top`$ over **all six** output blocks. Future powers are fixed independently of released work, so tracing each fresh label gives precisely the reduced state obtained by retaining all labels and tracing them at the end. Since the operators and observed projectors are real, propagate the real part of the initial density, including off-diagonal entries.

| Starting weight | Total steps | Direction ground | Reflected ground | Direction pass | Reflected pass |
| --- | ---: | ---: | ---: | ---: | ---: |
| Cold | 98,594,895 | .97130129 | .99999983 | .47243706 | .47243701 |
| Hot | 90,088,173 | .97352928 | .99999966 | .47243704 | .47243701 |

The extra hot-first step at index 526 changes the unreflected eight-sector measurement immediately by between .0036055 and .0036056 in total variation. After all remaining pulses the changes in each of the two unreflected probabilities in the table are below $`2^{-140}`$. This comparison only bounds these observables under this continuation.

## Native thresholds

Reprint both numbered inputs at the seeds of `2581f3af6`. Recover the literal rows without a gauge hint and then check the recovered rows against the known permutation. The first three masks have eight copies in each polarity and the fourth has 123. Taking one copy from each of the first three and all 246 copies of the fourth is a legal draw of 249 rows. At cap 128 the fourth mask alone is removed. This is a specified draw on a finite repeated-mask control.

Within any one error sector every exterior word has the same chance, by the translation argument. For one mask process the thirty literal pairs in order. Track $u,v$ equal to the first bank's excess over the second in counts of zero pairs and one pairs, and $c$ the total number of equal pairs. The number of mixed pairs is $`30-c`$, so the error against odd parity is $`1-(c\bmod2)`$. The sum of the two independently optimized pivot costs at opposite signs is

```math
 (c-|u|-|v|)/2 .
```

Use an explicit common bit in the two touching tables, summing over its two values only after multiplying counts. Sum both parities for the fourth mask. Each retained sector has exactly $`2^{236}`$ exterior words. With strict threshold $`45\cdot294/16`$ the nearest occupied passing and failing costs are 826 and 828 in **every** sector. The replay takes a word for each, fills its pivots and helpers, maps the names back and scores all 167,580 or 220,500 original clauses. The 32 complete returns have the predicted costs. For all sectors the passing fractions lie between .4724368 and .4724438. The displayed passage probabilities sum the sector rates with the actual direction law.

## Numerical enclosures

The calculation uses integer matrix arithmetic on a grid of step $`u=2^{-224}`$. The checker at `7b3855f0d` verifies the table decimals by rational inequalities. No floating-point eigenvalue or trigonometric evaluation enters a decision.

* **Calibration.** For dimensions two and four each entry of the generator costs at most $`3u`$ in absolute rounding error. Scale the argument by $`2^{-25}`$. Its norm is below $`1/32`$, and the error after scaling and rounding is below $`5u`$ in operator norm. The degree-42 Taylor series in Horner form has truncation error below $u$ by $`2/(32^{43}43!)\lt u`$. Changing the argument perturbs the polynomial by at most twice the argument error by telescoping powers. A real and imaginary grid rounding costs at most $`6u`$ in operator norm, contracted by at least a factor of 16 per inner level. Thus $`32u`$ covers the polynomial and truncation. Each of the 25 squarings about a unitary sends error $e$ to at most $`3e+6u`$ while $`e\le 1`$. This leaves less than $`2^{46}u`$ per pulse. The vector error starting from rounded square roots stays below $`2^{59}u`$, since each pulse adds at most twice its operator error plus $`3u`$. This covers the center residual claims including the rounded target projection. The total energy error is below $`2^{72}u`$ by expanding each quadratic form. For energies in $`[0,180]`$ the squared power before taking the root has derivative in energy bounded by $`6400^2\cdot956`$. Taking a square root by the half-power continuity bound and rounding adds less than $`2^{-56}`$ error to the power. The code tests the recorded margins with extra slack.
* **Directions.** A rounded load costs at most $`20u`$ in operator norm, by its dimensions and the individual root floors. Its reflected swap costs less than $`256u`$ including the product rounding. For the optional last reflection each entry errs by at most $`9u`$ by the quotient formula with denominator at least one. Hence $`512u`$ covers the matrix. Repeated squaring now costs at most $`3e+48u`$. For the 19 binary positions, each squared matrix is within $`2^{38}u`$. Applying at most 19 such matrices to the load, an optional extra walk step and the optional final reflection costs less than $`2^{46}u`$ in total operator error. The bound follows by telescoping against exact isometries, keeping computed norms below two.
* **All outcomes.** Each exact reduced channel contracts trace norm on Hermitian differences. Replacing its isometry by one within $e$ costs at most $`6e`$ on a computed real density of trace norm at most two, by expanding the difference before partial trace. Rounding the eight-by-eight output costs at most $`64u`$ in trace norm. The initial density error is below $`256u`$. Summing these charges over 1,134 pulses keeps trace error below $`2^{60}u`$, justifying the assumed norm bound. Allowing the rounded ground vector leaves every individual reported probability within $`2^{62}u`$ of its computed rational. The table check allows .499 units in the last shown decimal. For the changed pulse the two final rational differences are below $`2^{-145}`$ before applying this allowance.

## Transfer to the growing input

The numerical lists above use the exact-mean prescription on a fixed graph. Only the durations transfer to other graphs. On the typical family use the [incoming energy and two-sign local limit](what-direction-only-work-retains-across-many-signed-sat-walks.md#why-both-signs-occur-after-releasing-the-work), including its bounded-degree and hot-preparation hypotheses. Fit the times to increasing precision by the parent contraction, whose seed table is a single public constant independent of the formula size. One common positive time governs every frequency. The power requires the **total** incoming mean on the intended continuous trajectory, including the remaining components.

For example compute times to error $`O(N^{-4})`$. Prepare fresh hot copies with the retained score phase and simulate earlier continuous evolutions for calibration. At fixed total time, $`N^4`$ product-formula slices per pulse pay $`O(N^{-2})`$ operator error using the sum of $`O(N^2)`$ bounded commutator costs. Timing error costs $`O(N^{-3})`$ by the total generator norm. Use $`N^3`$ independent one-site projector tests for each incoming mean, with preparation and synthesis error per copy of order $`O(N^{-2})`$. Bounded variance gives error $`O(N^{-1/2})`$ outside probability $`O(N^{-2})`$ per pulse. Clip the estimate to the unit interval and choose an integer within one of the resulting power, capping it at $`2Ns+2`$. This costs polynomial time on all inputs, including off-promise failures, with a separate polynomial allowance for the calibration copies. The power sum is at most $`8260000N+O(1)`$. For example, given a polynomial bound on the number of gates, allocate each gate an inverse-polynomial approximation tolerance whose sum vanishes. Include the preparation, reversible score and erasure, all work releases, candidate completion and the full verifier in that count. The finite rounding lemma gives no exact integer guarantee for these sampled estimates.

Every incoming comparison history through the pulses has at most 1,133 weight changes. The isolated-angle lower bound keeps its energy density positive. Thus the parent local limit applies with both signs and the intended positive history retains limiting comparison weight $`2^{-1134}`$. No physical inverse-probability selection of that history is assumed. The equality here is a comparison of bounded local observables, with no assertion of closeness of the full density matrices. Therefore the empirical low-energy event retains the lower bound by polynomial approximation of continuous cutoffs, since each fixed moment averages bounded-support tests. Testing against the next axis is the 1,134th change. The [three-check residual](one-return-clock-for-single-and-touching-signed-sat-checks.md#where-the-intended-history-still-fails) persists on that history. Neither the local sign weight nor its diagnostic is a lower bound on the chance of a satisfying assignment. For the original site measurement at the stop, the [earlier verifier bound](what-direction-only-work-retains-across-many-signed-sat-walks.md#charge-the-final-hit-without-paying-for-the-removed-powers-twice) still applies on the typical noisy family, including clipped schedules on bad calibration events. The 239-site acceptance numbers are outside that family. These calculations yield no general SAT witness procedure.

```sh
python3 -B experiments/check_integer_powers_and_all_directions_of_the_shared_clock.py
lean --trust=0 -DwarningAsError=true lean/CommonClockTiming.lean
```
